/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Grading.PositiveEnd
public import TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
public import TauCeti.Topology.Homotopy.CylinderLoops
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Basic

/-!
# The index of a Floer trajectory

Let `(M, σ)` be a closed symplectic manifold, `ω` the area and `c` the first Chern number on its
spherical classes, and let `u` be a Floer trajectory (`TauCeti.SmoothTwoForm.IsFloerTrajectory`) of
a Hamiltonian `H` from a contractible orbit `x₀` to a contractible orbit `x₁`. A cap class `κ₁` of
`x₁` is transported along `u` to a cap class `u^*κ₁` of `x₀`. So together with a cap class `κ₀` of
`x₀` the trajectory has a class `B = κ₀ - u^*κ₁` in the spherical period group.

The *index* of `u` is `ind(u) = μ(x₁, κ₁) - μ(x₀, κ₀) + 2 c(B)`, which does not depend on the cap
classes. For nondegenerate orbits it is the Fredholm index of the linearized operator along `u`
(`TauCeti.Floer.IsUnitaryCylinderFrame.index_jetOperator_floerFrameConformalJetCoeff`), and so the
expected dimension of the space of parametrized trajectories near `u`. A trajectory which does not
depend on `s` has index zero.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm.IsFloerTrajectory`:

* `transport`: the transport of cap classes along a trajectory, from its end to its start.
* `index`: the index `ind(u)`.

## Main results

* `index_eq`: the formula for `ind(u)` at arbitrary cap classes.
* `index_eq_zero_of_forall_apply_eq`: stationary trajectories have index zero.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Mathematics Series 7, 1999, Lectures 1 and 2, on the index of trajectories.
* H. Hofer and D. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progress in Mathematics 133, Birkhäuser, 1995, on capped orbits.
-/

public section

noncomputable section

open Function Set Filter MeasureTheory CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}

namespace IsFloerTrajectory

variable {x₀ x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

/-- The loops of a Floer trajectory converge in `C(I, M)` to the orbit at which it starts. -/
private theorem tendsto_cylinderLoops_atBot (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) :
    Tendsto (cylinderLoops u hu.contMDiff_one.continuous) atBot
      (𝓝 (orbitLoop x₀).toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ by
    simpa [Function.comp_def, Prod.map] using (hu.tendsto_atBot t).comp
      ((tendsto_id (α := ℝ)).prodMap (continuous_subtypeVal.tendsto t))

/-- The loops of a Floer trajectory converge in `C(I, M)` to the orbit at which it ends. -/
private theorem tendsto_cylinderLoops_atTop (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) :
    Tendsto (cylinderLoops u hu.contMDiff_one.continuous) atTop
      (𝓝 (orbitLoop x₁).toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ by
    simpa [Function.comp_def, Prod.map] using (hu.tendsto_atTop t).comp
      ((tendsto_id (α := ℝ)).prodMap (continuous_subtypeVal.tendsto t))

/-- The cap class of the orbit at which a Floer trajectory starts obtained by following a cap class
of the orbit at which it ends along the trajectory
(`TauCeti.Floer.OrbitCapClass.transportAlong`). -/
def transport (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ : OrbitCapClass ω c x₁) :
    OrbitCapClass ω c x₀ :=
  OrbitCapClass.transportAlong (cylinderLoopHomotopy hu.contMDiff_one.continuous
    (apply_mk_zero_eq_apply_mk_one fun z ↦ hu.apply_add_one z.1 z.2)
    hu.tendsto_cylinderLoops_atBot hu.tendsto_cylinderLoops_atTop) κ

/-- The transport of cap classes along a trajectory is
`TauCeti.Floer.OrbitCapClass.transportAlong` for the homotopy of its loops. -/
theorem transport_def (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (κ : OrbitCapClass ω c x₁)
    (h₀ : Tendsto (cylinderLoops u hu.contMDiff_one.continuous) atBot
      (𝓝 (orbitLoop x₀).toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.contMDiff_one.continuous) atTop
      (𝓝 (orbitLoop x₁).toContinuousMap)) :
    hu.transport κ = OrbitCapClass.transportAlong
      (cylinderLoopHomotopy hu.contMDiff_one.continuous
        (apply_mk_zero_eq_apply_mk_one fun z ↦ hu.apply_add_one z.1 z.2) h₀ h₁) κ :=
  (rfl)

/-- Transport along a trajectory preserves the class by which two cap classes differ. -/
@[simp]
theorem transport_vsub_transport (hu : IsFloerTrajectory σ H J x₀.val x₁.val u)
    (κ' κ : OrbitCapClass ω c x₁) : hu.transport κ' -ᵥ hu.transport κ = κ' -ᵥ κ :=
  OrbitCapClass.transportAlong_vsub_transportAlong _ _ _

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  (hu : IsFloerTrajectory σ H J x₀.val x₁.val u) (hσ : σ.IsSymplectic)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

/-! ### The index -/

/-- The right-hand side of the formula for the index, for given cap classes of the orbits. -/
private def indexAt (κ₀ : OrbitCapClass ω c x₀) (κ₁ : OrbitCapClass ω c x₁) : ℤ :=
  hσ.orbitGrading hH hc ⟨x₁, κ₁⟩ - hσ.orbitGrading hH hc ⟨x₀, κ₀⟩ +
    2 * PeriodGroup.chern _ _ (κ₀ -ᵥ hu.transport κ₁)

/-- The formula for the index does not depend on the cap classes. -/
private theorem indexAt_eq (κ₀' κ₀ : OrbitCapClass ω c x₀) (κ₁' κ₁ : OrbitCapClass ω c x₁) :
    hu.indexAt hσ hH hc κ₀' κ₁' = hu.indexAt hσ hH hc κ₀ κ₁ := by
  have hg : κ₀' -ᵥ hu.transport κ₁' =
      (κ₀' -ᵥ κ₀) + (κ₀ -ᵥ hu.transport κ₁) - (κ₁' -ᵥ κ₁) := by
    rw [← hu.transport_vsub_transport,
      ← OrbitCapClass.neg_vsub_eq_vsub_rev (hu.transport κ₁) (hu.transport κ₁'), sub_neg_eq_add,
      OrbitCapClass.vsub_add_vsub_cancel, OrbitCapClass.vsub_add_vsub_cancel]
  have h := congrArg (PeriodGroup.chern _ _) hg
  simp only [map_sub, map_add] at h
  unfold indexAt
  linear_combination 2 * h + hσ.orbitGrading_sub_orbitGrading hH hc κ₁' κ₁ -
    hσ.orbitGrading_sub_orbitGrading hH hc κ₀' κ₀

variable (ω) in
/-- The **index** `μ(x₁, κ₁) - μ(x₀, κ₀) + 2 c(κ₀ - u^*κ₁)` of a Floer trajectory `u` in a closed
symplectic manifold, for any cap classes `κ₀`, `κ₁` of the orbits `x₀`, `x₁` at which it starts and
ends (`TauCeti.SmoothTwoForm.IsFloerTrajectory.index_eq`). -/
def index : ℤ :=
  hu.indexAt hσ hH hc (Classical.arbitrary (OrbitCapClass ω c x₀)) (Classical.arbitrary _)

/-- **The index can be computed with every choice of cap classes** of the two orbits. -/
theorem index_eq (κ₀ : OrbitCapClass ω c x₀) (κ₁ : OrbitCapClass ω c x₁) :
    hu.index ω hσ hH hc = hσ.orbitGrading hH hc ⟨x₁, κ₁⟩ - hσ.orbitGrading hH hc ⟨x₀, κ₀⟩ +
      2 * PeriodGroup.chern _ _ (κ₀ -ᵥ hu.transport κ₁) :=
  hu.indexAt_eq hσ hH hc _ κ₀ _ κ₁

/-- The index of a Floer trajectory which does not depend on `s` vanishes. -/
theorem index_eq_zero_of_forall_apply_eq (hst : ∀ s t, u (s, t) = u (0, t)) :
    hu.index ω hσ hH hc = 0 := by
  obtain ⟨h, hux⟩ := hu.eq_of_forall_apply_eq hst
  obtain rfl := Subtype.ext h
  let κ : OrbitCapClass ω c x₀ := Classical.arbitrary _
  have hκ : hu.transport κ = κ := OrbitCapClass.transportAlong_cylinderLoopHomotopy_eq_self _ _ _ _
    (fun s t ↦ by rw [hux]) κ
  rw [hu.index_eq hσ hH hc κ κ, hκ, OrbitCapClass.vsub_self]
  simp

end IsFloerTrajectory

end TauCeti.SmoothTwoForm
