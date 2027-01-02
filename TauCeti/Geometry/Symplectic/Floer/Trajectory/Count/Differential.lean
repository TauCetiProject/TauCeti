/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Basic
public import TauCeti.RingTheory.NovikovModule.Grading
public import TauCeti.RingTheory.NovikovModule.KernelMap
public import TauCeti.RingTheory.NovikovModule.Topology
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Support
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The mod-two Floer differential in a closed symplectic manifold

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`, let `H` be a smooth
Hamiltonian of period one with nondegenerate one-periodic orbits, and let `J_t` be a smooth periodic
family of almost complex structures tamed by `σ`. The Floer chains of `H` modulo two are the
completed combinations of the capped contractible orbits `p` of `H`, that is, functions `f(p)` with
values in `ZMod 2` whose support contains finitely many `p` of action at least any given level
(`TauCeti.NovikovModule` for the potential `TauCeti.Floer.CappedOrbit.hamiltonianAction`). This file
defines the Floer differential

`(d f)(p₀) = ∑ f(p₁) #{u}`,

where `u` runs over the Floer trajectories of index one, up to translation, which run from the orbit
of `p₀` as `s → -∞` to the orbit of `p₁` as `s → ∞` and for which the cap of `p₀` is obtained by
following that of `p₁` along `u`. The numbers are the counts of
`TauCeti.SmoothTwoForm.floerTrajectoryCount` in the class `0`, read modulo two.

* **The differential is defined.** The energy identity gives `𝒜_H(p₀) < 𝒜_H(p₁)` if the coefficient
  is nonzero. For fixed `p₁` only finitely many `p₀` of action at least a given level have a nonzero
  coefficient, also if the periods of the action are dense in `ℝ`. Indeed, the level bounds the
  energy, and trajectories of bounded energy have bounded integrals of every closed two-form, so
  they represent finitely many classes
  (`TauCeti.SmoothTwoForm.finite_setOf_cylinderClass_eq_and_area_lt`). So the coefficients of `d f`
  are finite sums, and `d f` is again a completed combination.
* **It is Novikov-linear.** Recapping `p₁` and `p₀` by the same class does not change the
  coefficient, so `d` is linear over the Floer Novikov ring of `M` over `ZMod 2`. It is defined
  without reference caps. The entries of its matrix for a choice of reference caps are the series
  `∑_A n(x₁, x₀; A) e^(-A)` of the counts in the classes `A`.
* **It is filtered and graded.** The differential strictly lowers the action and raises the cochain
  degree `n - μ` by one.

The conventions are those of the pair-of-pants product `TauCeti.SmoothTwoForm.pairOfPantsProduct`:
inputs are at the ends `s → ∞` and the output is at the end `s → -∞`, on the same completed chains.

The coefficients are numbers of trajectories when these are finite in number: see
`TauCeti.SmoothTwoForm.finite_rigidFloerTrajectorySpace` for monotone manifolds. A coefficient for
which there are infinitely many trajectories up to translation is `0` by convention, and then the
map has no geometric meaning. The construction itself does not need the finiteness. That `d ∘ d = 0`
for regular data is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `floerDifferentialKernel`: the coefficient of a capped orbit in the differential of another.
* `floerDifferential`: the differential on completed chains.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `floerDifferentialKernel_vadd_vadd`: the recapping law of the coefficients.
* `finite_setOf_nonempty_rigidFloerTrajectorySpace_and_le_hamiltonianAction`: only finitely many
  capped orbits of action at least a given level have a trajectory of index one to a given one.
* `floerDifferentialKernel_mem_novikovModule`: the differential of a capped orbit is a completed
  combination.
* `floerDifferential_apply_val`: the coefficients of the differential of a chain.
* `floerDifferential_ofFinsupp_single_val`: the differential of a capped orbit.
* `coeff_coordinates_floerDifferential_basis`: the matrix of the differential.
* `exists_hamiltonianAction_lt_of_floerDifferential_apply_val_ne_zero`: the differential strictly
  lowers the action.
* `floerDifferential_mem_potentialFiltration`: the differential preserves the action filtration.
* `floerDifferential_mem_gradeBy`: the differential raises the cochain degree by one.
* `continuous_floerDifferential`: continuity.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the differential in monotone manifolds.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule

section Kernel

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))

/-- **The coefficients of the Floer differential.** The coefficient of the capped orbit `p₀` in the
differential of the capped orbit `p₁` is the number modulo two of the Floer trajectories of index
one, up to translation, from the orbit of `p₀` to the orbit of `p₁` whose class relative to the two
caps is zero, that is, for which the cap of `p₀` is obtained by following that of `p₁` along the
trajectory. The number is read as `0` if there are infinitely many, as in
`TauCeti.SmoothTwoForm.floerTrajectoryCount`. -/
def floerDifferentialKernel (p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    ZMod 2 :=
  floerTrajectoryCount hσ hc hH J p₀.2 p₁.2 0

/-- The defining equation of `TauCeti.SmoothTwoForm.floerDifferentialKernel`. -/
theorem floerDifferentialKernel_def
    (p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    floerDifferentialKernel hσ hc hH J p₁ p₀ = floerTrajectoryCount hσ hc hH J p₀.2 p₁.2 0 :=
  (rfl)

variable {hσ hc hH J}

/-- If a coefficient of the Floer differential is nonzero, there is a Floer trajectory of index one
between the two orbits, of class `0` relative to the two caps. -/
theorem nonempty_rigidFloerTrajectorySpace_of_floerDifferentialKernel_ne_zero
    {p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)}
    (h : floerDifferentialKernel hσ hc hH J p₁ p₀ ≠ 0) :
    (rigidFloerTrajectorySpace hσ hc hH J p₀.2 p₁.2 0).Nonempty :=
  nonempty_rigidFloerTrajectorySpace_of_floerTrajectoryCount_ne_zero fun h₀ ↦
    h (by rw [floerDifferentialKernel_def, h₀, Nat.cast_zero])

/-- **The degree of the coefficients.** If the coefficient of `p₀` in the differential of `p₁` is
nonzero, then `μ(p₀) = μ(p₁) - 1`. -/
theorem hamiltonianGrading_eq_of_floerDifferentialKernel_ne_zero
    {p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)}
    (h : floerDifferentialKernel hσ hc hH J p₁ p₀ ≠ 0) :
    CappedOrbit.hamiltonianGrading hσ hc hH p₀ =
      CappedOrbit.hamiltonianGrading hσ hc hH p₁ - 1 := by
  simpa using hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace
    (nonempty_rigidFloerTrajectorySpace_of_floerDifferentialKernel_ne_zero h)

/-- **The action bound of the coefficients.** If the coefficient of `p₀` in the differential of `p₁`
is nonzero, then `𝒜_H(p₀) < 𝒜_H(p₁)`. -/
theorem hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
    {p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)}
    (h : floerDifferentialKernel hσ hc hH J p₁ p₀ ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha hH p₀ < CappedOrbit.hamiltonianAction hσ ha hH p₁ := by
  simpa using hamiltonianAction_lt_add_area_of_nonempty_rigidFloerTrajectorySpace ha hHper hJ
    hJper hJt (nonempty_rigidFloerTrajectorySpace_of_floerDifferentialKernel_ne_zero h)

/-- The action bound of
`TauCeti.SmoothTwoForm.hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero` as a potential bound
with the constant `0`, which is the form in which `TauCeti.NovikovModule.kernelMap` takes it. -/
theorem hamiltonianAction_le_add_zero_of_floerDifferentialKernel_ne_zero
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
    (p₁ p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t))
    (h : floerDifferentialKernel hσ hc hH J p₁ p₀ ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha hH p₀ ≤ CappedOrbit.hamiltonianAction hσ ha hH p₁ + 0 :=
  (hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero ha hHper hJ hJper hJt h).le.trans_eq
    (add_zero _).symm

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hH J)
  (x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
  (κ₁ : OrbitCapClass a c x₁)
  (x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
  (κ₀ : OrbitCapClass a c x₀)

/-- **The recapping law of the coefficients.** Recapping both orbits by the same class `B` does not
change the coefficients of the Floer differential. -/
@[simp]
theorem floerDifferentialKernel_vadd_vadd (B : SphericalPeriodGroup a c) :
    floerDifferentialKernel hσ hc hH J ⟨x₁, B +ᵥ κ₁⟩ ⟨x₀, B +ᵥ κ₀⟩ =
      floerDifferentialKernel hσ hc hH J ⟨x₁, κ₁⟩ ⟨x₀, κ₀⟩ := by
  simp [floerDifferentialKernel_def]

/-- **The coefficients at a recapped output.** Relative to reference caps `κ₁` and `κ₀`, the
coefficient of the output recapped by `B` is the count of Floer trajectories of index one in the
class `-B`. -/
theorem floerDifferentialKernel_vadd_right (B : SphericalPeriodGroup a c) :
    floerDifferentialKernel hσ hc hH J ⟨x₁, κ₁⟩ ⟨x₀, B +ᵥ κ₀⟩ =
      floerTrajectoryCount hσ hc hH J κ₀ κ₁ (-B) := by
  simpa [floerDifferentialKernel_def] using
    congrArg (Nat.cast (R := ZMod 2)) (floerTrajectoryCount_vadd_vadd hσ hc hH J κ₀ κ₁ 0 B 0)

end Recapping

end Kernel

section Differential

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
  (hnd : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x 0))

include ha hHper hJ hJper hJt hnd

/-- **Finitely many outputs above every action level.** For a capped orbit `p₁` and every `T`, only
finitely many capped orbits `p₀` of action at least `T` have a Floer trajectory of index one to
`p₁` along which the cap of `p₀` is obtained from that of `p₁`, whether or not these trajectories
are finite in number up to translation. -/
theorem finite_setOf_nonempty_rigidFloerTrajectorySpace_and_le_hamiltonianAction
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) (T : ℝ) :
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t) |
      (rigidFloerTrajectorySpace hσ hc hH J p₀.2 p₁.2 0).Nonempty ∧
        T ≤ CappedOrbit.hamiltonianAction hσ ha hH p₀}.Finite := by
  have : Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1) :=
    (hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      (hH.of_le (by simp)) fun γ hγ ↦ hnd γ (contractiblePeriodicSolutions_subset hγ)).to_subtype
  -- Fix a reference cap `k y` of every orbit `y`.
  let k (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1) :
    OrbitCapClass a c y := Classical.arbitrary _
  -- It suffices to bound the recappings of each orbit by their period.
  refine (forall_finite_ge_iff_forall_finite_vadd_lt
    (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hH) k
    {p₀ | (rigidFloerTrajectorySpace hσ hc hH J p₀.2 p₁.2 0).Nonempty}).2 (fun y C ↦ ?_) T
  -- The trajectories whose left end is recapped by `B` have class `-B`.
  refine ((finite_setOf_cylinderClass_eq_and_area_lt hσ ha hH hHper hJ hJper hJt hnd
    (k y) p₁.2 C).image Neg.neg).subset fun B ⟨h, hC⟩ ↦ ⟨-B, ⟨?_, ?_⟩, neg_neg B⟩
  · have hB := rigidFloerTrajectorySpace_vadd_vadd hσ hc hH J (k y) p₁.2 0 B 0
    rw [zero_vadd, add_zero, zero_sub] at hB
    rw [Set.mem_ofPred_eq, hB] at h
    obtain ⟨u, hu, -, huB⟩ := nonempty_rigidFloerTrajectorySpace_iff.1 h
    exact ⟨u, hu, huB⟩
  · simpa using hC

/-- **The differential of a capped orbit is a completed combination.** For a capped orbit `p₁` and
every `T`, only finitely many capped orbits of action at least `T` have a nonzero coefficient in the
differential of `p₁`. -/
theorem floerDifferentialKernel_mem_novikovModule
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    floerDifferentialKernel hσ hc hH J p₁ ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH) :=
  mem_iff_finite_ge.2 fun T ↦
    (finite_setOf_nonempty_rigidFloerTrajectorySpace_and_le_hamiltonianAction hσ ha hc hH hHper hJ
      hJper hJt hnd p₁ T).subset fun _ ⟨h, hT⟩ ↦
        ⟨nonempty_rigidFloerTrajectorySpace_of_floerDifferentialKernel_ne_zero h, hT⟩

variable [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)]

/-- **The mod-two Floer differential** of completed Floer chains in a closed connected symplectic
manifold, as a linear map over the Floer Novikov ring. The coefficient of the capped orbit `p₀` in
`d f` is the finite sum of `f(p₁)` times the number of Floer trajectories of index one, up to
translation, along which the cap of `p₀` is obtained from that of `p₁`
(`TauCeti.SmoothTwoForm.floerDifferential_apply_val`), read as `0` if there are infinitely many
(`TauCeti.SmoothTwoForm.floerDifferentialKernel`). There are finitely many contractible orbits since
they are nondegenerate; this is an instance argument, since the module structure over the Novikov
ring depends on it. -/
def floerDifferential :
    letI := module (R := ZMod 2) (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hH)
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH) :=
  novikovKernelMap (C := 0) (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hH)
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hH)
    (hamiltonianAction_le_add_zero_of_floerDifferentialKernel_ne_zero ha hHper hJ hJper hJt)
    (floerDifferentialKernel_mem_novikovModule hσ ha hc hH hHper hJ hJper hJt hnd)
    fun B x₁ κ₁ x₀ κ₀ ↦ floerDifferentialKernel_vadd_vadd hσ hc hH J x₁ κ₁ x₀ κ₀ B

/-- The Floer differential is the kernel map (`TauCeti.NovikovModule.kernelMap`) of its
coefficients, for any constant `C` in the action bound. -/
theorem floerDifferential_eq_kernelMap {C : ℝ}
    (hm : ∀ p₁ p₀, floerDifferentialKernel hσ hc hH J p₁ p₀ ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha hH p₀ ≤ CappedOrbit.hamiltonianAction hσ ha hH p₁ + C)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)) :
    floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd f =
      kernelMap hm (floerDifferentialKernel_mem_novikovModule hσ ha hc hH hHper hJ hJper hJt hnd)
        f := by
  ext p
  rw [floerDifferential, novikovKernelMap_apply, kernelMap_apply_val, kernelMap_apply_val]

/-- The coefficient of the capped orbit `p₀` in the differential of a chain. The sum has finitely
many nonzero terms. -/
@[simp]
theorem floerDifferential_apply_val
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    (floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd f).val p₀ =
      ∑ᶠ p₁, f.val p₁ * floerDifferentialKernel hσ hc hH J p₁ p₀ := by
  rw [floerDifferential, novikovKernelMap_apply, kernelMap_apply_val]

/-- **The differential of a capped orbit.** The differential of the capped orbit `p₁`, as a chain,
has the coefficients `TauCeti.SmoothTwoForm.floerDifferentialKernel` of `p₁`. -/
@[simp]
theorem floerDifferential_ofFinsupp_single_val
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)) :
    (floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd
      (ofFinsupp (CappedOrbit.hamiltonianAction (c := c) hσ ha hH) (Finsupp.single p₁ 1))).val =
      floerDifferentialKernel hσ hc hH J p₁ := by
  rw [floerDifferential, novikovKernelMap_apply, kernelMap_ofFinsupp_single_val]

/-- **The matrix of the Floer differential.** Let `κ y` be reference caps of the orbits `y` of `H`.
In the differential of the reference capped orbit `(y₁, κ y₁)`, the coordinate at the orbit `y₀` is
a Novikov series whose coefficient at `B` is the count
`TauCeti.SmoothTwoForm.floerTrajectoryCount` in the class `-B` relative to the reference caps,
modulo two: the number of Floer trajectories of index one of this class, up to translation, or `0`
if there are infinitely many. -/
theorem coeff_coordinates_floerDifferential_basis
    (κ : ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
      OrbitCapClass a c y)
    (y₁ y₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
    (B : SphericalPeriodGroup a c) :
    letI := module (R := ZMod 2) (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha hH)
    (coordinates (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hH) κ
      (floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hH) κ y₁)) y₀).coeff B =
      floerTrajectoryCount hσ hc hH J (κ y₀) (κ y₁) (-B) := by
  rw [floerDifferential, novikovKernelMap_apply, coordinates_kernelMap_basis _ _ _ _
    fun B x₁ κ₁ x₀ κ₀ ↦ floerDifferentialKernel_vadd_vadd hσ hc hH J x₁ κ₁ x₀ κ₀ B,
    coordinates_coeff]
  exact floerDifferentialKernel_vadd_right hσ hc hH J y₁ (κ y₁) y₀ (κ y₀) B

/-- **The differential strictly lowers the action.** Every capped orbit `p₀` in the support of `d f`
has action strictly less than some capped orbit in the support of `f`. -/
theorem exists_hamiltonianAction_lt_of_floerDifferential_apply_val_ne_zero
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)}
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H t)}
    (h : (floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd f).val p₀ ≠ 0) :
    ∃ p₁, f.val p₁ ≠ 0 ∧
      CappedOrbit.hamiltonianAction hσ ha hH p₀ < CappedOrbit.hamiltonianAction hσ ha hH p₁ := by
  rw [floerDifferential_apply_val] at h
  obtain ⟨p₁, hp₁⟩ := exists_ne_zero_of_finsum_ne_zero h
  exact ⟨p₁, left_ne_zero_of_mul hp₁, hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero ha
    hHper hJ hJper hJt (right_ne_zero_of_mul hp₁)⟩

/-- **The differential preserves the action filtration.** The differential of a chain supported on
capped orbits of action at most `D` is supported on capped orbits of action at most `D`. -/
theorem floerDifferential_mem_potentialFiltration {D : ℝ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)}
    (hf : f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha hH) D) :
    floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd f ∈
      potentialFiltration (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH) D := by
  rw [floerDifferential, novikovKernelMap_apply, ← add_zero D]
  exact kernelMap_mem_potentialFiltration _ _ hf

/-- **The differential raises the cochain degree by one.** Let the capped orbits be graded by the
cochain degree `n - μ`, where `2n` is the dimension of the manifold. The differential of a chain of
degree `i` has degree `i + 1`. -/
theorem floerDifferential_mem_gradeBy {i : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)}
    (hf : f ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc hH p) i) :
    floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd f ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha hH)
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc hH p)
        (i + 1) := by
  rw [floerDifferential, novikovKernelMap_apply]
  refine kernelMap_mem_gradeBy _ _ (fun p₁ p₀ h ↦ ?_) hf
  rw [hamiltonianGrading_eq_of_floerDifferentialKernel_ne_zero h]
  ring

/-- The Floer differential is continuous for the topology given by the action filtration. -/
theorem continuous_floerDifferential :
    Continuous (floerDifferential hσ ha hc hH hHper hJ hJper hJt hnd) := by
  rw [floerDifferential]
  refine Continuous.congr ?_ fun f ↦ (novikovKernelMap_apply _ _ _ _ _ f).symm
  exact continuous_kernelMap _ _

end Differential

end TauCeti.SmoothTwoForm
