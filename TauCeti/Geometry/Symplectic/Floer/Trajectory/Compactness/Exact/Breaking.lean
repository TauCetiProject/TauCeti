/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.CylinderSpace
import TauCeti.Dynamics.Flow.BrokenOrbit
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Dynamics.Flow.OrbitType
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Geometry.Symplectic.Floer.Stationary

/-!
# Breaking of Floer cylinders in a compact subset of an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, which need not be compact, and let
`Q ⊆ M` be compact, such as a sublevel set of the radial coordinate on the completion of a Liouville
domain. Let `H` be a smooth time-dependent Hamiltonian and `J_t` a smooth family of almost complex
structures tamed by `ω`. Consider Floer cylinders with values in `Q`: `C¹` maps
`u : ℝ × ℝ → M` of period one in `t`, solving `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, which are
smooth by elliptic regularity.

A sequence of them has a subsequence converging in `C¹` on compact subsets of the cylinder
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact`), but energy may escape along the
ends `s → ±∞`. This file proves that then the sequence **breaks**: if the one-periodic orbits of `H`
in `Q` are isolated, as nondegenerate orbits are, a sequence of Floer cylinders in `Q` from an orbit
`x₀` to an orbit `x₁ ≠ x₀` has a subsequence whose translates converge to a chain of Floer cylinders
running from `x₀ = y 0` to `y 1`, from `y 1` to `y 2`, …, and from `y ℓ` to `y (ℓ + 1) = x₁`.
The convergence holds in the compact-open topology on the space of Floer cylinders with values in
`Q` (`exists_subseq_forall_tendsto_translationFlow_of_mextDeriv_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), hence locally uniformly, pointwise and in `C¹` on compact
subsets (`exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_mextDeriv_eq`, in the same
namespace).

The action `A_H(x) = -∫_x α - ∫₀¹ H(t, x(t)) dt` is defined for every loop, so the loops need not be
contractible, and no bound on the energies is assumed. For closed weakly exact manifolds and
contractible loops the corresponding theorem is
`exists_subseq_forall_tendstoLocallyUniformly_comp_add_mem_periodicSolutions_of_isWeaklyExact`, in
the same namespace.

## Proof

The space of Floer cylinders with values in `Q`, with the compact-open topology, is a compact
metrizable space (`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.CylinderSpace`).
The translations `u ↦ u(· + c, ·)` form a flow on it. The action of the loop `u(0, ·)` is a Lyapunov
function of this flow: it is continuous, it does not increase along the flow, by the energy
identity, and it is constant along the orbit of `u` only if `u` has zero energy, that is, if `u`
does not depend on `s`.

So the rest points are the stationary cylinders over the one-periodic orbits in `Q`, which are
finite in number since they are isolated, and the theorem is the convergence of connecting orbits of
a flow to a broken orbit
(`Flow.exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet`).

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer cylinders in the completion of a Liouville domain).
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M}

/-- The translation flow along `s` on the space of Floer cylinders. -/
private noncomputable def cylinderFlow (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    Flow ℝ (floerCylinderSpace ω H J Q) :=
  (translationFlow ((1, 0) : ℝ × ℝ)).restrict isInvariant_translationFlow_floerCylinderSpace

private theorem val_cylinderFlow (c : ℝ) (u : floerCylinderSpace ω H J Q) :
    (cylinderFlow ω H J Q c u).val = translationFlow ((1, 0) : ℝ × ℝ) c u.val :=
  Flow.coe_restrict_apply _ _ c u

private theorem cylinderFlow_apply (c : ℝ) (u : floerCylinderSpace ω H J Q) (z : ℝ × ℝ) :
    (cylinderFlow ω H J Q c u).val z = u.val (z + (c, 0)) := by
  simp [cylinderFlow]

/-- The rest points of the translation flow are the cylinders that do not depend on `s`. -/
private theorem forall_cylinderFlow_eq_iff {u : floerCylinderSpace ω H J Q} :
    (∀ c, cylinderFlow ω H J Q c u = u) ↔ ∀ s t, u.val (s, t) = u.val (0, t) := by
  simp only [Subtype.ext_iff]
  exact ContinuousMap.forall_translationFlow_apply_eq_iff (u := u.val)

/-- The loops of a Floer cylinder converge along `l` when its translates do. -/
private theorem tendsto_of_tendsto_cylinderFlow {l : Filter ℝ} {u v : floerCylinderSpace ω H J Q}
    (h : Tendsto (fun c ↦ cylinderFlow ω H J Q c u) l (𝓝 v)) (t : ℝ) :
    Tendsto u.val (l ×ˢ 𝓝 t) (𝓝 (v.val (0, t))) :=
  ContinuousMap.tendsto_of_tendsto_translationFlow (by
    simpa only [comp_def, val_cylinderFlow] using (continuous_subtypeVal.tendsto v).comp h) t

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **The action does not increase along a Floer cylinder.** -/
private theorem antitone_action_cylinderFlow (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (u : floerCylinderSpace ω H J Q) :
    Antitone fun c ↦ exactLoopAction α.val H fun t ↦ (cylinderFlow ω H J Q c u).val (0, t) := by
  intro a b hab
  have hu' := (mem_floerCylinderSpace.1 u.property).1
  simpa [cylinderFlow_apply, exactLoopAction_def, fderiv_cylindrical_apply_stdComplexLineReal] using
    hω.neg_pathIntegral_sub_integral_le_sub_integral_Icc_of_mextDeriv_eq hα (G := fun z ↦ H z.2)
      ((Floer.contMDiff_uncurry_comp_snd hH).of_le (by simp))
      ((hu'.contMDiff hω hH hJ).of_le (by simp))
      (fun z ↦ hu'.apply_add_one z.1 z.2) hab (fun z ↦ J z.2 (u.val z))
      (fun z _ ↦ hJt z.2 (u.val z)) fun z _ ↦
        isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu'.isComplexLinearMap z)

/-- **The energy of a Floer cylinder** is the difference of the limits of its action. -/
private theorem lintegral_floerEnergyDensity_cylinder (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (u : floerCylinderSpace ω H J Q)
    {A₀ A₁ : ℝ}
    (h₀ : Tendsto (fun c ↦ exactLoopAction α.val H fun t ↦
      (cylinderFlow ω H J Q c u).val (0, t)) atBot (𝓝 A₀))
    (h₁ : Tendsto (fun c ↦ exactLoopAction α.val H fun t ↦
      (cylinderFlow ω H J Q c u).val (0, t)) atTop (𝓝 A₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u.val z) =
      ENNReal.ofReal (A₀ - A₁) := by
  have hu' := (mem_floerCylinderSpace.1 u.property).1
  exact hω.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq hα (hH.of_le (by simp))
    ((hu'.contMDiff hω hH hJ).of_le (by simp)) (fun z ↦ hu'.apply_add_one z.1 z.2)
    (fun z ↦ J z.2 (u.val z))
    (fun z _ ↦ hJt z.2 (u.val z))
    (fun z _ ↦
      isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu'.isComplexLinearMap z))
    (by simpa [cylinderFlow_apply, exactLoopAction_def] using h₀)
    (by simpa [cylinderFlow_apply, exactLoopAction_def] using h₁)

/-- **A Floer cylinder of constant action is stationary**, since its energy vanishes. -/
private theorem cylinderFlow_eq_of_forall_action_eq (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (u : floerCylinderSpace ω H J Q)
    (hu : ∀ c, exactLoopAction α.val H (fun t ↦ (cylinderFlow ω H J Q c u).val (0, t)) =
      exactLoopAction α.val H fun t ↦ u.val (0, t)) (c : ℝ) :
    cylinderFlow ω H J Q c u = u := by
  have hu' := (mem_floerCylinderSpace.1 u.property).1
  have hE := hω.lintegral_floerEnergyDensity_cylinder hα hH hJ hJt u
    (A₀ := exactLoopAction α.val H fun t ↦ u.val (0, t))
    (A₁ := exactLoopAction α.val H fun t ↦ u.val (0, t)) (by simp only [hu, tendsto_const_nhds])
    (by simp only [hu, tendsto_const_nhds])
  rw [sub_self, ENNReal.ofReal_zero] at hE
  exact forall_cylinderFlow_eq_iff.2 (hω.forall_apply_eq_of_lintegral_floerEnergyDensity_eq_zero
    (hH.of_le (by simp)) ((hu'.contMDiff hω hH hJ).of_le (by simp)) hu'.apply_add_one
    (fun z ↦ J z.2 (u.val z)) (fun z _ ↦ hJt z.2 (u.val z))
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1
      (hu'.isComplexLinearMap z)) hE) c

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The loop of a rest point of the translation flow is a one-periodic orbit in `Q`. -/
private theorem mem_periodicSolutions_of_cylinderFlow_eq {u : floerCylinderSpace ω H J Q}
    (hu : ∀ c, cylinderFlow ω H J Q c u = u) :
    (fun t ↦ u.val (0, t)) ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  have hu' := (mem_floerCylinderSpace.1 u.property).1
  exact mem_periodicSolutions_of_forall_apply_eq (hu'.contMDiff_one.mdifferentiable one_ne_zero)
    hu'.apply_add_one hu'.isComplexLinearMap (forall_cylinderFlow_eq_iff.1 hu)

variable [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The rest points are finite in number** when the one-periodic orbits in `Q` are isolated. -/
private theorem finite_setOf_cylinderFlow_eq [CompactSpace (floerCylinderSpace ω H J Q)]
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1, (∀ t, x t ∈ Q) →
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        (∀ t, x' t ∈ Q) → x' 0 = p → x' = x) :
    {u : floerCylinderSpace ω H J Q | ∀ c, cylinderFlow ω H J Q c u = u}.Finite := by
  -- Near a rest point `u`, every rest point has the same orbit, hence is `u`.
  refine Flow.finite_setOf_forall_apply_eq _ fun u hu ↦ ?_
  have hev := (((continuous_eval_const ((0 : ℝ), (0 : ℝ))).comp
    continuous_subtypeVal).tendsto u).eventually
      (hiso _ (mem_periodicSolutions_of_cylinderFlow_eq hu) fun t ↦
        (mem_floerCylinderSpace.1 u.property).2 _)
  filter_upwards [hev] with v hv hvfix
  have h := hv _ (mem_periodicSolutions_of_cylinderFlow_eq hvfix)
    (fun t ↦ (mem_floerCylinderSpace.1 v.property).2 _) rfl
  refine Subtype.ext (ContinuousMap.ext fun ⟨s, t⟩ ↦ ?_)
  rw [forall_cylinderFlow_eq_iff.1 hvfix, forall_cylinderFlow_eq_iff.1 hu]
  exact congrFun h t

/-- **A Floer cylinder runs between two rest points**, if there are finitely many of them: the
stationary cylinders over the limits of its loops. -/
private theorem exists_mem_unstableSet_inter_stableSet [CompactSpace (floerCylinderSpace ω H J Q)]
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hcont : Continuous fun u : floerCylinderSpace ω H J Q ↦
      exactLoopAction α.val H fun t ↦ u.val (0, t))
    (hfin : {u : floerCylinderSpace ω H J Q | ∀ c, cylinderFlow ω H J Q c u = u}.Finite)
    (u : floerCylinderSpace ω H J Q) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ t, Tendsto (fun s ↦ u.val (s, t)) atBot (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto (fun s ↦ u.val (s, t)) atTop (𝓝 (x₁ t))) :
    ∃ p q : floerCylinderSpace ω H J Q, (∀ z, p.val z = x₀ z.2) ∧ (∀ z, q.val z = x₁ z.2) ∧
      u ∈ (cylinderFlow ω H J Q).unstableSet p ∩ (cylinderFlow ω H J Q).stableSet q := by
  obtain ⟨p, q, hp, hq, hmem⟩ := Flow.exists_mem_unstableSet_inter_stableSet_of_finite hcont
    (hω.antitone_action_cylinderFlow hα hH hJ hJt u)
    (hω.cylinderFlow_eq_of_forall_action_eq (J := J) (Q := Q) hα hH hJ hJt) hfin
  refine ⟨p, q, fun z ↦ ?_, fun z ↦ ?_, hmem⟩
  · exact (forall_cylinderFlow_eq_iff.1 hp z.1 z.2).trans (tendsto_nhds_unique
      ((tendsto_of_tendsto_cylinderFlow (Flow.mem_unstableSet.1 hmem.1) z.2).comp
        (tendsto_id.prodMk tendsto_const_nhds)) (hx₀ z.2))
  · exact (forall_cylinderFlow_eq_iff.1 hq z.1 z.2).trans (tendsto_nhds_unique
      ((tendsto_of_tendsto_cylinderFlow (Flow.mem_stableSet.1 hmem.2) z.2).comp
        (tendsto_id.prodMk tendsto_const_nhds)) (hx₁ z.2))

/-- **Floer cylinders in a compact subset of an exact manifold converge to broken trajectories**, in
the space of Floer cylinders with values in `Q`. Let `ω = dα` be a nondegenerate exact two-form on
`M` and let `Q ⊆ M` be compact. Let `H` be a smooth time-dependent Hamiltonian whose one-periodic
orbits in `Q` are isolated at `t = 0` among the one-periodic orbits in `Q`, and let `J_t` be a
smooth family of almost complex structures tamed by `ω`. Let `u k` be Floer cylinders with values in
`Q` whose loops converge pointwise to `x₀` as `s → -∞` and to `x₁ ≠ x₀` as `s → ∞`. Then there are
a subsequence `φ`, a number `ℓ`, shifts `τ 0, …, τ ℓ`, Floer cylinders `g 0, …, g ℓ` with values in
`Q` and one-periodic orbits `x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` of `H` in `Q`, such that:

* the translates of `u (φ n)` by `τ j n` along `s` converge to `g j` in the compact-open topology,
  and `τ (j + 1) n - τ j n → ∞`;
* the loops of `g j` converge to `y j` as `s → -∞` and to `y (j + 1)` as `s → ∞`;
* the action `A_H(x) = -∫_x α - ∫₀¹ H(t, x(t)) dt` satisfies `A_H(y (j + 1)) < A_H(y j)`, and the
  energy of `g j` is `A_H(y j) - A_H(y (j + 1))`. -/
theorem exists_subseq_forall_tendsto_translationFlow_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1, (∀ t, x t ∈ Q) →
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        (∀ t, x' t ∈ Q) → x' 0 = p → x' = x)
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, u k ∈ floerCylinderSpace ω H J Q) {x₀ x₁ : ℝ → M} (hne : x₀ ≠ x₁)
    (hx₀ : ∀ k t, Tendsto (fun s ↦ u k (s, t)) atBot (𝓝 (x₀ t)))
    (hx₁ : ∀ k t, Tendsto (fun s ↦ u k (s, t)) atTop (𝓝 (x₁ t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → C(ℝ × ℝ, M), ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧ ∀ t, y i t ∈ Q) ∧
      (∀ j, g j ∈ floerCylinderSpace ω H J Q) ∧
      (∀ j, Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (τ j n) (u (φ n))) atTop
        (𝓝 (g j))) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j t, Tendsto (g j) (atBot ×ˢ 𝓝 t) (𝓝 (y j.castSucc t)) ∧
        Tendsto (g j) (atTop ×ˢ 𝓝 t) (𝓝 (y j.succ t))) ∧
      ∀ j, exactLoopAction α.val H (y j.succ) < exactLoopAction α.val H (y j.castSucc) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z) =
          ENNReal.ofReal
            (exactLoopAction α.val H (y j.castSucc) - exactLoopAction α.val H (y j.succ)) := by
  have := isCompact_iff_compactSpace.1
    (hω.isCompact_floerCylinderSpace_of_mextDeriv_eq hα hQ hH hJ hJt)
  have := metrizableSpace_floerCylinderSpace (ω := ω) (H := H) (J := J) hQ
  have hcont := (hω.continuousOn_exactLoopAction_floerCylinderSpace hα hQ hH hJ hJt 0).domRestrict
  have hanti := hω.antitone_action_cylinderFlow (J := J) (Q := Q) hα hH hJ hJt
  have hrest := hω.cylinderFlow_eq_of_forall_action_eq (J := J) (Q := Q) hα hH hJ hJt
  have hfin := finite_setOf_cylinderFlow_eq (J := J) hiso
  let v (k : ℕ) : floerCylinderSpace ω H J Q := ⟨u k, hu k⟩
  -- The translates of each cylinder run between the stationary cylinders over `x₀` and `x₁`.
  choose p q hp hq hpq using fun k ↦ hω.exists_mem_unstableSet_inter_stableSet hα hH hJ hJt
    hcont hfin (v k) (hx₀ k) (hx₁ k)
  have hp' (k : ℕ) : p k = p 0 :=
    Subtype.ext (ContinuousMap.ext fun z ↦ (hp k z).trans (hp 0 z).symm)
  have hq' (k : ℕ) : q k = q 0 :=
    Subtype.ext (ContinuousMap.ext fun z ↦ (hq k z).trans (hq 0 z).symm)
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hconv, hdiv, hg, hlt⟩ :=
    Flow.exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet hcont hanti hrest hfin
      (x := v) (fun h ↦ hne (funext fun t ↦ by rw [← hp 0 (0, t), h, hq 0 (0, t)]))
      fun k ↦ hp' k ▸ hq' k ▸ hpq k
  refine ⟨φ, hφ, ℓ, τ, fun j ↦ (g j).val, fun i t ↦ (y i).val (0, t),
    funext fun t ↦ by simp only [hy0, hp], funext fun t ↦ by simp only [hyl, hq],
    fun i ↦ ⟨mem_periodicSolutions_of_cylinderFlow_eq (hy i), fun t ↦
      (mem_floerCylinderSpace.1 (y i).property).2 _⟩,
    fun j ↦ (g j).property, fun j ↦ ?_, hdiv, fun j t ↦
      ⟨tendsto_of_tendsto_cylinderFlow (Flow.mem_unstableSet.1 (hg j).1) t,
        tendsto_of_tendsto_cylinderFlow (Flow.mem_stableSet.1 (hg j).2) t⟩,
    fun j ↦ ⟨(hlt j).1.trans (hlt j).2, ?_⟩⟩
  · simpa only [comp_def, val_cylinderFlow] using (continuous_subtypeVal.tendsto _).comp (hconv j)
  · exact hω.lintegral_floerEnergyDensity_cylinder hα hH hJ hJt (g j)
      ((hcont.tendsto _).comp (Flow.mem_unstableSet.1 (hg j).1))
      ((hcont.tendsto _).comp (Flow.mem_stableSet.1 (hg j).2))

/-- **Floer cylinders in a compact subset of an exact manifold converge to broken trajectories.**
Let `ω = dα` be a nondegenerate exact two-form on `M` and let `Q ⊆ M` be compact. Let `H` be a
smooth time-dependent Hamiltonian whose one-periodic orbits in `Q` are isolated at `t = 0` among
the one-periodic orbits in `Q`, as they are when they are nondegenerate
(`forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq`). Let `J_t` be a smooth family
of almost complex structures tamed by `ω`. Let `e : M → F` be a continuous map into a uniform
space.

Let `u_k : ℝ × ℝ → M` be `C¹` solutions of the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with values in `Q`, whose loops
converge pointwise to `x₀` as `s → -∞` and to `x₁ ≠ x₀` as `s → ∞`. Then there are a subsequence
`φ`, a number `ℓ`, shifts `τ 0, …, τ ℓ`, maps `g 0, …, g ℓ` and one-periodic orbits
`x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` of `H` in `Q`, such that:

* the translates `(s, t) ↦ u_{φ n} (s + τ j n, t)` converge to `g j`, locally uniformly after `e`,
  pointwise in `M` and in `C¹` in the charts at points of `Q`, and `τ (j + 1) n - τ j n → ∞`;
* each `g j` is a smooth Floer cylinder of period one in `t` with values in `Q`, whose loops
  converge to `y j` as `s → -∞` and to `y (j + 1)` as `s → ∞`;
* the action `A_H(x) = -∫_x α - ∫₀¹ H(t, x(t)) dt` satisfies `A_H(y (j + 1)) < A_H(y j)`, and the
  energy of `g j` is `A_H(y j) - A_H(y (j + 1))`. So no `g j` is stationary, and no energy is lost:
  the energies of the `g j` add up to `A_H(x₀) - A_H(x₁)`, the energy of each `u_k`. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1, (∀ t, x t ∈ Q) →
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        (∀ t, x' t ∈ Q) → x' 0 = p → x' = x)
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {F : Type*} [UniformSpace F]
    {e : M → F} (he : Continuous e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t)) (huQ : ∀ k z, u k z ∈ Q)
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    {x₀ x₁ : ℝ → M} (hne : x₀ ≠ x₁)
    (hx₀ : ∀ k t, Tendsto (fun s ↦ u k (s, t)) atBot (𝓝 (x₀ t)))
    (hx₁ : ∀ k t, Tendsto (fun s ↦ u k (s, t)) atTop (𝓝 (x₁ t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧ ∀ t, y i t ∈ Q) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z))) ∧
        ∀ x ∈ Q, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I x ∘ fun z ↦ u (φ n) (z + (τ j n, 0))))
          (fderiv ℝ (extChartAt I x ∘ g j)) atTop (g j ⁻¹' (extChartAt I x).source)) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (g j) ∧ (∀ s t, g j (s, t + 1) = g j (s, t)) ∧
        (∀ z, g j z ∈ Q) ∧
        ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z).toLinearMap) ∧
      (∀ j t, Tendsto (g j) (atBot ×ˢ 𝓝 t) (𝓝 (y j.castSucc t)) ∧
        Tendsto (g j) (atTop ×ˢ 𝓝 t) (𝓝 (y j.succ t))) ∧
      ∀ j, -pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H t (y j.succ t) <
          -pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H t (y j.castSucc t) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H t (y j.castSucc t)) -
              (-pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H t (y j.succ t))) := by
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hg, hconv, hdiv, hends, hlt⟩ :=
    hω.exists_subseq_forall_tendsto_translationFlow_of_mextDeriv_eq hα hQ hH hiso hJ hJt
      (u := fun k ↦ ⟨u k, (hu k).continuous⟩)
      (fun k ↦ mem_floerCylinderSpace.2 ⟨⟨hu k, hper k, hfl k⟩, huQ k⟩) hne hx₀ hx₁
  have hgS (j : Fin (ℓ + 1)) := mem_floerCylinderSpace.1 (hg j)
  simp only [← exactLoopAction_def]
  refine ⟨φ, hφ, ℓ, τ, fun j ↦ g j, y, hy0, hyl, hy, fun j ↦ ⟨?_, fun z ↦ ?_, fun x hx ↦ ?_⟩, hdiv,
    fun j ↦ ⟨(hgS j).1.contMDiff hω hH hJ, (hgS j).1.apply_add_one, (hgS j).2,
      (hgS j).1.isComplexLinearMap⟩, hends, hlt⟩
  · simpa using ContinuousMap.tendstoLocallyUniformly_comp_of_tendsto_translationFlow (hconv j) he
  · simpa using ContinuousMap.tendsto_apply_add_of_tendsto_translationFlow (hconv j) z
  · -- Convergence in the space of cylinders in `Q` is convergence in `C¹`.
    have hmem (n : ℕ) := isInvariant_translationFlow_floerCylinderSpace (τ j n)
      (show (⟨u (φ n), (hu (φ n)).continuous⟩ : C(ℝ × ℝ, M)) ∈ floerCylinderSpace ω H J Q from
        mem_floerCylinderSpace.2 ⟨⟨hu (φ n), hper (φ n), hfl (φ n)⟩, huQ (φ n)⟩)
    simpa only [ContinuousMap.coe_translationFlow_one_zero, ContinuousMap.coe_mk] using
      hω.tendstoLocallyUniformlyOn_fderiv_of_tendsto_floerCylinderSpace hα hQ hH hJ hJt
        (u := fun n ↦ ⟨_, hmem n⟩) (v := ⟨g j, hg j⟩) (tendsto_subtype_rng.2 (hconv j)) hx

end TauCeti.SmoothTwoForm.IsNondegenerate
