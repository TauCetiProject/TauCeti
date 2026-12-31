/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation.Manifold
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation

/-!
# The levels of the action along a Floer cylinder

Let `ω` be a nondegenerate weakly exact two-form on a Hausdorff boundaryless manifold `M` modelled
on a finite-dimensional space, `H` a `C¹` time-dependent Hamiltonian and `u : ℝ × ℝ → M` a `C²`
Floer cylinder, `1`-periodic in `t`, solving `∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` with the
convention `ι_{X_H} ω = dH`, for an `s`-independent family `J_t` of almost complex structures
tamed by `ω`, one loop of which has a cap. The action `A_H(u(s, ·))` of its loops
(`TauCeti.contractibleLoopAction`) is antitone in `s`
(`TauCeti.SmoothTwoForm.IsNondegenerate.antitone_contractibleLoopAction`), since its drop over
`[a, b]` is the energy of `u` over `[a, b] × [0, 1]`. This file shows that it is strictly
antitone unless `u` is stationary, and that it then runs through every value strictly between
its limits at the two ends exactly once.

* **Continuity.** The action is differentiable, hence continuous, in `s` along any `C²` cylinder
  (`TauCeti.SmoothTwoForm.IsNondegenerate.differentiable_contractibleLoopAction`). This needs
  neither the Floer equation nor the almost complex structures.
* **Strictness.** If the action takes the same value at `a < b`, the energy of `u` over
  `[a, b] × [0, 1]` vanishes, so `∂_s u = 0` there
  (`TauCeti.SmoothTwoForm.IsNondegenerate.apply_eq_of_contractibleLoopAction_eq`) and
  `u (s + c, t) = u (s, t)` on an open rectangle for every `0 < c < b - a`. The translate of `u`
  by `c` solves the same Floer equation, as the data do not depend on `s`, so by unique
  continuation it agrees with `u` everywhere, and `u` is stationary
  (`TauCeti.SmoothTwoForm.forall_apply_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.forall_apply_eq_of_contractibleLoopAction_eq`). So the
  action is strictly antitone exactly when `u` is not stationary
  (`TauCeti.SmoothTwoForm.IsNondegenerate.strictAnti_contractibleLoopAction_iff`). Unique
  continuation is where the regularity of `J` and of the Hamiltonian vector fields, read in the
  charts of `M`, enters.
* **Levels.** If the action of a nonstationary Floer cylinder tends to `L₀` as `s → -∞` and to
  `L₁` as `s → ∞`, as it does for finite energy
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_contractibleLoopAction_atBot_and_atTop`),
  then its values are exactly the open interval `(L₁, L₀)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.range_contractibleLoopAction`), and each of them is the
  action of exactly one loop of `u`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.existsUnique_contractibleLoopAction_eq`).

So a nonstationary Floer cylinder from `x₀` to `x₁` can be parametrized by the action instead of
`s`: the loop of `u` at action `A_H(x₀) - ℓ`, for `ℓ ∈ (0, A_H(x₀) - A_H(x₁))`, is well defined.
This is the parametrization of Barraud and Cornea under which a Floer trajectory becomes a Moore
path in the free loop space of length `A_H(x₀) - A_H(x₁)`, independent of the translations
`(s, t) ↦ (s + c, t)`, which only shift `s`.

For an exact form `ω = dα` the action `-∫_γ α - ∫₀¹ H(t, γ(t)) dt` is defined for every loop `γ`,
without caps, and the strictness holds by the same argument
(`TauCeti.SmoothTwoForm.IsNondegenerate.forall_apply_eq_of_neg_pathIntegral_sub_integral_eq`).

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.apply_eq_of_contractibleLoopAction_eq`: a Floer cylinder does not depend on `s`
  over an interval at whose ends the action takes the same value.
* `IsNondegenerate.forall_apply_eq_of_contractibleLoopAction_eq`: a Floer cylinder along which the
  action takes the same value twice is stationary.
* `IsNondegenerate.strictAnti_contractibleLoopAction_iff`: the action is strictly antitone along a
  Floer cylinder exactly when the cylinder is not stationary.
* `IsNondegenerate.range_contractibleLoopAction`: along a nonstationary Floer cylinder the action
  takes exactly the values strictly between its limits at the two ends.
* `IsNondegenerate.existsUnique_contractibleLoopAction_eq`: each of these values is the action of
  exactly one loop.
* `IsNondegenerate.apply_eq_of_neg_pathIntegral_sub_integral_eq` and
  `IsNondegenerate.forall_apply_eq_of_neg_pathIntegral_sub_integral_eq`: the first two results for
  the action of an exact form.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), §1.4 (the action decreases along Floer cylinders).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722 (Floer trajectories as paths parametrized by the action).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3 (the evaluation maps of the Floer
  moduli spaces).
-/

public section

noncomputable section

open Filter Function Set MeasureTheory
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M}
  {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}

omit [I.Boundaryless] [T2Space M] in
/-- **A Floer cylinder does not move where the action is constant.** Let `ω` be a nondegenerate
weakly exact two-form, `H` a jointly `C¹` Hamiltonian and `u` a `C²` map, of period one in `t`,
one loop of which has a cap, solving the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on
the rectangle `[a, b] × [0, 1]` for almost complex structures `J z` along `u` tamed by `ω` there.
If the loops `u(a, ·)` and `u(b, ·)` have the same action, then `u (s, t)` does not depend on
`s ∈ [a, b]`, for `t ∈ [0, 1]`: the energy of `u` over `[a, b] × [0, 1]`, which is the drop of the
action, vanishes. -/
theorem IsNondegenerate.apply_eq_of_contractibleLoopAction_eq (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t)) {a b : ℝ}
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t))
    (hA : contractibleLoopAction ω.val H (fun t ↦ u (a, t)) =
      contractibleLoopAction ω.val H (fun t ↦ u (b, t)))
    {s s' t : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    u (s, t) = u (s', t) := by
  rcases le_or_gt b a with hba | hab
  · rw [le_antisymm (hs.2.trans (hba.trans hs'.1)) (hs'.2.trans (hba.trans hs.1))]
  have hper' (z : ℝ × ℝ) : u (z.1, z.2 + 1) = u z := hper z.1 z.2
  -- The energy over `[a, b] × [0, 1]` is the drop of the action, which vanishes.
  refine hω.apply_eq_of_setLIntegral_floerEnergyDensity_eq_zero hH (hu.of_le one_le_two)
    isPreconnected_Icc (by rw [interior_Icc, closure_Ioo hab.ne]) hJ hfloer ?_ hs hs' ht
  rw [hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper'
    hab.le (exists_isCap_of_exists_isCap hu hper' hcap b).choose_spec J hJ hfloer, hA, sub_self,
    ENNReal.ofReal_zero]

/-- **A Floer cylinder along which the action takes the same value twice is stationary.** Let `ω`
be a nondegenerate weakly exact two-form, `H` a jointly `C¹` Hamiltonian and `u` a `C²` map, of
period one in `t`, solving the Floer equation `∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` everywhere
for almost complex structures `J_t` tamed by `ω`, one loop of which has a cap. Suppose moreover
that `J` and the Hamiltonian vector fields of `H`, read in every chart of `M`, are `C¹`. If the
loops `u(a, ·)` and `u(b, ·)` with `a < b` have the same action, then `u` does not depend on `s` at
all: it agrees with its translates by small `c > 0` on an open rectangle
(`TauCeti.SmoothTwoForm.IsNondegenerate.apply_eq_of_contractibleLoopAction_eq`), hence everywhere
by unique continuation. -/
theorem IsNondegenerate.forall_apply_eq_of_contractibleLoopAction_eq (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {a b : ℝ} (hab : a < b)
    (hA : contractibleLoopAction ω.val H (fun t ↦ u (a, t)) =
      contractibleLoopAction ω.val H (fun t ↦ u (b, t))) :
    ∀ s t, u (s, t) = u (0, t) :=
  forall_apply_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq hJ hX (hu.of_le one_le_two)
    hfl hab zero_lt_one fun _ hs _ hs' _ ht ↦
      hω.apply_eq_of_contractibleLoopAction_eq hωe hH hu hper (fun z ↦ J z.2 (u z))
        (fun _ _ ↦ hJt _ _)
        (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl z)) hcap hA
        (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht)

/-- **The action is strictly antitone along a nonstationary Floer cylinder.** Under the hypotheses
of `TauCeti.SmoothTwoForm.IsNondegenerate.forall_apply_eq_of_contractibleLoopAction_eq`, the
actions of the loops `u(s, ·)` form a strictly antitone function of `s` exactly when `u` depends on
`s`. -/
theorem IsNondegenerate.strictAnti_contractibleLoopAction_iff (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    (StrictAnti fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) ↔
      ∃ s t, u (s, t) ≠ u (0, t) := by
  refine ⟨fun h ↦ ?_, fun ⟨s, t, hst⟩ ↦ ?_⟩
  · -- A stationary cylinder has a constant action.
    by_contra! hst
    have h01 := h zero_lt_one
    simp only [show (fun t ↦ u (1, t)) = fun t ↦ u (0, t) from funext (hst 1)] at h01
    exact lt_irrefl _ h01
  refine (hω.antitone_contractibleLoopAction hωe hH hJt hu hper hfl hcap).strictAnti_of_injective
    fun a b hA ↦ ?_
  by_contra hab
  rcases lt_or_gt_of_ne hab with hab | hab
  · exact hst (hω.forall_apply_eq_of_contractibleLoopAction_eq hωe hH hJt hJ hX hu hper hfl hcap
      hab hA s t)
  · exact hst (hω.forall_apply_eq_of_contractibleLoopAction_eq hωe hH hJt hJ hX hu hper hfl hcap
      hab hA.symm s t)

/-- **The values of the action along a nonstationary Floer cylinder.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.forall_apply_eq_of_contractibleLoopAction_eq`, if `u`
depends on `s` and the actions of its loops tend to `L₀` as `s → -∞` and to `L₁` as `s → ∞`, then
the actions of the loops of `u` are exactly the reals strictly between `L₁` and `L₀`. -/
theorem IsNondegenerate.range_contractibleLoopAction (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) (hns : ∃ s t, u (s, t) ≠ u (0, t)) {L₀ L₁ : ℝ}
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁)) :
    (range fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) = Ioo L₁ L₀ := by
  have hA := (hω.strictAnti_contractibleLoopAction_iff hωe hH hJt hJ hX hu hper hfl hcap).2 hns
  refine Subset.antisymm (range_subset_iff.2 fun s ↦ ⟨hA.lt_of_tendsto h₁ s, hA.gt_of_tendsto h₀ s⟩)
    fun y hy ↦ mem_range_of_exists_le_of_exists_ge
      (hω.differentiable_contractibleLoopAction hωe hH hu (fun z ↦ hper z.1 z.2) hcap).continuous
      ((h₁.eventually (gt_mem_nhds hy.1)).exists.imp fun _ ↦ le_of_lt)
      ((h₀.eventually (lt_mem_nhds hy.2)).exists.imp fun _ ↦ le_of_lt)

/-- **Each level of the action is crossed once.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.range_contractibleLoopAction`, every real strictly between
the limits `L₁` and `L₀` of the action is the action of exactly one loop `u(s, ·)`. -/
theorem IsNondegenerate.existsUnique_contractibleLoopAction_eq (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) (hns : ∃ s t, u (s, t) ≠ u (0, t)) {L₀ L₁ : ℝ}
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁))
    {y : ℝ} (hy : y ∈ Ioo L₁ L₀) :
    ∃! s, contractibleLoopAction ω.val H (fun t ↦ u (s, t)) = y := by
  obtain ⟨s, hs⟩ := (hω.range_contractibleLoopAction hωe hH hJt hJ hX hu hper hfl hcap hns h₀
    h₁).symm ▸ hy
  exact ⟨s, hs, fun s' hs' ↦ ((hω.strictAnti_contractibleLoopAction_iff hωe hH hJt hJ hX hu hper
    hfl hcap).2 hns).injective (hs'.trans hs.symm)⟩

/-! ### The action of an exact form -/

section Exact

variable {α : SmoothForm I M ℝ 1}

omit [I.Boundaryless] [T2Space M] in
/-- **A Floer cylinder in an exact manifold does not move where the action is constant.** Let
`ω = dα` be a nondegenerate exact two-form, `H` a jointly `C¹` Hamiltonian and `u` a `C²` map, of
period one in `t`, solving the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the rectangle
`[a, b] × [0, 1]` for almost complex structures `J z` along `u` tamed by `ω` there. If the loops
`u(a, ·)` and `u(b, ·)` have the same action `-∫_γ α - ∫₀¹ H(t, γ(t)) dt`, then `u (s, t)` does not
depend on `s ∈ [a, b]`, for `t ∈ [0, 1]`. The loops need not be contractible. -/
theorem IsNondegenerate.apply_eq_of_neg_pathIntegral_sub_integral_eq (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t)) {a b : ℝ}
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hA : -pathIntegral α.val (fun t ↦ u (a, t)) 0 1 - ∫ t in 0..1, H t (u (a, t)) =
      -pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - ∫ t in 0..1, H t (u (b, t)))
    {s s' t : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    u (s, t) = u (s', t) := by
  rcases le_or_gt b a with hba | hab
  · rw [le_antisymm (hs.2.trans (hba.trans hs'.1)) (hs'.2.trans (hba.trans hs.1))]
  -- The energy over `[a, b] × [0, 1]` is the drop of the action, which vanishes.
  refine hω.apply_eq_of_setLIntegral_floerEnergyDensity_eq_zero hH (hu.of_le one_le_two)
    isPreconnected_Icc (by rw [interior_Icc, closure_Ioo hab.ne]) hJ hfloer ?_ hs hs' ht
  rw [hω.setLIntegral_floerEnergyDensity_Icc_eq_sub_sub_integral_of_mextDeriv_eq hα
    (G := fun z ↦ H z.2) (Floer.contMDiff_uncurry_comp_snd hH) hu (fun z ↦ hper z.1 z.2) hab.le J hJ
    hfloer]
  simp only [fderiv_cylindrical_apply_stdComplexLineReal, integral_zero, hA, sub_self,
    ENNReal.ofReal_zero]

/-- **A Floer cylinder in an exact manifold along which the action takes the same value twice is
stationary.** Let `ω = dα` be a nondegenerate exact two-form, `H` a jointly `C¹` Hamiltonian and `u`
a `C²` map, of period one in `t`, solving the Floer equation
`∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` everywhere for almost complex structures `J_t` tamed by `ω`.
Suppose moreover that `J` and the Hamiltonian vector fields of `H`, read in every chart of `M`, are
`C¹`. If the loops `u(a, ·)` and `u(b, ·)` with `a < b` have the same action, then `u` does not
depend on `s` at all. -/
theorem IsNondegenerate.forall_apply_eq_of_neg_pathIntegral_sub_integral_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ : ∀ β, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I β fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I β).target))
    (hX : ∀ β, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt β fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I β).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) {a b : ℝ} (hab : a < b)
    (hA : -pathIntegral α.val (fun t ↦ u (a, t)) 0 1 - ∫ t in 0..1, H t (u (a, t)) =
      -pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - ∫ t in 0..1, H t (u (b, t))) :
    ∀ s t, u (s, t) = u (0, t) :=
  forall_apply_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq hJ hX (hu.of_le one_le_two)
    hfl hab zero_lt_one fun _ hs _ hs' _ ht ↦
      hω.apply_eq_of_neg_pathIntegral_sub_integral_eq hα hH hu hper (fun z ↦ J z.2 (u z))
        (fun _ _ ↦ hJt _ _)
        (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl z)) hA
        (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht)

end Exact

end TauCeti.SmoothTwoForm
