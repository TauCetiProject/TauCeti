/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation.Manifold
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation
import TauCeti.MeasureTheory.Integral.Rectangle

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
  continuation it agrees with `u` everywhere
  (`TauCeti.SmoothTwoForm.periodic_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn`). A map
  invariant under every small translation in `s` does not depend on `s`
  (`Function.apply_eq_of_forall_periodic_Ioo`), so `u` is stationary
  (`TauCeti.SmoothTwoForm.IsNondegenerate.forall_apply_eq_of_contractibleLoopAction_eq`). So the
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

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.apply_eq_of_setIntegral_floerEnergyDensity_eq_zero`: a Floer cylinder does not
  depend on `s` over an interval over which its energy vanishes.
* `IsNondegenerate.forall_apply_eq_of_setIntegral_floerEnergyDensity_eq_zero`: a Floer cylinder
  whose energy vanishes over a band `[a, b] × [0, 1]` with `a < b` is stationary. This and the
  preceding result need no action functional, so `ω` need not be weakly exact.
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

omit [I.Boundaryless] in
/-- **A Floer cylinder does not move where its energy vanishes.** Let `ω` be a nondegenerate
two-form, `H` a jointly `C¹` Hamiltonian and `u` a `C¹` map solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the rectangle `[a, b] × [0, 1]` for almost complex
structures `J z` along `u` tamed by `ω` there. If the energy of `u` over the rectangle vanishes,
then `u (s, t)` does not depend on `s ∈ [a, b]`, for `t ∈ [0, 1]`. -/
theorem IsNondegenerate.apply_eq_of_setIntegral_floerEnergyDensity_eq_zero
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ}
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hE : ∫ z in Icc a b ×ˢ Icc 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0)
    {s s' t : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    u (s, t) = u (s', t) := by
  rcases le_or_gt b a with hba | hab
  · rw [le_antisymm (hs.2.trans (hba.trans hs'.1)) (hs'.2.trans (hba.trans hs.1))]
  -- The continuous nonnegative energy density vanishes on the rectangle.
  have hρ0 : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) 0
      (Icc a b ×ˢ Icc 0 1) :=
    eqOn_zero_of_setIntegral_rect_eq_zero hab zero_lt_one
      (hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH)
        hu).continuousOn
      (fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)) hE
  -- Hence `∂_s u` vanishes there, and each curve `r ↦ u (r, t)` is constant on `[a, b]`.
  have hc : MDifferentiable 𝓘(ℝ, ℝ) I fun r ↦ u (r, t) :=
    (hu.comp (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiable one_ne_zero
  have hc₀ (r : ℝ) (hr : r ∈ Ioo a b) : mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ u (r, t)) r = 0 := by
    have hvel : Manifold.curveVelocity I (fun r ↦ u (r, t)) r = 0 := by
      rw [Manifold.curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t)) (t := t)
        ((hu (r, t)).mdifferentiableAt one_ne_zero), ← stdComplexLineReal_eq]
      have hrt : (r, t) ∈ Icc a b ×ˢ Icc 0 1 := ⟨Ioo_subset_Icc_self hr, ht⟩
      exact (hω.floerEnergyDensity_cylindrical_eq_zero_iff (hJ _ hrt) (hfloer _ hrt)).1 (hρ0 hrt)
    ext1
    exact Manifold.curveVelocity_apply.symm.trans hvel
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hEq : EqOn (fun r ↦ u (r, t)) (fun _ ↦ u ((a + b) / 2, t)) (Icc a b) :=
    EqOn.of_subset_closure (fun r hr ↦ hc.mdifferentiableOn.apply_eq_of_mfderiv_eq_zero
      isOpen_Ioo isPreconnected_Ioo hc₀ hr hm) hc.continuous.continuousOn continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  exact (hEq hs).trans (hEq hs').symm

omit [I.Boundaryless] in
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
  refine hω.apply_eq_of_setIntegral_floerEnergyDensity_eq_zero hH (hu.of_le one_le_two) J hJ hfloer
    ?_ hs hs' ht
  rw [hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper' hab.le
    (exists_isCap_of_exists_isCap hu hper' hcap b).choose_spec, hA, sub_self]

/-- **A Floer cylinder whose energy vanishes over a band is stationary.** Let `ω` be a nondegenerate
two-form, `H` a jointly `C¹` Hamiltonian and `u` a `C¹` solution of the Floer equation
`∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` for almost complex structures `J_t` tamed by `ω`. Suppose
moreover that `J` and the Hamiltonian vector fields of `H`, read in every chart of `M`, are `C¹`. If
the energy of `u` over `[a, b] × [0, 1]` vanishes for some `a < b`, then `u` does not depend on `s`
at all: it agrees with its translates by small `c > 0` on an open rectangle, hence everywhere by
unique continuation. -/
theorem IsNondegenerate.forall_apply_eq_of_setIntegral_floerEnergyDensity_eq_zero
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) {a b : ℝ} (hab : a < b)
    (hE : ∫ z in Icc a b ×ˢ Icc 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0) :
    ∀ s t, u (s, t) = u (0, t) := by
  -- `u` agrees with its translate by any `c ∈ (0, b - a)` on an open rectangle, and by unique
  -- continuation everywhere.
  have hperiodic {c : ℝ} (hc : 0 < c) (hcb : c < b - a) : Periodic u (c, 0) := by
    refine periodic_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn hJ hX hu hfl
      (isOpen_Ioo.prod isOpen_Ioo)
      ((nonempty_Ioo.2 (by linarith : a < b - c)).prod (nonempty_Ioo.2 zero_lt_one))
      fun z hz ↦ ?_
    obtain ⟨s, t⟩ := z
    obtain ⟨⟨h₁, h₂⟩, ht⟩ := hz
    simp only [Prod.mk_add_mk, add_zero]
    exact hω.apply_eq_of_setIntegral_floerEnergyDensity_eq_zero hH hu (fun z ↦ J z.2 (u z))
      (fun _ _ ↦ hJt _ _)
      (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl z)) hE
      ⟨h₁.le, by linarith⟩ ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self ht)
  -- A map with every small period in `s` does not depend on `s`.
  intro s t
  exact Function.apply_eq_of_forall_periodic_Ioo (f := fun s ↦ u (s, t)) (sub_pos.2 hab)
    (fun c hc s ↦ by simpa using hperiodic hc.1 hc.2 (s, t)) s 0

/-- **A Floer cylinder along which the action takes the same value twice is stationary.** Let `ω`
be a nondegenerate weakly exact two-form, `H` a jointly `C¹` Hamiltonian and `u` a `C²` map, of
period one in `t`, solving the Floer equation `∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` everywhere
for almost complex structures `J_t` tamed by `ω`, one loop of which has a cap. Suppose moreover
that `J` and the Hamiltonian vector fields of `H`, read in every chart of `M`, are `C¹`. If the
loops `u(a, ·)` and `u(b, ·)` with `a < b` have the same action, then `u` does not depend on `s` at
all. -/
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
    ∀ s t, u (s, t) = u (0, t) := by
  -- The energy over `[a, b] × [0, 1]` is the drop of the action, which vanishes.
  refine hω.forall_apply_eq_of_setIntegral_floerEnergyDensity_eq_zero hH hJt hJ hX
    (hu.of_le one_le_two) hfl hab ?_
  rw [hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu
    (fun z ↦ hper z.1 z.2) hab.le
    (exists_isCap_of_exists_isCap hu (fun z ↦ hper z.1 z.2) hcap b).choose_spec, hA, sub_self]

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

end TauCeti.SmoothTwoForm
