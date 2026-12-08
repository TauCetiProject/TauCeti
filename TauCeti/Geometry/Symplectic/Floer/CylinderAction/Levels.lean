/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation.Manifold
import TauCeti.Geometry.Symplectic.Floer.Stationary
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

* **Continuity.** The drop of the action over `[a, b]` is the integral of the continuous energy
  density over `[a, b] × [0, 1]`, so the action is locally Lipschitz in `s`, hence continuous
  (`TauCeti.SmoothTwoForm.IsNondegenerate.continuous_contractibleLoopAction`). This needs neither
  the Floer equation nor the almost complex structures.
* **Strictness.** If the action takes the same value at `a < b`, the energy of `u` over
  `[a, b] × [0, 1]` vanishes, so `∂_s u = 0` there
  (`TauCeti.SmoothTwoForm.IsNondegenerate.apply_eq_of_contractibleLoopAction_eq`) and
  `u (s + c, t) = u (s, t)` on an open rectangle for every `0 < c < b - a`. The translate of `u`
  by `c` solves the same Floer equation, as the data do not depend on `s`, so by unique
  continuation it agrees with `u` everywhere
  (`TauCeti.SmoothTwoForm.periodic_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn`). A map
  invariant under every small translation in `s` does not depend on `s`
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

* `IsNondegenerate.continuous_contractibleLoopAction`: the action of the loops of a `C²` cylinder
  is continuous in `s`.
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

omit [I.Boundaryless] [T2Space M] in
/-- **The action is continuous along a cylinder.** For a nondegenerate weakly exact two-form and a
`C¹` time-dependent Hamiltonian, the actions of the loops `u(s, ·)` of a `C²` map `u`, `1`-periodic
in `t`, one loop of which has a cap, depend continuously on `s`. No Floer equation is needed: the
drop of the action over `[a, b]` is the integral of the continuous energy density over
`[a, b] × [0, 1]`, which is at most a constant times `b - a` on bounded intervals. -/
theorem IsNondegenerate.continuous_contractibleLoopAction (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    Continuous fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  set ρ : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  have hper' (z : ℝ × ℝ) : u (z.1, z.2 + 1) = u z := hper z.1 z.2
  have hρ : Continuous ρ := hω.continuous_floerEnergyDensity_zero_left
    (Floer.contMDiff_uncurry_comp_snd hH) (hu.of_le one_le_two)
  refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
  -- On the rectangle `[s₀ - 1, s₀ + 1] × [0, 1]` the energy density is bounded by some `C`.
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.exists_bound_of_continuousOn hρ.continuousOn
  -- So the action moves by at most `C (b - a)` over `[a, b] ⊆ [s₀ - 1, s₀ + 1]`.
  have hbound {a b : ℝ} (ha : s₀ - 1 ≤ a) (hab : a ≤ b) (hb : b ≤ s₀ + 1) :
      |A a - A b| ≤ C * (b - a) := by
    have hvol : volume.real (Icc a b ×ˢ Icc (0 : ℝ) 1) = b - a := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
        ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
    rw [← hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper' hab
      (exists_isCap_of_exists_isCap hu hper' hcap b).choose_spec, ← Real.norm_eq_abs, ← hvol]
    refine norm_setIntegral_le_of_norm_le_const ?_ fun z hz ↦
      hC z ⟨⟨ha.trans hz.1.1, hz.1.2.trans hb⟩, hz.2⟩
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hev : ∀ᶠ s in 𝓝 s₀, ‖A s - A s₀‖ ≤ C * |s - s₀| := by
    filter_upwards [Icc_mem_nhds (sub_one_lt s₀) (lt_add_one s₀)] with s hs
    rw [Real.norm_eq_abs]
    rcases le_total s s₀ with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
      exact hbound hs.1 h (by linarith)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact hbound (by linarith) h hs.2
  have h0 : Tendsto (fun s ↦ C * |s - s₀|) (𝓝 s₀) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := s₀))).abs.const_mul C).tendsto s₀
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hev h0)

omit [I.Boundaryless] in
/-- **A Floer cylinder does not move where the action is constant.** Let `ω` be a nondegenerate
weakly exact two-form, `H` a jointly `C¹` Hamiltonian and `u` a `C²` map, of period one in `t`,
solving the Floer equation `∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` everywhere for almost complex
structures `J_t` tamed by `ω`, one loop of which has a cap. If the loops `u(a, ·)` and `u(b, ·)`
have the same action, then `u (s, t)` does not depend on `s ∈ [a, b]`, for `t ∈ [0, 1]`: the
energy of `u` over `[a, b] × [0, 1]`, which is the drop of the action, vanishes. -/
theorem IsNondegenerate.apply_eq_of_contractibleLoopAction_eq (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {a b : ℝ}
    (hA : contractibleLoopAction ω.val H (fun t ↦ u (a, t)) =
      contractibleLoopAction ω.val H (fun t ↦ u (b, t)))
    {s s' t : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    u (s, t) = u (s', t) := by
  rcases le_or_gt b a with hba | hab
  · rw [le_antisymm (hs.2.trans (hba.trans hs'.1)) (hs'.2.trans (hba.trans hs.1))]
  have hper' (z : ℝ × ℝ) : u (z.1, z.2 + 1) = u z := hper z.1 z.2
  have hfloer (z : ℝ × ℝ) := isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl z)
  -- The energy over `[a, b] × [0, 1]` is the drop of the action, which vanishes, so the
  -- continuous nonnegative energy density vanishes on the rectangle.
  have hρ0 : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) 0
      (Icc a b ×ˢ Icc 0 1) := by
    refine eqOn_zero_of_setIntegral_rect_eq_zero hab zero_lt_one
      (hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH)
        (hu.of_le one_le_two)).continuousOn
      (fun z _ ↦ hω.floerEnergyDensity_zero_left_nonneg (hJt _ _) (hfloer z)) ?_
    rw [hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper' hab.le
      (exists_isCap_of_exists_isCap hu hper' hcap b).choose_spec, hA, sub_self]
  -- Hence `∂_s u` vanishes there, and each curve `r ↦ u (r, t)` is constant on `[a, b]`.
  have hc : MDifferentiable 𝓘(ℝ, ℝ) I fun r ↦ u (r, t) :=
    (hu.comp (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiable two_ne_zero
  have hc₀ (r : ℝ) (hr : r ∈ Ioo a b) : mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ u (r, t)) r = 0 := by
    have hvel : Manifold.curveVelocity I (fun r ↦ u (r, t)) r = 0 := by
      rw [Manifold.curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t)) (t := t)
        ((hu (r, t)).mdifferentiableAt two_ne_zero), ← stdComplexLineReal_eq]
      exact (hω.floerEnergyDensity_cylindrical_eq_zero_iff (hJt _ _) (hfloer (r, t))).1
        (hρ0 ⟨Ioo_subset_Icc_self hr, ht⟩)
    ext1
    exact Manifold.curveVelocity_apply.symm.trans hvel
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hEq : EqOn (fun r ↦ u (r, t)) (fun _ ↦ u ((a + b) / 2, t)) (Icc a b) :=
    EqOn.of_subset_closure (fun r hr ↦ hc.mdifferentiableOn.apply_eq_of_mfderiv_eq_zero
      isOpen_Ioo isPreconnected_Ioo hc₀ hr hm) hc.continuous.continuousOn continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  exact (hEq hs).trans (hEq hs').symm

/-- **A Floer cylinder along which the action takes the same value twice is stationary.** Under
the hypotheses of `TauCeti.SmoothTwoForm.IsNondegenerate.apply_eq_of_contractibleLoopAction_eq`,
suppose moreover that `J` and the Hamiltonian vector fields of `H`, read in every chart of `M`,
are `C¹`. If the loops `u(a, ·)` and `u(b, ·)` with `a < b` have the same action, then `u` does
not depend on `s` at all: it agrees with its translates by small `c > 0` on an open rectangle,
hence everywhere by unique continuation. -/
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
  -- `u` agrees with its translate by any `c ∈ (0, b - a)` on an open rectangle, and by unique
  -- continuation everywhere.
  have hperiodic {c : ℝ} (hc : 0 < c) (hcb : c < b - a) : Periodic u (c, 0) := by
    refine periodic_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn hJ hX (hu.of_le one_le_two)
      hfl (isOpen_Ioo.prod isOpen_Ioo)
      ((nonempty_Ioo.2 (by linarith : a < b - c)).prod (nonempty_Ioo.2 zero_lt_one))
      fun z hz ↦ ?_
    obtain ⟨s, t⟩ := z
    obtain ⟨⟨h₁, h₂⟩, ht⟩ := hz
    simp only [Prod.mk_add_mk, add_zero]
    exact hω.apply_eq_of_contractibleLoopAction_eq hωe hH hJt hu hper hfl hcap hA
      ⟨h₁.le, by linarith⟩ ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self ht)
  -- Every translation is a multiple of a small one.
  intro s t
  rcases eq_or_ne s 0 with rfl | hs0
  · rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (|s| / (b - a))
  have hn₀ : (0 : ℝ) < n := (div_nonneg (abs_nonneg s) (sub_pos.2 hab).le).trans_lt hn
  have hP : Periodic u (|s|, 0) := by
    have h := (hperiodic (div_pos (abs_pos.2 hs0) hn₀)
      ((div_lt_iff₀ hn₀).2 (by rwa [div_lt_iff₀ (sub_pos.2 hab), mul_comm] at hn))).nsmul n
    rwa [Prod.smul_mk, nsmul_eq_mul, mul_div_cancel₀ _ hn₀.ne', smul_zero] at h
  rcases le_or_gt 0 s with h | h
  · simpa [abs_of_nonneg h] using hP (0, t)
  · simpa [abs_of_neg h] using hP.sub_eq (0, t)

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
      (hω.continuous_contractibleLoopAction hωe hH hu hper hcap)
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
