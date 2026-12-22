/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.EvolutionFamily
public import TauCeti.Analysis.ODE.Propagator.OneSided
public import TauCeti.Analysis.ODE.VariationOfConstants
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Evolution families of bounded linear parts

The propagator `N_P(t, s)` of a time-dependent bounded linear equation `x' = P(t) x`
(`TauCeti.propagator`) is the evolution family of the linear part of the semilinear equation

`x' = P(t) x + b(t) F(t, x)`

on a Banach space. This file proves:

* `MeasureTheory.LocallyIntegrable.isEvolutionFamily_propagator`: for a locally integrable `P`,
  `propagator P` is an evolution family, with growth bound `(1, ω)` when `‖P r‖ ≤ ω` for almost
  every `r` (`MeasureTheory.LocallyIntegrable.hasGrowthBound_propagator`);
* `Continuous.hasGrowthBound_propagator_of_inner_le`: on a real Hilbert space, a continuous `P`
  has the same propagator growth bound under the one-sided estimate `⟪P r v, v⟫ ≤ ω ‖v‖²`;
* `MeasureTheory.IntegrableOn.isMildSolutionOn_propagator`: a solution of the semilinear
  equation on `[a, c]` whose forcing `r ↦ b r • F r (x r)` is integrable on `[a, c]` is a mild
  solution there, by the variation-of-constants formula `TauCeti.eq_propagator_apply_add_integral`;
* constant linear parts: `U t s = exp ((t - s) • A)` is an evolution family with growth bound
  `(1, ‖A‖)`, or `(1, ω)` under the one-sided estimate
  (`ContinuousLinearMap.hasGrowthBound_exp_smul_of_inner_le`);
* scalar linear parts: for a locally integrable `p : ℝ → ℝ`, `U t s = exp (∫ r in s..t, p r) • 1`
  is an evolution family with growth bound `(1, ω)` whenever `p ≤ ω` almost everywhere, however
  large `|p|` is, and for `p` continuous on `[a, c]` the solutions on `[a, c]` of
  `x' = p(t) x + b(t) F(t, x)` whose forcing `r ↦ b r • F r (x r)` is integrable on `[a, c]` are
  mild solutions for it.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010),
  209–286, equation (2.19).
-/

public section

open Set MeasureTheory intervalIntegral

noncomputable section

namespace TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Scalar linear parts -/

section Scalar

variable {p : ℝ → ℝ}

/-- For a locally integrable real coefficient `p`, for instance a continuous one, the scalar
family `U t s = exp (∫ r in s..t, p r) • 1` is an evolution family. -/
theorem _root_.MeasureTheory.LocallyIntegrable.isEvolutionFamily_exp_integral_smul_one
    (hp : LocallyIntegrable p) :
    IsEvolutionFamily fun t s ↦ Real.exp (∫ r in s..t, p r) • (1 : E →L[ℝ] E) := by
  have hi (s t : ℝ) : IntervalIntegrable p volume s t :=
    (hp.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  refine ⟨fun t ↦ ?_, fun s r t _ _ ↦ ?_, fun v ↦ ?_⟩
  · rw [integral_same, Real.exp_zero, one_smul]
  · rw [← integral_add_adjacent_intervals (hi s r) (hi r t)]
    ext v
    simp [smul_smul, Real.exp_add]
  · -- `∫ r in s..t, p r` is a difference of values of the primitive `t ↦ ∫ r in 0..t, p r`.
    have hprim : Continuous fun t ↦ ∫ r in (0 : ℝ)..t, p r :=
      continuous_primitive (fun _ _ ↦ hi _ _) 0
    have heq (q : ℝ × ℝ) : ∫ r in q.2..q.1, p r =
        (∫ r in (0 : ℝ)..q.1, p r) - ∫ r in (0 : ℝ)..q.2, p r :=
      (integral_interval_sub_left (hi _ _) (hi _ _)).symm
    simp only [heq, smul_apply, one_apply_eq_self]
    exact (((hprim.comp continuous_fst).sub (hprim.comp continuous_snd)).rexp.smul
      continuous_const).continuousOn

/-- If the locally integrable coefficient `p` satisfies `p ≤ ω` almost everywhere, the scalar
family `U t s = exp (∫ r in s..t, p r) • 1` has the growth bound `(1, ω)`, whatever the size of
`|p|`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.hasGrowthBound_exp_integral_smul_one {ω : ℝ}
    (hp : LocallyIntegrable p) (hω : ∀ᵐ r, p r ≤ ω) :
    HasGrowthBound (fun t s ↦ Real.exp (∫ r in s..t, p r) • (1 : E →L[ℝ] E)) 1 ω := by
  refine hasGrowthBound_iff.2 fun s t hst ↦ ?_
  have hint : ∫ r in s..t, p r ≤ ω * (t - s) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      integral_mono_ae hst (hp.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
        (intervalIntegrable_const (μ := volume)) hω
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_one_le).trans
    (Real.exp_le_exp.2 hint)

end Scalar

variable [CompleteSpace E] {P : ℝ → E →L[ℝ] E}

/-! ### Bounded time-dependent linear parts -/

/-- For a locally integrable coefficient `P`, the propagator `N_P(t, s)` of `x' = P(t) x` is an
evolution family. -/
theorem _root_.MeasureTheory.LocallyIntegrable.isEvolutionFamily_propagator
    (hP : LocallyIntegrable P) :
    IsEvolutionFamily (propagator P) where
  apply_self := propagator_self P
  comp _ _ _ hsr hrt :=
    propagator_comp_propagator (hP.integrableOn_isCompact isCompact_Icc)
      ⟨hsr, hrt⟩ ⟨le_rfl, hsr.trans hrt⟩ ⟨hsr.trans hrt, le_rfl⟩
  continuousOn _ := (hP.continuous_propagator.clm_apply continuous_const).continuousOn

/-- If `‖P r‖ ≤ ω` for almost every `r`, the propagator of `x' = P(t) x` has the growth bound
`(1, ω)`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.hasGrowthBound_propagator {ω : ℝ}
    (hP : LocallyIntegrable P) (hω : ∀ᵐ r, ‖P r‖ ≤ ω) : HasGrowthBound (propagator P) 1 ω := by
  refine hasGrowthBound_iff.2 fun s t hst ↦ ?_
  obtain ⟨r₀, hr₀⟩ := hω.exists
  have hω₀ : 0 ≤ ω := (norm_nonneg _).trans hr₀
  have h := norm_propagator_le_of_norm_le (𝕜 := ℝ) (s := s) (t := t)
    ((hP.integrableOn_isCompact isCompact_uIcc).intervalIntegrable)
    (intervalIntegrable_const (c := ω)) (hω.mono fun r hr _ ↦ hr)
  rwa [intervalIntegral.integral_const, smul_eq_mul,
    abs_of_nonneg (mul_nonneg (sub_nonneg.2 hst) hω₀), mul_comm, ← one_mul (Real.exp _)] at h

open scoped RealInnerProductSpace in
/-- The propagator of a continuous coefficient with quadratic form bounded above by
`ω ‖v‖²` has growth bound `(1, ω)`, even when the operator norms are unbounded in time. -/
theorem _root_.Continuous.hasGrowthBound_propagator_of_inner_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ω : ℝ} {A : ℝ → H →L[ℝ] H}
    (hA : Continuous A) (hω : ∀ r v, ⟪A r v, v⟫ ≤ ω * ‖v‖ ^ 2) :
    HasGrowthBound (propagator A) 1 ω :=
  hasGrowthBound_iff.2 fun s t hst ↦ by simpa using hA.norm_propagator_le_of_inner_le hω hst

/-- **Solutions are mild solutions.** If `P` is integrable on `[a, c]`, `x` solves
`x' = P(t) x + b(t) F(t, x)` on `[a, c]` (with one-sided derivatives at the endpoints) and the
forcing `r ↦ b r • F r (x r)` is integrable on `[a, c]`, then `x` is a mild solution on `[a, c]`
for the evolution family `propagator P`. -/
theorem _root_.MeasureTheory.IntegrableOn.isMildSolutionOn_propagator {b : ℝ → ℝ}
    {F : ℝ → E → E} {x : ℝ → E} {a c : ℝ} (hP : IntegrableOn P (Icc a c))
    (hf : IntegrableOn (fun r ↦ b r • F r (x r)) (Icc a c))
    (hx : ∀ r ∈ Icc a c, HasDerivWithinAt x (P r (x r) + b r • F r (x r)) (Icc a c) r) :
    IsMildSolutionOn (propagator P) b F x a c := by
  refine isMildSolutionOn_iff.2 ⟨inferInstance, fun s t has hst htc ↦ ?_⟩
  have hs : s ∈ Icc a c := ⟨has, hst.trans htc⟩
  have ht : t ∈ Icc a c := ⟨has.trans hst, htc⟩
  have hsmul (r : ℝ) : b r • propagator P t r (F r (x r)) = propagator P t r (b r • F r (x r)) :=
    (map_smul _ _ _).symm
  refine ⟨?_, ?_⟩
  · simp only [hsmul]
    exact ((hf.continuousOn_clm_apply (continuousOn_propagator_right hP ht)
      isCompact_Icc).mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hxc : ContinuousOn x (Icc a c) := fun r hr ↦ (hx r hr).continuousWithinAt
  have hint : IntegrableOn (fun u ↦ P u (x u) + b u • F u (x u)) (Icc a c) :=
    (hP.clm_apply_continuousOn hxc isCompact_Icc).add hf
  -- The derivative identity integrates to the integral equation, from `s` to every `r`.
  have heq (r : ℝ) (hr : r ∈ Icc a c) :
      x r = x s + ∫ u in s..r, (P u (x u) + b u • F u (x u)) := by
    have hsub : uIcc s r ⊆ Icc a c := uIcc_subset_Icc hs hr
    rw [integral_eq_sub_of_hasDeriv_right (hxc.mono hsub) (fun u hu ↦ ?_)
      ((hint.mono_set hsub).intervalIntegrable), add_sub_cancel]
    have hu' : u ∈ Ioo a c := Ioo_subset_Ioo (le_min hs.1 hr.1) (max_le hs.2 hr.2) hu
    exact ((hx u (Ioo_subset_Icc_self hu')).hasDerivAt
      (Icc_mem_nhds hu'.1 hu'.2)).hasDerivWithinAt
  rw [eq_propagator_apply_add_integral hP hf hs ht hxc heq]
  simp only [hsmul]

/-! ### Constant linear parts -/

/-- For a bounded operator `A`, the family `U t s = exp ((t - s) • A)` is an evolution family. -/
theorem _root_.ContinuousLinearMap.isEvolutionFamily_exp_smul (A : E →L[ℝ] E) :
    IsEvolutionFamily fun t s ↦ NormedSpace.exp ((t - s) • A) :=
  (continuous_const (y := A)).locallyIntegrable.isEvolutionFamily_propagator.congr
    fun s t _ ↦ by simp

/-- For a bounded operator `A`, the family `U t s = exp ((t - s) • A)` has the growth bound
`(1, ‖A‖)`. -/
theorem _root_.ContinuousLinearMap.hasGrowthBound_exp_smul (A : E →L[ℝ] E) :
    HasGrowthBound (fun t s ↦ NormedSpace.exp ((t - s) • A)) 1 ‖A‖ :=
  ((continuous_const (y := A)).locallyIntegrable.hasGrowthBound_propagator
    (.of_forall fun _ ↦ le_rfl)).congr fun s t _ ↦ by simp

open scoped RealInnerProductSpace in
/-- If `⟪A v, v⟫ ≤ ω ‖v‖²`, the family `U t s = exp ((t - s) • A)` has growth bound `(1, ω)`. -/
theorem _root_.ContinuousLinearMap.hasGrowthBound_exp_smul_of_inner_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ω : ℝ}
    (A : H →L[ℝ] H) (hA : ∀ v, ⟪A v, v⟫ ≤ ω * ‖v‖ ^ 2) :
    HasGrowthBound (fun t s ↦ NormedSpace.exp ((t - s) • A)) 1 ω :=
  ((continuous_const (y := A)).hasGrowthBound_propagator_of_inner_le fun _ ↦ hA).congr
    fun s t _ ↦ by simp

/-! ### Mild solutions for scalar linear parts -/

/-- For a real coefficient `p` continuous on `[a, c]`, a solution of
`x' = p(t) x + b(t) F(t, x)` on `[a, c]` with integrable forcing `r ↦ b r • F r (x r)` is a mild
solution on `[a, c]` for the scalar family `U t s = exp (∫ r in s..t, p r) • 1`, which agrees
there with the propagator of the coefficient `p(t) • 1`
(`ContinuousOn.propagator_ofReal_smul_one`). -/
theorem _root_.ContinuousOn.isMildSolutionOn_exp_integral_smul_one {p b : ℝ → ℝ}
    {F : ℝ → E → E} {x : ℝ → E} {a c : ℝ} (hp : ContinuousOn p (Icc a c))
    (hf : IntegrableOn (fun r ↦ b r • F r (x r)) (Icc a c))
    (hx : ∀ r ∈ Icc a c, HasDerivWithinAt x (p r • x r + b r • F r (x r)) (Icc a c) r) :
    IsMildSolutionOn (fun t s ↦ Real.exp (∫ r in s..t, p r) • (1 : E →L[ℝ] E)) b F x a c := by
  have hP : ContinuousOn (fun r ↦ p r • (1 : E →L[ℝ] E)) (Icc a c) :=
    hp.smul continuousOn_const
  refine (hP.integrableOn_Icc.isMildSolutionOn_propagator hf fun r hr ↦ ?_).congr
    fun s t has hst htc ↦ ?_
  · simpa only [smul_apply, one_apply_eq_self] using hx r hr
  · have hpst : ContinuousOn p (uIcc s t) :=
      hp.mono (uIcc_subset_Icc ⟨has, hst.trans htc⟩ ⟨has.trans hst, htc⟩)
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (hpst.propagator_ofReal_smul_one (𝕜 := ℝ) (E := E)).symm

end TauCeti.ExponentialIntegrators
