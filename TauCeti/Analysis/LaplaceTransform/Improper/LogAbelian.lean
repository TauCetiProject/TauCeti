/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.Analysis.Complex.HalfPlane.Cocompact
import TauCeti.Analysis.LaplaceTransform.Improper.Decay
import TauCeti.Analysis.LaplaceTransform.PowerLog
import TauCeti.Analysis.LaplaceTransform.Watson.Log
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The logarithmic Abelian theorem for the improper Laplace transform

Let `f : ℝ → E` take values in a complex Banach space, and suppose that its improper Laplace
integral `F(s) = ∫₀^∞ e^{-st} f(t) dt` converges at some point. If
`f(t) / (t^ν log (1/t)) → A` as `t → 0+`, for a complex exponent `ν`, then

`s^{ν + 1} F(s) / log s → Γ(ν + 1) A` as `s → ∞`

in every sector `δ |s| ≤ Re s` with `δ > 0`. Powers and logarithms are principal. For
`f(t) = t^ν log (1/t)` with `Re ν > -1` the quotient is `Γ(ν + 1) (1 - ψ(ν + 1) / log s)` with the
digamma function `ψ`, so the limit is approached only at the rate `1 / log |s|`.

For `Re ν ≤ -1` the local integrability of `f` at `0` forces `A = 0`, and the statement says that
`s^{ν + 1} F(s) / log s → 0`.

The proof subtracts `t^ν log (1/t) A` from `f`, which reduces the theorem to its case `A = 0`: a
function that is `o(t^β log t)` at `0+` has a transform that is `o(|s|^{-β - 1} log |s|)`. For this
the integral is split at a small `η`. The part over `(0, η)` is bounded by the absolute logarithmic
moments of `e^{-t Re s}`, and the part beyond `η` is exponentially small in `|s|`.

## Main results

* `TauCeti.isLittleO_improperLaplace_sector_of_isLittleO_rpow_mul_log`:
  if `f = o(t^β log t)` at `0+`, then `F(s) = o(|s|^{-(β + 1)} log |s|)` in sectors.
* `TauCeti.ImproperLaplaceConvergent.tendsto_cpow_div_log_smul_improperLaplace`: the logarithmic
  Abelian theorem in sectors, for complex exponents.
* `TauCeti.ImproperLaplaceConvergent.tendsto_rpow_div_log_smul_improperLaplace`: the case of a real
  exponent and real `x → +∞`.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 33.6, p. 227. Doetsch treats real `f`, continuous near `0`, real `A ≠ 0` and real
  `s`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {s₀ : ℂ}

/-! ### The remainder -/

/-- In a sector `δ |s| ≤ Re s` with `δ > 0`, the part of a convergent improper Laplace integral
beyond `η ≥ 0` is `O(e^{-(δη/2) |s|})`. -/
private theorem ImproperLaplaceConvergent.isBigO_improperLaplace_sub_exp_sector
    (hf : ImproperLaplaceConvergent f s₀) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    (fun s : ℂ ↦ improperLaplace f s - ∫ t in (0 : ℝ)..η, cexp (-s * t) • f t)
      =O[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}] fun s ↦ Real.exp (-(δ * η / 2) * ‖s‖) := by
  obtain ⟨C, hC⟩ := hf.hasImproperLaplace.exists_norm_primitive_le
  refine IsBigO.of_bound (C * (1 + 4 / δ)) ?_
  have hlarge := (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left
    (inf_le_left (b := 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}))
  filter_upwards [hlarge.eventually_ge_atTop (2 * ‖s₀‖ / δ), hlarge.eventually_ge_atTop ‖s₀‖,
    hlarge.eventually_gt_atTop 0, mem_inf_of_right (mem_principal_self _)]
    with s hs hs' hs0 (hsδ : δ * ‖s‖ ≤ s.re)
  rw [div_le_iff₀ hδ] at hs
  -- Far out, `Re (s - s₀) ≥ δ |s| / 2` and `|s - s₀| ≤ 2 |s|`.
  refine (hf.hasImproperLaplace.norm_improperLaplace_sub_intervalIntegral_le hC
    (δ := δ * ‖s‖ / 2) (R := 2 * ‖s‖) (by positivity)
    (by linarith [re_le_norm s₀]) (by linarith [norm_sub_le s s₀]) hη).trans_eq ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  congr 2
  · field_simp
    ring
  · ring

omit [CompleteSpace E] in
/-- For `β > -1`, `δ > 0` and `c > 0` there is an `ε > 0` with the following property. If
`‖f(t)‖ ≤ ε t^β |log t|` on `(0, η]`, with `η ≥ 0`, then at every `s` with `δ |s| ≤ Re s` and
`1 ≤ log |s|`, the part of the Laplace integral over `(0, η)` is at most
`c |s|^{-(β + 1)} log |s|`. -/
private theorem exists_forall_norm_intervalIntegral_cexp_neg_mul_smul_le {β δ c : ℝ}
    (hβ : -1 < β) (hδ : 0 < δ) (hc : 0 < c) : ∃ ε > 0, ∀ (f : ℝ → E) (η : ℝ), 0 ≤ η →
      (∀ t ∈ Ioc 0 η, ‖f t‖ ≤ ε * (t ^ β * |Real.log t|)) →
      ∀ s : ℂ, δ * ‖s‖ ≤ s.re → 1 ≤ Real.log ‖s‖ →
        ‖∫ t in (0 : ℝ)..η, cexp (-s * t) • f t‖ ≤
          c * (‖s‖ ^ (-(β + 1)) * Real.log ‖s‖) := by
  have hβ' : 0 < β + 1 := by linarith
  set M := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ β * |Real.log u|
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity
  set D := δ ^ (-(β + 1)) * (M + Real.Gamma (β + 1) * (1 + |Real.log δ|))
  have hD : 0 < D := by positivity
  refine ⟨c / D, div_pos hc hD, fun f η hη hbound s hsδ hlog ↦ ?_⟩
  have hs0 : 0 < ‖s‖ := by
    by_contra! h
    linarith [Real.log_nonpos (norm_nonneg s) (h.trans zero_le_one)]
  have hsre : 0 < s.re := (mul_pos hδ hs0).trans_le hsδ
  rw [intervalIntegral.integral_of_le hη]
  -- The logarithmic Gamma moments bound the integral in terms of `Re s`.
  have h := norm_setIntegral_Ioc_le_of_norm_le_exp_neg_mul_rpow_mul_abs_log
    (g := fun t : ℝ ↦ cexp (-s * t) • f t) hβ' hsre (div_pos hc hD).le (δ := η) fun t ht ↦ by
      rw [norm_smul, neg_mul, norm_exp_neg_mul_ofReal, add_sub_cancel_right, neg_mul]
      calc Real.exp (-(s.re * t)) * ‖f t‖
          ≤ Real.exp (-(s.re * t)) * (c / D * (t ^ β * |Real.log t|)) := by
            gcongr
            exact hbound t ht
        _ = _ := by ring
  rw [add_sub_cancel_right] at h
  refine h.trans ?_
  -- Compare `Re s` with `|s|`.
  have hpow : s.re ^ (-(β + 1)) ≤ δ ^ (-(β + 1)) * ‖s‖ ^ (-(β + 1)) := by
    rw [← Real.mul_rpow hδ.le hs0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hsδ (by linarith)
  have hlogre : |Real.log s.re| ≤ (1 + |Real.log δ|) * Real.log ‖s‖ := by
    have h1 := Real.log_le_log hsre (re_le_norm s)
    have h2 := Real.log_le_log (mul_pos hδ hs0) hsδ
    rw [Real.log_mul hδ.ne' hs0.ne'] at h2
    have h3 := le_mul_of_one_le_right (abs_nonneg (Real.log δ)) hlog
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log δ)], by linarith [abs_nonneg (Real.log δ)]⟩
  calc _ ≤ c / D * (δ ^ (-(β + 1)) * ‖s‖ ^ (-(β + 1)) *
        (M * Real.log ‖s‖ + Real.Gamma (β + 1) * ((1 + |Real.log δ|) * Real.log ‖s‖))) := by
        gcongr
        exact le_mul_of_one_le_right hM hlog
    _ = c / D * D * (‖s‖ ^ (-(β + 1)) * Real.log ‖s‖) := by ring
    _ = _ := by rw [div_mul_cancel₀ c hD.ne']

/-- If `f(t) = o(t^β log t)` as `t → 0+`, for a real `β`, then
`improperLaplace f s = o(|s|^{-(β + 1)} log |s|)` as `s → ∞` in every sector `δ |s| ≤ Re s` with
`δ > 0`. If the improper Laplace integral of `f` converges at no point, then `improperLaplace f` is
`0` by convention and the statement is trivial. -/
theorem isLittleO_improperLaplace_sector_of_isLittleO_rpow_mul_log {β : ℝ}
    (h0 : f =o[𝓝[>] 0] fun t ↦ t ^ β * Real.log t) {δ : ℝ} (hδ : 0 < δ) :
    improperLaplace f =o[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}]
      fun s ↦ ‖s‖ ^ (-(β + 1)) * Real.log ‖s‖ := by
  by_cases hconv : ∃ s₀, ImproperLaplaceConvergent f s₀
  swap
  · have hF : improperLaplace f = 0 := funext fun s ↦
      improperLaplace_of_not_improperLaplaceConvergent fun h ↦ hconv ⟨s, h⟩
    exact hF ▸ isLittleO_zero _ _
  obtain ⟨s₀, hf⟩ := hconv
  set l := cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}
  have hnorm : Tendsto (fun s : ℂ ↦ ‖s‖) l atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  have hlog := hnorm.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  rcases le_or_gt β (-1) with hβ | hβ
  · -- For `β ≤ -1` the comparison function is bounded below, and the transform tends to `0`.
    refine ((isLittleO_one_iff ℝ).mpr
      (by simpa using hf.tendsto_improperLaplace_sector 0 hδ)).trans_isBigO
        (IsBigO.of_bound 1 ?_)
    filter_upwards [hlog, hnorm.eventually_ge_atTop 1] with s hs hs1
    rw [one_mul, norm_one]
    exact (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hs1 (by linarith)) hs).trans
      (Real.le_norm_self _)
  refine IsLittleO.of_bound fun c hc ↦ ?_
  -- Choose `η` so small that the part over `(0, η)` is at most half of the bound.
  obtain ⟨ε, hε, hnear⟩ :=
    exists_forall_norm_intervalIntegral_cexp_neg_mul_smul_le (E := E) hβ hδ (half_pos hc)
  obtain ⟨η, hη : 0 < η, hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h0.bound hε)
  have hnear' := hnear f η hη.le fun t ht ↦ by
    simpa [abs_of_nonneg (Real.rpow_nonneg ht.1.le β)] using hbound ht
  -- The part beyond `η` is `o(|s|^{-(β + 1)})`.
  have htail := (hf.isBigO_improperLaplace_sub_exp_sector hδ hη.le).trans_isLittleO
    ((isLittleO_exp_neg_mul_rpow_atTop (by positivity) (-(β + 1))).comp_tendsto hnorm)
  filter_upwards [htail.bound (half_pos hc), hlog, mem_inf_of_right (mem_principal_self _)]
    with s hstail hslog hsδ
  have hpos : 0 ≤ ‖s‖ ^ (-(β + 1)) := by positivity
  rw [Function.comp_apply, Real.norm_of_nonneg hpos] at hstail
  rw [Real.norm_of_nonneg (mul_nonneg hpos (zero_le_one.trans hslog)), ← add_halves c, add_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (hstail.trans ?_) (hnear' s hsδ hslog))
  gcongr
  exact le_mul_of_one_le_right hpos hslog

/-! ### The Abelian theorem -/

/-- The size of the weight: for `0 < t`, `|t^ν log (1/t)| = t^{Re ν} |log t|`. -/
private theorem norm_cpow_mul_log_inv (ν : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ ν * (Real.log t⁻¹ : ℂ)‖ = t ^ ν.re * |Real.log t| := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_real, Real.log_inv, norm_neg,
    Real.norm_eq_abs]

/-- For `0 < t < 1` the weight `t^ν log (1/t)` is not `0`. -/
private theorem cpow_mul_log_inv_ne_zero (ν : ℂ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (t : ℂ) ^ ν * (Real.log t⁻¹ : ℂ) ≠ 0 := by
  rw [← norm_pos_iff, norm_cpow_mul_log_inv ν ht.1]
  exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (abs_pos.mpr (Real.log_neg ht.1 ht.2).ne)

omit [CompleteSpace E] in
/-- If `f` is locally integrable on `[0, ∞)` and `f(t) / (t^ν log (1/t))` has a nonzero limit as
`t → 0+`, then `Re ν > -1`. -/
private theorem neg_one_lt_re_of_tendsto_cpow_mul_log_inv_smul
    (hf : LocallyIntegrableOn f (Ici 0)) {ν : ℂ} {A : E} (hA0 : A ≠ 0)
    (hA : Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ ν * (Real.log t⁻¹ : ℂ))⁻¹ • f t) (𝓝[>] 0) (𝓝 A)) :
    -1 < ν.re := by
  by_contra! hν
  have hA' : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  -- Near `0`, `|f(t)| ≥ (|A| / 2) t^{Re ν} |log t| ≥ (|A| / 2) t^{Re ν}`.
  have hlow : ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ ν.re ≤ 2 / ‖A‖ * ‖f t‖ := by
    filter_upwards [hA.norm.eventually_const_lt (half_lt_self hA'),
      Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1), Ioo_mem_nhdsGT one_pos]
      with t ht hlog ht01
    have hw := norm_pos_iff.mpr (cpow_mul_log_inv_ne_zero ν ht01)
    rw [norm_smul, norm_inv, lt_inv_mul_iff₀ hw, norm_cpow_mul_log_inv ν ht01.1] at ht
    have hlog' : 1 ≤ |Real.log t| := by rw [abs_of_neg (by linarith)]; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hA']
    nlinarith [mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg ht01.1.le ν.re)]
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hlow
  refine not_integrableOn_Ioo_of_rpow_le_mul hν hη
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hsub (Ioo_subset_Ioc_self ht))
    (IntegrableOn.mono_set ?_ Ioo_subset_Icc_self)
  exact (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).norm

/-- The logarithmic Abelian theorem when the limit is `0`. -/
private theorem tendsto_cpow_div_log_smul_improperLaplace_zero {ν : ℂ}
    (hA : Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ ν * (Real.log t⁻¹ : ℂ))⁻¹ • f t) (𝓝[>] 0) (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℂ ↦ (s ^ (ν + 1) / log s) • improperLaplace f s)
      (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) (𝓝 0) := by
  have h0 : f =o[𝓝[>] 0] fun t ↦ t ^ ν.re * Real.log t := by
    have hw : (fun t : ℝ ↦ (t : ℂ) ^ ν * (Real.log t⁻¹ : ℂ)) =O[𝓝[>] 0]
        fun t ↦ t ^ ν.re * Real.log t := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [norm_cpow_mul_log_inv ν ht, norm_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_eq_abs, one_mul]
    refine (hw.smul_isLittleO ((isLittleO_one_iff ℝ).mpr hA)).congr' ?_ (by simp)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact smul_inv_smul₀ (cpow_mul_log_inv_ne_zero ν ht) _
  have hF := isLittleO_improperLaplace_sector_of_isLittleO_rpow_mul_log h0 hδ
  have hnorm : Tendsto (fun s : ℂ ↦ ‖s‖) (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  -- `|s^{ν + 1} / log s| ≤ e^{π |Im ν|} |s|^{Re ν + 1} / log |s|`.
  have hs : (fun s : ℂ ↦ s ^ (ν + 1) / log s) =O[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}]
      fun s ↦ ‖s‖ ^ (ν.re + 1) / Real.log ‖s‖ := by
    refine IsBigO.of_bound (Real.exp (Real.pi * |ν.im|)) ?_
    filter_upwards [hnorm.eventually_gt_atTop 1] with s hs1
    have hlog := Real.log_pos hs1
    have hle : Real.log ‖s‖ ≤ ‖log s‖ :=
      (le_abs_self _).trans (log_re s ▸ abs_re_le_norm (log s))
    rw [norm_div, Real.norm_of_nonneg (by positivity), ← mul_div_assoc,
      mul_comm (Real.exp _)]
    gcongr
    simpa using norm_cpow_le_mul_exp s (ν + 1)
  refine (isLittleO_one_iff ℝ).mp ((hs.smul_isLittleO hF).congr' .rfl ?_)
  filter_upwards [hnorm.eventually_gt_atTop 1] with s hs1
  have hlog := (Real.log_pos hs1).ne'
  rw [smul_eq_mul, div_mul_eq_mul_div, ← mul_assoc, ← Real.rpow_add (by linarith),
    add_neg_cancel, Real.rpow_zero, one_mul, div_self hlog]

/-- **The logarithmic Abelian theorem in sectors.** Let the improper Laplace integral of `f`
converge at some point, and let `f(t) / (t^ν log (1/t)) → A` as `t → 0+`, for a complex `ν`. Then
`s^{ν + 1} F(s) / log s → Γ(ν + 1) A` as `s → ∞` in every sector `δ |s| ≤ Re s` with `δ > 0`, where
`F` is the improper Laplace transform of `f`. For `Re ν ≤ -1` the hypotheses force `A = 0`. -/
theorem ImproperLaplaceConvergent.tendsto_cpow_div_log_smul_improperLaplace
    (hf : ImproperLaplaceConvergent f s₀) {ν : ℂ} {A : E}
    (hA : Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ ν * (Real.log t⁻¹ : ℂ))⁻¹ • f t) (𝓝[>] 0) (𝓝 A))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℂ ↦ (s ^ (ν + 1) / log s) • improperLaplace f s)
      (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) (𝓝 (Gamma (ν + 1) • A)) := by
  rcases eq_or_ne A 0 with rfl | hA0
  · simpa using tendsto_cpow_div_log_smul_improperLaplace_zero hA hδ
  have hν := neg_one_lt_re_of_tendsto_cpow_mul_log_inv_smul
    hf.hasImproperLaplace.locallyIntegrableOn hA0 hA
  set l := cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}
  have hnorm : Tendsto (fun s : ℂ ↦ ‖s‖) l atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  have hre : Tendsto re l atTop := tendsto_re_cocompact_inf_sector hδ
  -- The transform of `g(t) = t^ν log (1/t) A`.
  set g : ℝ → E := fun t ↦ ((t : ℂ) ^ ν * (Real.log t⁻¹ : ℂ)) • A
  have hg {s : ℂ} (hs : 0 < s.re) : HasImproperLaplace g s
      ((Gamma (ν + 1) / s ^ (ν + 1) * (log s - digamma (ν + 1))) • A) := by
    have h := (((ContinuousLinearMap.id ℂ ℂ).smulRight A).hasLaplace
      (hasLaplace_cpow_mul_log hν hs)).neg.hasImproperLaplace
    convert h using 1
    · ext t
      simp [g, Real.log_inv]
    · simp [← neg_smul, ← mul_neg]
  -- The remainder `f - g`.
  have hr0 : Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ ν * (Real.log t⁻¹ : ℂ))⁻¹ • (f - g) t)
      (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_sub_nhds_zero_iff.mpr hA).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Pi.sub_apply, smul_sub, inv_smul_smul₀ (cpow_mul_log_inv_ne_zero ν ht)]
  -- `|log s| → ∞`, so the transform of `g` has the asserted limit.
  have hlog : Tendsto (fun s : ℂ ↦ ‖log s‖) l atTop :=
    tendsto_atTop_mono (f := fun s ↦ Real.log ‖s‖)
      (fun s ↦ (le_abs_self _).trans (log_re s ▸ abs_re_le_norm (log s)))
      (Real.tendsto_log_atTop.comp hnorm)
  have hψ : Tendsto (fun s : ℂ ↦ (Gamma (ν + 1) * (1 - digamma (ν + 1) * (log s)⁻¹)) • A) l
      (𝓝 (Gamma (ν + 1) • A)) := by
    have h := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hlog)).const_mul
      (digamma (ν + 1))
    simpa using ((h.const_sub 1).const_mul (Gamma (ν + 1))).smul_const A
  have hsum := (tendsto_cpow_div_log_smul_improperLaplace_zero hr0 hδ).add hψ
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hre.eventually_gt_atTop (max s₀.re 0), hlog.eventually_gt_atTop 0] with s hs hs'
  have hs0 : 0 < s.re := (le_max_right _ _).trans_lt hs
  have hlog0 : log s ≠ 0 := norm_pos_iff.mp hs'
  have hpow : s ^ (ν + 1) ≠ 0 := by simp [cpow_eq_zero_iff, ne_zero_of_re_pos hs0]
  rw [((hf.of_re_lt ((le_max_left _ _).trans_lt hs)).hasImproperLaplace.sub
    (hg hs0)).improperLaplace_eq, smul_sub, sub_add, sub_eq_self, smul_smul, sub_eq_zero]
  congr 1
  field_simp

/-- **The logarithmic Abelian theorem** (Doetsch, Theorem 33.6). Let the improper Laplace integral
of `f` converge at some point, and let `f(t) / (t^β log (1/t)) → A` as `t → 0+`, for a real `β`.
Then `x^{β + 1} F(x) / log x → Γ(β + 1) A` as `x → +∞` through real values, where `F` is the
improper Laplace transform of `f`. For `β ≤ -1` the hypotheses force `A = 0`. -/
theorem ImproperLaplaceConvergent.tendsto_rpow_div_log_smul_improperLaplace
    (hf : ImproperLaplaceConvergent f s₀) {β : ℝ} {A : E}
    (hA : Tendsto (fun t : ℝ ↦ ((t ^ β * Real.log t⁻¹ : ℝ) : ℂ)⁻¹ • f t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ ((x ^ (β + 1) / Real.log x : ℝ) : ℂ) • improperLaplace f x) atTop
      (𝓝 ((Real.Gamma (β + 1) : ℂ) • A)) := by
  have h := (hf.tendsto_cpow_div_log_smul_improperLaplace (ν := β) (hA.congr' ?_) one_pos).comp
    (tendsto_ofReal_atTop_cocompact_inf_sector le_rfl)
  · rw [← Complex.Gamma_ofReal, ofReal_add, ofReal_one]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp [ofReal_cpow hx, ofReal_log hx]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ofReal_mul, ofReal_cpow (mem_Ioi.mp ht).le]

end TauCeti
