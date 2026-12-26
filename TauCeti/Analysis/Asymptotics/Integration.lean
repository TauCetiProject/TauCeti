/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integration of asymptotic relations

Order relations and asymptotic equivalences at `+∞` with a power `x ^ ν` may be integrated (NIST
DLMF §2.1(ii)). When the power is integrable on tails (`Re ν < -1`), a big-O or little-o relation
passes to the tail integrals `∫ t in Ioi x`, and an equivalence `f ∼ x ^ ν` gives the equivalence
of the tail integrals. When the primitive `∫ t in a..x` of the comparison function tends to `+∞`,
a little-o relation passes to the primitives, and for `ν = -1` or `-1 < Re ν` an equivalence
`f ∼ x ^ ν` gives the equivalence of the primitives, the fixed initial segment being negligible.
These are the hypotheses of the results below; for a general comparison function, tail
integrability alone does not preserve equivalence.

## Main results

* `Asymptotics.IsBigO.integral_Ioi_rpow`, `Asymptotics.IsLittleO.integral_Ioi_rpow`: if
  `f = O(t ^ r)` (respectively `o(t ^ r)`), then `∫ t in Ioi x, f t` is `O(x ^ (r + 1))`
  (respectively `o(x ^ (r + 1))`). No regularity of `f` is needed; the content is in the case
  `r < -1`.
* `Asymptotics.IsEquivalent.integral_Ioi_cpow` (DLMF 2.1.11): if `f(x) ∼ x ^ ν` with
  `Re ν < -1` and `f` is a.e. strongly measurable on some tail `(a, ∞)`, then
  `∫ t in Ioi x, f t ∼ -x ^ (ν + 1) / (ν + 1)`.
* `Asymptotics.IsLittleO.intervalIntegral_of_tendsto_atTop`: a little-o relation passes to
  primitives when the primitive of the eventually nonnegative comparison function tends to
  `+∞`; `Asymptotics.IsLittleO.intervalIntegral_rpow` and
  `Asymptotics.IsLittleO.intervalIntegral_inv` are the cases `t ^ r` with `-1 < r`, and `t⁻¹`.
* DLMF 2.1.12, for `f(x) ∼ x ^ ν` and the primitive `∫ t in a..x, f t`:
  `Asymptotics.IsBigO.tendsto_intervalIntegral_cpow` (it converges if `Re ν < -1`; only
  `f = O(x ^ ν)` is used),
  `Asymptotics.IsEquivalent.intervalIntegral_inv` (it is `∼ log x` if `ν = -1`) and
  `Asymptotics.IsEquivalent.intervalIntegral_cpow` (it is `∼ x ^ (ν + 1) / (ν + 1)` if
  `-1 < Re ν`); these two assume that `f` is locally integrable on `[a, ∞)`.
* `Filter.Tendsto.cesaro_intervalIntegral`: if `φ(s) → A`, then the Cesàro means
  `T⁻¹ ∫ₐ^T φ` tend to `A`.
* `TauCeti.intervalIntegral_eq_rpow_neg_mul_sub_add`: integration by parts against `u ^ (-β)` on
  `[a, T]` with `0 < a`, for a primitive of `u ^ β f(u)`.
* `TauCeti.tendsto_average_of_tendsto_intervalIntegral_rpow_mul_div`: for every real `β`, if
  `∫₀^t u ^ β f(u) du / t ^ (β + 1) → A`, then the Cesàro means `T⁻¹ ∫₀^T f` tend to `(β + 1) A`.

The statements of DLMF 2.1.11 and 2.1.12 and the proofs of the comparison of primitives are
adapted from `DLMFMathlib/Analysis/Asymptotics/IntegralComparison.lean`,
`DLMFMathlib/Analysis/Asymptotics/IntegralMajorants.lean` and
`DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.1(ii), (2.1.11) and (2.1.12),
  <https://dlmf.nist.gov/2.1.ii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 1, §4.1.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Tail integrals -/

namespace Asymptotics

/-- A big-O bound with constant `C` integrates over a tail with constant `C / -(r + 1)`
when `r < -1`. No regularity of the integrand is needed. -/
theorem IsBigOWith.integral_Ioi_rpow {f : ℝ → E} {C r : ℝ}
    (h : IsBigOWith C atTop f (fun t : ℝ ↦ t ^ r)) (hr : r < -1) :
    IsBigOWith (C / -(r + 1)) atTop (fun x ↦ ∫ t in Ioi x, f t)
      (fun x : ℝ ↦ x ^ (r + 1)) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp h.bound
  refine .of_bound ?_
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0] with x hxA hx
  have hb := TauCeti.norm_integral_Ioi_le_of_norm_le_mul_rpow hr hx
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have ht' := hA t (hxA.trans ht.le)
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hx.trans ht).le _)] at ht')
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  refine hb.trans_eq ?_
  have hr1 : r + 1 ≠ 0 := by linarith
  field_simp

/-- **Integration of a big-O relation over a tail**: if `f = O(t ^ r)` at `+∞`, then
`∫ t in Ioi x, f t = O(x ^ (r + 1))`. No regularity of `f` is needed. The content is in the case
`r < -1`. At `r = -1` the statement says that the tail integral is bounded, and for `-1 < r` it
says less than that; in both cases the tail integral in fact tends to `0`. -/
theorem IsBigO.integral_Ioi_rpow {f : ℝ → E} {r : ℝ} (h : f =O[atTop] fun t : ℝ ↦ t ^ r) :
    (fun x ↦ ∫ t in Ioi x, f t) =O[atTop] fun x : ℝ ↦ x ^ (r + 1) := by
  rcases lt_or_ge r (-1) with hr | hr
  · obtain ⟨C, hC⟩ := h.isBigOWith
    exact (hC.integral_Ioi_rpow hr).isBigO
  · exact ((tendsto_integral_Ioi_zero tendsto_id).isBigO_one ℝ).trans
      ((TauCeti.isBigO_rpow_rpow_atTop_of_le (by linarith : 0 ≤ r + 1)).congr_left
        fun x ↦ Real.rpow_zero x)

/-- **Integration of a little-o relation over a tail**: if `f = o(t ^ r)` at `+∞`, then
`∫ t in Ioi x, f t = o(x ^ (r + 1))`. No regularity of `f` is needed. The content is in the case
`r < -1`; for `-1 ≤ r` the statement follows from the fact that the tail integral tends to
`0`. -/
theorem IsLittleO.integral_Ioi_rpow {f : ℝ → E} {r : ℝ} (h : f =o[atTop] fun t : ℝ ↦ t ^ r) :
    (fun x ↦ ∫ t in Ioi x, f t) =o[atTop] fun x : ℝ ↦ x ^ (r + 1) := by
  rcases lt_or_ge r (-1) with hr | hr
  · refine .of_isBigOWith fun ε hε ↦ ?_
    have hp : 0 < -(r + 1) := by linarith
    have hb := (h.forall_isBigOWith (mul_pos hε hp)).integral_Ioi_rpow hr
    simpa only [mul_div_cancel_right₀ ε hp.ne'] using hb
  · exact ((isLittleO_one_iff ℝ).2 (tendsto_integral_Ioi_zero tendsto_id)).trans_isBigO
      ((TauCeti.isBigO_rpow_rpow_atTop_of_le (by linarith : 0 ≤ r + 1)).congr_left
        fun x ↦ Real.rpow_zero x)

/-- **DLMF 2.1.11**: if `f(x) ∼ x ^ ν` at `+∞` with `Re ν < -1`, then
`∫ t in Ioi x, f t ∼ -x ^ (ν + 1) / (ν + 1)`, provided that `f` is a.e. strongly measurable on
the tail `(a, ∞)` (for instance, continuous on `[a, ∞)`). -/
theorem IsEquivalent.integral_Ioi_cpow {f : ℝ → ℂ} {ν : ℂ} {a : ℝ}
    (h : f ~[atTop] fun x : ℝ ↦ (x : ℂ) ^ ν)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi a))) (hν : ν.re < -1) :
    (fun x ↦ ∫ t in Ioi x, f t) ~[atTop] fun x : ℝ ↦ -(x : ℂ) ^ (ν + 1) / (ν + 1) := by
  have hcpow := (TauCeti.isTheta_ofReal_cpow_rpow (eventually_gt_atTop 0) ν).isBigO
  have hfi := hasAntitoneBasis_atTop.tendsto_smallSets.eventually
    ((h.isBigO.trans hcpow).integrableAtFilter
      ⟨Ioi a, Ioi_mem_atTop a, hf⟩ (integrableAtFilter_rpow_atTop_iff.2 hν)).eventually
  have hO : (fun x : ℝ ↦ x ^ (ν.re + 1)) =O[atTop] fun x : ℝ ↦ -(x : ℂ) ^ (ν + 1) / (ν + 1) :=
    (TauCeti.isBigO_rpow_ofReal_cpow_div (ne_of_apply_ne Complex.re (by
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re]
      linarith))).neg_right.congr_right
      fun x ↦ (neg_div _ _).symm
  refine ((h.isLittleO.trans_isBigO hcpow).integral_Ioi_rpow.trans_isBigO hO).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hfi, eventually_gt_atTop 0] with x hfx hx
  simp only [Pi.sub_apply]
  rw [integral_sub (hfx.mono_set Ioi_subset_Ici_self) (integrableOn_Ioi_cpow_of_lt hν hx),
    integral_Ioi_cpow_of_lt hν hx]

/-! ### Primitives -/

/-- **DLMF 2.1.12, convergent case**: if `f = O(x ^ ν)` at `+∞` with `Re ν < -1` (in particular
if `f(x) ∼ x ^ ν`), then the primitive `∫ t in a..x, f t` tends to the constant
`∫ t in Ioi a, f t`. No regularity of `f` is needed: if `f` is not interval integrable on some
`[a, b]`, then the primitive is `0` for all `x ≥ b` and the limit `∫ t in Ioi a, f t` is `0`. -/
theorem IsBigO.tendsto_intervalIntegral_cpow {f : ℝ → E} {ν : ℂ} {a : ℝ}
    (h : f =O[atTop] fun x : ℝ ↦ (x : ℂ) ^ ν) (hν : ν.re < -1) :
    Tendsto (fun x ↦ ∫ t in a..x, f t) atTop (𝓝 (∫ t in Ioi a, f t)) := by
  by_cases! hf : ∀ x, a ≤ x → IntervalIntegrable f volume a x
  · have hloc : LocallyIntegrableOn f (Ici a) :=
      (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).2 fun k hk hkc ↦ by
        obtain ⟨b, hb⟩ := hkc.bddAbove
        rcases k.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
        · exact integrableOn_empty
        have hab : a ≤ b := (hk hy).trans (hb hy)
        exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (hf b hab)).mono_set
          fun t ht ↦ ⟨hk ht, hb ht⟩
    exact intervalIntegral_tendsto_integral_Ioi a
      ((hloc.integrableOn_of_isBigO_atTop
        (h.trans ((TauCeti.isTheta_ofReal_cpow_rpow (eventually_gt_atTop 0) ν).isBigO))
        (integrableAtFilter_rpow_atTop_iff.2 hν)).mono_set Ioi_subset_Ici_self) tendsto_id
  · obtain ⟨b, hab, hb⟩ := hf
    have hni : ¬IntegrableOn f (Ioi a) := fun hi ↦
      hb ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hi.mono_set Ioc_subset_Ioi_self))
    rw [integral_undef hni]
    exact tendsto_const_nhds.congr'
      ((TauCeti.intervalIntegral.eventually_integral_eq_zero_of_not_intervalIntegrable
        hab hb).mono fun x hx ↦ hx.symm)

private theorem isLittleO_intervalIntegral_of_not_intervalIntegrable {F : Type*}
    [NormedAddCommGroup F] {f : ℝ → E} {g : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (h : ¬IntervalIntegrable f volume a b) :
    (fun x ↦ ∫ t in a..x, f t) =o[atTop] g :=
  (isLittleO_zero _ _).congr'
    ((TauCeti.intervalIntegral.eventually_integral_eq_zero_of_not_intervalIntegrable hab h).mono
      fun _ hx ↦ hx.symm)
    EventuallyEq.rfl

/-- **Integration of a little-o relation**: if `f = o(g)` at `+∞`, where `g` is real and
eventually nonnegative and its primitive `∫ t in a..x, g t` tends to `+∞`, then
`∫ t in a..x, f t = o(∫ t in a..x, g t)`. The fixed initial segment is negligible. No regularity
is needed: if `g` failed to be interval integrable on some `[a, b]`, its primitive would be `0`
for all `x ≥ b`, contradicting the limit `+∞`; and if `f` is not interval integrable on some
`[a, b]`, its primitive is eventually `0`. -/
theorem IsLittleO.intervalIntegral_of_tendsto_atTop {f : ℝ → E} {g : ℝ → ℝ} {a : ℝ}
    (h : f =o[atTop] g) (hg0 : ∀ᶠ t in atTop, 0 ≤ g t)
    (hG : Tendsto (fun x ↦ ∫ t in a..x, g t) atTop atTop) :
    (fun x ↦ ∫ t in a..x, f t) =o[atTop] fun x ↦ ∫ t in a..x, g t := by
  by_cases! hf : ∀ x, a ≤ x → IntervalIntegrable f volume a x
  swap
  · obtain ⟨b, hab, hb⟩ := hf
    exact isLittleO_intervalIntegral_of_not_intervalIntegrable hab hb
  by_cases! hg : ∀ x, a ≤ x → IntervalIntegrable g volume a x
  swap
  · obtain ⟨b, hab, hb⟩ := hg
    obtain ⟨x, hx0, hx⟩ :=
      ((TauCeti.intervalIntegral.eventually_integral_eq_zero_of_not_intervalIntegrable
        hab hb).and (hG.eventually_gt_atTop 0)).exists
    exact absurd hx0 hx.ne'
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((h.bound (half_pos hε)).and hg0)
  have hab : a ≤ max a A := le_max_left _ _
  -- beyond `b = max a A` the primitive of `g` dominates the constant from the initial segment
  have hC : ∀ᶠ x in atTop, ‖∫ t in a..max a A, f t‖ - ε / 2 * ∫ t in a..max a A, g t ≤
      ε / 2 * ∫ t in a..x, g t := (hG.const_mul_atTop (half_pos hε)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (max a A), hC, hG.eventually_ge_atTop 0] with x hbx hxC hG0
  have hax := hab.trans hbx
  have hsub : uIcc (max a A) x ⊆ uIcc a x :=
    uIcc_subset_uIcc_right (mem_uIcc_of_le hab hbx)
  have hig := (hg x hax).mono_set hsub
  have hb := intervalIntegral.norm_integral_le_of_norm_le hbx (f := f)
    (Eventually.of_forall fun t ht ↦ by
      obtain ⟨h1, h2⟩ := hA t ((le_max_right a A).trans ht.1.le)
      rwa [Real.norm_of_nonneg h2] at h1) (hig.const_mul (ε / 2))
  rw [intervalIntegral.integral_const_mul] at hb
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hg _ hab) hig
  have hmul : ε / 2 * ∫ t in max a A..x, g t =
      ε / 2 * (∫ t in a..x, g t) - ε / 2 * ∫ t in a..max a A, g t := by
    rw [← hsplit]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf _ hab) ((hf x hax).mono_set hsub),
    Real.norm_of_nonneg hG0]
  linarith [norm_add_le (∫ t in a..max a A, f t) (∫ t in max a A..x, f t)]

/-- **Integration of a little-o relation with a power**: if `f = o(t ^ r)` at `+∞` with
`-1 < r`, then `∫ t in a..x, f t = o(x ^ (r + 1))`. -/
theorem IsLittleO.intervalIntegral_rpow {f : ℝ → E} {a r : ℝ}
    (h : f =o[atTop] fun t : ℝ ↦ t ^ r) (hr : -1 < r) :
    (fun x ↦ ∫ t in a..x, f t) =o[atTop] fun x : ℝ ↦ x ^ (r + 1) := by
  have hp : 0 < r + 1 := by linarith
  have hG (x : ℝ) : ∫ t in a..x, t ^ r = (x ^ (r + 1) - a ^ (r + 1)) / (r + 1) :=
    integral_rpow (Or.inl hr)
  have ht : Tendsto (fun x ↦ ∫ t in a..x, t ^ r) atTop atTop := by
    simpa only [hG, sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop
      (-(a ^ (r + 1))) (tendsto_rpow_atTop hp)).atTop_div_const hp
  have hc : (fun _ : ℝ ↦ a ^ (r + 1)) =O[atTop] fun x : ℝ ↦ x ^ (r + 1) :=
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hp)))).isBigO
  refine (h.intervalIntegral_of_tendsto_atTop
    ((eventually_ge_atTop 0).mono fun t ht ↦ Real.rpow_nonneg ht _) ht).trans_isBigO ?_
  simp only [hG, div_eq_inv_mul]
  exact ((isBigO_refl _ _).sub hc).const_mul_left _

/-- **Integration of a little-o relation with `t⁻¹`**: if `f = o(t⁻¹)` at `+∞`, then
`∫ t in a..x, f t = o(log x)`. -/
theorem IsLittleO.intervalIntegral_inv {f : ℝ → E} {a : ℝ}
    (h : f =o[atTop] fun t : ℝ ↦ t⁻¹) : (fun x ↦ ∫ t in a..x, f t) =o[atTop] Real.log := by
  by_cases! hf : ∀ x, a ≤ x → IntervalIntegrable f volume a x
  swap
  · obtain ⟨b, hab, hb⟩ := hf
    exact isLittleO_intervalIntegral_of_not_intervalIntegrable hab hb
  have hab : a ≤ max a 1 := le_max_left _ _
  have hb : 0 < max a 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hfb (x : ℝ) (hx : max a 1 ≤ x) : IntervalIntegrable f volume (max a 1) x :=
    (hf x (hab.trans hx)).mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hab hx))
  have hG (x : ℝ) (hx : max a 1 ≤ x) :
      ∫ t in max a 1..x, t⁻¹ = Real.log x - Real.log (max a 1) := by
    rw [integral_inv_of_pos hb (hb.trans_le hx), Real.log_div (hb.trans_le hx).ne' hb.ne']
  have hGe : (fun x ↦ Real.log x - Real.log (max a 1)) =ᶠ[atTop]
      fun x ↦ ∫ t in max a 1..x, t⁻¹ :=
    (eventually_ge_atTop (max a 1)).mono fun x hx ↦ (hG x hx).symm
  have hlog : Tendsto (fun x ↦ Real.log x - Real.log (max a 1)) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-Real.log (max a 1)) Real.tendsto_log_atTop
  have h1 : (fun x ↦ ∫ t in max a 1..x, f t) =o[atTop] Real.log :=
    (h.intervalIntegral_of_tendsto_atTop
      ((eventually_ge_atTop 0).mono fun t ht ↦ inv_nonneg.2 ht) (hlog.congr' hGe)).trans_isBigO
      (((isBigO_refl Real.log atTop).sub Real.isLittleO_const_log_atTop.isBigO).congr'
        hGe EventuallyEq.rfl)
  have hc : (fun _ : ℝ ↦ ∫ t in a..max a 1, f t) =o[atTop] Real.log :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
  refine (h1.add hc).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (max a 1)] with x hx
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals (hf _ hab) (hfb x hx)]

/-- **DLMF 2.1.12, growing case**: if `f(x) ∼ x ^ ν` at `+∞` with `-1 < Re ν` and `f` is locally
integrable on `[a, ∞)`, then `∫ t in a..x, f t ∼ x ^ (ν + 1) / (ν + 1)`. -/
theorem IsEquivalent.intervalIntegral_cpow {f : ℝ → ℂ} {ν : ℂ} {a : ℝ}
    (h : f ~[atTop] fun x : ℝ ↦ (x : ℂ) ^ ν) (hf : LocallyIntegrableOn f (Ici a))
    (hν : -1 < ν.re) :
    (fun x ↦ ∫ t in a..x, f t) ~[atTop] fun x : ℝ ↦ (x : ℂ) ^ (ν + 1) / (ν + 1) := by
  have hO := TauCeti.isBigO_rpow_ofReal_cpow_div (ne_of_apply_ne Complex.re (by
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re]
    linarith))
  have hfi (x : ℝ) (hx : a ≤ x) : IntervalIntegrable f volume a x :=
    hf.intervalIntegrable (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self)
  have hgi (x : ℝ) : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ ν) volume a x :=
    intervalIntegral.intervalIntegrable_cpow' hν
  have ho : (fun x ↦ ∫ t in a..x, (f t - (t : ℂ) ^ ν)) =o[atTop]
      fun x : ℝ ↦ (x : ℂ) ^ (ν + 1) / (ν + 1) :=
    (IsLittleO.intervalIntegral_rpow
      (h.isLittleO.trans_isBigO
        (TauCeti.isTheta_ofReal_cpow_rpow (eventually_gt_atTop 0) ν).isBigO)
      hν).trans_isBigO hO
  -- the constant of integration is negligible, since the leading term is unbounded
  have hc : (fun _ : ℝ ↦ (a : ℂ) ^ (ν + 1) / (ν + 1)) =o[atTop]
      fun x : ℝ ↦ (x : ℂ) ^ (ν + 1) / (ν + 1) :=
    (isLittleO_const_left.2 (Or.inr
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by linarith))))).trans_isBigO hO
  refine (ho.sub hc).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop a] with x hx
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hfi x hx) (hgi x), integral_cpow (Or.inl hν)]
  ring

/-- **DLMF 2.1.12, logarithmic case**: if `f(x) ∼ x⁻¹` at `+∞` and `f` is locally integrable on
`[a, ∞)`, then `∫ t in a..x, f t ∼ log x`. -/
theorem IsEquivalent.intervalIntegral_inv {f : ℝ → ℂ} {a : ℝ}
    (h : f ~[atTop] fun x : ℝ ↦ (x : ℂ)⁻¹) (hf : LocallyIntegrableOn f (Ici a)) :
    (fun x ↦ ∫ t in a..x, f t) ~[atTop] fun x : ℝ ↦ (Real.log x : ℂ) := by
  have hab : a ≤ max a 1 := le_max_left _ _
  have hb : 0 < max a 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hfb (x : ℝ) (hx : max a 1 ≤ x) : IntervalIntegrable f volume (max a 1) x :=
    hf.intervalIntegrable (by rw [uIcc_of_le hx]; exact fun t ht ↦ hab.trans ht.1)
  have hgb (x : ℝ) (hx : max a 1 ≤ x) :
      IntervalIntegrable (fun t : ℝ ↦ (t : ℂ)⁻¹) volume (max a 1) x :=
    ContinuousOn.intervalIntegrable (Complex.continuous_ofReal.continuousOn.inv₀ fun t ht ↦ by
      rw [uIcc_of_le hx] at ht
      exact Complex.ofReal_ne_zero.2 (hb.trans_le ht.1).ne')
  have hgI (x : ℝ) (hx : max a 1 ≤ x) :
      ∫ t in max a 1..x, (t : ℂ)⁻¹ = (Real.log x : ℂ) - Real.log (max a 1) := by
    simp_rw [← Complex.ofReal_inv]
    rw [intervalIntegral.integral_ofReal, integral_inv_of_pos hb (hb.trans_le hx),
      Real.log_div (hb.trans_le hx).ne' hb.ne', Complex.ofReal_sub]
  have hinv : (fun x : ℝ ↦ (x : ℂ)⁻¹) =O[atTop] fun x : ℝ ↦ x⁻¹ :=
    IsBigO.of_bound' (.of_forall fun x ↦ by rw [norm_inv, norm_inv, Complex.norm_real])
  have hlog : Real.log =O[atTop] fun x : ℝ ↦ (Real.log x : ℂ) :=
    IsBigO.of_bound' (.of_forall fun x ↦ (Complex.norm_real _).ge)
  have ho : (fun x ↦ ∫ t in max a 1..x, (f t - (t : ℂ)⁻¹)) =o[atTop]
      fun x : ℝ ↦ (Real.log x : ℂ) :=
    (IsLittleO.intervalIntegral_inv (h.isLittleO.trans_isBigO hinv)).trans_isBigO hlog
  -- the constants are negligible, since the logarithm is unbounded
  have hc : (fun _ : ℝ ↦ (∫ t in a..max a 1, f t) - Real.log (max a 1)) =o[atTop]
      fun x : ℝ ↦ (Real.log x : ℂ) :=
    (isLittleO_const_left.2 (Or.inr
      (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))).trans_isBigO hlog
  refine (ho.add hc).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (max a 1)] with x hx
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (by rw [uIcc_of_le hab]; exact Icc_subset_Ici_self)) (hfb x hx)
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hfb x hx) (hgb x hx), hgI x hx, ← hadj]
  ring

end Asymptotics

/-! ### Cesàro means and weighted primitives -/

/-- **Cesàro means of a convergent function.** If `φ(s) → A` as `s → ∞` and `φ` is interval
integrable on `[a, T]` for every `T ≥ a`, then `T⁻¹ ∫ₐ^T φ → A`. -/
theorem Filter.Tendsto.cesaro_intervalIntegral [CompleteSpace E] {φ : ℝ → E} {a : ℝ} {A : E}
    (hφ : Tendsto φ atTop (𝓝 A)) (hφi : ∀ T, a ≤ T → IntervalIntegrable φ volume a T) :
    Tendsto (fun T ↦ T⁻¹ • ∫ s in a..T, φ s) atTop (𝓝 A) := by
  have ho : (fun T ↦ ∫ s in a..T, (φ s - A)) =o[atTop] fun T : ℝ ↦ T ^ ((0 : ℝ) + 1) := by
    refine Asymptotics.IsLittleO.intervalIntegral_rpow ?_ (by norm_num)
    simp only [Real.rpow_zero]
    exact (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hφ)
  have hlim := ho.tendsto_inv_smul_nhds_zero.add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul a)).smul_const A)
  simp only [zero_add, mul_zero, sub_zero, one_smul, Real.rpow_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop 0] with T haT hT
  rw [intervalIntegral.integral_sub (hφi T haT) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_sub, smul_smul,
    show T⁻¹ * (T - a) = 1 - a * T⁻¹ by field_simp, sub_add_cancel]

namespace TauCeti

open Real

/-- **Integration by parts against `u ^ (-β)`.** Let `0 < a ≤ T`, let `a` lie between `c` and
`T`, and let `u ^ β f(u)` be integrable between `c` and `T`. With `G(s) = ∫_c^s u ^ β f(u) du`,
`∫ₐ^T f = T ^ (-β) G(T) - a ^ (-β) G(a) + β ∫ₐ^T s ^ (-β - 1) G(s) ds`. -/
theorem intervalIntegral_eq_rpow_neg_mul_sub_add {f : ℝ → ℝ} {β a c T : ℝ} (ha : 0 < a)
    (haT : a ≤ T) (hac : a ∈ uIcc c T)
    (hf : IntervalIntegrable (fun u ↦ u ^ β * f u) volume c T) :
    ∫ u in a..T, f u = T ^ (-β) * (∫ u in c..T, u ^ β * f u) -
      a ^ (-β) * (∫ u in c..a, u ^ β * f u) +
      β * ∫ s in a..T, s ^ (-β - 1) * ∫ u in c..s, u ^ β * f u := by
  have hpos (x : ℝ) (hx : x ∈ uIcc a T) : 0 < x := by
    rw [uIcc_of_le haT] at hx
    exact ha.trans_le hx.1
  have hsub : uIcc a T ⊆ uIcc c T := uIcc_subset_uIcc hac right_mem_uIcc
  have hφ : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ x ^ (-β)) a T :=
    ContDiffOn.absolutelyContinuousOnInterval fun x hx ↦
      (contDiffAt_rpow_const_of_ne (hpos x hx).ne').contDiffWithinAt
  have h := hφ.integral_mul_deriv_eq_deriv_mul
    ((hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).mono hsub)
  have h₁ : ∫ x in a..T, x ^ (-β) * deriv (fun s ↦ ∫ u in c..s, u ^ β * f u) x =
      ∫ x in a..T, f x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hxI
    have hxc := uIoc_subset_uIcc hxI
    rw [(hx (hsub hxc) c left_mem_uIcc).deriv, ← mul_assoc, ← rpow_add (hpos x hxc),
      neg_add_cancel, rpow_zero, one_mul]
  have h₂ : ∫ x in a..T, deriv (fun x : ℝ ↦ x ^ (-β)) x * ∫ u in c..x, u ^ β * f u =
      -β * ∫ x in a..T, x ^ (-β - 1) * ∫ u in c..x, u ^ β * f u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [(hasDerivAt_rpow_const (.inl (hpos x hx).ne')).deriv, mul_assoc]
  rw [h₁, h₂] at h
  rw [h]
  ring

/-- **From a weighted primitive to Cesàro means.** Let `f` and `u ^ β f(u)` be integrable on
`[0, 1]`. If `∫₀^t u ^ β f(u) du / t ^ (β + 1) → A` as `t → ∞`, then the Cesàro means
`T⁻¹ ∫₀^T f` tend to `(β + 1) A`. -/
theorem tendsto_average_of_tendsto_intervalIntegral_rpow_mul_div {f : ℝ → ℝ} {β A : ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable (fun u ↦ u ^ β * f u) volume 0 1)
    (h : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, u ^ β * f u) / t ^ (β + 1)) atTop (𝓝 A)) :
    Tendsto (fun T ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 ((β + 1) * A)) := by
  have hrpow (p T : ℝ) (hT : 1 ≤ T) : ContinuousOn (fun s : ℝ ↦ s ^ p) (uIcc 1 T) :=
    fun x hx ↦ (continuousAt_rpow_const x p (.inl (one_pos.trans_le
      (by rw [uIcc_of_le hT] at hx; exact hx.1)).ne')).continuousWithinAt
  by_cases! hgi : ∀ T, 1 ≤ T → IntervalIntegrable (fun u ↦ u ^ β * f u) volume 1 T
  swap
  · -- Otherwise both primitives vanish near `∞`, and `A = 0`.
    obtain ⟨T₀, hT₀, hT₀i⟩ := hgi
    have hT₀' : (0 : ℝ) ≤ T₀ := zero_le_one.trans hT₀
    have hsub : uIcc 1 T₀ ⊆ uIcc 0 T₀ := uIcc_subset_uIcc_right (mem_uIcc_of_le zero_le_one hT₀)
    have hG := intervalIntegral.eventually_integral_eq_zero_of_not_intervalIntegrable hT₀'
      fun hi ↦ hT₀i (hi.mono_set hsub)
    have hF := intervalIntegral.eventually_integral_eq_zero_of_not_intervalIntegrable
      (f := f) hT₀' fun hi ↦ hT₀i ((hi.mono_set hsub).continuousOn_mul (hrpow β T₀ hT₀))
    have hA : A = 0 := tendsto_nhds_unique h <|
      tendsto_const_nhds.congr' (hG.mono fun t ht ↦ by simp only [ht, zero_div])
    rw [hA, mul_zero]
    exact tendsto_const_nhds.congr' (hF.mono fun T hT ↦ by simp only [hT, mul_zero])
  have h0T (T : ℝ) (hT : 1 ≤ T) := hg.trans (hgi T hT)
  have hφ : Tendsto (fun s ↦ s ^ (-β - 1) * ∫ u in (0 : ℝ)..s, u ^ β * f u) atTop (𝓝 A) := by
    refine h.congr' ((eventually_gt_atTop 0).mono fun s hs ↦ ?_)
    simp only [show -β - 1 = -(β + 1) by ring, rpow_neg hs.le, inv_mul_eq_div]
  have hcont (T : ℝ) (hT : 1 ≤ T) : IntervalIntegrable
      (fun s ↦ s ^ (-β - 1) * ∫ u in (0 : ℝ)..s, u ^ β * f u) volume 1 T :=
    ((hrpow _ T hT).mul ((intervalIntegral.continuousOn_primitive_interval' (h0T T hT)
      left_mem_uIcc).mono (uIcc_subset_uIcc_right (mem_uIcc_of_le zero_le_one hT))))
      |>.intervalIntegrable
  have havg := hφ.cesaro_intervalIntegral hcont
  simp only [smul_eq_mul] at havg
  have hfi (T : ℝ) (hT : 1 ≤ T) : IntervalIntegrable f volume 1 T := by
    refine ((hgi T hT).continuousOn_mul (hrpow (-β) T hT)).congr fun x hx ↦ ?_
    have hx0 : 0 < x := one_pos.trans (uIoc_of_le hT ▸ hx).1
    simp only [← mul_assoc, ← rpow_add hx0, neg_add_cancel, rpow_zero, one_mul]
  have hlim := ((tendsto_inv_atTop_zero.mul_const
    ((∫ t in (0 : ℝ)..1, f t) - ∫ u in (0 : ℝ)..1, u ^ β * f u)).add hφ).add (havg.const_mul β)
  rw [zero_mul, zero_add, ← one_add_mul, add_comm 1 β] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [← intervalIntegral.integral_add_adjacent_intervals hf (hfi T hT),
    intervalIntegral_eq_rpow_neg_mul_sub_add one_pos hT (mem_uIcc_of_le zero_le_one hT)
      (h0T T hT), one_rpow, rpow_sub (one_pos.trans_le hT), rpow_one]
  field_simp [(one_pos.trans_le hT).ne']
  ring

end TauCeti
