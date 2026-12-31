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
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Geometric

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
* `Asymptotics.IsLittleO.intervalIntegral_cexp` shows that taking a primitive preserves
  `o(exp (k x))` for complex `k` with positive real part. For locally integrable functions,
  `Asymptotics.IsEquivalent.intervalIntegral_cexp` integrates the corresponding equivalence.
* DLMF 2.1.12, for `f(x) ∼ x ^ ν` and the primitive `∫ t in a..x, f t`:
  `Asymptotics.IsBigO.tendsto_intervalIntegral_cpow` (it converges if `Re ν < -1`; only
  `f = O(x ^ ν)` is used),
  `Asymptotics.IsEquivalent.intervalIntegral_inv` (it is `∼ log x` if `ν = -1`) and
  `Asymptotics.IsEquivalent.intervalIntegral_cpow` (it is `∼ x ^ (ν + 1) / (ν + 1)` if
  `-1 < Re ν`); these two assume that `f` is locally integrable on `[a, ∞)`.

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

private theorem IsLittleO.intervalIntegral_of_primitive {f : ℝ → E} {g φ : ℝ → ℝ} {a c : ℝ}
    (h : f =o[atTop] g) (hg : ∀ᶠ t in atTop, 0 ≤ g t) (hc : 0 < c)
    (ht : Tendsto φ atTop atTop)
    (hi : (fun x ↦ ∫ t in a..x, g t) =ᶠ[atTop] fun x ↦ (φ x - φ a) / c) :
    (fun x ↦ ∫ t in a..x, f t) =o[atTop] φ := by
  have hG : Tendsto (fun x ↦ ∫ t in a..x, g t) atTop atTop := by
    apply Tendsto.congr' hi.symm
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-(φ a)) ht).atTop_div_const hc
  have ha : (fun _ : ℝ ↦ φ a) =O[atTop] φ :=
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp ht))).isBigO
  refine (h.intervalIntegral_of_tendsto_atTop hg hG).trans_isBigO ?_
  refine IsBigO.congr' ?_ hi.symm EventuallyEq.rfl
  simp only [div_eq_inv_mul]
  exact ((isBigO_refl _ _).sub ha).const_mul_left _

/-- **Integration of a little-o relation with a power**: if `f = o(t ^ r)` at `+∞` with
`-1 < r`, then `∫ t in a..x, f t = o(x ^ (r + 1))`. -/
theorem IsLittleO.intervalIntegral_rpow {f : ℝ → E} {a r : ℝ}
    (h : f =o[atTop] fun t : ℝ ↦ t ^ r) (hr : -1 < r) :
    (fun x ↦ ∫ t in a..x, f t) =o[atTop] fun x : ℝ ↦ x ^ (r + 1) := by
  have hp : 0 < r + 1 := by linarith
  exact h.intervalIntegral_of_primitive
    ((eventually_ge_atTop 0).mono fun t ht ↦ Real.rpow_nonneg ht _) hp
    (tendsto_rpow_atTop hp) (.of_forall fun _ ↦ integral_rpow (Or.inl hr))

/-- If `f(t) = o(exp (k t))` at `+∞` with `0 < re k`, then the primitive
`∫ t in a..x, f t` is also `o(exp (k x))`. -/
theorem IsLittleO.intervalIntegral_cexp {f : ℝ → E} {a : ℝ} {k : ℂ}
    (h : f =o[atTop] fun t : ℝ ↦ Complex.exp (k * t)) (hk : 0 < k.re) :
    (fun x ↦ ∫ t in a..x, f t) =o[atTop] fun x : ℝ ↦ Complex.exp (k * x) := by
  rw [← isLittleO_norm_right] at h ⊢
  simp only [Complex.norm_exp, Complex.re_mul_ofReal] at h ⊢
  exact h.intervalIntegral_of_primitive (.of_forall fun _ ↦ (Real.exp_pos _).le) hk
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk))
    (.of_forall fun _ ↦ TauCeti.integral_exp_mul hk.ne')

private theorem IsEquivalent.intervalIntegral_of_primitive {f g φ : ℝ → E} {a : ℝ}
    (hf : LocallyIntegrableOn f (Ici a))
    (hg : ∀ x, a ≤ x → IntervalIntegrable g volume a x)
    (hi : ∀ x, a ≤ x → ∫ t in a..x, g t = φ x - φ a)
    (ho : (fun x ↦ ∫ t in a..x, (f t - g t)) =o[atTop] φ)
    (hc : (fun _ : ℝ ↦ φ a) =o[atTop] φ) :
    (fun x ↦ ∫ t in a..x, f t) ~[atTop] φ := by
  refine (ho.sub hc).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop a] with x hx
  have hfi : IntervalIntegrable f volume a x :=
    hf.intervalIntegrable (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self)
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub hfi (hg x hx), hi x hx]
  abel

/-- If `f(t) ∼ exp (k t)` at `+∞` with `0 < re k` and `f` is locally integrable on
`[a, ∞)`, then `∫ t in a..x, f t ∼ exp (k x) / k`. -/
theorem IsEquivalent.intervalIntegral_cexp {f : ℝ → ℂ} {a : ℝ} {k : ℂ}
    (h : f ~[atTop] fun t : ℝ ↦ Complex.exp (k * t)) (hf : LocallyIntegrableOn f (Ici a))
    (hk : 0 < k.re) :
    (fun x ↦ ∫ t in a..x, f t) ~[atTop] fun x : ℝ ↦ Complex.exp (k * x) / k := by
  have hk0 : k ≠ 0 := ne_of_apply_ne Complex.re hk.ne'
  let E (t : ℝ) := Complex.exp (k * t)
  have ht : Tendsto (fun t ↦ ‖E t‖) atTop atTop := by
    simp only [E, Complex.norm_exp, Complex.re_mul_ofReal]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)
  have hc : (fun _ : ℝ ↦ E a / k) =o[atTop] E := isLittleO_const_left.2 (Or.inr ht)
  have hO : E =O[atTop] fun x ↦ E x / k := by
    simpa only [mul_div_cancel₀ _ hk0] using
      (isBigO_refl (fun x ↦ E x / k) atTop).const_mul_left k
  have he : Continuous E := by unfold E; fun_prop
  refine IsEquivalent.intervalIntegral_of_primitive hf (fun x _ ↦ he.intervalIntegrable a x)
    ?_ ((h.isLittleO.intervalIntegral_cexp hk).trans_isBigO hO) (hc.trans_isBigO hO)
  intro x _
  rw [integral_exp_mul_complex hk0, sub_div]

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
  have h1 : (fun x ↦ ∫ t in max a 1..x, f t) =o[atTop] Real.log :=
    h.intervalIntegral_of_primitive
      ((eventually_ge_atTop 0).mono fun t ht ↦ inv_nonneg.2 ht) zero_lt_one
      Real.tendsto_log_atTop ((eventually_ge_atTop (max a 1)).mono fun x hx ↦ by
        simpa only [div_one] using hG x hx)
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
  refine IsEquivalent.intervalIntegral_of_primitive hf (fun x _ ↦ hgi x) ?_ ho hc
  intro x _
  rw [integral_cpow (Or.inl hν), sub_div]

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

/-- A boundary term and an integral with an eventually nondecreasing positive weight
cost at most one logarithm. Integrability need not be assumed since the interval integral
of a nonintegrable function is zero. -/
theorem isBigO_of_boundary_add_integral {F B H : ℝ → E} {w : ℝ → ℝ} {c : E} {C b : ℝ}
    (hw : ∀ᶠ t in atTop, ∀ x ≥ t, w t ≤ w x)
    (hw₁ : ∀ᶠ t in atTop, 0 < w t)
    (hF : ∀ᶠ x in atTop, F x = B x + (∫ t in b..x, H t) + c)
    (hb : ∀ᶠ x in atTop, ‖B x‖ ≤ C * w x * Real.log x)
    (hh : ∀ᶠ t in atTop, ‖H t‖ ≤ C * w t / t) :
    F =O[atTop] (fun x ↦ w x * Real.log x) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((hh.and hw).and (hw₁.and (hb.and ((eventually_gt_atTop 1).and (eventually_ge_atTop b)))))
  obtain ⟨⟨-, ha'⟩, hwa, hba, ha₁, hba'⟩ := ha a le_rfl
  have hC : 0 ≤ C := by
    rw [mul_assoc] at hba
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hba) (mul_pos hwa (Real.log_pos ha₁))
  let D := ‖∫ t in b..a, H t‖ + ‖c‖
  refine IsBigO.of_bound (2 * C + D) ?_
  filter_upwards [eventually_ge_atTop a, hF,
    (Real.tendsto_log_atTop.const_mul_atTop hwa).eventually_ge_atTop 1] with x hx he hl
  have hwx : 1 ≤ w x * Real.log x :=
    hl.trans (mul_le_mul_of_nonneg_right (ha' x hx) (Real.log_nonneg (ha₁.le.trans hx)))
  have hi : ‖∫ t in a..x, H t‖ ≤ C * w x * Real.log x := by
    refine TauCeti.intervalIntegral.norm_integral_le_mul_log ha₁.le hx fun t ht ↦ ?_
    obtain ⟨htH, htw⟩ := (ha t ht.1).1
    exact htH.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htw x ht.2) hC) (by linarith [ht.1]))
  have htop : ‖∫ t in b..x, H t‖ ≤ ‖∫ t in b..a, H t‖ + C * w x * Real.log x := by
    by_cases hint : IntervalIntegrable H volume b x
    · obtain ⟨hba, hax⟩ := (IntervalIntegrable.trans_iff (mem_uIcc_of_le hba' hx)).mp hint
      rw [← intervalIntegral.integral_add_adjacent_intervals hba hax]
      exact (norm_add_le _ _).trans (add_le_add_right hi _)
    · rw [intervalIntegral.integral_undef hint, norm_zero]
      exact add_nonneg (norm_nonneg _) ((norm_nonneg _).trans hi)
  have hD := le_mul_of_one_le_right (show 0 ≤ D by unfold D; positivity) hwx
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hwx), he]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  dsimp only [D] at *
  linarith [(ha x hx).2.2.1]

end Asymptotics
