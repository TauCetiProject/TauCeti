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
public import TauCeti.Analysis.Asymptotics.Expansion.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.Asymptotics.Expansion.Poincare
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integration of asymptotic relations

Order relations and asymptotic equivalences at `+∞` may be integrated (NIST DLMF §2.1(ii)). For
a decaying comparison function one integrates over the tail `(x, ∞)`; for a growing one, over
`[a, x]`, and the fixed initial segment is negligible.

## Main results

* `Asymptotics.IsBigO.integral_Ioi_rpow`, `Asymptotics.IsLittleO.integral_Ioi_rpow`: if
  `f = O(t ^ r)` (respectively `o(t ^ r)`), then `∫ t in Ioi x, f t` is `O(x ^ (r + 1))`
  (respectively `o(x ^ (r + 1))`). No regularity of `f` is needed; the content is in the case
  `r < -1`.
* `Asymptotics.IsEquivalent.integral_Ioi_cpow` (DLMF 2.1.11): if `f(x) ∼ x ^ ν` with
  `Re ν < -1`, then `∫ t in Ioi x, f t ∼ -x ^ (ν + 1) / (ν + 1)`.
* `Asymptotics.IsLittleO.intervalIntegral_of_tendsto_atTop`: a little-o relation passes to
  primitives when the primitive of the eventually nonnegative comparison function tends to
  `+∞`; `Asymptotics.IsLittleO.intervalIntegral_rpow` and
  `Asymptotics.IsLittleO.intervalIntegral_inv` are the cases `t ^ r` with `-1 < r`, and `t⁻¹`.
* DLMF 2.1.12, for `f(x) ∼ x ^ ν` and the primitive `∫ t in a..x, f t`:
  `Asymptotics.IsBigO.tendsto_intervalIntegral_cpow` (it converges if `Re ν < -1`; only
  `f = O(x ^ ν)` is used),
  `Asymptotics.IsEquivalent.intervalIntegral_inv` (it is `∼ log x` if `ν = -1`) and
  `Asymptotics.IsEquivalent.intervalIntegral_cpow` (it is `∼ x ^ (ν + 1) / (ν + 1)` if
  `-1 < Re ν`).
* `Asymptotics.HasAsymptoticExpansion.integral_Ioi`: a Poincaré expansion `∑ aₛ x⁻ˢ` at `+∞`
  with `a₀ = a₁ = 0` may be integrated termwise:
  `∫ t in Ioi x, f t ∼ ∑_{s ≥ 1} (aₛ₊₁ / s) x⁻ˢ`.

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

/-- The tail integral of a function bounded by `C * t ^ r` on `(x, ∞)`, where `r < -1` and
`0 < x`, is bounded by the tail integral of the bound. No regularity of `f` is needed: if `f` is
not integrable its integral is `0`. -/
theorem norm_integral_Ioi_le_of_norm_le_mul_rpow {f : ℝ → E} {C r x : ℝ} (hr : r < -1)
    (hx : 0 < x) (h : ∀ t, x < t → ‖f t‖ ≤ C * t ^ r) :
    ‖∫ t in Ioi x, f t‖ ≤ C * (-x ^ (r + 1) / (r + 1)) := by
  have hb := norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hr hx).const_mul C)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ h t ht)
  rwa [integral_const_mul, integral_Ioi_rpow_of_lt hr hx] at hb

namespace Asymptotics

/-- **Integration of a big-O relation over a tail**: if `f = O(t ^ r)` at `+∞`, then
`∫ t in Ioi x, f t = O(x ^ (r + 1))`. No regularity of `f` is needed. The content is in the case
`r < -1`; for `-1 ≤ r` the statement only says that the tail integral is bounded, and it tends
to `0`. -/
theorem IsBigO.integral_Ioi_rpow {f : ℝ → E} {r : ℝ} (h : f =O[atTop] fun t : ℝ ↦ t ^ r) :
    (fun x ↦ ∫ t in Ioi x, f t) =O[atTop] fun x : ℝ ↦ x ^ (r + 1) := by
  rcases lt_or_ge r (-1) with hr | hr
  · obtain ⟨C, hC⟩ := h.bound
    obtain ⟨A, hA⟩ := eventually_atTop.mp hC
    refine IsBigO.of_bound (C / (-(r + 1))) ?_
    filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0] with x hxA hx
    have hb := norm_integral_Ioi_le_of_norm_le_mul_rpow hr hx fun t ht ↦ by
      have ht' := hA t (hxA.trans ht.le)
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hx.trans ht).le _)] at ht'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    refine hb.trans_eq ?_
    have hr1 : r + 1 ≠ 0 := by linarith
    field_simp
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
  · refine IsLittleO.of_bound fun ε hε ↦ ?_
    have hc : 0 < ε * (-(r + 1)) := mul_pos hε (by linarith)
    obtain ⟨A, hA⟩ := eventually_atTop.mp (h.bound hc)
    filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0] with x hxA hx
    have hb := norm_integral_Ioi_le_of_norm_le_mul_rpow hr hx fun t ht ↦ by
      have ht' := hA t (hxA.trans ht.le)
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hx.trans ht).le _)] at ht'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    refine hb.trans_eq ?_
    have hr1 : r + 1 ≠ 0 := by linarith
    field_simp
  · exact ((isLittleO_one_iff ℝ).2 (tendsto_integral_Ioi_zero tendsto_id)).trans_isBigO
      ((TauCeti.isBigO_rpow_rpow_atTop_of_le (by linarith : 0 ≤ r + 1)).congr_left
        fun x ↦ Real.rpow_zero x)

/-- For `ν ≠ -1` the real power `x ^ (Re ν + 1)` is `O(x ^ (ν + 1) / (ν + 1))` at `+∞`. -/
private theorem isBigO_rpow_ofReal_cpow_div {ν : ℂ} (hn : ν + 1 ≠ 0) :
    (fun x : ℝ ↦ x ^ (ν.re + 1)) =O[atTop] fun x : ℝ ↦ (x : ℂ) ^ (ν + 1) / (ν + 1) := by
  refine IsBigO.of_bound ‖ν + 1‖ ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hnn : ‖ν + 1‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.add_re, Complex.one_re,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), mul_div_cancel₀ _ hnn]

/-- `ν + 1 ≠ 0` when `Re ν ≠ -1`. -/
private theorem add_one_ne_zero_of_re_ne {ν : ℂ} (hν : ν.re ≠ -1) : ν + 1 ≠ 0 := fun hz ↦ by
  have hr := congrArg Complex.re hz
  rw [Complex.add_re, Complex.one_re, Complex.zero_re] at hr
  exact hν (by linarith)

/-- **DLMF 2.1.11**: if `f(x) ∼ x ^ ν` at `+∞` with `Re ν < -1`, then
`∫ t in Ioi x, f t ∼ -x ^ (ν + 1) / (ν + 1)`. For `f` continuous on `[a, ∞)` the measurability
hypothesis holds. -/
theorem IsEquivalent.integral_Ioi_cpow {f : ℝ → ℂ} {ν : ℂ} {a : ℝ}
    (h : f ~[atTop] fun x : ℝ ↦ (x : ℂ) ^ ν)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi a))) (hν : ν.re < -1) :
    (fun x ↦ ∫ t in Ioi x, f t) ~[atTop] fun x : ℝ ↦ -(x : ℂ) ^ (ν + 1) / (ν + 1) := by
  have hcpow := TauCeti.isBigO_ofReal_cpow_rpow (eventually_gt_atTop 0) ν
  obtain ⟨C, hC⟩ := (h.isBigO.trans hcpow).bound
  obtain ⟨A, hA⟩ := eventually_atTop.mp hC
  have hO : (fun x : ℝ ↦ x ^ (ν.re + 1)) =O[atTop] fun x : ℝ ↦ -(x : ℂ) ^ (ν + 1) / (ν + 1) :=
    (isBigO_rpow_ofReal_cpow_div (add_one_ne_zero_of_re_ne hν.ne)).neg_right.congr_right
      fun x ↦ (neg_div _ _).symm
  refine ((h.isLittleO.trans_isBigO hcpow).integral_Ioi_rpow.trans_isBigO hO).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0, eventually_ge_atTop a]
    with x hxA hx hxa
  -- `f` is integrable on the tail `(x, ∞)`
  have hfi : IntegrableOn f (Ioi x) :=
    Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hν hx).const_mul C)
      (hf.mono_set (Ioi_subset_Ioi hxa))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht' := hA t (hxA.trans ht.le)
        rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hx.trans ht).le _)] at ht')
  simp only [Pi.sub_apply]
  rw [integral_sub hfi (integrableOn_Ioi_cpow_of_lt hν hx), integral_Ioi_cpow_of_lt hν hx]

/-! ### Primitives -/

/-- If `f` is not interval integrable on `[a, b]`, its primitive from `a` vanishes beyond `b`. -/
private theorem eventually_intervalIntegral_eq_zero {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (h : ¬IntervalIntegrable f volume a b) : ∀ᶠ x in atTop, ∫ t in a..x, f t = 0 := by
  filter_upwards [eventually_ge_atTop b] with x hx
  exact intervalIntegral.integral_undef fun hi ↦ h (hi.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (hab.trans hx)]
    exact Icc_subset_Icc le_rfl hx))

/-- **DLMF 2.1.12, convergent case**: if `f = O(x ^ ν)` at `+∞` with `Re ν < -1` (in particular
if `f(x) ∼ x ^ ν`), then the primitive `∫ t in a..x, f t` tends to the constant
`∫ t in Ioi a, f t`. No regularity of `f` is needed: if `f` is not integrable on some `[a, b]`,
both sides are `0`. -/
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
        (h.trans (TauCeti.isBigO_ofReal_cpow_rpow (eventually_gt_atTop 0) ν))
        (integrableAtFilter_rpow_atTop_iff.2 hν)).mono_set Ioi_subset_Ici_self) tendsto_id
  · obtain ⟨b, hab, hb⟩ := hf
    have hni : ¬IntegrableOn f (Ioi a) := fun hi ↦
      hb ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hi.mono_set Ioc_subset_Ioi_self))
    rw [integral_undef hni]
    exact tendsto_const_nhds.congr'
      ((eventually_intervalIntegral_eq_zero hab hb).mono fun x hx ↦ hx.symm)

/-- If `u = O(v)` along `l` and `‖u‖` tends to `+∞`, then so does `‖v‖`. This is Mathlib's
`Asymptotics.IsBigO.trans_tendsto_norm_atTop` for functions into two different normed
groups. -/
theorem IsBigO.trans_tendsto_norm_atTop' {α F G : Type*} [SeminormedAddCommGroup F]
    [SeminormedAddCommGroup G] {u : α → F} {v : α → G} {l : Filter α} (huv : u =O[l] v)
    (hu : Tendsto (fun x ↦ ‖u x‖) l atTop) : Tendsto (fun x ↦ ‖v x‖) l atTop := by
  have hu' : Tendsto (fun x ↦ ‖‖u x‖‖) l atTop := by simpa only [_root_.norm_norm] using hu
  simpa only [_root_.norm_norm] using huv.norm_norm.trans_tendsto_norm_atTop hu'

/-- **Integration of a little-o relation**: if `f = o(g)` at `+∞`, where `g` is real and
eventually nonnegative and its primitive `∫ t in a..x, g t` tends to `+∞`, then
`∫ t in a..x, f t = o(∫ t in a..x, g t)`. The fixed initial segment is negligible. No regularity
is needed: `g` is interval integrable because its primitive is unbounded, and if `f` is not then
its primitive vanishes eventually. -/
theorem IsLittleO.intervalIntegral_of_tendsto_atTop {f : ℝ → E} {g : ℝ → ℝ} {a : ℝ}
    (h : f =o[atTop] g) (hg0 : ∀ᶠ t in atTop, 0 ≤ g t)
    (hG : Tendsto (fun x ↦ ∫ t in a..x, g t) atTop atTop) :
    (fun x ↦ ∫ t in a..x, f t) =o[atTop] fun x ↦ ∫ t in a..x, g t := by
  by_cases! hf : ∀ x, a ≤ x → IntervalIntegrable f volume a x
  swap
  · obtain ⟨b, hab, hb⟩ := hf
    exact (isLittleO_zero _ _).congr'
      ((eventually_intervalIntegral_eq_zero hab hb).mono fun x hx ↦ hx.symm) EventuallyEq.rfl
  by_cases! hg : ∀ x, a ≤ x → IntervalIntegrable g volume a x
  swap
  · obtain ⟨b, hab, hb⟩ := hg
    obtain ⟨x, hx0, hx⟩ :=
      ((eventually_intervalIntegral_eq_zero hab hb).and (hG.eventually_gt_atTop 0)).exists
    exact absurd hx0 hx.ne'
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((h.bound (half_pos hε)).and hg0)
  have hab : a ≤ max a A := le_max_left _ _
  -- beyond `b = max a A` the primitive of `g` dominates the constant from the initial segment
  have hC : ∀ᶠ x in atTop, ‖∫ t in a..max a A, f t‖ - ε / 2 * ∫ t in a..max a A, g t ≤
      ε / 2 * ∫ t in a..x, g t := (hG.const_mul_atTop (half_pos hε)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (max a A), hC, hG.eventually_ge_atTop 0] with x hbx hxC hG0
  have hax := hab.trans hbx
  have hsub : uIcc (max a A) x ⊆ uIcc a x := by
    rw [uIcc_of_le hbx, uIcc_of_le hax]
    exact Icc_subset_Icc hab le_rfl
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
    exact (isLittleO_zero _ _).congr'
      ((eventually_intervalIntegral_eq_zero hab hb).mono fun x hx ↦ hx.symm) EventuallyEq.rfl
  have hab : a ≤ max a 1 := le_max_left _ _
  have hb : 0 < max a 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hfb (x : ℝ) (hx : max a 1 ≤ x) : IntervalIntegrable f volume (max a 1) x :=
    (hf x (hab.trans hx)).mono_set (by
      rw [uIcc_of_le hx, uIcc_of_le (hab.trans hx)]
      exact Icc_subset_Icc hab le_rfl)
  have hG (x : ℝ) (hx : max a 1 ≤ x) :
      ∫ t in max a 1..x, t⁻¹ = Real.log x - Real.log (max a 1) := by
    rw [integral_inv_of_pos hb (hb.trans_le hx), Real.log_div (hb.trans_le hx).ne' hb.ne']
  have hGe : (fun x ↦ Real.log x - Real.log (max a 1)) =ᶠ[atTop]
      fun x ↦ ∫ t in max a 1..x, t⁻¹ :=
    (eventually_ge_atTop (max a 1)).mono fun x hx ↦ (hG x hx).symm
  have hlog : Tendsto (fun x ↦ Real.log x - Real.log (max a 1)) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-Real.log (max a 1)) Real.tendsto_log_atTop
  have hc (c : E) : (fun _ : ℝ ↦ c) =o[atTop] Real.log :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
  have hc' : (fun _ : ℝ ↦ Real.log (max a 1)) =o[atTop] Real.log :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
  have h1 : (fun x ↦ ∫ t in max a 1..x, f t) =o[atTop] Real.log :=
    (h.intervalIntegral_of_tendsto_atTop
      ((eventually_ge_atTop 0).mono fun t ht ↦ inv_nonneg.2 ht) (hlog.congr' hGe)).trans_isBigO
      (((isBigO_refl Real.log atTop).sub hc'.isBigO).congr' hGe EventuallyEq.rfl)
  refine (h1.add (hc (∫ t in a..max a 1, f t))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (max a 1)] with x hx
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals (hf _ hab) (hfb x hx)]

/-- **DLMF 2.1.12, growing case**: if `f(x) ∼ x ^ ν` at `+∞` with `-1 < Re ν` and `f` is locally
integrable on `[a, ∞)`, then `∫ t in a..x, f t ∼ x ^ (ν + 1) / (ν + 1)`. -/
theorem IsEquivalent.intervalIntegral_cpow {f : ℝ → ℂ} {ν : ℂ} {a : ℝ}
    (h : f ~[atTop] fun x : ℝ ↦ (x : ℂ) ^ ν) (hf : LocallyIntegrableOn f (Ici a))
    (hν : -1 < ν.re) :
    (fun x ↦ ∫ t in a..x, f t) ~[atTop] fun x : ℝ ↦ (x : ℂ) ^ (ν + 1) / (ν + 1) := by
  have hO := isBigO_rpow_ofReal_cpow_div (add_one_ne_zero_of_re_ne hν.ne')
  have hfi (x : ℝ) (hx : a ≤ x) : IntervalIntegrable f volume a x :=
    hf.intervalIntegrable (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self)
  have hgi (x : ℝ) : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ ν) volume a x :=
    intervalIntegral.intervalIntegrable_cpow' hν
  have ho : (fun x ↦ ∫ t in a..x, (f t - (t : ℂ) ^ ν)) =o[atTop]
      fun x : ℝ ↦ (x : ℂ) ^ (ν + 1) / (ν + 1) :=
    (IsLittleO.intervalIntegral_rpow
      (h.isLittleO.trans_isBigO (TauCeti.isBigO_ofReal_cpow_rpow (eventually_gt_atTop 0) ν))
      hν).trans_isBigO hO
  -- the constant of integration is negligible, since the leading term is unbounded
  have hc : (fun _ : ℝ ↦ (a : ℂ) ^ (ν + 1) / (ν + 1)) =o[atTop]
      fun x : ℝ ↦ (x : ℂ) ^ (ν + 1) / (ν + 1) :=
    isLittleO_const_left.2 (Or.inr (hO.trans_tendsto_norm_atTop'
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by linarith)))))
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
    isLittleO_const_left.2 (Or.inr (hlog.trans_tendsto_norm_atTop'
      (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop)))
  refine (ho.add hc).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (max a 1)] with x hx
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (by rw [uIcc_of_le hab]; exact Icc_subset_Ici_self)) (hfb x hx)
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hfb x hx) (hgb x hx), hgI x hx, ← hadj]
  ring

/-! ### Termwise integration of a Poincaré expansion -/

/-- The tail integral of the remainder of an inverse-power sum with `a 0 = a 1 = 0`, computed
term by term. -/
private theorem integral_Ioi_sub_sum_inv_pow_smul [CompleteSpace E] {f : ℝ → E} {a : ℕ → E}
    (h0 : a 0 = 0) (h1 : a 1 = 0) {x : ℝ} (hx : 0 < x) (hf : IntegrableOn f (Ioi x)) (N : ℕ) :
    ∫ t in Ioi x, (f t - ∑ n ∈ range (N + 2), (t ^ n)⁻¹ • a n) =
      (∫ t in Ioi x, f t) - ∑ n ∈ range (N + 1), (x ^ n)⁻¹ • ((n : ℝ)⁻¹ • a (n + 1)) := by
  have hsum (t : ℝ) : ∑ n ∈ range (N + 2), (t ^ n)⁻¹ • a n =
      ∑ m ∈ range N, (t ^ (m + 1 + 1))⁻¹ • a (m + 1 + 1) := by
    rw [sum_range_succ', sum_range_succ', h0, h1, smul_zero, smul_zero, add_zero, add_zero]
  have hint (m : ℕ) : IntegrableOn (fun t : ℝ ↦ (t ^ (m + 1 + 1))⁻¹ • a (m + 1 + 1)) (Ioi x) :=
    (TauCeti.integrableOn_Ioi_inv_pow_succ (Nat.succ_pos m) hx).smul_const _
  simp only [hsum]
  rw [integral_sub hf (integrable_finsetSum _ fun m _ ↦ hint m),
    integral_finsetSum _ fun m _ ↦ hint m, sum_range_succ' _ N]
  simp only [integral_smul_const, TauCeti.integral_Ioi_inv_pow_succ (Nat.succ_pos _) hx,
    Nat.cast_zero, inv_zero, zero_smul, smul_zero, add_zero, smul_smul, mul_inv, mul_comm]

/-- **Termwise integration of a Poincaré expansion** (DLMF §2.1(ii)): if `f(x) ∼ ∑ aₛ x⁻ˢ` at
`+∞` with `a₀ = a₁ = 0`, then `∫ t in Ioi x, f t ∼ ∑_{s ≥ 1} (aₛ₊₁ / s) x⁻ˢ`. The coefficient
of index `0` of the integrated expansion is `0`. For `f` continuous on `[c, ∞)` the measurability
hypothesis holds. -/
theorem HasAsymptoticExpansion.integral_Ioi [CompleteSpace E] {f : ℝ → E} {a : ℕ → E} {c : ℝ}
    (hf : HasAsymptoticExpansion atTop (fun n (x : ℝ) ↦ (x ^ n)⁻¹) a f)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi c))) (h0 : a 0 = 0) (h1 : a 1 = 0) :
    HasAsymptoticExpansion atTop (fun n (x : ℝ) ↦ (x ^ n)⁻¹) (fun n ↦ (n : ℝ)⁻¹ • a (n + 1))
      fun x ↦ ∫ t in Ioi x, f t := by
  -- `f = O(t⁻²)`, so that `f` is integrable on tails
  have hf2 : f =O[atTop] fun t : ℝ ↦ (t ^ (1 + 1))⁻¹ := by
    refine (hf.isBigO 2).congr_left fun t ↦ ?_
    rw [sum_range_succ, sum_range_one, h0, h1, smul_zero, smul_zero, add_zero, sub_zero]
  obtain ⟨C, hC⟩ := hf2.bound
  obtain ⟨A, hA⟩ := eventually_atTop.mp hC
  refine .of_isLittleO fun N ↦ ?_
  -- the remainder after `N + 2` terms is `O(t ^ (-(N + 2)))`; integrate it over the tail
  have hpow : (fun t : ℝ ↦ (t ^ (N + 2))⁻¹) =ᶠ[atTop] fun t : ℝ ↦ t ^ (-((N + 2 : ℕ) : ℝ)) :=
    (eventually_ge_atTop 0).mono fun t ht ↦ by
      dsimp only
      rw [Real.rpow_neg ht, Real.rpow_natCast]
  have he : -((N + 2 : ℕ) : ℝ) + 1 = -((N + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  have hpow' : (fun x : ℝ ↦ x ^ (-((N + 2 : ℕ) : ℝ) + 1)) =ᶠ[atTop]
      fun x : ℝ ↦ (x ^ (N + 1))⁻¹ :=
    (eventually_ge_atTop 0).mono fun x hx ↦ by
      dsimp only
      rw [he, Real.rpow_neg hx, Real.rpow_natCast]
  refine (((hf.isBigO (N + 2)).congr' EventuallyEq.rfl hpow).integral_Ioi_rpow.congr' ?_
    hpow').trans_isLittleO (isAsymptoticScale_inv_pow_atTop.isLittleO N)
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0, eventually_ge_atTop c]
    with x hxA hx hxc
  refine integral_Ioi_sub_sum_inv_pow_smul h0 h1 hx (Integrable.mono'
    ((TauCeti.integrableOn_Ioi_inv_pow_succ le_rfl hx).const_mul C)
    (hfm.mono_set (Ioi_subset_Ioi hxc))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)) N
  have ht' := hA t (hxA.trans ht.le)
  rwa [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (hx.trans ht).le _))] at ht'

end Asymptotics
