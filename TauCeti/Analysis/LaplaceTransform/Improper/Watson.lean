/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.Improper.Decay
import TauCeti.Analysis.LaplaceTransform.Remainder
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.Asymptotics

/-!
# Watson's lemma for the improper Laplace transform

Let `f : ℝ → E` have values in a complex Banach space, and let its Laplace integral converge at some
point as an improper integral, so that `F(s) = ∫₀^∞ e^{-st} f(t) dt` exists in a half-plane. If
`Re ν_0 < Re ν_1 < ⋯` and

`f(t) ∼ ∑ c_n t^{ν_n}` as `t → 0+`,

then

`F(s) ∼ ∑ Γ(ν_n + 1) c_n s^{-(ν_n + 1)}` as `s → ∞`

in every sector `δ |s| ≤ Re s`, `δ > 0`. Powers are principal, and both expansions are in the sense
of `Asymptotics.HasAsymptoticExpansion`: the remainder after `N` terms is `O` of the scale function
with index `N`. The usual assumption `Re ν_0 > -1` is not needed: a convergent Laplace integral has
`f` integrable near `0`, so that `c_n = 0` whenever `Re ν_n ≤ -1`.

For absolutely convergent integrals this is `Asymptotics.hasAsymptoticExpansion_laplace_sector` of
`TauCeti.Analysis.LaplaceTransform.Watson.Basic`. Here the integral may converge conditionally, as
for `f(t) = sin t / t` at `s = 0`; the behaviour of `f` away from `0` does not enter the expansion.

The terms are transforms of powers (`TauCeti.hasLaplace_cpow_sub_one`), so that the remainder of
`F` is the transform of the remainder of `f`, and the theorem follows from its big-O form: if
`f(t) = O(t^a)` as `t → 0+`, then `F(s) = O(|s|^{-(a + 1)})` in the sector. For that, the integral
is split at `1`. The integral over `(0, 1)` is absolutely convergent, and
`TauCeti.isBigO_integral_cexp_neg_mul_smul` applies. The integral over `(1, ∞)` is the error of the
transform truncated at `1`, which is `O(e^{-δ|s|/2})` by
`TauCeti.HasImproperLaplace.norm_improperLaplace_sub_intervalIntegral_le`.

## Main results

* `TauCeti.isBigO_improperLaplace_sector`: the big-O form.
* `TauCeti.ImproperLaplaceConvergent.hasAsymptoticExpansion_improperLaplace_of_neg_one_lt`: Watson's
  lemma for a sequence of exponents with `Re ν_n > -1`, in any order.
* `TauCeti.ImproperLaplaceConvergent.hasAsymptoticExpansion_improperLaplace`: Watson's lemma for
  exponents with strictly increasing real parts.

The reduction to the remainder and the comparison of `Re s` with `|s|` in the sector are adapted
from `TauCeti.Analysis.LaplaceTransform.Watson.Basic`, and so from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), `DLMFMathlib/Analysis/Asymptotics/WatsonSector.lean`.
That project also has a conditionally convergent form for scalar functions and exponents
`(n + λ)/μ - 1`, in `DLMFMathlib/Analysis/Asymptotics/WatsonConditional.lean`; it is proved there
from a normalized primitive of the integrand and is not used here.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 33.7, p. 228.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open Finset (range)
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {s₀ : ℂ} {δ : ℝ}

/-- In a sector `δ |s| ≤ Re s`, the part of the improper Laplace integral over `(1, ∞)` is smaller
than every power of `|s|`. -/
private theorem ImproperLaplaceConvergent.isBigO_tail_one_sector
    (hf : ImproperLaplaceConvergent f s₀) (hδ : 0 < δ) (p : ℝ) :
    (fun s : ℂ ↦ improperLaplace f s - ∫ t in (0 : ℝ)..1, cexp (-s * t) • f t)
      =O[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}] fun s ↦ ‖s‖ ^ p := by
  have h := hf.hasImproperLaplace
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  have hnorm : Tendsto (fun s : ℂ ↦ ‖s‖) (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  refine IsBigO.trans (IsBigO.of_bound (C * (1 + 4 / δ)) ?_)
    ((isLittleO_exp_neg_mul_rpow_atTop (half_pos hδ) p).isBigO.comp_tendsto hnorm)
  filter_upwards [hnorm.eventually_gt_atTop 0, hnorm.eventually_ge_atTop ‖s₀‖,
    hnorm.eventually_ge_atTop (2 * ‖s₀‖ / δ), mem_inf_of_right (mem_principal_self _)]
    with s hs hs1 hs2 hsδ
  -- far out in the sector, `Re (s - s₀) ≥ δ |s| / 2` and `|s - s₀| ≤ 2 |s|`
  rw [div_le_iff₀ hδ] at hs2
  have hre : s₀.re + δ / 2 * ‖s‖ ≤ s.re := by linarith [hsδ, re_le_norm s₀]
  refine (h.norm_improperLaplace_sub_intervalIntegral_le hC (mul_pos (half_pos hδ) hs) hre
    (R := 2 * ‖s‖) ((norm_sub_le s s₀).trans (by linarith)) zero_le_one).trans_eq ?_
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
  congr 2
  · field_simp
    norm_num
  · ring

/-- **The Abelian theorem at infinity, big-O form.** If `f(t) = O(t^a)` as `t → 0+`, then
`improperLaplace f s = O(|s|^{-(a + 1)})` as `s → ∞` in every sector `δ |s| ≤ Re s`, `δ > 0`. If the
improper Laplace integral of `f` converges at no point, then `improperLaplace f` is `0` by
definition; for `a ≤ -1` the statement is weaker than
`TauCeti.ImproperLaplaceConvergent.tendsto_improperLaplace_sector`. -/
theorem isBigO_improperLaplace_sector {a : ℝ} (h0 : f =O[𝓝[>] 0] fun t ↦ t ^ a) (hδ : 0 < δ) :
    improperLaplace f =O[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}]
      fun s ↦ ‖s‖ ^ (-(a + 1)) := by
  by_cases hf : ∃ s₀, ImproperLaplaceConvergent f s₀
  swap
  · exact (isBigO_zero _ _).congr_left fun s ↦
      (improperLaplace_of_not_improperLaplaceConvergent (not_exists.mp hf s)).symm
  obtain ⟨s₀, hf⟩ := hf
  have hnorm : Tendsto (fun s : ℂ ↦ ‖s‖) (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  rcases le_or_gt a (-1) with ha | ha
  · refine ((isLittleO_one_iff ℝ).mpr (by simpa using hf.tendsto_improperLaplace_sector 0 hδ))
      |>.isBigO.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [hnorm.eventually_ge_atTop 1] with s hs
    have h1 := Real.one_le_rpow hs (by linarith : 0 ≤ -(a + 1))
    rwa [norm_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans h1)]
  have hre : Tendsto re (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) atTop := tendsto_atTop_mono' _
    (mem_inf_of_right (mem_principal_self _)) (hnorm.const_mul_atTop hδ)
  -- the integral over `(0, 1)` is the transform of the restriction of `f`
  have hG : (Ioc 0 1).indicator f =O[𝓝[>] 0] fun t ↦ t ^ (a + 1 - 1) := by
    rw [add_sub_cancel_right]
    refine h0.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using (indicator_of_mem ht f).symm
  have hhead (s : ℂ) : ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) • (Ioc 0 1).indicator f t =
      ∫ t in (0 : ℝ)..1, cexp (-s * t) • f t := by
    simp_rw [← indicator_smul_apply (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ cexp (-(s * t))) f, neg_mul]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
      intervalIntegral.integral_of_le zero_le_one]
  -- in the sector `Re s ≥ δ |s|`
  have hscale : (fun s : ℂ ↦ s.re ^ (-(a + 1))) =O[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}]
      fun s ↦ ‖s‖ ^ (-(a + 1)) := by
    refine IsBigO.of_bound (δ ^ (-(a + 1))) ?_
    filter_upwards [hnorm.eventually_gt_atTop 0, hre.eventually_gt_atTop 0,
      mem_inf_of_right (mem_principal_self _)] with s hs hs' hsδ
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← Real.mul_rpow hδ.le hs.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hδ hs) hsδ (by linarith)
  refine ((hf.isBigO_tail_one_sector hδ _).add
    ((isBigO_integral_cexp_neg_mul_smul hre hG).trans hscale)).congr_left fun s ↦ ?_
  rw [hhead, sub_add_cancel]

/-- **Watson's lemma under conditional convergence**, for exponents in any order. If the improper
Laplace integral of `f` converges at some point, `f(t) ∼ ∑ c_n t^{ν_n}` as `t → 0+`, and
`Re ν_n > -1` whenever `c_n ≠ 0`, then `improperLaplace f s ∼ ∑ Γ(ν_n + 1) c_n s^{-(ν_n + 1)}` as
`s → ∞` in every sector `δ |s| ≤ Re s`, `δ > 0`: for every `N` the remainder after `N` terms is
`O(s^{-(ν_N + 1)})`. -/
theorem ImproperLaplaceConvergent.hasAsymptoticExpansion_improperLaplace_of_neg_one_lt
    (hf : ImproperLaplaceConvergent f s₀) {ν : ℕ → ℂ} {c : ℕ → E}
    (hν : ∀ n, c n ≠ 0 → -1 < (ν n).re)
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun n (t : ℝ) ↦ (t : ℂ) ^ ν n) c f) (hδ : 0 < δ) :
    HasAsymptoticExpansion (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re})
      (fun n s ↦ s ^ (-(ν n + 1))) (fun n ↦ Gamma (ν n + 1) • c n) (improperLaplace f) := by
  refine HasAsymptoticExpansion.of_isBigO fun N ↦ ?_
  have hnorm : Tendsto (fun s : ℂ ↦ ‖s‖) (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  have hre : Tendsto re (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) atTop := tendsto_atTop_mono' _
    (mem_inf_of_right (mem_principal_self _)) (hnorm.const_mul_atTop hδ)
  -- the transform of the partial sum
  have hterm {s : ℂ} (hs : 0 < s.re) (n : ℕ) : HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν n • c n) s
      (s ^ (-(ν n + 1)) • Gamma (ν n + 1) • c n) := by
    rcases eq_or_ne (c n) 0 with hc | hc
    · simp [hc]
    have hν' : 0 < (ν n + 1).re := by simpa using neg_lt_iff_pos_add.mp (hν n hc)
    simpa [smul_smul, mul_comm] using ((ContinuousLinearMap.id ℂ ℂ).smulRight (c n)).hasLaplace
      (hasLaplace_cpow_sub_one hν' hs)
  -- the remainder of `f`, and the bound for its transform
  have hR : (f - fun t : ℝ ↦ ∑ n ∈ range N, (t : ℂ) ^ ν n • c n) =O[𝓝[>] 0]
      fun t ↦ t ^ (ν N).re :=
    (hexp.isBigO N).trans (isTheta_ofReal_cpow_rpow self_mem_nhdsWithin _).isBigO
  have hpow : (fun s : ℂ ↦ ‖s‖ ^ (-((ν N).re + 1)))
      =O[cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}] fun s ↦ s ^ (-(ν N + 1)) := by
    simpa using (isTheta_cpow_const_rpow (f := id) (b := -(ν N + 1)) fun _ _ ↦
      (hnorm.eventually_gt_atTop 0).mono fun s hs ↦ norm_pos_iff.mp hs).symm.isBigO
  refine ((isBigO_improperLaplace_sector hR hδ).trans hpow).congr' ?_ EventuallyEq.rfl
  filter_upwards [hre.eventually_gt_atTop s₀.re, hre.eventually_gt_atTop 0] with s hs₀ hs
  exact ((hf.of_re_lt hs₀).hasImproperLaplace.sub
    (hasLaplace_sum fun n _ ↦ hterm hs n).hasImproperLaplace).improperLaplace_eq

omit [CompleteSpace E] in
/-- If `f` is integrable near `0` and `f(t) ∼ ∑ c_n t^{ν_n}` as `t → 0+` with `Re ν_n` strictly
increasing, then `c_n = 0` whenever `Re ν_n ≤ -1`. -/
private theorem coeff_eq_zero_of_re_le_neg_one (hf : IntegrableAtFilter f (𝓝[>] 0)) {ν : ℕ → ℂ}
    (hν : StrictMono fun n ↦ (ν n).re) {c : ℕ → E}
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun n (t : ℝ) ↦ (t : ℂ) ^ ν n) c f) {n : ℕ}
    (hn : (ν n).re ≤ -1) : c n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_contra hc
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  -- otherwise `f(t)` is equivalent to its first nonzero term `t^{ν_n} c_n`
  have hterm : (fun t : ℝ ↦ t ^ (ν n).re) =O[𝓝[>] 0] fun t : ℝ ↦ (t : ℂ) ^ ν n • c n :=
    (isTheta_ofReal_cpow_rpow ht0 _).symm.isBigO.trans <|
      IsBigO.of_bound ‖c n‖⁻¹ <| Eventually.of_forall fun t ↦ by
        rw [norm_smul, mul_comm, mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr hc)]
  have hlt : (fun t : ℝ ↦ t ^ (ν (n + 1)).re) =o[𝓝[>] 0] fun t ↦ t ^ (ν n).re := by
    refine (((isLittleO_one_iff ℝ).mpr (tendsto_rpow_nhdsGT_zero
      (sub_pos.mpr (hν n.lt_succ_self)))).mul_isBigO (isBigO_refl _ _)).congr' ?_
      (Eventually.of_forall fun t ↦ one_mul _)
    filter_upwards [ht0] with t ht
    rw [← Real.rpow_add ht, sub_add_cancel]
  have hequiv : IsEquivalent (𝓝[>] 0) f fun t : ℝ ↦ (t : ℂ) ^ ν n • c n := by
    refine ((((hexp.isBigO (n + 1)).trans (isTheta_ofReal_cpow_rpow ht0 _).isBigO).trans_isLittleO
      hlt).trans_isBigO hterm).congr_left fun t ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ ?_, zero_add, Pi.sub_apply]
    have hk := Finset.mem_range.mp hk
    rw [ih k hk ((hν hk).le.trans hn), smul_zero]
  obtain ⟨s, hs, hint⟩ := (hterm.trans hequiv.isBigO_symm).integrableAtFilter
    (measurable_id.pow_const _).stronglyMeasurable.stronglyMeasurableAtFilter hf
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  exact hn.not_gt ((intervalIntegral.integrableOn_Ioo_rpow_iff hε).mp (hint.mono_set hεs))

/-- **Watson's lemma under conditional convergence** (Doetsch, Theorem 33.7). If the improper
Laplace integral of `f` converges at some point and `f(t) ∼ ∑ c_n t^{ν_n}` as `t → 0+` with
`Re ν_n` strictly increasing, then `improperLaplace f s ∼ ∑ Γ(ν_n + 1) c_n s^{-(ν_n + 1)}` as
`s → ∞` in every sector `δ |s| ≤ Re s`, `δ > 0`, with principal powers. Convergence of the integral
forces `c_n = 0` whenever `Re ν_n ≤ -1`. -/
theorem ImproperLaplaceConvergent.hasAsymptoticExpansion_improperLaplace
    (hf : ImproperLaplaceConvergent f s₀) {ν : ℕ → ℂ} (hν : StrictMono fun n ↦ (ν n).re)
    {c : ℕ → E} (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun n (t : ℝ) ↦ (t : ℂ) ^ ν n) c f)
    (hδ : 0 < δ) :
    HasAsymptoticExpansion (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re})
      (fun n s ↦ s ^ (-(ν n + 1))) (fun n ↦ Gamma (ν n + 1) • c n) (improperLaplace f) :=
  hf.hasAsymptoticExpansion_improperLaplace_of_neg_one_lt (fun _ hc ↦ not_le.mp fun hn ↦
    hc (coeff_eq_zero_of_re_le_neg_one ((hf.hasImproperLaplace.locallyIntegrableOn 0
      self_mem_Ici).filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)) hν hexp hn)) hexp hδ

end TauCeti
