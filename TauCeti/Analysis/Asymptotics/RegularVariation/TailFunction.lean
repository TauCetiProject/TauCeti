/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
import TauCeti.Analysis.Asymptotics.RegularVariation.Laplace
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# The Abelian estimate and truncated moments for a regularly varying tail

Let `F` be a probability measure on `ℝ≥0` whose tail `tailFn F x = F((x, ∞))` is regularly
varying with index `-α`, `α < 1`. Writing the Laplace transform through the tail,
`1 - F̂(s) = s ∫₀^∞ F((v, ∞)) e^{-sv} dv`, the Abelian theorem for regularly varying functions
gives `1 - F̂(s) ∼ Γ(1 - α) F((1/s, ∞))` as `s ↓ 0`. This is the estimate behind the asymptotics
of the renewal function of a law with infinite mean, and behind the stable limit of sums of such
laws.

For a finite measure `F` with a regularly varying tail, the file also bounds quantities at a
threshold by the tail there, uniformly in the threshold. The tails at the proportional thresholds
`c x` and `x` are comparable, and for an index `-α` the truncated moment of order `t > α` at `y` is
at most a constant multiple of `y ^ t F((y, ∞))`. Both bounds enter the Fuk–Nagaev inequality for
sums with a truncated maximum.

The file also records the asymptotics of the cutoff index `⌊1 / F((y, ∞))⌋` at `y = δ x`, as
`x → ∞`. For a tail of index `-α` with `0 < α < 1`, this is the order of the number of independent
variables of law `F` whose sum is typically of the order of `y`.

## Main results

* `TauCeti.tendsto_one_sub_laplaceTransform_div_tailFn`: **the Abelian estimate**
  `(1 - F̂(s)) / F((1/s, ∞)) → Γ(1 - α)` as `s ↓ 0`, for a regularly varying tail of index `-α`
  with `α < 1`.
* `TauCeti.tendsto_laplaceTransform_div_pow`: if moreover `n F((a n, ∞)) → 1`, then
  `F̂(l / a n) ^ n → exp (-Γ(1 - α) l ^ α)` for `l > 0`.
* `TauCeti.exists_tailFn_mul_le_mul_tailFn`: a regularly varying tail at `c x` is at most a
  constant multiple of the tail at `x`, for every `c > 0` and every `x`.
* `TauCeti.exists_setIntegral_rpow_le_mul_tailFn`: for a regularly varying tail of index `-α`
  and `t > α`, the truncated moments are dominated by the tail,
  `∫_{u ≤ y} u ^ t dF ≤ K y ^ t F((y, ∞))` for all `y > 0` (by the layer-cake formula and
  Karamata's theorem).
* `TauCeti.tendsto_natFloor_inv_tailFn_atTop`,
  `TauCeti.tendsto_natFloor_inv_tailFn_mul_tailFn_const_mul`,
  `TauCeti.tendsto_natFloor_inv_tailFn_mul_tailFn` and
  `TauCeti.tendsto_comp_natFloor_inv_tailFn_div`: for `δ > 0` the cutoff index
  `N = ⌊1 / F((δ x, ∞))⌋` satisfies `N → ∞`, `N F((δ x, ∞)) → 1` and `N F((x, ∞)) → δ ^ α` as
  `x → ∞`, for a tail of index `-α`. If moreover `α > 0` and `a` is a quantile norming, then
  `a N / (δ x) → 1`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §8.1.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, volume II,
  second edition, Wiley, 1971, §XIII.5.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace TauCeti

/-- **The Abelian estimate.** If the tail of a probability measure `F` on `ℝ≥0` is regularly
varying with index `-α`, `α < 1`, then `(1 - F̂(s)) / F((1/s, ∞)) → Γ(1 - α)` as `s ↓ 0`. -/
theorem tendsto_one_sub_laplaceTransform_div_tailFn (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) :
    Tendsto (fun s ↦ (1 - laplaceTransform F s) / tailFn F s⁻¹) (𝓝[>] 0)
      (𝓝 (Real.Gamma (1 - α))) := by
  have hint (x : ℝ) : IntegrableOn (tailFn F) (Ioc 0 x) :=
    ((locallyIntegrable_tailFn F).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hlim := (hF.tendsto_integral_mul_exp_neg_div_div_mul (measurable_tailFn F) hint
    (by linarith)).comp tendsto_inv_nhdsGT_zero
  rw [neg_add_eq_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [Function.comp_apply, div_inv_eq_mul]
  rw [laplaceTransform_eq_sub_mul_integral_tailFn F hs, probReal_univ, sub_sub_cancel]
  simp_rw [mul_comm _ s]
  field_simp

/-- **The transforms of normed convolution powers.** Let the tail of a probability measure `F` on
`ℝ≥0` be regularly varying with index `-α`, `α < 1`, and let `n F((a n, ∞)) → 1`. Then
`F̂(l / a n) ^ n → exp (-Γ(1 - α) l ^ α)` for every `l > 0`. The left side is the Laplace transform
at `l` of the sum of `n` independent variables of law `F`, divided by `a n`. -/
theorem tendsto_laplaceTransform_div_pow (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n ↦ laplaceTransform F (l / a n) ^ n) atTop
      (𝓝 (Real.exp (-(Real.Gamma (1 - α) * l ^ α)))) := by
  have hanti := antitone_tailFn F
  have hatop := hF.tendsto_atTop_of_tendsto_mul hanti tendsto_natCast_atTop_atTop ha
  have hzero : Tendsto (fun n ↦ l / a n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop hatop, by
      filter_upwards [hatop.eventually_gt_atTop 0] with n hn using div_pos hl hn⟩
  -- `n (1 - F̂(l / a n))` is the product of the Abelian ratio at `l / a n`, the ratio of the tails
  -- at `a n / l` and `a n`, and `n F((a n, ∞))`.
  have hprod := (((tendsto_one_sub_laplaceTransform_div_tailFn F hα hF).comp hzero).mul
    ((hF.tendsto_div l⁻¹ (inv_pos.2 hl)).comp hatop)).mul ha
  rw [mul_one, Real.inv_rpow hl.le, Real.rpow_neg hl.le, inv_inv] at hprod
  have hexp : Tendsto (fun n : ℕ ↦ n * (laplaceTransform F (l / a n) - 1)) atTop
      (𝓝 (-(Real.Gamma (1 - α) * l ^ α))) := by
    refine hprod.neg.congr fun n ↦ ?_
    have h1 := (hF.pos_of_antitone hanti (a n)).ne'
    have h2 := (hF.pos_of_antitone hanti (a n / l)).ne'
    simp only [Function.comp_apply, inv_div, ← div_eq_mul_inv]
    field_simp
    ring
  simpa using Real.tendsto_one_add_pow_exp_of_tendsto hexp

/-- **Tails at proportional thresholds are comparable.** If the tail of a finite measure `F` on
`ℝ≥0` is regularly varying, then for every `c > 0` there is `K > 0` with
`F((c x, ∞)) ≤ K F((x, ∞))` for every real `x`. -/
theorem exists_tailFn_mul_le_mul_tailFn (F : Measure ℝ≥0) [IsFiniteMeasure F] {ρ : ℝ}
    (hF : IsRegularlyVarying ρ (tailFn F)) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ x, tailFn F (c * x) ≤ K * tailFn F x := by
  have hanti := antitone_tailFn F
  have hpos := hF.pos_of_antitone hanti
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((hF.tendsto_div c hc).eventually_lt_const (lt_add_one (c ^ ρ)))
  refine ⟨max (c ^ ρ + 1) (F.real univ / tailFn F x₀), lt_max_of_lt_left (by positivity),
    fun x ↦ ?_⟩
  rcases le_or_gt x₀ x with hx₀x | hxx₀
  · have h := (hx₀ x hx₀x).le
    rw [div_le_iff₀ (hpos x), mul_comm x c] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos x).le)
  · calc tailFn F (c * x) ≤ F.real univ := tailFn_le_measureReal_univ F _
      _ = F.real univ / tailFn F x₀ * tailFn F x₀ := (div_mul_cancel₀ _ (hpos x₀).ne').symm
      _ ≤ _ := by
          gcongr
          · exact (hpos _).le
          · exact le_max_right _ _
          · exact hanti hxx₀.le

/-! ### Truncated moments -/

/-- Karamata's theorem for `z ↦ z ^ (t - 1) F((z, ∞))`, regularly varying with index
`t - 1 - α > -1`: eventually `∫_0^y z ^ (t - 1) F((z, ∞)) dz ≤ 2 / (t - α) · y ^ t F((y, ∞))`. -/
private theorem eventually_integral_rpow_mul_tailFn_le (F : Measure ℝ≥0) [IsFiniteMeasure F]
    {α t : ℝ} (hF : IsRegularlyVarying (-α) (tailFn F)) (hαt : α < t) (ht : 0 < t) :
    ∀ᶠ y in atTop, ∫ z in 0..y, z ^ (t - 1) * tailFn F z ≤ 2 / (t - α) * y ^ t * tailFn F y := by
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  set U : ℝ → ℝ := fun z ↦ z ^ (t - 1) * tailFn F z
  have hint (x : ℝ) : IntegrableOn U (Ioc 0 x) := by
    simpa only [U, tailFn_def, mul_comm] using
      integrableOn_weighted_tail_Ioc (μ := F) (b := x) (fun u : ℝ≥0 ↦ (u : ℝ)) ht
  have hK := ((isRegularlyVarying_rpow (t - 1)).mul hF).tendsto_mul_div_integral (c := 0)
    ((measurable_id.pow_const _).mul (measurable_tailFn F)) hint (by linarith)
  filter_upwards [hK.eventually (lt_mem_nhds (by linarith : (t - α) / 2 < t - 1 + -α + 1)),
    eventually_gt_atTop 0] with y (hlt : (t - α) / 2 < y * U y / ∫ z in 0..y, U z) hy
  have hUy : 0 < y * U y := mul_pos hy (mul_pos (Real.rpow_pos_of_pos hy _) (hpos y))
  have hI : 0 < ∫ z in 0..y, U z := by
    by_contra hI
    exact (div_nonpos_of_nonneg_of_nonpos hUy.le (not_lt.1 hI)).not_gt
      ((by linarith : (0 : ℝ) < (t - α) / 2).trans hlt)
  have hyU : y * U y = y ^ t * tailFn F y := by
    simp only [U, Real.rpow_sub_one hy.ne']
    field_simp
  rw [lt_div_iff₀ hI, hyU] at hlt
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- **Truncated moments of a regularly varying tail.** If the tail of a finite measure `F` on
`ℝ≥0` is regularly varying with index `-α` and `α < t`, the truncated moment of order `t` is
dominated by the tail: there is `K > 0` with `∫_{u ≤ y} u ^ t dF ≤ K y ^ t F((y, ∞))` for every
`y > 0`. -/
theorem exists_setIntegral_rpow_le_mul_tailFn (F : Measure ℝ≥0) [IsFiniteMeasure F] {α t : ℝ}
    (hF : IsRegularlyVarying (-α) (tailFn F)) (hαt : α < t) :
    ∃ K > 0, ∀ y > 0, ∫ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, (u : ℝ) ^ t ∂F ≤ K * y ^ t * tailFn F y := by
  have hanti := antitone_tailFn F
  have hpos := hF.pos_of_antitone hanti
  have hα : 0 ≤ α := by
    simpa using hF.inv.nonneg_of_monotoneOn (x₀ := 0)
      fun a _ b _ hab ↦ inv_anti₀ (hpos b) (hanti hab)
  have ht : 0 < t := hα.trans_lt hαt
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (eventually_integral_rpow_mul_tailFn_le F hF hαt ht)
  refine ⟨max (2 * t / (t - α)) (F.real univ / tailFn F y₀),
    lt_max_of_lt_left (div_pos (by positivity) (sub_pos.2 hαt)), fun y hy ↦ ?_⟩
  rcases le_or_gt y₀ y with hy₀y | hyy₀
  · -- Large `y`: the layer-cake bound and Karamata's theorem.
    calc ∫ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, (u : ℝ) ^ t ∂F
        ≤ t * ∫ z in 0..y, z ^ (t - 1) * tailFn F z :=
          setIntegral_rpow_le_mul_integral_tailFn F ht hy.le
      _ ≤ t * (2 / (t - α) * y ^ t * tailFn F y) := mul_le_mul_of_nonneg_left (hy₀ y hy₀y) ht.le
      _ = 2 * t / (t - α) * y ^ t * tailFn F y := by ring
      _ ≤ _ := by
          gcongr
          · exact (hpos _).le
          · exact le_max_left _ _
  · -- Small `y`: `u ^ t ≤ y ^ t` on `{u ≤ y}`, and the tail at `y` is at least the tail at `y₀`.
    calc ∫ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, (u : ℝ) ^ t ∂F
        ≤ ∫ _ in {u : ℝ≥0 | (u : ℝ) ≤ y}, y ^ t ∂F :=
          setIntegral_mono_of_nonneg (fun u _ ↦ Real.rpow_nonneg u.coe_nonneg t)
            (fun u hu ↦ Real.rpow_le_rpow u.coe_nonneg hu ht.le) (integrable_const _)
      _ ≤ F.real univ * y ^ t := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (by positivity)
      _ = F.real univ / tailFn F y₀ * y ^ t * tailFn F y₀ := by
          field_simp [(hpos y₀).ne']
      _ ≤ _ := by
          gcongr
          · exact (hpos _).le
          · exact le_max_right _ _
          · exact hanti hyy₀.le

/-! ### The cutoff index -/

/-- If the tail of `F` never vanishes, its inverse at `δ x` tends to `∞` with `x`. -/
private theorem tendsto_inv_tailFn_const_mul_atTop {F : Measure ℝ≥0} (hpos : ∀ x, 0 < tailFn F x)
    {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun x : ℝ ↦ (tailFn F (δ * x))⁻¹) atTop atTop :=
  ((tendsto_nhdsWithin_iff.2 ⟨tendsto_tailFn_atTop F, .of_forall hpos⟩).comp
    (tendsto_id.const_mul_atTop hδ)).inv_tendsto_nhdsGT_zero

/-- If the tail of `F` never vanishes, the cutoff index `⌊1 / F((δ x, ∞))⌋` tends to `∞` with `x`,
for every `δ > 0`. -/
theorem tendsto_natFloor_inv_tailFn_atTop {F : Measure ℝ≥0} (hpos : ∀ x, 0 < tailFn F x) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun x : ℝ ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_inv_tailFn_const_mul_atTop hpos hδ)

/-- If the tail of `F` never vanishes, the cutoff index `N = ⌊1 / F((δ x, ∞))⌋` satisfies
`N F((δ x, ∞)) → 1` as `x → ∞`, for every `δ > 0`. -/
theorem tendsto_natFloor_inv_tailFn_mul_tailFn_const_mul {F : Measure ℝ≥0}
    (hpos : ∀ x, 0 < tailFn F x) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊ * tailFn F (δ * x)) atTop (𝓝 1) :=
  ((tendsto_nat_floor_div_atTop (R := ℝ)).comp
    (tendsto_inv_tailFn_const_mul_atTop hpos hδ)).congr fun x ↦ by
      simp only [Function.comp_apply, div_inv_eq_mul]

/-- If the tail of a finite measure `F` is regularly varying with index `-α`, the cutoff index
`N = ⌊1 / F((δ x, ∞))⌋` satisfies `N F((x, ∞)) → δ ^ α` as `x → ∞`, for every `δ > 0`. -/
theorem tendsto_natFloor_inv_tailFn_mul_tailFn {F : Measure ℝ≥0} [IsFiniteMeasure F] {α : ℝ}
    (hF : IsRegularlyVarying (-α) (tailFn F)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊ * tailFn F x) atTop (𝓝 (δ ^ α)) := by
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  have h := (tendsto_natFloor_inv_tailFn_mul_tailFn_const_mul hpos hδ).div (hF.tendsto_div δ hδ)
    (Real.rpow_pos_of_pos hδ _).ne'
  rw [Real.rpow_neg hδ.le, one_div, inv_inv] at h
  refine h.congr fun x ↦ ?_
  have := (hpos (δ * x)).ne'
  have := (hpos x).ne'
  simp only [Pi.div_apply, mul_comm x δ]
  field_simp

/-- Let the tail of a finite measure `F` be regularly varying with index `-α`, `α > 0`, and let `a`
be a quantile norming, `n F((a n, ∞)) → 1`. The norming at the cutoff index
`N = ⌊1 / F((δ x, ∞))⌋` satisfies `a N / (δ x) → 1` as `x → ∞`, for every `δ > 0`. -/
theorem tendsto_comp_natFloor_inv_tailFn_div {F : Measure ℝ≥0} [IsFiniteMeasure F] {α : ℝ}
    (hα : 0 < α) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ a ⌊(tailFn F (δ * x))⁻¹⌋₊ / (δ * x)) atTop (𝓝 1) := by
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  have hN := tendsto_natFloor_inv_tailFn_atTop hpos hδ
  -- The tails at `a N` and at `δ x` are both asymptotic to `1 / N`.
  have h := (ha.comp hN).div (tendsto_natFloor_inv_tailFn_mul_tailFn_const_mul hpos hδ) one_ne_zero
  rw [div_one] at h
  simpa only [Real.one_rpow, id_eq] using hF.tendsto_div_of_tendsto_comp_div (antitone_tailFn F)
    (neg_neg_of_pos hα) one_pos (tendsto_id.const_mul_atTop hδ) (h.congr' (by
      filter_upwards [hN.eventually_ne_atTop 0] with x hx
      exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hx)))

end TauCeti
