/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation
import TauCeti.Probability.Martingale.Transform.Normalization

/-!
# Maximal extrapolation from a weak Hardy bound

A weak Hardy bound for a predictable operator-valued martingale transform controls its maximal
truncations. The coefficients need only have strongly measurable evaluations; no separate uniform
bound on their operator norms is required. Inactive coefficients can be discarded without changing
any finite test, and the weak bound itself controls the remaining coefficients. The weak bound is
tested on all finite windows, with constants independent of the window.

Write `T★f` and `f★` for the maximal functions of the transform and of the martingale over a
window `[a, b]`, and let `K` be the weak Hardy bound at an exponent `1 ≤ q < ∞`.

* `TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy_of_majorant`:
  if `w j` is a predictable majorant of the jump norm `‖f j - f (j - 1)‖` for `a < j ≤ b`, with
  maximum `w★`, then
  `‖T★f‖_p ≤ 2 ^ (1 / p + 1 / q) (3 e + 1) (1 + p / q) K ‖max (f★, w★)‖_p` for `0 < p < ∞`. The
  martingale on a cover `f` is almost everywhere constant up to time `a` and has a level in some
  `Lʳ`, `1 ≤ r < ∞`.
* `TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy`: without a
  majorant, `‖T★f‖_p ≤ 113 p (1 + p / q) K ‖f★‖_p` for `1 ≤ p < ∞`, including the strong Hardy
  endpoint `p = 1`. The martingale on a cover `f` is almost everywhere constant up to time `a` and
  `f b` lies in `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Theorem 3.5.4 and §§3.5.b–3.5.c.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- A weak Hardy bound on finite tests bounds the weighted differences of every finite test that
vanishes up to its starting time, because the initial term of its transform is zero. -/
private theorem eLorentzNorm_sum_Ioc_le_of_weak_hardy {q K : ℝ≥0∞}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLorentzNorm (martingaleTransform z v a g b) q ∞ μ ≤ K * eLpNorm (runningMax g b) q μ)
    ⦃a b : ℤ⦄ (hab : a ≤ b) ⦃u : ℤ → Ω → E⦄ (hu : MartingaleOnCover u ℱ μ)
    (hua : ∀ j ≤ a, u j = 0) (hub : ∀ j, b ≤ j → u j = u b) (huq : MemLp (u b) q μ) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
      K * eLpNorm (runningMax u b) q μ := by
  have hsum : (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) =
      martingaleTransform z v a u b := by
    ext ω
    simp only [martingaleTransform_apply, hua a le_rfl, Pi.zero_apply, map_zero, zero_add]
  rw [hsum]
  exact hK hab hu (fun j hj ↦ (hua j hj).trans (hua a le_rfl).symm) hub huq

/-- **The maximal transform estimate with a predictable majorant.** Let the orbits of `z` be
strongly measurable for the tail σ-algebra and those of each `v j` strongly `ℱ (j - 1)`-measurable,
and let `1 ≤ q < ∞`. Suppose that the transform satisfies the weak Hardy bound
`‖T g‖_{q, ∞} ≤ K ‖g★‖_q` for every martingale on a cover `g` that is constant up to a time `a'` and
from a time `b' ≥ a'` on, with `g b' ∈ L^q`. Let `f` be a martingale on a cover that is almost
everywhere constant up to time `a` and has a level in `Lʳ`, `1 ≤ r < ∞`, and let `w j` be an
`ℱ (j - 1)`-measurable majorant of `‖f j - f (j - 1)‖` for `a < j ≤ b`. Then, for `0 < p < ∞`, the
maximal functions over the window `[a, b]` satisfy

`‖T★f‖_p ≤ 2 ^ (1 / p + 1 / q) (3 e + 1) (1 + p / q) K ‖max (f★, w★)‖_p`.

No bound on the coefficients is assumed: the weak Hardy bound controls them on the initial value
and on the differences of `f`. -/
theorem MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy_of_majorant
    {q p r : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞) (hp : p ≠ 0) (hp_top : p ≠ ∞)
    {K : ℝ≥0}
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLorentzNorm (martingaleTransform z v a g b) q ∞ μ ≤
        K * eLpNorm (runningMax g b) q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b n : ℤ}
    (ha : ∀ j ≤ a, f j =ᵐ[μ] f a) (hr : 1 ≤ r) (hr_top : r ≠ ∞) (hfr : MemLp (f n) r μ)
    {w : ℤ → Ω → ℝ≥0} (hw : ∀ j ∈ Ioc a b, StronglyMeasurable[ℱ (j - 1)] (w j))
    (hfw : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖f j ω - f (j - 1) ω‖ₑ ≤ w j ω) :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a f j ω‖ₑ) p μ ≤
      ENNReal.ofReal (2 ^ (p.toReal⁻¹ + q.toReal⁻¹) * (3 * Real.exp 1 + 1) *
        (1 + p.toReal / q.toReal)) * K *
        eLpNorm (fun ω ↦ max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞))) p μ := by
  have hq₀ : q ≠ 0 := (one_pos.trans_le hq).ne'
  have hKL : K ≤ 2 ^ q.toReal⁻¹ * K :=
    le_mul_of_one_le_left' (NNReal.one_le_rpow one_le_two (by positivity))
  refine hf.eLpNorm_iSup_transform_le_of_le (L := 2 ^ q.toReal⁻¹ * K) hq₀ hq_top hp hp_top
    (eLorentzNorm_sum_Ioc_le_of_weak_hardy hK) (by simp) (fun j hj ↦ ?_) ?_ (fun j hj ↦ ?_)
    (fun j _ ↦ ?_) hw hfw
  · exact stronglyMeasurable_martingaleTransform (fun i _ ↦ hf.stronglyAdapted i) (mem_Icc.1 hj).1
      (fun x ↦ (hz x).mono (iInf_le _ a)) fun i _ x ↦ (hv i x).mono (ℱ.mono (by omega))
  · -- The initial coefficient is bounded by `K` on the initial value.
    filter_upwards [hf.ae_eNorm_clm_apply_le ha hr hr_top hfr hz hq₀ hq_top hK] with ω hω
    have h := ENNReal.toReal_mono (by finiteness) hω
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at h
    rw [martingaleTransform_of_le z v le_rfl]
    exact h.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hKL) (norm_nonneg _))
  · exact .of_forall fun ω ↦ by
      rw [martingaleTransform_sub_eq_sum_Ioc z v (Int.le_sub_one_of_lt (mem_Ioc.1 hj).1)
        (Int.sub_le_self j zero_le_one), Ioc_sub_one_left_eq_Icc, Icc_self, sum_singleton]
  · -- The predictable coefficients are bounded by `2 ^ (1 / q) K` on the differences.
    filter_upwards [hf.ae_eNorm_clm_apply_sub_le hv hq hq_top hK j] with ω hω
    simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv] using
      ENNReal.toReal_mono (by finiteness) hω

/-- A weak `H^q → L^{q,∞}` bound on all finite tests gives the strong maximal
`Hᵖ → Lᵖ` bound `113 p (1 + p / q) K`, for every `1 ≤ p < ∞`. This includes the
strong `H¹ → L¹` endpoint. The martingale is almost everywhere constant up to the start `a` of the
window and its value at the end `b` lies in `Lᵖ`; it need not be constant from time `b` on. Only
predictability of the evaluations of the original coefficients is assumed: the weak bound supplies
the effective coefficient bounds by normalization. -/
theorem MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy
    {q p : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {K : ℝ≥0}
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLorentzNorm (martingaleTransform z v a g b) q ∞ μ ≤
        K * eLpNorm (runningMax g b) q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ} (hab : a ≤ b)
    (ha : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfp : MemLp (f b) p μ) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ) p μ ≤
      ENNReal.ofReal (113 * p.toReal * (1 + p.toReal / q.toReal)) * K *
        eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ := by
  obtain ⟨z', v', hz', hv', -, -, -, -, heq, -, hweak⟩ :=
    exists_normalized_transform_coefficients (μ := μ) hz hv
  have hbounds := hweak q K hq hq_top hK
  let L : ℝ≥0 := 2 ^ q.toReal⁻¹ * K
  have hL : (L : ℝ) = 2 ^ q.toReal⁻¹ * K := by simp [L, NNReal.coe_rpow]
  have hKL : (K : ℝ) ≤ L := by
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ q.toReal⁻¹)
    rw [hL]
    nlinarith [K.coe_nonneg]
  have hzL (x : E) : ∀ᵐ ω ∂μ, ‖z' ω x‖ ≤ L * ‖x‖ := by
    filter_upwards [(hbounds x).1] with ω hω
    have h := ENNReal.toReal_mono (by finiteness) hω
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hKL (norm_nonneg _))
  have hvL (j : ℤ) (x : E) : ∀ᵐ ω ∂μ, ‖v' j ω x‖ ≤ L * ‖x‖ := by
    filter_upwards [(hbounds x).2 j] with ω hω
    have h := ENNReal.toReal_mono (by finiteness) hω
    rw [hL]
    simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv] using h
  -- The normalized coefficients satisfy the same weak bound, because they define the same tests.
  have hK' := eLorentzNorm_sum_Ioc_le_of_weak_hardy (μ := μ) (ℱ := ℱ) (z := z') (v := v')
    (q := q) (K := K) fun c d hcd g hg hgc hgd hgq ↦
      (eLorentzNorm_congr_ae (heq g hg q d hq hq_top hgq c
        (fun j hj ↦ .of_eq (hgc j hj)) d)).trans_le (hK hcd hg hgc hgd hgq)
  -- Stopping `f` at time `b` changes neither `f` nor its transform on the window.
  have hmax := (hf.min_const b).eLpNorm_iSup_eNorm_martingaleTransform_le_of_le hq hq_top hp hp_top
    hK' (L := L) hL.le
    (fun x ↦ ((hz' x).mono ((iInf_le _ a).trans (ℱ.le a))).aestronglyMeasurable) hzL
    (fun j _ x ↦ (hv' j x).mono (ℱ.mono (by omega))) (fun j _ x ↦ hvL j x) hab
    (fun j hj ↦ by simpa only [min_eq_left (hj.trans hab), min_eq_left hab] using ha j hj)
    (fun j hj ↦ .of_eq (by simp only [min_eq_right hj, min_self]))
  have hinput : (fun ω ↦ ⨆ j ∈ Icc a b, ‖f (min j b) ω‖ₑ) = fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ :=
    funext fun ω ↦ biSup_congr fun j hj ↦ by rw [min_eq_left (mem_Icc.1 hj).2]
  have hmaxeq : (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z' v' a (fun k ↦ f (min k b)) n ω‖ₑ)
      =ᵐ[μ] fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ := by
    filter_upwards [ae_all_iff.2 (fun n ↦ heq f hf p b hp hp_top hfp a ha n)] with ω hω
    exact biSup_congr fun n hn ↦ by
      rw [martingaleTransform_min_const z' v' hab (mem_Icc.1 hn).2, hω]
  rwa [eLpNorm_congr_ae hmaxeq, hinput] at hmax

end TauCeti
