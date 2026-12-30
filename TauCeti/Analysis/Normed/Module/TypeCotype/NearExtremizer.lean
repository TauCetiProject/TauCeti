/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Norm.Localization
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import TauCeti.Analysis.Normed.Module.RademacherSum.L1

/-!
# Near extremizers of the type-two and cotype-two constants

For a unit coefficient law `ν` (real signs over `ℝ`, uniform phases over `ℂ`), the fixed-length
constants `TauCeti.TypeCotype.typeAt E ν 2 2 N` and `TauCeti.TypeCotype.cotypeAt E ν 2 2 N` are at
most `√N`. This file shows that a tuple almost attaining either bound spans an almost isometric
copy of `ℓ¹_N`, respectively of `ℓ∞_N`, with explicit control of the distortion.

The probabilistic input is a localization: independent unit coefficients fall within distance
`π / K` of any prescribed unit tuple `θ` with probability at least `K ^ (-N)`, and on that event
the random sum is within `(π / K) ∑ ‖xᵢ‖` of `∑ θᵢ xᵢ`.

* `TauCeti.TypeCotype.exists_continuousLinearMap_l1_of_lt_typeAt`: with `0 < ε ≤ 1`,
  `h = ε / (20 N)` and `δ ≤ h ^ (N + 1)`, the strict inequality `√((1 - δ) N) < typeAt E ν 2 2 N`
  yields a bounded linear map `T : ℓ¹_N → E` and `b > 0` with
  `b ‖a‖ ≤ ‖T a‖ ≤ (1 + ε) b ‖a‖`.
* `TauCeti.TypeCotype.exists_continuousLinearMap_pi_of_lt_cotypeAt`: with
  `0 ≤ δ ≤ h ^ (2 (N + 1))`, the strict inequality `√(N / (1 + δ)) < cotypeAt E ν 2 2 N` yields
  a bounded linear map `T : ℓ∞_N → E` and `b > 0` with
  `b ‖a‖ ≤ ‖T a‖ ≤ (1 + ε) b ‖a‖`, for the supremum norm `‖a‖`.

The localization estimates are imported from
`TauCeti.Probability.RandomSums.Norm.Localization`. The deterministic input
`TauCeti.sub_mul_sum_norm_le_norm_sum_smul` from `RademacherSum/L1.lean` combines lower bounds
on unit-coefficient sums and on vector lengths to give a lower `ℓ¹` bound.
`TauCeti.two_mul_sub_mul_norm_le_norm_sum_smul` from `BoundedCoefficients.lean` combines an
upper bound `‖∑ aᵢ xᵢ‖ ≤ U ‖a‖` for all coefficients with lower bounds on vector lengths to
give a lower `ℓ∞` bound by reflection. `TauCeti.norm_sum_smul_le_of_forall_norm_eq_one` supplies
that upper bound from unit coefficients.

These are the near-extremizer estimates behind the Maurey–Pisier theorem: at a fixed length `N`,
a space whose type-two or cotype-two constant comes close to `√N` contains `ℓ¹_N`, respectively
`ℓ∞_N`, with distortion at most `1 + ε`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemmas 7.3.21–7.3.22, pp. 103–108.
-/

public section

open MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- If the Cauchy–Schwarz bound `(∑ yⱼ)² ≤ N ∑ yⱼ²` for nonnegative `yⱼ` is attained up to the
factor `1 - δ`, with `δ ≤ 1 / 400` and `δ N ≤ (ε / 20)²`, then each `yᵢ` lies within `ε / 19`
times the mean `(∑ yⱼ) / card ι` of that mean. -/
private theorem abs_sub_mean_le_of_mul_sum_sq_le {y : ι → ℝ} {δ ε : ℝ} (hy : ∀ j, 0 ≤ y j)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 400) (hδN : δ * Fintype.card ι ≤ (ε / 20) ^ 2)
    (h : (1 - δ) * Fintype.card ι * ∑ j, y j ^ 2 ≤ (∑ j, y j) ^ 2) (i : ι) :
    |y i - (∑ j, y j) / Fintype.card ι| ≤ ε / 19 * ((∑ j, y j) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have h1 := Finset.sq_sub_mean_le Finset.univ y (Finset.mem_univ i)
  simp only [Finset.card_univ] at h1
  have hL0 : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j)
  have hs0 : 0 ≤ (∑ j, y j) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun j _ ↦ hy j) hN.le
  generalize hs : (∑ j, y j) / (Fintype.card ι : ℝ) = s at h1 hs0 ⊢
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by positivity) hs0)
  have hA : ∑ j, y j = Fintype.card ι * s := by rw [← hs]; field_simp
  rw [hA] at h h1
  generalize ∑ j, y j ^ 2 = L2 at h h1 hL0
  generalize (Fintype.card ι : ℝ) = N at hN hδN h h1
  rw [show (N * s) ^ 2 / N = N * s ^ 2 by field_simp] at h1
  have h2 : (1 - δ) * L2 ≤ N * s ^ 2 := le_of_mul_le_mul_left (by linarith) hN
  have h5 : (1 - δ) * (δ * L2) ≤ (ε / 20) ^ 2 * s ^ 2 := by
    calc (1 - δ) * (δ * L2) = δ * ((1 - δ) * L2) := by ring
      _ ≤ δ * (N * s ^ 2) := mul_le_mul_of_nonneg_left h2 hδ
      _ = (δ * N) * s ^ 2 := by ring
      _ ≤ (ε / 20) ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hδN (sq_nonneg s)
  have h7 := mul_le_mul_of_nonneg_right (show (399 : ℝ) / 400 ≤ 1 - δ by linarith)
    (mul_nonneg hδ hL0)
  rw [show (ε / 20) ^ 2 * s ^ 2 = (ε * s) ^ 2 / 400 by ring] at h5
  rw [show (ε / 19 * s) ^ 2 = (ε * s) ^ 2 / 361 by ring]
  nlinarith [sq_nonneg (ε * s)]

/-- For `0 < h ≤ 1 / 20` there is `K ≥ 1` with `π / K ≤ (80 / 19) h` and `K ^ N t ≤ h` whenever
`t ≤ h ^ (N + 1)`. -/
private theorem exists_nat_pi_div_le (N : ℕ) {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 20) :
    ∃ K : ℕ, K ≠ 0 ∧ π / K ≤ 80 / 19 * h ∧ ∀ t ≤ h ^ (N + 1), (K : ℝ) ^ N * t ≤ h := by
  set K := ⌊1 / h⌋₊
  have hK1 : (K : ℝ) * h ≤ 1 := (le_div_iff₀ hh0).1 (Nat.floor_le (by positivity))
  have hK2 : 19 / 20 ≤ (K : ℝ) * h := by
    have h1 : 1 / h < K + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh0] at h1
    nlinarith
  have hKpos : (0 : ℝ) < K := by
    by_contra h0
    have : (K : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hK2
    norm_num at hK2
  refine ⟨K, by exact_mod_cast hKpos.ne', ?_, fun t ht ↦ ?_⟩
  · rw [div_le_iff₀ hKpos]
    nlinarith [pi_le_four]
  · calc (K : ℝ) ^ N * t ≤ (K : ℝ) ^ N * h ^ (N + 1) := by gcongr
      _ = ((K : ℝ) * h) ^ N * h := by ring
      _ ≤ 1 * h := by gcongr; exact pow_le_one₀ (by positivity) hK1
      _ = h := one_mul h

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι] in
/-- The scale `h = ε / (20 N)` of the near-extremizer estimates. -/
private theorem div_twenty_mul_props {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : N ≠ 0) :
    0 < ε / (20 * N) ∧ ε / (20 * N) * N = ε / 20 ∧ ε / (20 * N) ≤ ε / 20 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN)
  refine ⟨by positivity, by field_simp, div_le_div_of_nonneg_left hε.le (by norm_num) ?_⟩
  linarith

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The constants of the `ℓ¹` estimate: if `c ≤ (99 / 380) ε s`, then the lower scale
`s - ε s / 19 - c` is positive and `1 + ε` times it dominates the upper scale `s + ε s / 19`. -/
private theorem ell_one_scale {ε s c : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : 0 < s)
    (hc : c ≤ 99 / 380 * (ε * s)) :
    0 < s - ε / 19 * s - c ∧ s + ε / 19 * s ≤ (1 + ε) * (s - ε / 19 * s - c) := by
  have hes : ε * s ≤ s := mul_le_of_le_one_left hs.le hε1
  have hb : s - 119 / 380 * (ε * s) ≤ s - ε / 19 * s - c := by
    linarith [show ε / 19 * s = 1 / 19 * (ε * s) by ring]
  refine ⟨by linarith, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 1 + ε)
  have h2 : ε * (ε * s) ≤ ε * s := mul_le_of_le_one_left (by positivity) hε1
  linarith [mul_pos hε hs, show (1 + ε) * (s - 119 / 380 * (ε * s)) =
    s + ε * s - 119 / 380 * (ε * s) - 119 / 380 * (ε * (ε * s)) by ring,
    show ε / 19 * s = 1 / 19 * (ε * s) by ring]

/-- A tuple witnessing `√((1 - δ) N) < typeAt E ν 2 2 N` nearly attains both the trivial bound
`H ≤ ∑ ‖xᵢ‖` and the Cauchy–Schwarz bound `∑ ‖xᵢ‖ ≤ √N ‖x‖₂`. -/
private theorem exists_of_lt_typeAt [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) {N : ℕ}
    {δ : ℝ} (hδ1 : δ < 1) (ht : ENNReal.ofReal √((1 - δ) * N) < typeAt E ν 2 2 N) :
    ∃ x : Fin N → E, 0 < ∑ i, ‖x i‖ ∧
      (1 - δ) * N * ∑ i, ‖x i‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 ∧
      (1 - δ) * (∑ i, ‖x i‖) ^ 2 ≤ (lawNorm ν 2 x).toReal ^ 2 := by
  rw [typeAt_def, lt_iSup_iff] at ht
  obtain ⟨x, hx⟩ := ht
  set L := ‖WithLp.toLp 2 x‖
  set A := ∑ i, ‖x i‖
  set H := (lawNorm ν 2 x).toReal
  have hupper : lawNorm ν 2 x ≤ ENNReal.ofReal A :=
    lawNorm_le_sum_norm_of_ae_norm_le_one (hν.ae_norm_eq_one.mono fun _ hz ↦ hz.le) x
  have hHA : H ≤ A := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun i _ ↦
    norm_nonneg _) hupper
  have hlt := ENNReal.mul_lt_of_lt_div hx
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hlt
  have hHlt : √((1 - δ) * N) * L < H :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper)).1 hlt
  have hL2 : L ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    simpa [L] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ E) (WithLp.toLp 2 x)
  have hCS : A ^ 2 ≤ N * L ^ 2 := by
    simpa [hL2] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖x i‖)
  have hsq : (1 - δ) * N * L ^ 2 ≤ H ^ 2 := by
    have h1 := mul_self_le_mul_self (by positivity) hHlt.le
    rwa [mul_mul_mul_comm, Real.mul_self_sqrt (by have := Nat.cast_nonneg (α := ℝ) N; nlinarith),
      ← sq, ← sq] at h1
  have hHA2 : H ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hHA 2
  have hApos : 0 < A := lt_of_lt_of_le (lt_of_le_of_lt (by positivity) hHlt) hHA
  refine ⟨x, hApos, by rw [← hL2]; linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hCS (by linarith : (0 : ℝ) ≤ 1 - δ)]

/-- **Near extremizers of type two.** Let `ν` be a unit law, `0 < ε ≤ 1`, `h = ε / (20 N)` and
`δ ≤ h ^ (N + 1)`. If the type-two constant of `N` vectors exceeds `√((1 - δ) N)`, then `E`
contains `ℓ¹_N` with distortion at most `1 + ε`: there are vectors `xᵢ` and a scale `b > 0` with
`b ∑ ‖aᵢ‖ ≤ ‖∑ aᵢ xᵢ‖ ≤ (1 + ε) b ∑ ‖aᵢ‖` for all scalars `aᵢ`. -/
private theorem exists_mul_sum_norm_le_norm_sum_smul_of_lt_typeAt [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) {N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : δ ≤ (ε / (20 * N)) ^ (N + 1))
    (ht : ENNReal.ofReal √((1 - δ) * N) < typeAt E ν 2 2 N) :
    ∃ (x : Fin N → E) (b : ℝ), 0 < b ∧ ∀ a : Fin N → 𝕜,
      b * ∑ i, ‖a i‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ (1 + ε) * b * ∑ i, ‖a i‖ := by
  have hN : N ≠ 0 := by rintro rfl; simp at ht
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  -- Only `δ₀ = max δ 0` matters, and `δ₀ ≤ h ^ 2 ≤ 1 / 400`.
  set h := ε / (20 * N)
  set δ₀ := max δ 0
  obtain ⟨hh0, hhN, hh⟩ := div_twenty_mul_props hε hN
  have hδh : δ₀ ≤ h ^ (N + 1) := max_le hδ (by positivity)
  have hδ2 : δ₀ ≤ h ^ 2 := hδh.trans (pow_le_pow_of_le_one hh0.le (by linarith) (by omega))
  have hδ1 : δ₀ ≤ 1 / 400 := hδ2.trans (by nlinarith)
  obtain ⟨x, hA, hCS, hH⟩ := exists_of_lt_typeAt hν (δ := δ₀) (by linarith)
    (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left δ 0]) hNpos.le))) ht)
  set A := ∑ i, ‖x i‖
  -- Every sum with unit coefficients is almost as long as `A`.
  obtain ⟨K, hK0, hpiK, hKδ⟩ := exists_nat_pi_div_le N hh0 (by linarith)
  set η := (K : ℝ) ^ N * δ₀ + π / K
  have hη : η * N ≤ 99 / 380 * ε := by
    have := add_le_add (mul_le_mul_of_nonneg_right (hKδ δ₀ hδh) hNpos.le)
      (mul_le_mul_of_nonneg_right hpiK hNpos.le)
    simp only [η, add_mul]; linarith [show 80 / 19 * h * N = 80 / 19 * (h * N) by ring]
  -- Every length is within `ε s / 19` of the mean length `s`.
  set s := A / N
  have hAs : A = N * s := by simp only [s]; field_simp
  have hspos : 0 < s := div_pos hA hNpos
  have hlen (i : Fin N) : s - ε / 19 * s ≤ ‖x i‖ ∧ ‖x i‖ ≤ s + ε / 19 * s := by
    have hδN : δ₀ * (Fintype.card (Fin N) : ℝ) ≤ (ε / 20) ^ 2 := by
      rw [Fintype.card_fin]
      nlinarith [mul_le_mul_of_nonneg_right hδ2 hNpos.le, show h ^ 2 * N = h * (ε / 20) by
        rw [← hhN]; ring, mul_le_mul_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ ε / 20)]
    have h1 := abs_sub_mean_le_of_mul_sum_sq_le (y := fun j ↦ ‖x j‖) (fun j ↦ norm_nonneg _)
      hε.le (le_max_right δ 0) hδ1 hδN (by simpa only [Fintype.card_fin] using hCS) i
    simp only [Fintype.card_fin] at h1
    constructor <;> linarith [abs_le.1 h1]
  -- The lower `ℓ¹` estimate uses every unit-coefficient sum, the upper one the lengths.
  have hηA : η * A ≤ 99 / 380 * (ε * s) := by
    have := mul_le_mul_of_nonneg_right hη hspos.le
    rw [hAs]
    linarith [show η * (N * s) = η * N * s by ring]
  obtain ⟨hb0, hb1⟩ := ell_one_scale hε hε1 hspos hηA
  refine ⟨x, s - ε / 19 * s - η * A, hb0, fun a ↦ ⟨?_, ?_⟩⟩
  · refine sub_mul_sum_norm_le_norm_sum_smul (fun i ↦ (hlen i).1) (fun θ hθ ↦ ?_) a
    have := hν.one_sub_mul_sum_norm_le_norm_sum_smul hθ hK0 hH
    simp only [Fintype.card_fin] at this
    linarith
  · refine (TauCeti.norm_sum_smul_le_sum_norm_mul
      (a := a) (s := Finset.univ) (fun i _ ↦ (hlen i).2)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hb1 (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)

/-- A tuple witnessing `√(N / (1 + δ)) < cotypeAt E ν 2 2 N` has positive first moment `H₁`,
every vector of length at most `H₁`, and `N H₂² ≤ (1 + δ) ∑ ‖xᵢ‖²`. -/
private theorem exists_of_lt_cotypeAt [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) {N : ℕ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ENNReal.ofReal √(N / (1 + δ)) < cotypeAt E ν 2 2 N) :
    ∃ x : Fin N → E, 0 < (lawNorm ν 1 x).toReal ∧ (∀ i, ‖x i‖ ≤ (lawNorm ν 1 x).toReal) ∧
      N * (lawNorm ν 2 x).toReal ^ 2 ≤ (1 + δ) * ∑ i, ‖x i‖ ^ 2 ∧
      (lawNorm ν 1 x).toReal ≤ (lawNorm ν 2 x).toReal := by
  rw [cotypeAt_def, lt_iSup_iff] at hd
  obtain ⟨x, hx⟩ := hd
  have hfin : lawNorm ν 2 x ≠ ∞ := (hν.memLp_id 2).lawNorm_ne_top x
  set L := ‖WithLp.toLp 2 x‖
  have hlt := ENNReal.mul_lt_of_lt_div hx
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hlt
  have hle1 (i : Fin N) : ‖x i‖ ≤ (lawNorm ν 1 x).toReal := hν.norm_le_toReal_lawNorm le_rfl x i
  have hL2 : L ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    simpa [L] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ E) (WithLp.toLp 2 x)
  have hsq : N * (lawNorm ν 2 x).toReal ^ 2 ≤ (1 + δ) * L ^ 2 := by
    have h1 := mul_self_le_mul_self (by positivity) hlt.le
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), ← sq, ← sq,
      div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h1
    linarith
  have hLpos : 0 < L := lt_of_le_of_lt (by positivity) hlt
  have hpos : 0 < (lawNorm ν 1 x).toReal := by
    by_contra hne
    have h0 : (lawNorm ν 1 x).toReal = 0 := le_antisymm (not_lt.1 hne) ENNReal.toReal_nonneg
    have : L ^ 2 ≤ 0 := by
      rw [hL2]
      exact Finset.sum_nonpos fun i _ ↦ by
        nlinarith [hle1 i, norm_nonneg (x i), h0]
    nlinarith
  exact ⟨x, hpos, hle1, hL2 ▸ hsq,
    ENNReal.toReal_mono hfin (lawNorm_mono_exponent one_le_two x)⟩

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- If `N H² ≤ (1 + δ) ∑ ‖xⱼ‖²` with every `‖xⱼ‖ ≤ H` and `N δ ≤ ε / 20`, then every vector
has length at least `(1 - ε / 20) H`. -/
private theorem one_sub_mul_le_norm_of_mul_sq_le {N : ℕ} {x : Fin N → E} {H δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδN : N * δ ≤ ε / 20)
    (hle : ∀ i, ‖x i‖ ≤ H)
    (h : N * H ^ 2 ≤ (1 + δ) * ∑ i, ‖x i‖ ^ 2) (i : Fin N) : (1 - ε / 20) * H ≤ ‖x i‖ := by
  -- The other `N - 1` vectors contribute at most `(N - 1) H²`.
  have hrest : ∑ j ∈ Finset.univ.erase i, ‖x j‖ ^ 2 ≤ (N - 1) * H ^ 2 := by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase i) (fun j ↦ ‖x j‖ ^ 2) (H ^ 2)
      fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hle j) 2
    rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt i.pos), Nat.cast_one] at this
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ ‖x j‖ ^ 2) (Finset.mem_univ i)
  have h1 : N * H ^ 2 ≤ (1 + δ) * (‖x i‖ ^ 2 + (N - 1) * H ^ 2) := by nlinarith
  have e1 : (1 + δ) * (1 - ε / 20) ^ 2 ≤ 1 - (N - 1) * δ := by
    have : (1 - ε / 20) ^ 2 ≤ 1 - ε / 20 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_nonneg hε.le hδ0]
  have e2 : (1 - (N - 1) * δ) * H ^ 2 ≤ (1 + δ) * ‖x i‖ ^ 2 := by nlinarith
  have h2 : ((1 - ε / 20) * H) ^ 2 ≤ ‖x i‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 1 + δ)
    nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg H), e2]
  by_cases hneg : (1 - ε / 20) * H ≤ 0
  · exact hneg.trans (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (not_le.1 hneg).le (norm_nonneg _) two_ne_zero).1 h2

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The constants of the `ℓ∞` estimate: with `U = (1 + 99 ε / 380) H`, the lower scale
`2 (1 - ε / 20) H - U` is positive and `1 + ε` times it dominates `U`. -/
private theorem ell_infty_scale {ε H : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hH : 0 < H) :
    0 < 2 * ((1 - ε / 20) * H) - (1 + 99 / 380 * ε) * H ∧
      (1 + 99 / 380 * ε) * H ≤ (1 + ε) * (2 * ((1 - ε / 20) * H) - (1 + 99 / 380 * ε) * H) := by
  have hεH : ε * H ≤ H := mul_le_of_le_one_left hH.le hε1
  rw [show 2 * ((1 - ε / 20) * H) - (1 + 99 / 380 * ε) * H = H - 137 / 380 * (ε * H) by ring,
    show (1 + 99 / 380 * ε) * H = H + 99 / 380 * (ε * H) by ring]
  refine ⟨by linarith, ?_⟩
  have h1 : ε * (ε * H) ≤ ε * H := mul_le_mul_of_nonneg_left hεH hε.le
  rw [show (1 + ε) * (H - 137 / 380 * (ε * H)) =
    H + ε * H - 137 / 380 * (ε * H) - 137 / 380 * (ε * (ε * H)) by ring]
  nlinarith [mul_pos hε hH]

/-- **Near extremizers of cotype two.** Let `ν` be a unit law, `0 < ε ≤ 1`, `h = ε / (20 N)` and
`0 ≤ δ ≤ h ^ (2 (N + 1))`. If the cotype-two constant of `N` vectors exceeds `√(N / (1 + δ))`,
then `E` contains `ℓ∞_N` with distortion at most `1 + ε`: there are vectors `xᵢ` and a scale
`b > 0` with `b ‖a‖ ≤ ‖∑ aᵢ xᵢ‖ ≤ (1 + ε) b ‖a‖` for all scalars `aᵢ`, where `‖a‖` is the
supremum norm. -/
private theorem exists_mul_norm_le_norm_sum_smul_of_lt_cotypeAt [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) {N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (ε / (20 * N)) ^ (2 * (N + 1)))
    (hd : ENNReal.ofReal √(N / (1 + δ)) < cotypeAt E ν 2 2 N) :
    ∃ (x : Fin N → E) (b : ℝ), 0 < b ∧ ∀ a : Fin N → 𝕜,
      b * ‖a‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ (1 + ε) * b * ‖a‖ := by
  classical
  have hN : N ≠ 0 := by rintro rfl; simp at hd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set h := ε / (20 * N)
  obtain ⟨hh0, hhN, hh⟩ := div_twenty_mul_props hε hN
  -- `t = √δ ≤ h ^ (N + 1)` and `N δ ≤ ε / 20`.
  have ht : √δ ≤ h ^ (N + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ h ^ (N + 1)), ← pow_mul, mul_comm]
    exact Real.sqrt_le_sqrt hδ
  have hδN : N * δ ≤ ε / 20 := by
    have h1 : δ ≤ h ^ 2 := hδ.trans (pow_le_pow_of_le_one hh0.le (by linarith) (by omega))
    nlinarith [mul_le_mul_of_nonneg_left h1 hNpos.le]
  obtain ⟨x, hH₁, hle1, hsq, h12⟩ := exists_of_lt_cotypeAt hν hδ0 hd
  set H₁ := (lawNorm ν 1 x).toReal
  have hL : ∑ i, ‖x i‖ ^ 2 ≤ N * H₁ ^ 2 := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      pow_le_pow_left₀ (norm_nonneg _) (hle1 i) 2
  have hvar : (lawNorm ν 2 x).toReal ^ 2 ≤ (1 + √δ ^ 2) * H₁ ^ 2 := by
    rw [Real.sq_sqrt hδ0]
    refine le_of_mul_le_mul_left ?_ hNpos
    nlinarith [mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ 1 + δ)]
  -- Every sum with unit coefficients has norm at most `U = (1 + 99 ε / 380) H₁`.
  obtain ⟨K, hK0, hpiK, hKt⟩ := exists_nat_pi_div_le N hh0 (by linarith)
  have hU (θ : Fin N → 𝕜) (hθ : ∀ i, ‖θ i‖ = 1) :
      ‖∑ i, θ i • x i‖ ≤ (1 + 99 / 380 * ε) * H₁ := by
    have h1 := hν.norm_sum_smul_le_one_add_mul_lawNorm_one hθ hK0 (Real.sqrt_nonneg δ) hvar
    simp only [Fintype.card_fin] at h1
    have h2 : (1 + (K : ℝ) ^ N * √δ) * H₁ ≤ (1 + ε / 20) * H₁ :=
      mul_le_mul_of_nonneg_right (by linarith [hKt _ ht]) hH₁.le
    have h3 : π / K * ∑ i, ‖x i‖ ≤ 80 / 19 * h * (N * H₁) :=
      mul_le_mul hpiK (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle1 i)
        (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) (by positivity)
    have h4 : 80 / 19 * h * (N * H₁) = 4 / 19 * ε * H₁ := by
      rw [show 80 / 19 * h * (N * H₁) = 80 / 19 * (h * N) * H₁ by ring, hhN]; ring
    linarith
  have hlen := one_sub_mul_le_norm_of_mul_sq_le hδ0 hε hε1 hδN hle1
    (by nlinarith [pow_le_pow_left₀ hH₁.le h12 2])
  obtain ⟨hb0, hb1⟩ := ell_infty_scale hε hε1 hH₁
  have hpoly (a : Fin N → 𝕜) : ‖∑ i, a i • x i‖ ≤ (1 + 99 / 380 * ε) * H₁ * ‖a‖ :=
    (TauCeti.norm_sum_smul_le_of_forall_norm_eq_one hU (norm_nonneg a)
      (fun i _ ↦ norm_le_pi_norm a i)).trans_eq (mul_comm _ _)
  exact ⟨x, _, hb0, fun a ↦ ⟨two_mul_sub_mul_norm_le_norm_sum_smul hlen hpoly a,
    (hpoly a).trans (mul_le_mul_of_nonneg_right hb1 (norm_nonneg a))⟩⟩

/-- A type-two constant near `√N` yields a bounded linear embedding of `ℓ¹_N` with
distortion at most `1 + ε` and a common positive scale. -/
theorem exists_continuousLinearMap_l1_of_lt_typeAt [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) {N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : δ ≤ (ε / (20 * N)) ^ (N + 1))
    (ht : ENNReal.ofReal √((1 - δ) * N) < typeAt E ν 2 2 N) :
    ∃ (T : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * b * ‖a‖ := by
  obtain ⟨x, b, hb, hx⟩ := exists_mul_sum_norm_le_norm_sum_smul_of_lt_typeAt hν hε hε1 hδ ht
  let L := (Fintype.linearCombination 𝕜 x).comp (WithLp.linearEquiv 1 𝕜 (Fin N → 𝕜)).toLinearMap
  have hL (a : PiLp 1 (fun _ : Fin N ↦ 𝕜)) :
      b * ‖a‖ ≤ ‖L a‖ ∧ ‖L a‖ ≤ (1 + ε) * b * ‖a‖ := by
    simpa [L, Fintype.linearCombination_apply, PiLp.norm_eq_of_L1] using hx (WithLp.ofLp a)
  refine ⟨L.mkContinuous ((1 + ε) * b) (fun a ↦ (hL a).2), b, hb, fun a ↦ ?_⟩
  simpa only [LinearMap.mkContinuous_apply] using hL a

/-- A cotype-two constant near `√N` yields a bounded linear embedding of `ℓ∞_N` with
distortion at most `1 + ε` and a common positive scale. -/
theorem exists_continuousLinearMap_pi_of_lt_cotypeAt [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) {N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (ε / (20 * N)) ^ (2 * (N + 1)))
    (hd : ENNReal.ofReal √(N / (1 + δ)) < cotypeAt E ν 2 2 N) :
    ∃ (T : (Fin N → 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ a, b * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * b * ‖a‖ := by
  obtain ⟨x, b, hb, hx⟩ :=
    exists_mul_norm_le_norm_sum_smul_of_lt_cotypeAt hν hε hε1 hδ0 hδ hd
  let L := Fintype.linearCombination 𝕜 x
  have hL (a : Fin N → 𝕜) : ‖L a‖ ≤ (1 + ε) * b * ‖a‖ := by
    simpa only [L, Fintype.linearCombination_apply] using (hx a).2
  refine ⟨L.mkContinuous ((1 + ε) * b) hL, b, hb, fun a ↦ ?_⟩
  simpa only [LinearMap.mkContinuous_apply, L, Fintype.linearCombination_apply] using hx a

end TauCeti.TypeCotype
