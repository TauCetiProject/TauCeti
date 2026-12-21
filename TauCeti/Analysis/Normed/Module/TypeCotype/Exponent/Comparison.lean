/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Endpoints
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Data.ENNReal.Inv

/-!
# Length bounds for optimal type and cotype constants

At a fixed random moment, changing the sequence exponent from `p` to `q ≥ p > 0`
costs at most `n ^ (1 / p.toReal - 1 / q.toReal)` at length `n`. The direction is
opposite for type and cotype. These comparisons work for arbitrary coefficient laws,
including laws without finite moments.

For sign-symmetric unit coefficients the endpoint estimates give the square-root bounds
for both constants at sequence exponent two. Conversely, matched type and cotype
constants control weighted suprema of the second-moment constants. The moment cost
is any admissible `TauCeti.MomentBound`, so the estimates retain the multiplier
supplied by the coefficient law. These are the necessary length estimates in the
finite-test criteria for nontrivial type and finite cotype.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 100–103.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

section Sequence

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} {p q s : ℝ≥0∞} {n : ℕ}

/-- Increasing the sequence exponent in a fixed-length type constant costs at most
the corresponding power of the length. The random moment and coefficient law are arbitrary. -/
theorem typeAt_le_card_rpow_mul (hp : p ≠ 0) (hpq : p ≤ q) :
    typeAt E ν q s n ≤ (n : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) *
      typeAt E ν p s n := by
  rw [typeAt_le_iff]
  intro x
  have hnorm := PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm (WithLp.toLp q x) hp hpq
    (fun i ↦ norm_nonneg (x i))
  have he := ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hp hpq
  have h := ENNReal.ofReal_le_ofReal hnorm
  rw [Fintype.card_fin, ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) he, ENNReal.ofReal_natCast] at h
  calc
    lawNorm ν s x ≤ typeAt E ν p s n * ENNReal.ofReal ‖WithLp.toLp p x‖ :=
      lawNorm_le_typeAt_mul x
    _ ≤ typeAt E ν p s n *
        ((n : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) *
          ENNReal.ofReal ‖WithLp.toLp q x‖) := mul_le_mul' le_rfl h
    _ = _ := by ac_rfl

/-- Decreasing the sequence exponent in a fixed-length cotype constant costs at most
the corresponding power of the length. No finite-moment hypothesis is needed. -/
theorem cotypeAt_le_card_rpow_mul (hp : p ≠ 0) (hpq : p ≤ q) :
    cotypeAt E ν p s n ≤ (n : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) *
      cotypeAt E ν q s n := by
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ?_
  have hnorm := PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm (WithLp.toLp q x) hp hpq
    (fun i ↦ norm_nonneg (x i))
  have he := ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hp hpq
  have h := ENNReal.ofReal_le_ofReal hnorm
  rw [Fintype.card_fin, ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) he, ENNReal.ofReal_natCast] at h
  calc
    _ ≤ ((n : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) *
        ENNReal.ofReal ‖WithLp.toLp q x‖) / lawNorm ν s x :=
      ENNReal.div_le_div_right h _
    _ = (n : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) *
        (ENNReal.ofReal ‖WithLp.toLp q x‖ / lawNorm ν s x) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (div_le_cotypeAt x)

/-- The reverse power of the length normalizes the sequence-exponent type comparison. -/
theorem card_rpow_mul_typeAt_le (hp : p ≠ 0) (hpq : p ≤ q) :
    (n : ℝ≥0∞) ^ (1 / q.toReal - 1 / p.toReal) * typeAt E ν q s n ≤
      typeAt E ν p s n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc
    _ ≤ (n : ℝ≥0∞) ^ (1 / q.toReal - 1 / p.toReal) *
        ((n : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) * typeAt E ν p s n) :=
      mul_le_mul' le_rfl (typeAt_le_card_rpow_mul hp hpq)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ (by simpa using hn.ne') (by simp)]
      simp

/-- The reverse power of the length normalizes the sequence-exponent cotype comparison. -/
theorem card_rpow_mul_cotypeAt_le (hp : p ≠ 0) (hpq : p ≤ q) :
    (n : ℝ≥0∞) ^ (1 / q.toReal - 1 / p.toReal) * cotypeAt E ν p s n ≤
      cotypeAt E ν q s n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc
    _ ≤ (n : ℝ≥0∞) ^ (1 / q.toReal - 1 / p.toReal) *
        ((n : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) * cotypeAt E ν q s n) :=
      mul_le_mul' le_rfl (cotypeAt_le_card_rpow_mul hp hpq)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ (by simpa using hn.ne') (by simp)]
      simp

end Sequence

section TypeUnit

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞} {n : ℕ}

/-- Unit-ball coefficients have fixed-length type-two constant at most the square root
of the length, at every random moment, including infinity. -/
theorem typeAt_two_le_sqrt (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) :
    typeAt E ν 2 s n ≤ (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  have h := (typeAt_le_card_rpow_mul (E := E) (ν := ν) (s := s)
    (p := 1) (q := 2) (n := n) one_ne_zero (by norm_num)).trans
      (mul_le_mul' le_rfl (typeAt_one_le_one_of_ae_norm_le_one hν))
  norm_num at h ⊢
  exact h

end TypeUnit

section CotypeUnit

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {s : ℝ≥0∞} {n : ℕ}

/-- Sign-symmetric unit coefficients have fixed-length cotype-two constant at most the
square root of the length, at every random moment at least one. -/
theorem cotypeAt_two_le_sqrt [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : 1 ≤ s) :
    cotypeAt E ν 2 s n ≤ (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  have h := (cotypeAt_le_card_rpow_mul (E := E) (ν := ν) (s := s)
    (p := 2) (q := ∞) (n := n) two_ne_zero le_top).trans
      (mul_le_mul' le_rfl (cotypeAt_top_le_one_of_ae_norm_eq_one hν hs))
  norm_num at h ⊢
  exact h

end CotypeUnit

section Matched

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} {p q : ℝ≥0∞} {K : ℝ≥0}

/-- A matched type constant controls the weighted supremum of finite type-two constants,
with any admissible cost for moving the random moment from `p` to two. -/
theorem iSup_card_rpow_mul_typeAt_two_le (hp : p ≠ 0) (hp2 : p ≤ 2)
    (hK : MomentBound ν E 2 p K) :
    (⨆ n : ℕ+, (n : ℝ≥0∞) ^ (1 / 2 - 1 / p.toReal) * typeAt E ν 2 2 n) ≤
      K * tau E ν p p := by
  refine iSup_le fun n ↦ ?_
  have hm : typeAt E ν 2 2 n ≤ K * typeAt E ν 2 p n :=
    typeAt_le_mul_of_lawNorm_le
      (fun x ↦ by simpa only [lawNorm_def] using momentBound_iff.mp hK n x)
  calc
    _ ≤ (n : ℝ≥0∞) ^ (1 / 2 - 1 / p.toReal) * (K * typeAt E ν 2 p n) :=
      mul_le_mul' le_rfl hm
    _ = K * ((n : ℝ≥0∞) ^ (1 / 2 - 1 / p.toReal) * typeAt E ν 2 p n) := by ac_rfl
    _ ≤ K * typeAt E ν p p n := by
      apply mul_le_mul' le_rfl
      simpa only [ENNReal.toReal_ofNat] using
        card_rpow_mul_typeAt_le (E := E) (ν := ν) (s := p) hp hp2
    _ ≤ _ := mul_le_mul' le_rfl (typeAt_le_tau n)

/-- A matched cotype constant controls the weighted supremum of finite cotype-two constants,
with any positive admissible cost for moving the random moment from two to `q`. -/
theorem iSup_card_rpow_mul_cotypeAt_two_le (hq : 2 ≤ q) (hK₀ : K ≠ 0)
    (hK : MomentBound ν E q 2 K) :
    (⨆ n : ℕ+, (n : ℝ≥0∞) ^ (1 / q.toReal - 1 / 2) * cotypeAt E ν 2 2 n) ≤
      K * cot E ν q q := by
  refine iSup_le fun n ↦ ?_
  have hm : cotypeAt E ν 2 2 n ≤ K * cotypeAt E ν 2 q n :=
    cotypeAt_le_mul_of_lawNorm_le (by exact_mod_cast hK₀) ENNReal.coe_ne_top
      (fun x ↦ by simpa only [lawNorm_def] using momentBound_iff.mp hK n x)
  calc
    _ ≤ (n : ℝ≥0∞) ^ (1 / q.toReal - 1 / 2) * (K * cotypeAt E ν 2 q n) :=
      mul_le_mul' le_rfl hm
    _ = K * ((n : ℝ≥0∞) ^ (1 / q.toReal - 1 / 2) * cotypeAt E ν 2 q n) := by ac_rfl
    _ ≤ K * cotypeAt E ν q q n := by
      apply mul_le_mul' le_rfl
      simpa only [ENNReal.toReal_ofNat] using
        card_rpow_mul_cotypeAt_le (E := E) (ν := ν) (s := q) two_ne_zero hq
    _ ≤ _ := mul_le_mul' le_rfl (cotypeAt_le_cot n)

end Matched

end TauCeti.TypeCotype
