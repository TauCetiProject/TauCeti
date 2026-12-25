/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.ProductRandomization
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Double
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Multiplier constants for random double sums

For a square array `x : Fin k × Fin k → E` and a scalar array `a`, the entrywise product `a • x`
can be compared with `x` in the double random norm `MeasureTheory.Measure.doubleNorm ν s`, which
randomizes the entry `(i, j)` by the product `εᵢ ε'ⱼ` of a row and a column coefficient.

* `TauCeti.TypeCotype.Mask` distinguishes two classes of multipliers: `Mask.full`, all scalar
  arrays with entries in the closed unit ball, and `Mask.lower`, the lower triangular indicator
  including the diagonal.
* `TauCeti.TypeCotype.maskConst E M ν s` is the supremum, over all sizes and all multipliers of the
  class `M`, of the ratios `doubleNorm ν s (a • x) / doubleNorm ν s x`. For the full class it is
  the constant `αₛ`, for the lower class the triangular truncation constant `Δₛ`.

For a sign-symmetric unimodular probability law the mask constant is the optimal multiplier in
the finite test (`TauCeti.TypeCotype.maskConst_le_iff`). For a unit probability law, such as real
signs or complex phases, the full mask constant dominates the triangular one and both comparison
constants `TauCeti.TypeCotype.alphaPlus` and `TauCeti.TypeCotype.alphaMinus`, and for `1 ≤ s` it is
at most their product:

* `TauCeti.TypeCotype.maskConst_le_maskConst_full`: `Δₛ ≤ αₛ`;
* `TauCeti.TypeCotype.alphaPlus_le_maskConst_full`: `αₛ⁺ ≤ αₛ`;
* `TauCeti.TypeCotype.alphaMinus_le_maskConst_full`: `αₛ⁻ ≤ αₛ`;
* `TauCeti.TypeCotype.maskConst_full_le_alphaPlus_mul_alphaMinus`: `αₛ ≤ αₛ⁺ αₛ⁻`.

The two lower bounds average over independent entry multipliers: by
`MeasureTheory.Measure.lawNorm_eq_eLpNorm_doubleNorm_smul`, the random norm with independent entry
coefficients is the Lˢ average of the double norms of the arrays `θ • x`, and each of these is
comparable to the double norm of `x` because `θ` and its entrywise inverse are full masks. The
upper bound passes through independent entries and uses the contraction principle there. All
four estimates hold at every moment, including infinity, except that the upper bound needs
`1 ≤ s`. Zero padding reduces rectangular arrays to square ones.

Changing positive finite moments costs the square of the product of the single-sum moment
multipliers, for both mask classes. Real signs use Kahane's multipliers; uniform complex
phases use the complex Kahane estimate through moment one. Finiteness of either mask
constant is therefore independent of the positive finite moment. Moments below one are
included, and no completeness assumption is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, Definitions 7.5.1–7.5.2 and Propositions 7.5.3–7.5.4, pp. 130–132, and
  Definition 7.5.7, p. 136.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

/-- The two classes of entrywise multipliers on square arrays: `Mask.full` consists of all scalar
arrays with entries in the closed unit ball, and `Mask.lower` of the lower triangular indicator
including the diagonal. -/
inductive Mask where
  /-- All scalar arrays with entries of norm at most one. -/
  | full
  /-- The lower triangular indicator, including the diagonal. -/
  | lower
  deriving DecidableEq

namespace Mask

variable {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}

/-- The scalar arrays belonging to a class of multipliers: for `Mask.full` the arrays with entries
of norm at most one, and for `Mask.lower` the indicator of the entries `(i, j)` with `j ≤ i`. -/
def Allowed : Mask → (Fin n × Fin n → 𝕜) → Prop
  | .full, a => ∀ ij, ‖a ij‖ ≤ 1
  | .lower, a => ∀ ij, a ij = if ij.2 ≤ ij.1 then 1 else 0

/-- A full multiplier is a scalar array with entries in the closed unit ball. -/
@[simp]
theorem allowed_full_iff {a : Fin n × Fin n → 𝕜} : full.Allowed a ↔ ∀ ij, ‖a ij‖ ≤ 1 := .rfl

/-- The lower multiplier is the indicator of the lower triangle, including the diagonal. -/
@[simp]
theorem allowed_lower_iff {a : Fin n × Fin n → 𝕜} :
    lower.Allowed a ↔ ∀ ij, a ij = if ij.2 ≤ ij.1 then 1 else 0 := .rfl

/-- Every multiplier of a class has entries in the closed unit ball, so it is a full
multiplier. -/
theorem Allowed.full {M : Mask} {a : Fin n × Fin n → 𝕜} (ha : M.Allowed a) : full.Allowed a := by
  cases M with
  | full => exact ha
  | lower =>
    intro ij
    rw [ha ij]
    split_ifs <;> simp

end Mask

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  (E : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The mask constant of a class `M` of multipliers: the supremum, over square arrays of every
size and every multiplier `a` of the class, of the ratio of the double random norm of the
entrywise product `a • x` to that of `x`. For `Mask.full` this is the contraction constant `αₛ`,
and for `Mask.lower` the triangular truncation constant `Δₛ`. For a sign-symmetric unimodular
probability law it is the optimal multiplier in the corresponding finite test
(`TauCeti.TypeCotype.maskConst_le_iff`). -/
def maskConst (M : Mask) (ν : Measure 𝕜) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (x : Fin k × Fin k → E) (a : Fin k × Fin k → 𝕜) (_ : M.Allowed a),
    doubleNorm ν s (a • x) / doubleNorm ν s x

variable {E} {M : Mask} {ν : Measure 𝕜} {s : ℝ≥0∞} {k : ℕ}

/-- The ratio formula for the mask constant. -/
theorem maskConst_def : maskConst E M ν s =
    ⨆ (k : ℕ) (x : Fin k × Fin k → E) (a : Fin k × Fin k → 𝕜) (_ : M.Allowed a),
      doubleNorm ν s (a • x) / doubleNorm ν s x := (rfl)

/-- Every array and every multiplier of the class bound the mask constant from below. -/
theorem div_le_maskConst (x : Fin k × Fin k → E) {a : Fin k × Fin k → 𝕜} (ha : M.Allowed a) :
    doubleNorm ν s (a • x) / doubleNorm ν s x ≤ maskConst E M ν s := by
  rw [maskConst_def]
  exact le_iSup_of_le k <| le_iSup_of_le x <| le_iSup_of_le a <| le_iSup_of_le ha le_rfl

/-- A constant passing every finite test bounds the mask constant. -/
theorem maskConst_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (x : Fin k × Fin k → E) (a : Fin k × Fin k → 𝕜), M.Allowed a →
      doubleNorm ν s (a • x) ≤ C * doubleNorm ν s x) :
    maskConst E M ν s ≤ C := by
  rw [maskConst_def]
  exact iSup_le fun k ↦ iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun ha ↦
    ENNReal.div_le_of_le_mul (h k x a ha)

/-- Every class of multipliers has mask constant at most that of the full class. In particular the
triangular truncation constant `Δₛ` is at most the contraction constant `αₛ`. -/
theorem maskConst_le_maskConst_full : maskConst E M ν s ≤ maskConst E .full ν s := by
  rw [maskConst_def]
  exact iSup_le fun k ↦ iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun ha ↦
    div_le_maskConst x ha.full

end NormedField

section UnitLaw

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {M : Mask} {s C : ℝ≥0∞} {k l : ℕ}

/-- For a sign-symmetric unimodular probability law, the mask constant is an admissible
multiplier: the double random norm of `a • x` is at most the mask constant times that of `x`,
for every multiplier `a` of the class. This holds at every moment, including infinity. -/
theorem doubleNorm_smul_le_maskConst_mul [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (x : Fin k × Fin k → E) {a : Fin k × Fin k → 𝕜} (ha : M.Allowed a) :
    doubleNorm ν s (a • x) ≤ maskConst E M ν s * doubleNorm ν s x := by
  rcases eq_or_ne (doubleNorm ν s x) 0 with h0 | h0
  · -- A vanishing double norm forces the array, or the exponent, to vanish.
    rcases eq_or_ne s 0 with rfl | hs
    · rw [doubleNorm_exponent_zero]
      exact zero_le
    · rw [(doubleNorm_eq_zero_iff_of_ae_norm_eq_one hν hs).1 h0, smul_zero, doubleNorm_zero]
      exact zero_le
  exact (ENNReal.div_le_iff_le_mul (.inl h0)
    (.inl (doubleNorm_ne_top_of_ae_norm_le_one (hν.mono fun _ hz ↦ hz.le) x))).1
    (div_le_maskConst x ha)

/-- For a sign-symmetric unimodular probability law, multiplying an array entrywise by arbitrary
scalars costs at most the full mask constant times the supremum norm of the scalar array,
including for rectangular arrays.
This holds at every moment, including infinity. -/
theorem doubleNorm_smul_le_maskConst_full_mul_enorm [ν.IsNegInvariant]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (x : Fin k × Fin l → E) (a : Fin k × Fin l → 𝕜) :
    doubleNorm ν s (a • x) ≤ maskConst E .full ν s * ‖a‖ₑ * doubleNorm ν s x := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  let c : 𝕜 := ‖a‖
  have hc : ‖c‖ = ‖a‖ := by simp [c]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc.trans_ne (norm_ne_zero_iff.2 ha))
  let e₁ := Fin.castLEEmb (le_max_left k l)
  let e₂ := Fin.castLEEmb (le_max_right k l)
  let b := Function.extend (Prod.map e₁ e₂) (c⁻¹ • a) 0
  let y := Function.extend (Prod.map e₁ e₂) (c • x) 0
  have hb : Mask.full.Allowed b := by
    intro ij
    dsimp [b, Function.extend]
    split
    · rw [norm_mul, norm_inv, hc]
      exact (inv_mul_le_one₀ (norm_pos_iff.2 ha)).2 (norm_le_pi_norm a _)
    · simp
  have hscale : doubleNorm ν s (c • x) = ‖a‖ₑ * doubleNorm ν s x := by
    simp only [doubleNorm_def, Pi.smul_apply]
    simp_rw [smul_comm _ c, ← Finset.smul_sum]
    rw [← Pi.smul_def, eLpNorm_const_smul]
    simp [← ofReal_norm, hc]
  have h := doubleNorm_smul_le_maskConst_mul (s := s) hν y hb
  have heq : b • y = Function.extend (Prod.map e₁ e₂) (a • x) 0 := by
    ext ij
    dsimp [b, y, Function.extend]
    split <;> simp [smul_smul, mul_comm, hc0]
  simpa only [heq, y, doubleNorm_extend_zero, hscale, mul_assoc] using h

/-- For a sign-symmetric unimodular probability law, a constant bounds the mask constant exactly
when it passes every finite test with multipliers of the class. -/
theorem maskConst_le_iff [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) : maskConst E M ν s ≤ C ↔
    ∀ (k : ℕ) (x : Fin k × Fin k → E) (a : Fin k × Fin k → 𝕜), M.Allowed a →
      doubleNorm ν s (a • x) ≤ C * doubleNorm ν s x :=
  ⟨fun h _ x _ ha ↦ (doubleNorm_smul_le_maskConst_mul hν x ha).trans (mul_le_mul_left h _),
    maskConst_le_of_forall⟩

omit [IsProbabilityMeasure ν] in
/-- For a unit law, the entry coefficients are almost surely full multipliers, and so are their
entrywise inverses. -/
private theorem ae_allowed_full_smul (hν : IsUnitLaw ν) :
    ∀ᵐ θ ∂Measure.pi (fun _ : Fin k × Fin k ↦ ν),
      Mask.full.Allowed θ ∧ Mask.full.Allowed θ⁻¹ ∧ ∀ x : Fin k × Fin k → E, θ⁻¹ • θ • x = x := by
  filter_upwards [Measure.ae_pi_of_ae fun _ : Fin k × Fin k ↦ hν.ae_norm_eq_one] with θ hθ
  refine ⟨fun ij ↦ (hθ ij).le, fun ij ↦ by simp [hθ ij], fun x ↦ funext fun ij ↦ ?_⟩
  have h0 : θ ij ≠ 0 := norm_ne_zero_iff.1 ((hθ ij).trans_ne one_ne_zero)
  simp [smul_smul, h0]

/-- On square arrays, for a unit probability law, the random norm with independent entry
coefficients is at most the full mask constant times the double random norm. -/
private theorem lawNorm_le_maskConst_full_mul (hν : IsUnitLaw ν) (x : Fin k × Fin k → E) :
    lawNorm ν s x ≤ maskConst E .full ν s * doubleNorm ν s x := by
  have := hν.symmetricLaw.isNegInvariant
  rw [lawNorm_eq_eLpNorm_doubleNorm_smul hν.symmetricLaw hν.ae_norm_eq_one]
  have h := eLpNorm_le_of_ae_eNorm_bound (p := s) (C := maskConst E .full ν s * doubleNorm ν s x)
    (measurable_doubleNorm_smul x).aestronglyMeasurable <| by
    filter_upwards [ae_allowed_full_smul (E := E) hν] with θ hθ
    exact doubleNorm_smul_le_maskConst_mul hν.ae_norm_eq_one x hθ.1
  simpa using h

/-- On square arrays, for a unit probability law, the double random norm is at most the full mask
constant times the random norm with independent entry coefficients. -/
private theorem doubleNorm_le_maskConst_full_mul (hν : IsUnitLaw ν) (x : Fin k × Fin k → E) :
    doubleNorm ν s x ≤ maskConst E .full ν s * lawNorm ν s x := by
  have := hν.symmetricLaw.isNegInvariant
  rcases eq_or_ne s 0 with rfl | hs
  · rw [doubleNorm_exponent_zero]
    exact zero_le
  -- The double norm of `x` is the `Lˢ` norm of a constant function of the entry coefficients.
  have hconst : doubleNorm ν s x =
      eLpNorm (fun _ : Fin k × Fin k → 𝕜 ↦ doubleNorm ν s x) s (Measure.pi fun _ ↦ ν) := by
    simp [eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero _)]
  rw [lawNorm_eq_eLpNorm_doubleNorm_smul hν.symmetricLaw hν.ae_norm_eq_one,
    ← eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hs), hconst]
  refine eLpNorm_mono_eNorm_ae aestronglyMeasurable_const ?_
  filter_upwards [ae_allowed_full_smul (E := E) hν] with θ hθ
  simpa [hθ.2.2] using doubleNorm_smul_le_maskConst_mul hν.ae_norm_eq_one (θ • x) hθ.2.1

/-- Padding a rectangular array with zero rows and columns to a square array preserves both
random norms for a probability coefficient law. -/
private theorem exists_square (x : Fin k × Fin l → E) :
    ∃ (n : ℕ) (y : Fin n × Fin n → E), lawNorm ν s y = lawNorm ν s x ∧
      doubleNorm ν s y = doubleNorm ν s x :=
  ⟨max k l, Function.extend (Prod.map (Fin.castLEEmb (le_max_left k l))
      (Fin.castLEEmb (le_max_right k l))) x 0,
    by rw [← Function.Embedding.coe_prodMap]; exact lawNorm_extend_zero _ x,
    doubleNorm_extend_zero _ _ x⟩

/-- For a unit probability law, the comparison constant `αₛ⁺` is at most the full mask constant
`αₛ`, at every moment, including infinity. -/
theorem alphaPlus_le_maskConst_full (hν : IsUnitLaw ν) :
    alphaPlus E ν s ≤ maskConst E .full ν s :=
  alphaPlus_le_of_forall fun _ _ x ↦ by
    obtain ⟨n, y, hl, hd⟩ := exists_square (ν := ν) (s := s) x
    rw [← hl, ← hd]
    exact lawNorm_le_maskConst_full_mul hν y

/-- For a unit probability law, the comparison constant `αₛ⁻` is at most the full mask constant
`αₛ`, at every moment, including infinity. -/
theorem alphaMinus_le_maskConst_full (hν : IsUnitLaw ν) :
    alphaMinus E ν s ≤ maskConst E .full ν s :=
  alphaMinus_le_of_forall fun _ _ x ↦ by
    obtain ⟨n, y, hl, hd⟩ := exists_square (ν := ν) (s := s) x
    rw [← hl, ← hd]
    exact doubleNorm_le_maskConst_full_mul hν y

/-- For a unit probability law and `1 ≤ s ≤ ∞`, the full mask constant `αₛ` is at most the
product of the comparison constants `αₛ⁺` and `αₛ⁻`: pass to independent entry coefficients,
contract there, and return to products of row and column coefficients. -/
theorem maskConst_full_le_alphaPlus_mul_alphaMinus (hν : IsUnitLaw ν) (hs : 1 ≤ s) :
    maskConst E .full ν s ≤ alphaPlus E ν s * alphaMinus E ν s := by
  have := hν.symmetricLaw.isNegInvariant
  refine maskConst_le_of_forall fun k x a ha ↦ ?_
  calc doubleNorm ν s (a • x) ≤ alphaMinus E ν s * lawNorm ν s (a • x) :=
        doubleNorm_le_alphaMinus_mul hν.ae_norm_eq_one _
    _ ≤ alphaMinus E ν s * lawNorm ν s x := by
        gcongr
        simpa using lawNorm_smul_le_of_forall_norm_le hν.symmetricLaw hs (M := 1) ha x
    _ ≤ alphaMinus E ν s * (alphaPlus E ν s * doubleNorm ν s x) := by
        gcongr
        exact lawNorm_le_alphaPlus_mul hν.ae_norm_eq_one x
    _ = alphaPlus E ν s * alphaMinus E ν s * doubleNorm ν s x := by ring

end UnitLaw

section Transport

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
  {M : Mask} {p q A B : ℝ≥0∞}

/-- Comparisons of double random norms in both directions transport either mask constant
with the product of the two comparison multipliers. Infinite constants are allowed. -/
theorem maskConst_le_mul_of_doubleNorm_le (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (hpq : ∀ (n : ℕ) (x : Fin n × Fin n → E), doubleNorm ν q x ≤ A * doubleNorm ν p x)
    (hqp : ∀ (n : ℕ) (x : Fin n × Fin n → E), doubleNorm ν p x ≤ B * doubleNorm ν q x) :
    maskConst E M ν q ≤ A * B * maskConst E M ν p := by
  refine maskConst_le_of_forall fun n x a ha ↦ ?_
  calc
    doubleNorm ν q (a • x) ≤ A * doubleNorm ν p (a • x) := hpq n _
    _ ≤ A * (maskConst E M ν p * doubleNorm ν p x) :=
      mul_le_mul' le_rfl (doubleNorm_smul_le_maskConst_mul hν x ha)
    _ ≤ A * (maskConst E M ν p * (B * doubleNorm ν q x)) := by
      gcongr
      exact hqp n x
    _ = _ := by ring

/-- Single-sum moment multipliers at least one transport the full or triangular mask
constant with the square of their product. The moments need not be ordered. -/
theorem maskConst_le_sq_mul_of_momentBounds (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    {K L : ℝ≥0} (hpq : MomentBound ν E q p K) (hqp : MomentBound ν E p q L)
    (hK : 1 ≤ K) (hL : 1 ≤ L) :
    maskConst E M ν q ≤ ((K : ℝ≥0∞) * L) ^ 2 * maskConst E M ν p := by
  simpa only [mul_pow] using maskConst_le_mul_of_doubleNorm_le hν
    (fun _ x ↦ hpq.doubleNorm_le_of_one_le hK x)
    (fun _ x ↦ hqp.doubleNorm_le_of_one_le hL x)

end Transport

section Rademacher

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Mask} {p q : ℝ}

/-- Changing a positive finite moment of either real-sign mask constant costs at most
`(kahaneConst p q * kahaneConst q p)²`. This also covers moments below one. -/
theorem maskConst_rademacherMeasure_le_kahaneConst_sq_mul (hp : 0 < p) (hq : 0 < q) :
    maskConst E M Probability.rademacherMeasure (.ofReal q) ≤
      ((kahaneConst p q : ℝ≥0∞) * kahaneConst q p) ^ 2 *
        maskConst E M Probability.rademacherMeasure (.ofReal p) := by
  simpa only [mul_pow] using
    maskConst_le_mul_of_doubleNorm_le isUnitLaw_rademacherMeasure.ae_norm_eq_one
      (fun _ x ↦ doubleNorm_rademacherMeasure_le_kahaneConst_sq_mul hp hq x)
      (fun _ x ↦ doubleNorm_rademacherMeasure_le_kahaneConst_sq_mul hq hp x)

/-- Finiteness of the full or triangular real-sign mask constant is independent of the
positive finite random moment. -/
theorem maskConst_rademacherMeasure_lt_top_iff (hp : 0 < p) (hq : 0 < q) :
    maskConst E M Probability.rademacherMeasure (.ofReal p) < ∞ ↔
      maskConst E M Probability.rademacherMeasure (.ofReal q) < ∞ := by
  constructor <;> intro h
  · exact (maskConst_rademacherMeasure_le_kahaneConst_sq_mul hp hq).trans_lt
      (ENNReal.mul_lt_top (by finiteness) h)
  · exact (maskConst_rademacherMeasure_le_kahaneConst_sq_mul hq hp).trans_lt
      (ENNReal.mul_lt_top (by finiteness) h)

end Rademacher

section Phase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Mask} {p q : ℝ}

/-- Changing positive finite moments of either phase mask constant costs the squared
product of the two complex Kahane multipliers, here taken through moment one. -/
theorem maskConst_phaseLaw_le_kahaneConst_sq_mul (hp : 0 < p) (hq : 0 < q) :
    maskConst E M (phaseLaw : Measure ℂ) (.ofReal q) ≤
      (((4 * kahaneConst 1 q * kahaneConst p 1 : ℝ≥0) : ℝ≥0∞) *
        (4 * kahaneConst 1 p * kahaneConst q 1 : ℝ≥0)) ^ 2 *
          maskConst E M (phaseLaw : Measure ℂ) (.ofReal p) := by
  have hK (a b : ℝ) (ha : 0 ≤ a) :
      (1 : ℝ≥0) ≤ 4 * kahaneConst 1 b * kahaneConst a 1 := by
    calc
      1 ≤ 4 * 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl (one_le_kahaneConst zero_le_one))
        (one_le_kahaneConst ha)
  have := isUnitLaw_phaseLaw.symmetricLaw.isNegInvariant
  exact maskConst_le_sq_mul_of_momentBounds isUnitLaw_phaseLaw.ae_norm_eq_one
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw (.inl isUnitLaw_phaseLaw) hp le_rfl)
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw (.inl isUnitLaw_phaseLaw) hq le_rfl)
    (hK p q hp.le) (hK q p hq.le)

/-- Finiteness of the full or triangular phase mask constant is independent of the
positive finite random moment. -/
theorem maskConst_phaseLaw_lt_top_iff (hp : 0 < p) (hq : 0 < q) :
    maskConst E M (phaseLaw : Measure ℂ) (.ofReal p) < ∞ ↔
      maskConst E M (phaseLaw : Measure ℂ) (.ofReal q) < ∞ := by
  constructor <;> intro h
  · exact (maskConst_phaseLaw_le_kahaneConst_sq_mul hp hq).trans_lt
      (ENNReal.mul_lt_top (by finiteness) h)
  · exact (maskConst_phaseLaw_le_kahaneConst_sq_mul hq hp).trans_lt
      (ENNReal.mul_lt_top (by finiteness) h)

end Phase

end TauCeti.TypeCotype
