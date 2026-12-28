/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Probability.RandomSums.Norm
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Probability.RandomSums.Norm.Index

/-!
# Sign changes and deletions in the finite product-law norm

Let the coefficient law `ν` be invariant under negation, such as uniform signs, uniform phases
or a standard Gaussian law. Over any second-countable normed field, changing the signs of some
vectors of a finite tuple does not change its random norm `MeasureTheory.Measure.lawNorm ν p`
(`MeasureTheory.Measure.lawNorm_units_smul`). Over `ℝ` or `ℂ`, averaging a tuple with a sign
change shows that replacing some of its vectors by zero cannot increase the random norm when
`1 ≤ p ≤ ∞` (`MeasureTheory.Measure.lawNorm_indicator_le`). For `0 < p < 1` it can increase, at
most by the factor `ENNReal.LpAddConst p = 2 ^ (1 / p - 1)`
(`MeasureTheory.Measure.lawNorm_indicator_le_LpAddConst_mul`). None of these results assumes a
scalar moment, and the law need only be σ-finite. They let finite tests of operator families split
a tuple into blocks. For a probability law and `1 ≤ p ≤ ∞`, it follows that a subtuple along an
injection (`MeasureTheory.Measure.lawNorm_comp_embedding_le`), and each block of a doubly indexed
tuple (`MeasureTheory.Measure.lawNorm_le_lawNorm_uncurry`), has at most the random norm of the
whole tuple; at every exponent the bound for subtuples holds with the factor `ENNReal.LpAddConst p`
(`MeasureTheory.Measure.lawNorm_comp_embedding_le_LpAddConst_mul`).

For a sign-symmetric probability law with nonzero scalar moment over a normed field in which
`2 ≠ 0`, only the zero tuple has zero random norm
(`MeasureTheory.Measure.lawNorm_eq_zero_iff`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–8.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section NormedField

variable {𝕜 E ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [SecondCountableTopology 𝕜] [Fintype ι] {ν : Measure 𝕜} [ν.IsNegInvariant] {p : ℝ≥0∞}

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Changing the signs of some vectors of a tuple does not change its random norm, for a
σ-finite coefficient law invariant under negation, at every exponent. -/
@[simp]
theorem lawNorm_units_smul [SigmaFinite ν] (ε : ι → ℤˣ) (x : ι → E) :
    lawNorm ν p (fun i ↦ ε i • x i) = lawNorm ν p x := by
  have hmp : MeasurePreserving (fun (z : ι → 𝕜) i ↦ ε i • z i) (Measure.pi fun _ ↦ ν)
      (Measure.pi fun _ ↦ ν) :=
    measurePreserving_pi _ _ fun i ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h
      · convert MeasurePreserving.id ν using 1
        ext c
        simp [h]
      · convert Measure.measurePreserving_neg ν using 1
        ext c
        simp [h]
  have hcomp := eLpNorm_comp_measurePreserving (p := p)
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable hmp
  rw [lawNorm_def, lawNorm_def, ← hcomp]
  congr 1
  ext z
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For a sign-symmetric probability coefficient law with nonzero scalar moment of order `p`,
over a normed field in which `2 ≠ 0`, the random norm of a tuple vanishes only for the zero
tuple. -/
@[simp]
theorem lawNorm_eq_zero_iff [NeZero (2 : 𝕜)] [IsProbabilityMeasure ν]
    (h0 : eLpNorm id p ν ≠ 0) {x : ι → E} :
    lawNorm ν p x = 0 ↔ x = 0 := by
  classical
  refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ hx ▸ lawNorm_zero⟩
  have hp : p ≠ 0 := by
    rintro rfl
    exact h0 (eLpNorm_exponent_zero aestronglyMeasurable_id)
  -- Vanishing does not depend on the positive exponent, so pass to `p = 1`.
  have hx1 : lawNorm ν 1 x = 0 := by
    rw [lawNorm_def] at hx ⊢
    exact eLpNorm_eq_zero_of_ae_zero ((eLpNorm_eq_zero_iff hp).1 hx)
  have h01 : eLpNorm id 1 ν ≠ 0 := fun h ↦
    h0 (eLpNorm_eq_zero_of_ae_zero ((eLpNorm_eq_zero_iff one_ne_zero).1 h))
  -- Adding `x` to `x` with the signs off `i` reversed leaves `2 • x i` at `i`.
  let ε : ι → ℤˣ := fun j ↦ if j = i then 1 else -1
  have heq : Pi.single i ((2 : 𝕜) • x i) = x + fun j ↦ ε j • x j := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [ε, two_smul]
    · simp [ε, hj]
  have h := lawNorm_add_le (ν := ν) le_rfl x fun j ↦ ε j • x j
  rw [← heq, aestronglyMeasurable_id.lawNorm_single, lawNorm_units_smul, hx1, add_zero] at h
  have h2 := (mul_eq_zero.1 (nonpos_iff_eq_zero.1 h)).resolve_left h01
  exact (smul_eq_zero.1 (eNorm_eq_zero.1 h2)).resolve_left two_ne_zero

end NormedField

section RCLike

variable {𝕜 E ι : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] {ν : Measure 𝕜} [ν.IsNegInvariant]
  {p : ℝ≥0∞}

/-- **Deleting terms at any exponent.** Replacing some vectors of a tuple by zero increases its
random norm at most by the factor `ENNReal.LpAddConst p`, for a σ-finite coefficient law invariant
under negation. The factor is `2 ^ (1 / p - 1)` for `0 < p < 1`; it is attained by independent
real signs, where deleting one term of `r₁ + r₂` leaves `‖r₁‖ₚ = 2 ^ (1 / p - 1) ‖r₁ + r₂‖ₚ`. For
`1 ≤ p` it is one (`MeasureTheory.Measure.lawNorm_indicator_le`). -/
theorem lawNorm_indicator_le_LpAddConst_mul [SigmaFinite ν] (p : ℝ≥0∞) (s : Set ι) (x : ι → E) :
    lawNorm ν p (s.indicator x) ≤ ENNReal.LpAddConst p * lawNorm ν p x := by
  classical
  -- The tuple restricted to `s` is the average of `x` and `x` with the signs off `s` reversed.
  let ε : ι → ℤˣ := fun i ↦ if i ∈ s then 1 else -1
  have heq : s.indicator x = (2⁻¹ : 𝕜) • (x + fun i ↦ ε i • x i) := by
    ext i
    by_cases hi : i ∈ s
    · simp [ε, hi, ← two_smul 𝕜 (x i), smul_smul]
    · simp [ε, hi]
  rw [heq, lawNorm_smul]
  calc
    _ ≤ ‖(2⁻¹ : 𝕜)‖ₑ *
        (ENNReal.LpAddConst p * (lawNorm ν p x + lawNorm ν p fun i ↦ ε i • x i)) := by
      gcongr
      exact lawNorm_add_le' p _ _
    _ = ENNReal.LpAddConst p * lawNorm ν p x := by
      have h2 : ‖(2 : 𝕜)‖ₑ = 2 := by simp [← ofReal_norm]
      rw [lawNorm_units_smul, ← two_mul, mul_left_comm, ← mul_assoc ‖(2⁻¹ : 𝕜)‖ₑ,
        eNorm_inv two_ne_zero, h2, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_mul]

/-- Replacing some vectors of a tuple by zero does not increase its random norm, for a
σ-finite coefficient law invariant under negation and `1 ≤ p ≤ ∞`. -/
theorem lawNorm_indicator_le [SigmaFinite ν] (hp : 1 ≤ p) (s : Set ι) (x : ι → E) :
    lawNorm ν p (s.indicator x) ≤ lawNorm ν p x := by
  simpa [ENNReal.LpAddConst_of_one_le hp] using
    lawNorm_indicator_le_LpAddConst_mul (ν := ν) p s x

/-- A subtuple along an injection has at most `ENNReal.LpAddConst p` times the random norm of the
whole tuple, at every exponent `p`, for a probability coefficient law over `ℝ` or `ℂ` invariant
under negation. For `1 ≤ p` the factor is one
(`MeasureTheory.Measure.lawNorm_comp_embedding_le`). -/
theorem lawNorm_comp_embedding_le_LpAddConst_mul [IsProbabilityMeasure ν] (p : ℝ≥0∞)
    {κ : Type*} [Fintype κ] (e : κ ↪ ι) (x : ι → E) :
    lawNorm ν p (x ∘ e) ≤ ENNReal.LpAddConst p * lawNorm ν p x := by
  classical
  have h : Function.extend e (x ∘ e) 0 = (Set.range e).indicator x := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [e.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ (Set.mem_range.not.1 hj), Set.indicator_of_notMem hj]
  rw [← lawNorm_extend_zero e, h]
  exact lawNorm_indicator_le_LpAddConst_mul p _ x

/-- A subtuple along an injection has at most the random norm of the whole tuple, for a
probability coefficient law over `ℝ` or `ℂ` invariant under negation and `1 ≤ p ≤ ∞`. No finite
moment is needed. -/
theorem lawNorm_comp_embedding_le [IsProbabilityMeasure ν] (hp : 1 ≤ p) {κ : Type*} [Fintype κ]
    (e : κ ↪ ι) (x : ι → E) : lawNorm ν p (x ∘ e) ≤ lawNorm ν p x := by
  simpa [ENNReal.LpAddConst_of_one_le hp] using
    lawNorm_comp_embedding_le_LpAddConst_mul (ν := ν) p e x

/-- Each block of a doubly indexed tuple has at most the random norm of the concatenation, for a
probability coefficient law over `ℝ` or `ℂ` invariant under negation and `1 ≤ p ≤ ∞`. No finite
moment is needed. -/
theorem lawNorm_le_lawNorm_uncurry [IsProbabilityMeasure ν] (hp : 1 ≤ p) {κ : Type*} [Fintype κ]
    (x : κ → ι → E) (k : κ) : lawNorm ν p (x k) ≤ lawNorm ν p (Function.uncurry x) := by
  simpa only [Function.comp_def, Function.Embedding.sectR_apply, Function.uncurry_apply_pair]
    using lawNorm_comp_embedding_le hp (Function.Embedding.sectR k ι) (Function.uncurry x)

end RCLike

end MeasureTheory.Measure
