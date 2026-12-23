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

/-!
# Sign changes and deletions in the finite product-law norm

Let the coefficient law `ν` be invariant under negation, such as uniform signs, uniform phases
or a standard Gaussian law. Over any second-countable normed field, changing the signs of some
vectors of a finite tuple does not change its random norm `MeasureTheory.Measure.lawNorm ν p`
(`MeasureTheory.Measure.lawNorm_units_smul`). Over `ℝ` or `ℂ`, averaging a tuple with a sign
change shows that replacing some of its vectors by zero cannot increase the random norm when
`1 ≤ p ≤ ∞` (`MeasureTheory.Measure.lawNorm_indicator_le`). Neither result assumes a scalar
moment, and the law need only be σ-finite. They let finite tests of operator families split a
tuple into blocks.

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

/-- Changing the signs of some coordinates preserves the product of a σ-finite law on an
additive group that is invariant under negation. -/
theorem measurePreserving_pi_units_smul {G ι : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableNeg G] [Fintype ι] {μ : Measure G} [μ.IsNegInvariant] [SigmaFinite μ]
    (ε : ι → ℤˣ) :
    MeasurePreserving (fun (z : ι → G) i ↦ ε i • z i) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ) :=
  measurePreserving_pi _ _ fun i ↦ by
    rcases Int.units_eq_one_or (ε i) with h | h
    · convert MeasurePreserving.id μ using 1
      ext c
      simp [h]
    · convert Measure.measurePreserving_neg μ using 1
      ext c
      simp [h]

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
  have hcomp := eLpNorm_comp_measurePreserving (p := p)
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable
    (measurePreserving_pi_units_smul (μ := ν) ε)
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
  rw [← heq, lawNorm_single, lawNorm_units_smul, hx1, add_zero] at h
  have h2 := (mul_eq_zero.1 (nonpos_iff_eq_zero.1 h)).resolve_left h01
  exact (smul_eq_zero.1 (eNorm_eq_zero.1 h2)).resolve_left two_ne_zero

end NormedField

section RCLike

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} [ν.IsNegInvariant] {p : ℝ≥0∞}

/-- Replacing some vectors of a tuple by zero does not increase its random norm, for a
σ-finite coefficient law invariant under negation and `1 ≤ p ≤ ∞`. -/
theorem lawNorm_indicator_le [SigmaFinite ν] (hp : 1 ≤ p) (s : Set ι) (x : ι → E) :
    lawNorm ν p (s.indicator x) ≤ lawNorm ν p x := by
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
    _ ≤ ‖(2⁻¹ : 𝕜)‖ₑ * (lawNorm ν p x + lawNorm ν p fun i ↦ ε i • x i) := by
      gcongr
      exact lawNorm_add_le hp _ _
    _ = lawNorm ν p x := by
      rw [lawNorm_units_smul, ← two_mul, ← mul_assoc, eNorm_inv two_ne_zero]
      have h2 : ‖(2 : 𝕜)‖ₑ = 2 := by simp [← ofReal_norm]
      rw [h2, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end RCLike

end MeasureTheory.Measure
