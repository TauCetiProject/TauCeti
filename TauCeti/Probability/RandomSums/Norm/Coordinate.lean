/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Probability.RandomSums.Norm.Sign.Basic
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Module.RademacherSum.Signs
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Random sums in finite supremum spaces

Two averaging arguments bound the random norm `MeasureTheory.Measure.lawNorm ν s` of a finite
tuple in a finite supremum space from below.

* `MeasureTheory.Measure.lawNorm_pi_single_apply_le`: averaging over sign changes of the
  coordinates. If one coordinate of each vector is kept and the others are replaced by zero,
  the random norm of order `p` does not increase, for a σ-finite coefficient law invariant under
  negation and `1 ≤ p ≤ ∞`.
* `MeasureTheory.Measure.ofReal_norm_toLp_mul_lawNorm_pi_single_one_le`: averaging over
  permutations of the coordinates. For finite `s`, the `ℓˢ` norm of the weights `aᵢ` times the
  random norm of order `s` of the `n` basis vectors `eᵢ` is at most `n ^ (1 / s)` times that of the
  weighted basis vectors `aᵢ eᵢ`.

The second argument uses that the random norm of the tuple `aᵢ eᵢ` is the moment of a maximum of
weighted coefficient moduli (`MeasureTheory.Measure.lawNorm_pi_single_eq_lintegral`).

Together they reduce a tuple with one selected coordinate per vector to the basis vectors, whose
random sum has as its norm the maximum of independent coefficient moduli. This is how the
coordinate functionals of `ℓ∞ⁿ` are tested against Gaussian sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–8, and §8.6.b, pp. 237–240.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section Selection

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]
  {ν : Measure 𝕜} {p : ℝ≥0∞}

/-- **Selecting one coordinate of each vector.** Let `x` be a finite tuple in a finite supremum
space and let `σ` select one coordinate for each index. Replacing every other coordinate of `x j`
by zero, for every `j`, does not increase the random norm, for a σ-finite coefficient law
invariant under negation and `1 ≤ p ≤ ∞`. The selection may repeat coordinates. -/
theorem lawNorm_pi_single_apply_le {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] [SigmaFinite ν] [ν.IsNegInvariant] (hp : 1 ≤ p) (σ : κ → ι)
    (x : κ → ∀ i, E i) :
    lawNorm ν p (fun j ↦ (Pi.single (σ j) (x j (σ j)) : ∀ i, E i)) ≤ lawNorm ν p x := by
  -- Changing the sign of coordinate `i` by `ε i` and the sign of `x j` by `ε (σ j)` preserves the
  -- random norm. Averaged over all signs `ε`, only the selected coordinates survive.
  let N : ℕ := Fintype.card (ι → ℤˣ)
  have hN : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let y (ε : ι → ℤˣ) (j : κ) : ∀ i, E i := fun i ↦ ε i • ε (σ j) • x j i
  have hy (ε : ι → ℤˣ) : lawNorm ν p (y ε) = lawNorm ν p x := by
    rw [← lawNorm_units_smul (fun j ↦ ε (σ j)) x, lawNorm_def, lawNorm_def]
    refine eLpNorm_congr_eNorm_ae (by fun_prop : Continuous _).aestronglyMeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have h : ∑ j, z j • y ε j = fun i ↦ ε i • (∑ j, z j • ε (σ j) • x j) i := by
      ext i
      simp [y, Finset.smul_sum, smul_comm (ε i)]
    simp [← ofReal_norm, h, Pi.norm_def]
  have hsum : (fun j ↦ (Pi.single (σ j) (x j (σ j)) : ∀ i, E i)) = (N : 𝕜)⁻¹ • ∑ ε, y ε := by
    ext j i
    rw [Pi.smul_apply, Pi.smul_apply, eq_inv_smul_iff₀ hN]
    simp only [Finset.sum_apply, y, TauCeti.sum_units_smul_units_smul]
    split_ifs with h
    · subst h
      simp only [Pi.single_eq_same, N, Nat.cast_smul_eq_nsmul]
    · simp [h]
  calc
    _ = (N : ℝ≥0∞)⁻¹ * lawNorm ν p (∑ ε, y ε) := by
      rw [hsum, lawNorm_smul, eNorm_inv hN]
      simp [← ofReal_norm]
    _ ≤ (N : ℝ≥0∞)⁻¹ * ∑ ε : ι → ℤˣ, lawNorm ν p (y ε) := by
      gcongr
      exact Finset.le_sum_of_subadditive (lawNorm ν p) lawNorm_zero.le (lawNorm_add_le hp) _ _
    _ = lawNorm ν p x := by
      simp only [hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [N]) (ENNReal.natCast_ne_top _), one_mul]

end Selection

section Weights

variable {𝕜 ι E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} {s : ℝ≥0∞}

/-- The random norm of a tuple supported on the diagonal of a finite supremum space, as the
moment of a maximum of weighted coefficient moduli, for every coefficient law and every exponent
`0 < s < ∞`. -/
theorem lawNorm_pi_single_eq_lintegral [DecidableEq ι] (hs0 : s ≠ 0) (hs : s ≠ ∞)
    (a : ι → E) :
    lawNorm ν s (fun i ↦ (Pi.single i (a i) : ι → E)) =
      (∫⁻ z : ι → 𝕜, ⨆ i, ‖z i‖ₑ ^ s.toReal * ‖a i‖ₑ ^ s.toReal ∂Measure.pi fun _ ↦ ν) ^
        (1 / s.toReal) := by
  have hpos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs
  have hsum (z : ι → 𝕜) : ∑ i, z i • (Pi.single i (a i) : ι → E) = fun i ↦ z i • a i := by
    simp_rw [← Pi.single_smul, Finset.univ_sum_single]
  rw [lawNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs
    (by fun_prop : Continuous _).aestronglyMeasurable]
  simp only [hsum, eNorm_eq_nnNorm, Pi.nnNorm_def, ENNReal.coe_finset_sup, Finset.sup_eq_iSup,
    Finset.mem_univ, iSup_pos, ENNReal.iSup_rpow_of_pos hpos, nnNorm_smul, ENNReal.coe_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hpos.le]

/-- **Weighted basis vectors of a finite supremum space.** The `ℓˢ` norm of the weights `a` times
the random norm of the basis vectors `eᵢ` is at most `n ^ (1 / s)` times the random norm of the
tuple `aᵢ eᵢ`, where `n = card ι`, for every coefficient law and every finite exponent `s`. In
terms of the coefficients, `‖a‖ₛ * ‖maxᵢ |zᵢ|‖ₛ ≤ n ^ (1 / s) * ‖maxᵢ |zᵢ| ‖aᵢ‖‖ₛ`. If all `‖aᵢ‖`
are equal and `s ≠ 0`, both sides agree. -/
theorem ofReal_norm_toLp_mul_lawNorm_pi_single_one_le [DecidableEq ι] (hs : s ≠ ∞)
    (a : ι → E) :
    ENNReal.ofReal ‖WithLp.toLp s a‖ * lawNorm ν s (fun i ↦ (Pi.single i 1 : ι → 𝕜)) ≤
      (Fintype.card ι : ℝ≥0∞) ^ (1 / s.toReal) *
        lawNorm ν s fun i ↦ (Pi.single i (a i) : ι → E) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [lawNorm_def (x := fun i ↦ (Pi.single i 1 : ι → 𝕜)),
      eLpNorm_exponent_zero (by fun_prop : Continuous _).aestronglyMeasurable, mul_zero]
    exact zero_le
  have hpos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs
  have ha : ENNReal.ofReal ‖WithLp.toLp s a‖ =
      (∑ i, ‖a i‖ₑ ^ s.toReal) ^ (1 / s.toReal) := by
    have h0 (i : ι) : 0 ≤ ‖a i‖ ^ s.toReal := by positivity
    rw [PiLp.norm_eq_sum hpos,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i]
    simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le, ofReal_norm]
  have h1 := lawNorm_pi_single_eq_lintegral (ν := ν) hs0 hs (1 : ι → 𝕜)
  simp only [Pi.one_apply, eNorm_one, ENNReal.one_rpow, mul_one] at h1
  rw [ha, h1, lawNorm_pi_single_eq_lintegral hs0 hs,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow
    (TauCeti.sum_mul_lintegral_pi_iSup_le (f := fun z : 𝕜 ↦ ‖z‖ₑ ^ s.toReal) (by fun_prop)
      fun i ↦ ‖a i‖ₑ ^ s.toReal) (by positivity)

end Weights

end MeasureTheory.Measure
