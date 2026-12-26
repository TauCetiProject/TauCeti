/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Even moments of random sums and word expansions

Let `z = (zᵢ)` be independent coefficients with a common law `ν` that is invariant under
multiplication by every scalar of modulus one (`TauCeti.SymmetricLaw 𝕜 id ν`). For scalars `aᵢ`,

  `|∑ᵢ zᵢ aᵢ|²ⁿ = ∑_w (∏ₖ conj z_{iₖ} z_{jₖ}) (∏ₖ conj a_{iₖ} a_{jₖ})`,

a sum over the words `w = ((i₁, j₁), …, (iₙ, jₙ))`. The expectation of each word
`∏ₖ conj z_{iₖ} z_{jₖ}` is nonnegative: a rotation of the coefficients multiplies the word by a
unimodular scalar, so either its expectation vanishes or the word is invariant under all rotations,
and then it equals `∏ₖ |z_{iₖ}| |z_{jₖ}|`.

Consequently, if the `2n`-th power of the norm of `∑ᵢ zᵢ xᵢ` in a normed space has an expansion in
the same words, with coefficients at most `∏ₖ ‖x_{iₖ}‖ ‖x_{jₖ}‖`, then the `2n`-th moment of
the vector sum is at most that of the scalar sum `∑ᵢ zᵢ ‖xᵢ‖`. Traces of words in operators
give such expansions for the Schatten norms at even exponents.

## Main results

* `TauCeti.SymmetricLaw.integral_prod_conj_mul_nonneg`: the expectation of a word is nonnegative.
* `TauCeti.ofReal_norm_sum_mul_pow_two_mul`: the word expansion of `|∑ᵢ zᵢ aᵢ|²ⁿ`.
* `TauCeti.SymmetricLaw.lawNorm_le_lawNorm_norm_of_forall_eq_sum`: the comparison of the vector sum
  with the scalar sum of the norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, 7.1.11–7.1.12, pp. 62–63.
-/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate ComplexOrder

variable {𝕜 ι : Type*} [RCLike 𝕜]

private theorem continuous_prod_conj_mul {κ : Type*} [Fintype κ] (i j : κ → ι) :
    Continuous fun z : ι → 𝕜 ↦ ∏ k, conj (z (i k)) * z (j k) :=
  continuous_finsetProd _ fun k _ ↦
    (RCLike.continuous_conj.comp (continuous_apply (i k))).mul (continuous_apply (j k))

namespace TauCeti

variable [Fintype ι] {ν : Measure 𝕜}

/-- **Words have nonnegative expectation.** For independent coefficients `zᵢ` with a common
symmetric law, `𝔼 ∏ₖ conj z_{iₖ} z_{jₖ} ≥ 0`. If the word is not integrable, its Bochner integral
is `0`. -/
theorem SymmetricLaw.integral_prod_conj_mul_nonneg [SigmaFinite ν] (hν : SymmetricLaw 𝕜 id ν)
    {κ : Type*} [Fintype κ] (i j : κ → ι) :
    0 ≤ ∫ z : ι → 𝕜, ∏ k, conj (z (i k)) * z (j k) ∂Measure.pi fun _ ↦ ν := by
  set W : (ι → 𝕜) → 𝕜 := fun z ↦ ∏ k, conj (z (i k)) * z (j k)
  have hW (a z : ι → 𝕜) : W (a • z) = W a * W z := by
    simp only [W, smul_eq_mul, Pi.mul_apply, map_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ mul_mul_mul_comm _ _ _ _
  by_cases h0 : ∫ z, W z ∂Measure.pi (fun _ : ι ↦ ν) = 0
  · exact h0.ge
  -- A rotation by `a` multiplies the nonzero expectation by `W a`, so `W a = 1`.
  have hinv (a : ι → 𝕜) (ha : ∀ i, ‖a i‖ = 1) : W a = 1 := by
    have hmp := hν.measurePreserving_smul_pi ha
    have hm : AEStronglyMeasurable W (Measure.pi fun _ : ι ↦ ν) :=
      (continuous_prod_conj_mul i j).aestronglyMeasurable
    have h := integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hm)
    rw [hmp.map_eq] at h
    simp only [hW, integral_const_mul] at h
    exact (mul_eq_right₀ h0).1 h.symm
  -- Rotating every coordinate to its modulus shows that the word is nonnegative.
  refine integral_nonneg fun z ↦ ?_
  choose a ha hz using fun i ↦ RCLike.exists_norm_eq_mul_self (z i)
  have hz' : W z = W fun i ↦ (‖z i‖ : 𝕜) := by
    rw [← one_mul (W z), ← hinv a ha, ← hW]
    exact congrArg W (funext fun i ↦ (hz i).symm)
  simp only [Pi.zero_apply, hz', W, RCLike.conj_ofReal]
  exact Finset.prod_nonneg fun k _ ↦ by
    rw [← RCLike.ofReal_mul]
    exact RCLike.ofReal_nonneg.2 (by positivity)

/-- A word `∏ₖ conj z_{iₖ} z_{jₖ}` of length `2m` in independent coefficients with a finite moment
of order `2m` is integrable. -/
theorem _root_.MeasureTheory.MemLp.integrable_prod_conj_mul [IsProbabilityMeasure ν]
    {κ : Type*} [Fintype κ] (hν : MemLp id (2 * Fintype.card κ : ℕ) ν) (i j : κ → ι) :
    Integrable (fun z : ι → 𝕜 ↦ ∏ k, conj (z (i k)) * z (j k)) (Measure.pi fun _ ↦ ν) := by
  have hsum : MemLp (fun z : ι → 𝕜 ↦ ∑ i, ‖z i‖) (2 * Fintype.card κ : ℕ)
      (Measure.pi fun _ : ι ↦ ν) :=
    memLp_finsetSum _ fun i _ ↦
      (hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)).norm
  refine hsum.integrable_norm_pow'.mono' (continuous_prod_conj_mul i j).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hle (i : ι) : ‖z i‖ ≤ ‖∑ i, ‖z i‖‖ :=
    (Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_univ i)).trans
      (Real.le_norm_self _)
  rw [norm_prod, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with k
  rw [norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul (hle _) (hle _) (norm_nonneg _) (norm_nonneg _)

/-- **Word expansion of an even power of a scalar sum**:
`|∑ᵢ zᵢ aᵢ|²ⁿ = ∑_w (∏ₖ conj z_{iₖ} z_{jₖ}) (∏ₖ conj a_{iₖ} a_{jₖ})`, summed over the words
`w = ((i₁, j₁), …, (iₙ, jₙ))`. -/
theorem ofReal_norm_sum_mul_pow_two_mul (n : ℕ) (z a : ι → 𝕜) :
    ((‖∑ i, z i * a i‖ ^ (2 * n) : ℝ) : 𝕜) = ∑ w : Fin n → ι × ι,
      (∏ k, conj (z (w k).1) * z (w k).2) * ∏ k, conj (a (w k).1) * a (w k).2 := by
  rw [pow_mul, RCLike.ofReal_pow, RCLike.ofReal_pow, ← RCLike.conj_mul, map_sum,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type', sum_pow_eq_sum_prod_ofFn]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [List.prod_ofFn, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [map_mul, mul_mul_mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsProbabilityMeasure ν]

/-- Integrating a word expansion of the `2n`-th power of the norm of a random sum. -/
private theorem ofReal_integral_norm_pow_eq {n : ℕ} (hν : MemLp id (2 * n : ℕ) ν) {x : ι → E}
    {t : (Fin n → ι × ι) → 𝕜}
    (hx : ∀ z : ι → 𝕜, ((‖∑ i, z i • x i‖ ^ (2 * n) : ℝ) : 𝕜) =
      ∑ w, (∏ k, conj (z (w k).1) * z (w k).2) * t w) :
    ((∫ z : ι → 𝕜, ‖∑ i, z i • x i‖ ^ (2 * n) ∂Measure.pi fun _ ↦ ν : ℝ) : 𝕜) =
      ∑ w, (∫ z : ι → 𝕜, ∏ k, conj (z (w k).1) * z (w k).2 ∂Measure.pi fun _ ↦ ν) * t w := by
  have hint (w : Fin n → ι × ι) := MemLp.integrable_prod_conj_mul (κ := Fin n)
    (by simpa using hν) (fun k ↦ (w k).1) fun k ↦ (w k).2
  rw [← integral_ofReal]
  simp_rw [hx]
  rw [integral_finsetSum _ fun w _ ↦ (hint w).mul_const _]
  simp_rw [integral_mul_const]

/-- The comparison of `2n`-th moments behind
`TauCeti.SymmetricLaw.lawNorm_le_lawNorm_norm_of_forall_eq_sum`, for a law with a finite moment of
order `2n`. -/
private theorem SymmetricLaw.integral_norm_pow_le (hν : SymmetricLaw 𝕜 id ν) {n : ℕ}
    (hνn : MemLp id (2 * n : ℕ) ν) {x : ι → E} {t : (Fin n → ι × ι) → 𝕜}
    (hx : ∀ z : ι → 𝕜, ((‖∑ i, z i • x i‖ ^ (2 * n) : ℝ) : 𝕜) =
      ∑ w, (∏ k, conj (z (w k).1) * z (w k).2) * t w)
    (ht : ∀ w, ‖t w‖ ≤ ∏ k, ‖x (w k).1‖ * ‖x (w k).2‖) :
    ∫ z : ι → 𝕜, ‖∑ i, z i • x i‖ ^ (2 * n) ∂Measure.pi (fun _ ↦ ν) ≤
      ∫ z : ι → 𝕜, ‖∑ i, z i • (‖x i‖ : 𝕜)‖ ^ (2 * n) ∂Measure.pi (fun _ ↦ ν) := by
  set I : (Fin n → ι × ι) → 𝕜 := fun w ↦
    ∫ z : ι → 𝕜, ∏ k, conj (z (w k).1) * z (w k).2 ∂Measure.pi fun _ ↦ ν
  have hI (w : Fin n → ι × ι) : (‖I w‖ : 𝕜) = I w :=
    RCLike.norm_of_nonneg' (hν.integral_prod_conj_mul_nonneg _ _)
  have h₁ : _ = ∑ w, I w * t w := ofReal_integral_norm_pow_eq hνn hx
  have h₂ : ∫ z : ι → 𝕜, ‖∑ i, z i • (‖x i‖ : 𝕜)‖ ^ (2 * n) ∂Measure.pi (fun _ ↦ ν) =
      ∑ w, ‖I w‖ * ∏ k, ‖x (w k).1‖ * ‖x (w k).2‖ := by
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [ofReal_integral_norm_pow_eq hνn fun z ↦
      ofReal_norm_sum_mul_pow_two_mul n z fun i ↦ (‖x i‖ : 𝕜)]
    push_cast
    exact Finset.sum_congr rfl fun w _ ↦ by simp only [hI, I, RCLike.conj_ofReal]
  rw [h₂]
  calc _ ≤ ‖((∫ z : ι → 𝕜, ‖∑ i, z i • x i‖ ^ (2 * n) ∂Measure.pi (fun _ ↦ ν) : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal]
        exact le_abs_self _
    _ ≤ ∑ w, ‖I w * t w‖ := by
        rw [h₁]
        exact norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun w _ ↦ by
        rw [norm_mul]
        gcongr
        exact ht w

/-- **Domination by the scalar sum of the norms.** Let `ν` be a symmetric coefficient law and let
`x` be a finite tuple in a normed space. Suppose that, for all coefficients `z`,

  `‖∑ᵢ zᵢ xᵢ‖²ⁿ = ∑_w (∏ₖ conj z_{iₖ} z_{jₖ}) t_w`

over the words `w = ((i₁, j₁), …, (iₙ, jₙ))`, with `|t_w| ≤ ∏ₖ ‖x_{iₖ}‖ ‖x_{jₖ}‖`. Then the random
norm of `x` at the moment `2n` is at most that of the scalar tuple `(‖xᵢ‖)`. Both sides may be
infinite. -/
theorem SymmetricLaw.lawNorm_le_lawNorm_norm_of_forall_eq_sum (hν : SymmetricLaw 𝕜 id ν) {n : ℕ}
    {x : ι → E} {t : (Fin n → ι × ι) → 𝕜}
    (hx : ∀ z : ι → 𝕜, ((‖∑ i, z i • x i‖ ^ (2 * n) : ℝ) : 𝕜) =
      ∑ w, (∏ k, conj (z (w k).1) * z (w k).2) * t w)
    (ht : ∀ w, ‖t w‖ ≤ ∏ k, ‖x (w k).1‖ * ‖x (w k).2‖) :
    ν.lawNorm (2 * n : ℕ) x ≤ ν.lawNorm (2 * n : ℕ) fun i ↦ (‖x i‖ : 𝕜) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, Nat.cast_zero, Measure.lawNorm_def,
      eLpNorm_exponent_zero (Continuous.aestronglyMeasurable (by fun_prop))]
    exact zero_le
  have hp0 : ((2 * n : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by simpa)
  by_cases hνn : MemLp id (2 * n : ℕ) ν
  · have hle := hν.integral_norm_pow_le hνn hx ht
    rw [Measure.lawNorm_def, Measure.lawNorm_def,
      (hνn.sum_smul_pi x).eLpNorm_eq_integral_rpow_norm hp0 (ENNReal.natCast_ne_top _),
      (hνn.sum_smul_pi _).eLpNorm_eq_integral_rpow_norm hp0 (ENNReal.natCast_ne_top _)]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    gcongr
  · -- With an infinite moment, the right-hand side is infinite unless `x = 0`.
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, not_lt_top_iff] at hνn
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have h1 : 1 ≤ ((2 * n : ℕ) : ℝ≥0∞) := by exact_mod_cast (by lia : 1 ≤ 2 * n)
      have hx' : (fun i ↦ (‖x i‖ : 𝕜)) ≠ 0 := fun h ↦ hx0 (funext fun i ↦ by
        simpa using congrFun h i)
      rw [Measure.lawNorm_eq_top hν h1 hνn hx']
      exact le_top

end TauCeti
