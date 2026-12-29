/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Lower bounds for the distance to a lattice from its Gram–Schmidt vectors

Let `c₀, …, cₙ₋₁` be vectors of a real inner product space `E`, with Gram–Schmidt vectors
`c*ᵢ = gramSchmidt ℝ c i`, let `Γ` be the `ℤ`-span of the `cᵢ`, and let `y = ∑ᵢ sᵢ cᵢ` with real
coefficients `sᵢ`. Write `‖x‖ = |x - round x|` for the distance from a real number `x` to the
nearest integer. If every `c*ᵢ` has length at least `ℓ`, then `y` is far from `Γ` as soon as one
of its coefficients is far from `ℤ` and all the later ones are integers, or nearly so. These are
the bounds behind the reduction of the large solutions of Diophantine inequalities by lattice
basis reduction: for an LLL-reduced basis one may take `ℓ = 2^(-(n-1)/2) ‖c₀‖`.

The Gram–Schmidt process is triangular: `cᵢ` is `c*ᵢ` plus a combination of the `c*ⱼ` with
`j < i`. Hence the `c*ₖ`-coordinate of `∑ᵢ aᵢ cᵢ` is `aₖ` when `aᵢ = 0` for every `i > k`, and
the orthogonality of the `c*ᵢ` gives `‖c*ₖ‖ |aₖ| ≤ ‖∑ᵢ aᵢ cᵢ‖`. No linear independence is needed,
and this step holds over any `RCLike` field.

## Main results

* `TauCeti.norm_gramSchmidt_mul_norm_le_norm_sum_smul`: `‖c*ₖ‖ ‖aₖ‖ ≤ ‖∑ᵢ aᵢ cᵢ‖` whenever
  `aᵢ = 0` for all `i > k`.
* `TauCeti.mul_abs_sub_round_le_norm_sub_sum_smul`: if `‖c*ᵢ‖ ≥ ℓ` for all `i` and `sᵢ ∈ ℤ`
  for all `i > i₀`, then `ℓ ‖s_{i₀}‖ ≤ ‖v - y‖` for every `v ∈ Γ`.
* `TauCeti.mul_sub_card_mul_le_norm_sub_sum_smul`: if `‖c*ᵢ‖ ≥ ℓ ≥ 0` for all `i`, `‖sᵢ‖ ≤ δ₁`
  and `‖cᵢ‖ ≤ M` for all `i > i₀`, and `δ₂ ≤ ‖s_{i₀}‖`, then
  `ℓ δ₂ - #{i | i > i₀} δ₁ M ≤ ‖v - y‖` for every `v ∈ Γ`.
* `TauCeti.norm_sq_mul_abs_sub_round_sq_le_two_pow_mul_norm_sub_sum_smul_sq` and
  `TauCeti.norm_div_sqrt_two_pow_mul_sub_mul_le_norm_sub_sum_smul`: the two bounds for a family
  `c₀, …, cₙ` with `‖c₀‖² ≤ 2ⁿ ‖c*ᵢ‖²` for all `i`, as for an LLL-reduced basis.

## References

* B. M. M. de Weger, *Algorithms for Diophantine Equations*, CWI Tract 65, Centrum voor Wiskunde
  en Informatica, Amsterdam, 1989, Lemmas 3.5 and 3.6.
* A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534, Proposition 1.11.
-/

public section

open Finset InnerProductSpace

namespace TauCeti

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

/-- If the coefficients `a i` vanish for all `i > k`, then the Gram–Schmidt vector `c*ₖ` bounds
the combination `∑ i, a i • c i` from below: `‖c*ₖ‖ ‖a k‖ ≤ ‖∑ i, a i • c i‖`. The family `c`
need not be linearly independent. -/
theorem norm_gramSchmidt_mul_norm_le_norm_sum_smul {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (c : ι → E) {a : ι → 𝕜} {k : ι}
    (ha : ∀ i, k < i → a i = 0) :
    ‖gramSchmidt 𝕜 c k‖ * ‖a k‖ ≤ ‖∑ i, a i • c i‖ := by
  set g := gramSchmidt 𝕜 c k
  -- Only the `k`-th term contributes to the `g`-coordinate, and `⟪g, c k⟫ = ⟪g, g⟫`.
  have hinner : inner 𝕜 g (∑ i, a i • c i) = a k * inner 𝕜 g g := by
    rw [inner_sum, sum_eq_single k]
    · rw [inner_smul_right, gramSchmidt_def'' 𝕜 c k, inner_add_right, inner_sum, sum_eq_zero,
        add_zero]
      intro i hi
      rw [inner_smul_right, gramSchmidt_orthogonal 𝕜 c (mem_Iio.1 hi).ne', mul_zero]
    · intro i _ hik
      rcases hik.lt_or_gt with h | h
      · rw [inner_smul_right, gramSchmidt_inv_triangular 𝕜 c h, mul_zero]
      · rw [ha i h, zero_smul, inner_zero_right]
    · simp
  have h := norm_inner_le_norm (𝕜 := 𝕜) g (∑ i, a i • c i)
  rw [hinner, norm_mul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  rcases (norm_nonneg g).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by linarith) hpos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let the Gram–Schmidt vectors of `c` have length at least `ℓ`, and let `y = ∑ i, s i • c i`
where `s i` is an integer for every `i > i₀`. Then every point `v` of the `ℤ`-span of the `c i`
satisfies `ℓ ‖s i₀‖ ≤ ‖v - y‖`, where `‖x‖ = |x - round x|` is the distance to the nearest
integer. -/
theorem mul_abs_sub_round_le_norm_sub_sum_smul {c : ι → E} {ℓ : ℝ}
    (hℓ : ∀ i, ℓ ≤ ‖gramSchmidt ℝ c i‖) {s : ι → ℝ} {i₀ : ι}
    (hs : ∀ i, i₀ < i → ∃ z : ℤ, s i = z) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ℓ * |s i₀ - round (s i₀)| ≤ ‖v - ∑ i, s i • c i‖ := by
  classical
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv
  have hsum : ∑ i, r i • c i - ∑ i, s i • c i = ∑ i, ((r i : ℝ) - s i) • c i := by
    simp [sub_smul, Int.cast_smul_eq_zsmul]
  -- `k` is the largest index which is `i₀` or has `r k ≠ s k`.
  set T : Finset ι := insert i₀ ({i | (r i : ℝ) - s i ≠ 0} : Finset ι)
  obtain ⟨k, hkT, hkmax⟩ : ∃ k ∈ T, ∀ i ∈ T, i ≤ k :=
    ⟨T.max' (insert_nonempty _ _), max'_mem _ _, fun i hi ↦ le_max' _ _ hi⟩
  simp only [T, mem_insert, mem_filter, mem_univ, true_and, forall_eq_or_imp] at hkT hkmax
  have hk : ∀ i, k < i → (r i : ℝ) - s i = 0 := fun i hi ↦ by
    by_contra h
    exact hi.not_ge (hkmax.2 i h)
  have hd : |s i₀ - round (s i₀)| ≤ |(r k : ℝ) - s k| := by
    rcases hkmax.1.eq_or_lt with rfl | h
    · exact (round_le (s i₀) (r i₀)).trans_eq (abs_sub_comm _ _)
    · have hk0 : (r k : ℝ) - s k ≠ 0 := hkT.resolve_left h.ne'
      obtain ⟨z, hz⟩ := hs k h
      rw [hz, ← Int.cast_sub] at hk0 ⊢
      have h1 : (1 : ℝ) ≤ |((r k - z : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (by exact_mod_cast hk0)
      linarith [abs_sub_round (s i₀)]
  rw [hsum]
  rw [← Real.norm_eq_abs] at hd
  exact (mul_le_mul (hℓ k) hd (abs_nonneg _) (norm_nonneg _)).trans
    (norm_gramSchmidt_mul_norm_le_norm_sum_smul c hk)

/-- Let the Gram–Schmidt vectors of `c` have length at least `ℓ ≥ 0`, and let
`y = ∑ i, s i • c i`. Suppose that `‖s i‖ ≤ δ₁` and `‖c i‖ ≤ M` for every `i > i₀`, and that
`δ₂ ≤ ‖s i₀‖`, where `‖x‖ = |x - round x|` is the distance to the nearest integer. Then every
point `v` of the `ℤ`-span of the `c i` satisfies `ℓ δ₂ - #{i | i > i₀} δ₁ M ≤ ‖v - y‖`. -/
theorem mul_sub_card_mul_le_norm_sub_sum_smul {c : ι → E} {ℓ : ℝ} (hℓ₀ : 0 ≤ ℓ)
    (hℓ : ∀ i, ℓ ≤ ‖gramSchmidt ℝ c i‖) {s : ι → ℝ} {i₀ : ι} {δ₁ δ₂ M : ℝ}
    (hδ₁ : ∀ i, i₀ < i → |s i - round (s i)| ≤ δ₁) (hδ₂ : δ₂ ≤ |s i₀ - round (s i₀)|)
    (hM : ∀ i, i₀ < i → ‖c i‖ ≤ M) {v : E} (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ℓ * δ₂ - #{i | i₀ < i} * δ₁ * M ≤ ‖v - ∑ i, s i • c i‖ := by
  classical
  -- Round the coefficients after `i₀` to the nearest integers and apply the previous bound.
  set t : ι → ℝ := fun i ↦ if i₀ < i then (round (s i) : ℝ) else s i
  have hb := mul_abs_sub_round_le_norm_sub_sum_smul hℓ (s := t) (i₀ := i₀)
    (fun i hi ↦ ⟨round (s i), by simp [t, hi]⟩) hv
  rw [show t i₀ = s i₀ by simp [t]] at hb
  have hty : ‖∑ i, t i • c i - ∑ i, s i • c i‖ ≤ #{i | i₀ < i} * δ₁ * M := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖t i • c i - s i • c i‖
      _ = ∑ i with i₀ < i, ‖((round (s i) : ℝ) - s i) • c i‖ := by
        rw [sum_filter]
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i₀ < i <;> simp [t, hi, sub_smul]
      _ ≤ ∑ i with i₀ < i, δ₁ * M := sum_le_sum fun i hi ↦ by
        have hi := (mem_filter.1 hi).2
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul (hδ₁ i hi) (hM i hi) (norm_nonneg _) ((abs_nonneg _).trans (hδ₁ i hi))
      _ = #{i | i₀ < i} * δ₁ * M := by rw [sum_const, nsmul_eq_mul, mul_assoc]
  have htri := norm_sub_le_norm_sub_add_norm_sub v (∑ i, s i • c i) (∑ i, t i • c i)
  rw [norm_sub_rev (∑ i, s i • c i)] at htri
  linarith [mul_le_mul_of_nonneg_left hδ₂ hℓ₀]

/-- If `‖c 0‖² ≤ 2ⁿ ‖c*ᵢ‖²` for every Gram–Schmidt vector `c*ᵢ` of `c₀, …, cₙ`, as for an
LLL-reduced basis, then every `c*ᵢ` has length at least `‖c 0‖ / √2ⁿ`. -/
theorem norm_div_sqrt_two_pow_le_norm_gramSchmidt {n : ℕ} {c : Fin (n + 1) → E}
    (hc : ∀ i, ‖c 0‖ ^ 2 ≤ 2 ^ n * ‖gramSchmidt ℝ c i‖ ^ 2) (i : Fin (n + 1)) :
    ‖c 0‖ / √2 ^ n ≤ ‖gramSchmidt ℝ c i‖ := by
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt zero_le_two, mul_comm]
  exact hc i

/-- Let `c₀, …, cₙ` satisfy `‖c 0‖² ≤ 2ⁿ ‖c*ᵢ‖²` for all `i`, as for an LLL-reduced basis, and let
`y = ∑ i, s i • c i` where `s i` is an integer for every `i > i₀`. Then every point `v` of the
`ℤ`-span of the `c i` satisfies `2⁻ⁿ ‖s i₀‖² ‖c 0‖² ≤ ‖v - y‖²`, where `‖x‖ = |x - round x|` is
the distance to the nearest integer. -/
theorem norm_sq_mul_abs_sub_round_sq_le_two_pow_mul_norm_sub_sum_smul_sq {n : ℕ}
    {c : Fin (n + 1) → E} (hc : ∀ i, ‖c 0‖ ^ 2 ≤ 2 ^ n * ‖gramSchmidt ℝ c i‖ ^ 2)
    {s : Fin (n + 1) → ℝ} {i₀ : Fin (n + 1)} (hs : ∀ i, i₀ < i → ∃ z : ℤ, s i = z) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ‖c 0‖ ^ 2 * |s i₀ - round (s i₀)| ^ 2 ≤ 2 ^ n * ‖v - ∑ i, s i • c i‖ ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity)
    (mul_abs_sub_round_le_norm_sub_sum_smul (norm_div_sqrt_two_pow_le_norm_gramSchmidt hc) hs hv) 2
  rw [mul_pow, div_pow, ← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt zero_le_two,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  linarith

/-- Let `c₀, …, cₙ` satisfy `‖c 0‖² ≤ 2ⁿ ‖c*ᵢ‖²` for all `i`, as for an LLL-reduced basis, and let
`y = ∑ i, s i • c i`. Suppose that `‖s i‖ ≤ δ₁` and `‖c i‖ ≤ M` for every `i > i₀`, and that
`δ₂ ≤ ‖s i₀‖`, where `‖x‖ = |x - round x|` is the distance to the nearest integer. Then every
point `v` of the `ℤ`-span of the `c i` satisfies
`‖c 0‖ / √2ⁿ · δ₂ - (n - i₀) δ₁ M ≤ ‖v - y‖`. -/
theorem norm_div_sqrt_two_pow_mul_sub_mul_le_norm_sub_sum_smul {n : ℕ} {c : Fin (n + 1) → E}
    (hc : ∀ i, ‖c 0‖ ^ 2 ≤ 2 ^ n * ‖gramSchmidt ℝ c i‖ ^ 2) {s : Fin (n + 1) → ℝ}
    {i₀ : Fin (n + 1)} {δ₁ δ₂ M : ℝ} (hδ₁ : ∀ i, i₀ < i → |s i - round (s i)| ≤ δ₁)
    (hδ₂ : δ₂ ≤ |s i₀ - round (s i₀)|) (hM : ∀ i, i₀ < i → ‖c i‖ ≤ M) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ‖c 0‖ / √2 ^ n * δ₂ - ((n - i₀ : ℕ) : ℝ) * δ₁ * M ≤ ‖v - ∑ i, s i • c i‖ := by
  simpa [filter_lt_eq_Ioi, Fin.card_Ioi] using mul_sub_card_mul_le_norm_sub_sum_smul
    (by positivity) (norm_div_sqrt_two_pow_le_norm_gramSchmidt hc) hδ₁ hδ₂ hM hv

end TauCeti
