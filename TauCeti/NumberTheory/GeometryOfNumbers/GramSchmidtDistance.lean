/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# Lower bounds for the distance to a lattice from its Gram–Schmidt vectors

Let `c₀, …, cₙ₋₁` be vectors of a real inner product space `E`, with Gram–Schmidt vectors
`c*ᵢ = gramSchmidt ℝ c i`, let `Γ` be the `ℤ`-span of the `cᵢ`, and let `y = ∑ᵢ sᵢ cᵢ` with real
coefficients `sᵢ`. Write `‖x‖ = |x - round x|` for the distance from a real number `x` to the
nearest integer. If every `c*ᵢ` with `i ≥ i₀` has length at least `ℓ`, then `y` is far from `Γ`
as soon as its coefficient `s_{i₀}` is far from `ℤ` and all the later ones are integers, or nearly
so. These are the bounds behind the reduction of the large solutions of Diophantine inequalities
by lattice basis reduction: for an LLL-reduced basis one may take `ℓ = 2^(-(n-1)/2) ‖c₀‖`.

The proofs pick the largest index `k ≥ i₀` at which the coefficients of `v - y` do not vanish and
apply `TauCeti.norm_gramSchmidt_mul_norm_le_norm_sum_smul`, `‖c*ₖ‖ ‖aₖ‖ ≤ ‖∑ᵢ aᵢ cᵢ‖` whenever
`aᵢ = 0` for all `i > k`, from `TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho`. The
LLL-type bounds take `ℓ = ‖c₀‖ / √2ⁿ`, which is at most `‖c*ᵢ‖` when `‖c₀‖² ≤ 2ⁿ ‖c*ᵢ‖²`.

## Main results

* `TauCeti.mul_abs_sub_round_le_norm_sub_sum_smul`: if `‖c*ᵢ‖ ≥ ℓ` for all `i ≥ i₀` and
  `sᵢ ∈ ℤ` for all `i > i₀`, then `ℓ ‖s_{i₀}‖ ≤ ‖v - y‖` for every `v ∈ Γ`.
* `TauCeti.mul_sub_card_mul_le_norm_sub_sum_smul`: if `ℓ ≥ 0`, `‖c*ᵢ‖ ≥ ℓ` for all `i ≥ i₀`,
  `‖sᵢ‖ ≤ δ₁` and `‖cᵢ‖ ≤ M` for all `i > i₀`, and `δ₂ ≤ ‖s_{i₀}‖`, then
  `ℓ δ₂ - #{i | i > i₀} δ₁ M ≤ ‖v - y‖` for every `v ∈ Γ`.
* `TauCeti.norm_sq_mul_abs_sub_round_sq_le_two_pow_mul_norm_sub_sum_smul_sq` and
  `TauCeti.norm_div_sqrt_two_pow_mul_sub_mul_le_norm_sub_sum_smul`: the two bounds for a family
  `c₀, …, cₙ` with `‖c₀‖² ≤ 2ⁿ ‖c*ᵢ‖²` for all `i ≥ i₀`, as for an LLL-reduced basis.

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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let the Gram–Schmidt vectors `c*ᵢ` of `c` with `i ≥ i₀` have length at least `ℓ`, and let
`y = ∑ i, s i • c i` where `s i` is an integer for every `i > i₀`. Then every point `v` of the
`ℤ`-span of the `c i` satisfies `ℓ ‖s i₀‖ ≤ ‖v - y‖`, where `‖x‖ = |x - round x|` is the distance
to the nearest integer. -/
theorem mul_abs_sub_round_le_norm_sub_sum_smul {c : ι → E} {i₀ : ι} {ℓ : ℝ}
    (hℓ : ∀ i, i₀ ≤ i → ℓ ≤ ‖gramSchmidt ℝ c i‖) {s : ι → ℝ}
    (hs : ∀ i, i₀ < i → ∃ z : ℤ, s i = z) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ℓ * |s i₀ - round (s i₀)| ≤ ‖v - ∑ i, s i • c i‖ := by
  classical
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv
  have hsum : ∑ i, r i • c i - ∑ i, s i • c i = ∑ i, ((r i : ℝ) - s i) • c i := by
    simp [sub_smul, Int.cast_smul_eq_zsmul]
  -- `k` is the largest index which is `i₀` or has `r k ≠ s k`.
  set T : Finset ι := insert i₀ ({i | (r i : ℝ) - s i ≠ 0} : Finset ι)
  obtain ⟨k, hkT, hkmax⟩ := T.exists_max_image (fun i ↦ i) (insert_nonempty _ _)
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
  exact (mul_le_mul (hℓ k hkmax.1) hd (abs_nonneg _) (norm_nonneg _)).trans
    (norm_gramSchmidt_mul_norm_le_norm_sum_smul c (mem_univ k) fun i _ ↦ hk i)

/-- Let the Gram–Schmidt vectors `c*ᵢ` of `c` with `i ≥ i₀` have length at least `ℓ ≥ 0`, and
let `y = ∑ i, s i • c i`. Suppose that `‖s i‖ ≤ δ₁` and `‖c i‖ ≤ M` for every `i > i₀`, and that
`δ₂ ≤ ‖s i₀‖`, where `‖x‖ = |x - round x|` is the distance to the nearest integer. Then every
point `v` of the `ℤ`-span of the `c i` satisfies `ℓ δ₂ - #{i | i > i₀} δ₁ M ≤ ‖v - y‖`. -/
theorem mul_sub_card_mul_le_norm_sub_sum_smul {c : ι → E} {i₀ : ι} {ℓ : ℝ} (hℓ₀ : 0 ≤ ℓ)
    (hℓ : ∀ i, i₀ ≤ i → ℓ ≤ ‖gramSchmidt ℝ c i‖) {s : ι → ℝ} {δ₁ δ₂ M : ℝ}
    (hδ₁ : ∀ i, i₀ < i → |s i - round (s i)| ≤ δ₁) (hδ₂ : δ₂ ≤ |s i₀ - round (s i₀)|)
    (hM : ∀ i, i₀ < i → ‖c i‖ ≤ M) {v : E} (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ℓ * δ₂ - #{i | i₀ < i} * δ₁ * M ≤ ‖v - ∑ i, s i • c i‖ := by
  classical
  -- Round the coefficients after `i₀` to the nearest integers and apply the previous bound.
  set t : ι → ℝ := fun i ↦ if i₀ < i then (round (s i) : ℝ) else s i
  have hb := mul_abs_sub_round_le_norm_sub_sum_smul hℓ (s := t)
    (fun i hi ↦ ⟨round (s i), by simp [t, hi]⟩) hv
  rw [show t i₀ = s i₀ by simp [t]] at hb
  have hty : ‖∑ i, t i • c i - ∑ i, s i • c i‖ ≤ #{i | i₀ < i} * δ₁ * M := by
    rw [← dist_eq_norm]
    refine (dist_sum_sum_le_of_le univ (d := fun i ↦ if i₀ < i then δ₁ * M else 0)
      fun i _ ↦ ?_).trans_eq ?_
    · by_cases hi : i₀ < i
      · simp only [t, hi, ↓reduceIte, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        rw [abs_sub_comm]
        exact mul_le_mul (hδ₁ i hi) (hM i hi) (norm_nonneg _) ((abs_nonneg _).trans (hδ₁ i hi))
      · simp [t, hi]
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
  have htri := norm_sub_le_norm_sub_add_norm_sub v (∑ i, s i • c i) (∑ i, t i • c i)
  rw [norm_sub_rev (∑ i, s i • c i)] at htri
  linarith [mul_le_mul_of_nonneg_left hδ₂ hℓ₀]

/-- The real inequality behind the LLL-type bounds: `x² ≤ 2ⁿ y²` with `0 ≤ y` gives
`x / √2ⁿ ≤ y`. -/
private theorem div_sqrt_two_pow_le_of_sq_le {n : ℕ} {x y : ℝ} (hy : 0 ≤ y)
    (h : x ^ 2 ≤ 2 ^ n * y ^ 2) : x / √2 ^ n ≤ y := by
  rw [div_le_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, pow_right_comm, Real.sq_sqrt zero_le_two, mul_comm]

/-- Let `c₀, …, cₙ` satisfy `‖c 0‖² ≤ 2ⁿ ‖c*ᵢ‖²` for all `i ≥ i₀`, as for an LLL-reduced basis,
and let `y = ∑ i, s i • c i` where `s i` is an integer for every `i > i₀`. Then every point `v` of
the `ℤ`-span of the `c i` satisfies `2⁻ⁿ ‖s i₀‖² ‖c 0‖² ≤ ‖v - y‖²`, where `‖x‖ = |x - round x|`
is the distance to the nearest integer. -/
theorem norm_sq_mul_abs_sub_round_sq_le_two_pow_mul_norm_sub_sum_smul_sq {n : ℕ}
    {c : Fin (n + 1) → E} {i₀ : Fin (n + 1)}
    (hc : ∀ i, i₀ ≤ i → ‖c 0‖ ^ 2 ≤ 2 ^ n * ‖gramSchmidt ℝ c i‖ ^ 2) {s : Fin (n + 1) → ℝ}
    (hs : ∀ i, i₀ < i → ∃ z : ℤ, s i = z) {v : E} (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ‖c 0‖ ^ 2 * |s i₀ - round (s i₀)| ^ 2 ≤ 2 ^ n * ‖v - ∑ i, s i • c i‖ ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity)
    (mul_abs_sub_round_le_norm_sub_sum_smul
      (fun i hi ↦ div_sqrt_two_pow_le_of_sq_le (norm_nonneg _) (hc i hi)) hs hv) 2
  rw [mul_pow, div_pow, pow_right_comm, Real.sq_sqrt zero_le_two,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  linarith

/-- Let `c₀, …, cₙ` satisfy `‖c 0‖² ≤ 2ⁿ ‖c*ᵢ‖²` for all `i ≥ i₀`, as for an LLL-reduced basis,
and let `y = ∑ i, s i • c i`. Suppose that `‖s i‖ ≤ δ₁` and `‖c i‖ ≤ M` for every `i > i₀`, and that
`δ₂ ≤ ‖s i₀‖`, where `‖x‖ = |x - round x|` is the distance to the nearest integer. Then every
point `v` of the `ℤ`-span of the `c i` satisfies
`‖c 0‖ / √2ⁿ · δ₂ - (n - i₀) δ₁ M ≤ ‖v - y‖`. -/
theorem norm_div_sqrt_two_pow_mul_sub_mul_le_norm_sub_sum_smul {n : ℕ} {c : Fin (n + 1) → E}
    {i₀ : Fin (n + 1)} (hc : ∀ i, i₀ ≤ i → ‖c 0‖ ^ 2 ≤ 2 ^ n * ‖gramSchmidt ℝ c i‖ ^ 2)
    {s : Fin (n + 1) → ℝ} {δ₁ δ₂ M : ℝ} (hδ₁ : ∀ i, i₀ < i → |s i - round (s i)| ≤ δ₁)
    (hδ₂ : δ₂ ≤ |s i₀ - round (s i₀)|) (hM : ∀ i, i₀ < i → ‖c i‖ ≤ M) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ‖c 0‖ / √2 ^ n * δ₂ - ((n - i₀ : ℕ) : ℝ) * δ₁ * M ≤ ‖v - ∑ i, s i • c i‖ := by
  simpa [filter_lt_eq_Ioi, Fin.card_Ioi] using mul_sub_card_mul_le_norm_sub_sum_smul
    (by positivity) (fun i hi ↦ div_sqrt_two_pow_le_of_sq_le (norm_nonneg _) (hc i hi)) hδ₁ hδ₂
    hM hv

end TauCeti
