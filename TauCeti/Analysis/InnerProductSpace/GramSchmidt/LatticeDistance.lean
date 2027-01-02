/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
public import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter

/-!
# Lower bounds for the distance to a lattice from its Gram–Schmidt vectors

Let `c₀, …, cₙ₋₁` be vectors of a real inner product space `E`, with Gram–Schmidt vectors
`c*ᵢ = gramSchmidt ℝ c i`, let `Γ` be the `ℤ`-span of the `cᵢ`, and let `y = ∑ᵢ sᵢ cᵢ` with real
coefficients `sᵢ`. Write `distInt x = |x - round x|` (`TauCeti.distInt`) for the distance from a
real number `x` to the nearest integer. If every `c*ᵢ` with `i ≥ i₀` has length at least `ℓ`, then
`y` is far from `Γ` as soon as its coefficient `s_{i₀}` is far from `ℤ` and all the later ones are
integers, or nearly so. These are the bounds behind the reduction of the large solutions of
Diophantine inequalities by lattice basis reduction; the forms for an LLL-reduced basis are in
`TauCeti.Analysis.InnerProductSpace.GramSchmidt.LLL.Distance`.

The proofs pick the largest index `k ≥ i₀` at which the coefficients of `v - y` do not vanish and
apply `TauCeti.norm_gramSchmidt_mul_norm_le_norm_sum_smul`, `‖c*ₖ‖ ‖aₖ‖ ≤ ‖∑ᵢ aᵢ cᵢ‖` whenever
`aᵢ = 0` for all `i > k`, from `TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho`.

## Main results

* `TauCeti.mul_distInt_le_norm_sub_sum_smul`: if `‖c*ᵢ‖ ≥ ℓ` for all `i ≥ i₀` and `sᵢ ∈ ℤ` for
  all `i > i₀`, then `ℓ · distInt s_{i₀} ≤ ‖v - y‖` for every `v ∈ Γ`.
* `TauCeti.mul_sub_card_mul_le_norm_sub_sum_smul`: if `ℓ ≥ 0`, `‖c*ᵢ‖ ≥ ℓ` for all `i ≥ i₀`,
  `distInt sᵢ ≤ δ₁` and `‖cᵢ‖ ≤ M` for all `i > i₀`, and `δ₂ ≤ distInt s_{i₀}`, then
  `ℓ δ₂ - #{i | i > i₀} δ₁ M ≤ ‖v - y‖` for every `v ∈ Γ`.

## References

* B. M. M. de Weger, *Algorithms for Diophantine Equations*, CWI Tract 65, Centrum voor Wiskunde
  en Informatica, Amsterdam, 1989, Lemmas 3.5 and 3.6.
-/

public section

open Finset InnerProductSpace

namespace TauCeti

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let the Gram–Schmidt vectors `c*ᵢ` of `c` with `i ≥ i₀` have length at least `ℓ`, and let
`y = ∑ i, s i • c i` where `s i` is an integer for every `i > i₀`. Then every point `v` of the
`ℤ`-span of the `c i` satisfies `ℓ · distInt (s i₀) ≤ ‖v - y‖`, where `distInt` is the distance
to the nearest integer. -/
theorem mul_distInt_le_norm_sub_sum_smul {c : ι → E} {i₀ : ι} {ℓ : ℝ}
    (hℓ : ∀ i, i₀ ≤ i → ℓ ≤ ‖gramSchmidt ℝ c i‖) {s : ι → ℝ}
    (hs : ∀ i, i₀ < i → ∃ z : ℤ, s i = z) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ℓ * distInt (s i₀) ≤ ‖v - ∑ i, s i • c i‖ := by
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
  have hd : distInt (s i₀) ≤ |(r k : ℝ) - s k| := by
    rcases hkmax.1.eq_or_lt with rfl | h
    · exact (distInt_le_abs_sub_intCast (s i₀) (r i₀)).trans_eq (abs_sub_comm _ _)
    · have hk0 : (r k : ℝ) - s k ≠ 0 := hkT.resolve_left h.ne'
      obtain ⟨z, hz⟩ := hs k h
      rw [hz, ← Int.cast_sub] at hk0 ⊢
      have h1 : (1 : ℝ) ≤ |((r k - z : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (by exact_mod_cast hk0)
      linarith [distInt_le_half (s i₀)]
  rw [hsum]
  rw [← Real.norm_eq_abs] at hd
  exact (mul_le_mul (hℓ k hkmax.1) hd (distInt_nonneg _) (norm_nonneg _)).trans
    (norm_gramSchmidt_mul_norm_le_norm_sum_smul c (mem_univ k) fun i _ ↦ hk i)

/-- Let the Gram–Schmidt vectors `c*ᵢ` of `c` with `i ≥ i₀` have length at least `ℓ ≥ 0`, and
let `y = ∑ i, s i • c i`. Suppose that `distInt (s i) ≤ δ₁` and `‖c i‖ ≤ M` for every `i > i₀`,
and that `δ₂ ≤ distInt (s i₀)`, where `distInt` is the distance to the nearest integer. Then every
point `v` of the `ℤ`-span of the `c i` satisfies `ℓ δ₂ - #{i | i > i₀} δ₁ M ≤ ‖v - y‖`. -/
theorem mul_sub_card_mul_le_norm_sub_sum_smul {c : ι → E} {i₀ : ι} {ℓ : ℝ} (hℓ₀ : 0 ≤ ℓ)
    (hℓ : ∀ i, i₀ ≤ i → ℓ ≤ ‖gramSchmidt ℝ c i‖) {s : ι → ℝ} {δ₁ δ₂ M : ℝ}
    (hδ₁ : ∀ i, i₀ < i → distInt (s i) ≤ δ₁) (hδ₂ : δ₂ ≤ distInt (s i₀))
    (hM : ∀ i, i₀ < i → ‖c i‖ ≤ M) {v : E} (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ℓ * δ₂ - #{i | i₀ < i} * δ₁ * M ≤ ‖v - ∑ i, s i • c i‖ := by
  classical
  -- Round the coefficients after `i₀` to the nearest integers and apply the previous bound.
  set t : ι → ℝ := fun i ↦ if i₀ < i then (round (s i) : ℝ) else s i
  have hb := mul_distInt_le_norm_sub_sum_smul hℓ (s := t)
    (fun i hi ↦ ⟨round (s i), by simp [t, hi]⟩) hv
  rw [show t i₀ = s i₀ by simp [t]] at hb
  have hty : ‖∑ i, t i • c i - ∑ i, s i • c i‖ ≤ #{i | i₀ < i} * δ₁ * M := by
    rw [← dist_eq_norm]
    refine (dist_sum_sum_le_of_le univ (d := fun i ↦ if i₀ < i then δ₁ * M else 0)
      fun i _ ↦ ?_).trans_eq ?_
    · by_cases hi : i₀ < i
      · simp only [t, hi, ↓reduceIte, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        rw [abs_sub_comm, ← distInt_def]
        exact mul_le_mul (hδ₁ i hi) (hM i hi) (norm_nonneg _) ((distInt_nonneg _).trans (hδ₁ i hi))
      · simp [t, hi]
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
  have htri := norm_sub_le_norm_sub_add_norm_sub v (∑ i, s i • c i) (∑ i, t i • c i)
  rw [norm_sub_rev (∑ i, s i • c i)] at htri
  linarith [mul_le_mul_of_nonneg_left hδ₂ hℓ₀]

end TauCeti
