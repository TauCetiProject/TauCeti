/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Distance to the uniform distribution through characters

For a function `f` on a finite commutative group `A`, Fourier inversion over the characters
`ψ : A → ℂ` reads

`|A| f(a) = ∑_ψ f̂(ψ) ψ(-a)`, with `f̂(ψ) = ∑_b f(b) ψ(b)`.

The trivial character contributes `f̂(0) = ∑_b f(b)`, so the deviation of `f` from its mean is
carried by the nontrivial characters alone, each value `ψ(-a)` having norm `1`. Summing over `a`
bounds the `ℓ¹` distance from the mean by the total size of the nontrivial Fourier coefficients:

`∑_a ‖f(a) - (∑_b f(b)) / |A|‖ ≤ ∑_{ψ ≠ 0} ‖f̂(ψ)‖`.

For a probability distribution this is an `ℓ¹` distance to the uniform distribution, and it is how
equidistribution on a finite group is proved: bound every nontrivial Fourier coefficient.

When every nontrivial coefficient vanishes the deviation is zero. Applied to the number of times a
map `a : ι → A` takes each value, this says that `a` takes every value equally often exactly when
`∑ i, ψ (a i) = 0` for every nontrivial character `ψ`; for a self-map of `A` it is a criterion for
bijectivity.

## Main results

* `TauCeti.card_mul_eq_sum_addChar`: Fourier inversion, `|A| f(a) = ∑_ψ f̂(ψ) ψ(-a)`.
* `TauCeti.sum_norm_sub_mean_le_sum_norm_fourier`: the `ℓ¹` bound above.
* `TauCeti.forall_sum_addChar_eq_zero_iff_card_mul_card_filter`: a map `a : ι → A` takes every
  value equally often exactly when its nontrivial character sums vanish.
* `TauCeti.bijective_iff_forall_sum_addChar_eq_zero`: a self-map of `A` is bijective exactly when
  its nontrivial character sums vanish.

## References

* E. M. Stein and R. Shakarchi, *Fourier Analysis: An Introduction*, Chapter 7, §2, for Fourier
  inversion on a finite abelian group.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997: Theorem 7.7, p. 350, for the bijectivity
  criterion over a finite field.
-/

public section

namespace TauCeti

open Finset

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- **Fourier inversion on a finite commutative group**:
`|A| f(a) = ∑_ψ (∑_b f(b) ψ(b)) ψ(-a)`, the sum running over the characters `ψ : A → ℂ`. -/
theorem card_mul_eq_sum_addChar (f : A → ℂ) (a : A) :
    (Fintype.card A : ℂ) * f a = ∑ ψ : AddChar A ℂ, (∑ b, f b * ψ b) * ψ (-a) := by
  classical
  simp_rw [sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, mul_ite, mul_zero, ← sub_eq_add_neg, sub_eq_zero,
    sum_ite_eq', mem_univ, ite_true, mul_comm]

/-- **The `ℓ¹` distance from the mean is bounded by the nontrivial Fourier coefficients**: for
`f` on a finite commutative group,

`∑_a ‖f(a) - (∑_b f(b)) / |A|‖ ≤ ∑_{ψ ≠ 0} ‖∑_b f(b) ψ(b)‖`.

For a probability distribution `f` the left side is the `ℓ¹` distance to the uniform
distribution. -/
theorem sum_norm_sub_mean_le_sum_norm_fourier (f : A → ℂ) :
    ∑ a, ‖f a - (∑ b, f b) / Fintype.card A‖ ≤
      ∑ ψ ∈ univ.erase (0 : AddChar A ℂ), ‖∑ b, f b * ψ b‖ := by
  classical
  -- Each deviation is `|A|⁻¹` times the inversion sum with the trivial character removed.
  have hdev (a : A) : f a - (∑ b, f b) / Fintype.card A =
      (Fintype.card A : ℂ)⁻¹ * ∑ ψ ∈ univ.erase (0 : AddChar A ℂ), (∑ b, f b * ψ b) * ψ (-a) := by
    have h := card_mul_eq_sum_addChar f a
    rw [← add_sum_erase _ _ (mem_univ (0 : AddChar A ℂ))] at h
    simp only [AddChar.zero_apply, mul_one] at h
    field_simp
    linear_combination h
  have hterm (a : A) : ‖f a - (∑ b, f b) / Fintype.card A‖ ≤
      (Fintype.card A : ℝ)⁻¹ * ∑ ψ ∈ univ.erase (0 : AddChar A ℂ), ‖∑ b, f b * ψ b‖ := by
    rw [hdev, norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun ψ _ ↦ ?_)
    rw [norm_mul, AddChar.norm_apply, mul_one]
  refine (sum_le_sum fun a _ ↦ hterm a).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- **Equidistribution through characters**: a map `a : ι → A` from a finite type to a finite
commutative group takes every value equally often, `|A| · #{i | a i = b} = |ι|` for every `b`,
exactly when `∑ i, ψ (a i) = 0` for every nontrivial character `ψ : A → ℂ`. -/
theorem forall_sum_addChar_eq_zero_iff_card_mul_card_filter {ι : Type*} [Fintype ι]
    [DecidableEq A] (a : ι → A) :
    (∀ ψ : AddChar A ℂ, ψ ≠ 1 → ∑ i, ψ (a i) = 0) ↔
      ∀ b, Fintype.card A * #{i | a i = b} = Fintype.card ι := by
  -- Summing `g` against the number of times `a` takes each value is summing `g ∘ a`.
  have hfib (g : A → ℂ) : ∑ b, (#{i | a i = b} : ℂ) * g b = ∑ i, g (a i) := by
    simp_rw [natCast_card_filter, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp
  refine ⟨fun h b ↦ ?_, fun h ψ hψ ↦ ?_⟩
  · -- Fourier inversion of the counting function: only the trivial character contributes.
    have hinv := card_mul_eq_sum_addChar (fun b ↦ (#{i | a i = b} : ℂ)) b
    rw [← add_sum_erase _ _ (mem_univ (1 : AddChar A ℂ)),
      sum_eq_zero (s := univ.erase 1) fun ψ hψ ↦ by rw [hfib, h ψ (ne_of_mem_erase hψ), zero_mul],
      add_zero, hfib]
      at hinv
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_apply] at hinv
    exact_mod_cast hinv
  · have hsum : (Fintype.card A : ℂ) * ∑ i, ψ (a i) = Fintype.card ι * ∑ b, ψ b := by
      rw [← hfib, mul_sum, mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc, ← h b, Nat.cast_mul]
    rw [AddChar.sum_eq_zero_iff_ne_zero.2 hψ, mul_zero] at hsum
    exact (mul_eq_zero.1 hsum).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- A self-map `a` of a finite commutative group is a bijection exactly when
`∑ x, ψ (a x) = 0` for every nontrivial character `ψ : A → ℂ`. -/
theorem bijective_iff_forall_sum_addChar_eq_zero (a : A → A) :
    Function.Bijective a ↔ ∀ ψ : AddChar A ℂ, ψ ≠ 1 → ∑ x, ψ (a x) = 0 := by
  classical
  rw [forall_sum_addChar_eq_zero_iff_card_mul_card_filter]
  refine ⟨fun ha b ↦ ?_, fun h ↦ Finite.surjective_iff_bijective.1 fun b ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := ha.2 b
    rw [card_eq_one.2 ⟨x, by ext; simp [ha.1.eq_iff]⟩, mul_one]
  · have hb : #{x | a x = b} = 1 :=
      Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((h b).trans (mul_one _).symm)
    obtain ⟨x, hx⟩ := card_pos.1 (hb ▸ Nat.one_pos)
    exact ⟨x, (mem_filter.1 hx).2⟩

end TauCeti
