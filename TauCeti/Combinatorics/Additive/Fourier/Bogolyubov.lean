/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import TauCeti.Combinatorics.Additive.Fourier.CharSum

/-!
# Bogolyubov's lemma in finite abelian groups

For a nonempty finite subset `A` of a finite abelian group `G`, the iterated sum-difference set
`A + A - A - A` contains a Bohr set `Bohr(R, 1/4) = {x ∈ G | ∀ ψ ∈ R, 0 ≤ Re ψ(x)}` of rank
`|R| < |G|² / |A|²`. Taking `R` to be the nontrivial characters with `|S_A(ψ)|² > |A|³ / |G|`,
Parseval's identity bounds `|R|` and shows that for any `x` with `Re ψ(x) ≥ 0` on `R`, the
character sum `∑ ψ, |S_A(ψ)|⁴ ψ(-x)` has strictly positive real part, hence `x ∈ A + A - A - A`.

## Main results

* `Finset.exists_bohr_subset_add_sub`: Bogolyubov's lemma in a finite abelian group.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 7.8.5.
-/

public section

open scoped Pointwise

namespace Finset

private theorem sum_norm_charSum_pow_four_mul_eq_zero {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] (A : Finset G) {x : G} (hx : x ∉ A + A - A - A) :
    ∑ ψ : AddChar G ℂ, (‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x) = 0 := by
  have := Fintype.ofFinite G
  have hexp (ψ : AddChar G ℂ) :
      (‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x) =
        ∑ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), ψ (q.1.1 + q.2.1 - q.1.2 - q.2.2 - x) := by
    have h4 : (‖charSum A ψ‖ : ℂ) ^ 4 = ((‖charSum A ψ‖ : ℂ) ^ 2) ^ 2 := by ring
    rw [h4, norm_charSum_sq_eq_sum A ψ, sq, sum_product]
    simp_rw [sum_product]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun a₁ _ ↦ ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun a₃ _ ↦ ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun a₂ _ ↦ ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun a₄ _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    abel
  simp_rw [hexp]
  rw [sum_sum_addChar_eq_card_mul_card_filter]
  have hempty : #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 + q.2.1 - q.1.2 - q.2.2 - x = 0} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq hzero
    obtain ⟨hq1, hq2⟩ := mem_product.mp hq
    obtain ⟨ha₁, ha₃⟩ := mem_product.mp hq1
    obtain ⟨ha₂, ha₄⟩ := mem_product.mp hq2
    exact hx (sub_eq_zero.mp hzero ▸ sub_mem_sub (sub_mem_sub (add_mem_add ha₁ ha₂) ha₃) ha₄)
  rw [hempty, Nat.cast_zero, mul_zero]

private theorem bohr_rank_lt {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G)
    (hA : A.Nonempty) (R : Finset (AddChar G ℂ)) (hR0 : (0 : AddChar G ℂ) ∉ R)
    (hR : ∀ ψ ∈ R, (#A : ℝ) ^ 3 < Fintype.card G * ‖charSum A ψ‖ ^ 2) :
    #R * #A ^ 2 < Fintype.card G ^ 2 := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have : Nonempty G := ⟨hA.choose⟩
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (#R : ℝ) * (#A : ℝ) ^ 3 < (Fintype.card G : ℝ) ^ 2 * #A := by
    calc (#R : ℝ) * (#A : ℝ) ^ 3
        = ∑ _ψ ∈ R, (#A : ℝ) ^ 3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ψ ∈ R, (Fintype.card G : ℝ) * ‖charSum A ψ‖ ^ 2 :=
          sum_le_sum fun ψ hψ ↦ (hR ψ hψ).le
      _ ≤ ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), (Fintype.card G : ℝ) * ‖charSum A ψ‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (fun ψ hψ ↦ mem_erase.mpr ⟨fun h ↦ hR0 (h ▸ hψ),
            mem_univ _⟩) fun _ _ _ ↦ by positivity
      _ = (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2) := by
          rw [← mul_sum, sum_erase_zero_norm_charSum_sq]
      _ < (Fintype.card G : ℝ) ^ 2 * #A := by
          have h0 : 0 < (Fintype.card G : ℝ) * (#A : ℝ) ^ 2 := by positivity
          linarith
  have hcast : (#R : ℝ) * (#A : ℝ) ^ 2 < (Fintype.card G : ℝ) ^ 2 :=
    lt_of_mul_lt_mul_right (by linarith [hsum]) hApos.le
  exact_mod_cast hcast

private theorem sum_sdiff_bohr_lower {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G)
    (R : Finset (AddChar G ℂ)) (x : G)
    (hR : ∀ ψ ∈ (univ.erase (0 : AddChar G ℂ)) \ R,
      (Fintype.card G : ℝ) * ‖charSum A ψ‖ ^ 2 ≤ (#A : ℝ) ^ 3) :
    -((Fintype.card G : ℝ) * (#A : ℝ) ^ 4 - (#A : ℝ) ^ 5) ≤
      ∑ ψ ∈ (univ.erase (0 : AddChar G ℂ)) \ R,
        (Fintype.card G : ℝ) * (‖charSum A ψ‖ ^ 4 * (ψ x).re) := by
  have hterm (ψ : AddChar G ℂ) (hψ : ψ ∈ (univ.erase (0 : AddChar G ℂ)) \ R) :
      -(#A : ℝ) ^ 3 * ‖charSum A ψ‖ ^ 2 ≤
        (Fintype.card G : ℝ) * (‖charSum A ψ‖ ^ 4 * (ψ x).re) := by
    have hle := hR ψ hψ
    have hre1 : -1 ≤ (ψ x).re := by
      have h := (neg_le_abs (ψ x).re).trans (Complex.abs_re_le_norm (ψ x))
      rw [AddChar.norm_apply] at h
      linarith
    have h1 : -‖charSum A ψ‖ ^ 4 ≤ ‖charSum A ψ‖ ^ 4 * (ψ x).re := by
      nlinarith [pow_nonneg (norm_nonneg (charSum A ψ)) 4]
    have h2 : -((Fintype.card G : ℝ) * ‖charSum A ψ‖ ^ 2 * ‖charSum A ψ‖ ^ 2) ≤
        (Fintype.card G : ℝ) * (‖charSum A ψ‖ ^ 4 * (ψ x).re) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card G)]
    nlinarith [sq_nonneg ‖charSum A ψ‖]
  calc -((Fintype.card G : ℝ) * (#A : ℝ) ^ 4 - (#A : ℝ) ^ 5)
      = -(#A : ℝ) ^ 3 * (∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖charSum A ψ‖ ^ 2) := by
        rw [sum_erase_zero_norm_charSum_sq]; ring
    _ ≤ ∑ ψ ∈ (univ.erase (0 : AddChar G ℂ)) \ R, -(#A : ℝ) ^ 3 * ‖charSum A ψ‖ ^ 2 := by
        simp only [mul_sum, neg_mul, sum_neg_distrib, neg_le_neg_iff]
        exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ by positivity
    _ ≤ ∑ ψ ∈ (univ.erase (0 : AddChar G ℂ)) \ R,
          (Fintype.card G : ℝ) * (‖charSum A ψ‖ ^ 4 * (ψ x).re) := sum_le_sum hterm

/-- **Bogolyubov's lemma in a finite abelian group**: for every nonempty `A ⊆ G`, there is a set
`R` of characters with `|R| · |A|² < |G|²` such that every `x ∈ G` with `Re ψ(x) ≥ 0` for all
`ψ ∈ R` lies in `A + A - A - A`. -/
theorem exists_bohr_subset_add_sub {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) :
    ∃ R : Finset (AddChar G ℂ), #R * #A ^ 2 < Fintype.card G ^ 2 ∧
      ∀ x : G, (∀ ψ ∈ R, 0 ≤ (ψ x).re) → x ∈ A + A - A - A := by
  classical
  let R : Finset (AddChar G ℂ) :=
    univ.filter fun ψ ↦ ψ ≠ 0 ∧ (#A : ℝ) ^ 3 < Fintype.card G * ‖charSum A ψ‖ ^ 2
  refine ⟨R, bohr_rank_lt A hA R (by simp [R]) fun ψ hψ ↦ (mem_filter.mp hψ).2.2, ?_⟩
  intro x hx
  by_contra hnx
  have hre := congrArg Complex.re (sum_norm_charSum_pow_four_mul_eq_zero A hnx)
  have hre_eq : (∑ ψ : AddChar G ℂ, (‖charSum A ψ‖ : ℂ) ^ 4 * ψ (-x)).re =
      ∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 4 * (ψ x).re := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun ψ _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, AddChar.map_neg_eq_conj, Complex.conj_re]
  have hre' : ∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 4 * (ψ x).re = 0 := by
    rw [← hre_eq, hre, Complex.zero_re]
  have h0 : ‖charSum A (0 : AddChar G ℂ)‖ ^ 4 * ((0 : AddChar G ℂ) x).re = (#A : ℝ) ^ 4 := by
    rw [charSum_zero, Complex.norm_natCast, AddChar.zero_apply, Complex.one_re, mul_one]
  have hR_nonneg :
      0 ≤ ∑ ψ ∈ R, (Fintype.card G : ℝ) * (‖charSum A ψ‖ ^ 4 * (ψ x).re) :=
    sum_nonneg fun ψ hψ ↦
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg _) 4) (hx ψ hψ))
  have hRest : -((Fintype.card G : ℝ) * (#A : ℝ) ^ 4 - (#A : ℝ) ^ 5) ≤
      ∑ ψ ∈ (univ.erase (0 : AddChar G ℂ)) \ R,
        (Fintype.card G : ℝ) * (‖charSum A ψ‖ ^ 4 * (ψ x).re) := by
    refine sum_sdiff_bohr_lower A R x fun ψ hψ ↦ ?_
    have hψne : ψ ≠ 0 := (mem_erase.mp (mem_sdiff.mp hψ).1).1
    have hψnR : ¬(ψ ∈ univ ∧ ψ ≠ 0 ∧ (#A : ℝ) ^ 3 < Fintype.card G * ‖charSum A ψ‖ ^ 2) := by
      simpa only [R, mem_filter] using (mem_sdiff.mp hψ).2
    exact not_lt.mp fun hlt ↦ hψnR ⟨mem_univ ψ, hψne, hlt⟩
  have hsplit : (Fintype.card G : ℝ) * ∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 4 * (ψ x).re =
      (Fintype.card G : ℝ) * (#A : ℝ) ^ 4 +
        ∑ ψ ∈ R, (Fintype.card G : ℝ) * (‖charSum A ψ‖ ^ 4 * (ψ x).re) +
        ∑ ψ ∈ (univ.erase (0 : AddChar G ℂ)) \ R,
          (Fintype.card G : ℝ) * (‖charSum A ψ‖ ^ 4 * (ψ x).re) := by
    have hRsub : R ⊆ univ.erase (0 : AddChar G ℂ) := fun ψ hψ ↦
      mem_erase.mpr ⟨(mem_filter.mp hψ).2.1, mem_univ _⟩
    rw [← add_sum_erase _ _ (mem_univ (0 : AddChar G ℂ)), h0, mul_add, mul_sum,
      ← sum_sdiff hRsub, add_comm (∑ ψ ∈ _ \ R, _), add_assoc]
  rw [hre', mul_zero] at hsplit
  have hApos : (0 : ℝ) < (#A : ℝ) ^ 5 := pow_pos (Nat.cast_pos.mpr hA.card_pos) 5
  linarith

end Finset
