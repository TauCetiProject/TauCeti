/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import TauCeti.Combinatorics.Additive.Fourier.CharSum

/-!
# Fourier counting of three-term arithmetic progressions

For a finite subset `A` of a finite abelian group `G`, `Finset.threeAPCount A` counts the triples
`(x, y, z) ∈ A³` with `x + z = y + y` (including the trivial triples `x = y = z`). Expressing the
indicator of `x + z - (y + y) = 0` via character orthogonality gives the counting identity, from
which an upper bound `M` on nontrivial character sums forces `|A|³ ≤ |G| (N₃(A) + M |A|)`.
Consequently, in a nontrivial finite abelian group, any `ThreeAPFree` subset `A` has a nontrivial
character sum of modulus at least `|A|² / |G| - 1`.

## Main definitions

* `Finset.threeAPCount`: the number of triples `(x, y, z) ∈ A³` with `x + z = y + y`.

## Main results

* `Finset.card_mul_threeAPCount`: `|G| · N₃(A) = ∑ ψ, charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y))`.
* `Finset.card_pow_three_le`: if `‖charSum A ψ‖ ≤ M` for all `ψ ≠ 0` and `0 ≤ M`, then
  `|A|³ ≤ |G| (N₃(A) + M |A|)`.
* `Finset.exists_ne_zero_norm_charSum_ge`: every `ThreeAPFree` subset `A` of a nontrivial finite
  abelian group has a nontrivial character `ψ` with `|A|² / |G| - 1 ≤ ‖charSum A ψ‖`.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Proposition 6.1.9, Lemma 6.2.4, and Lemma 6.2.6.
-/

public section

namespace Finset

/-- The number of triples `(x, y, z) ∈ A³` with `x + z = y + y`, trivial ones included;
equivalently the number of pairs `(x, d)` with `x, x + d, x + 2d ∈ A`. -/
@[expose] def threeAPCount {G : Type*} [Add G] [DecidableEq G] (A : Finset G) : ℕ :=
  #{t ∈ A ×ˢ A ×ˢ A | t.1 + t.2.2 = t.2.1 + t.2.1}

/-- **The counting identity for three-term progressions**:
`|G| · N₃(A) = ∑ ψ, charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y))`. -/
theorem card_mul_threeAPCount {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    (Fintype.card G : ℂ) * threeAPCount A =
      ∑ ψ : AddChar G ℂ, charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y)) := by
  have hterm (ψ : AddChar G ℂ) :
      charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y)) =
        ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ψ (x + z - (y + y)) := by
    rw [charSum, sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  simp_rw [hterm]
  rw [sum_comm]
  have hrhs : (∑ x ∈ A, ∑ ψ : AddChar G ℂ, ∑ y ∈ A, ∑ z ∈ A, ψ (x + z - (y + y))) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, if x + z = y + y then (Fintype.card G : ℂ) else 0 := by
    refine sum_congr rfl fun x _ ↦ sum_comm.trans (sum_congr rfl fun y _ ↦ ?_)
    rw [sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [hrhs]
  simp only [threeAPCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_product]
  simp_rw [sum_product]

private theorem neg_re_charSum_mul_le {G : Type*} [AddCommGroup G] [Finite G] (A : Finset G)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖charSum A ψ‖ ≤ M)
    (ψ : AddChar G ℂ) :
    -(charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y))).re ≤ M * ‖charSum A ψ‖ ^ 2 := by
  have hchar : ∑ y ∈ A, ψ (-(y + y)) = charSum A (-(2 • ψ)) := by
    rw [charSum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [AddChar.neg_apply, two_smul, AddChar.add_apply, ← AddChar.map_add_eq_mul, neg_add]
  rw [hchar]
  by_cases h2 : 2 • ψ = 0
  · have hreal : ∀ a : G, (ψ a).im = 0 := fun a ↦ by
      rw [← Complex.conj_eq_iff_im, ← AddChar.map_neg_eq_conj]
      have h2a : ψ (-(a + a)) = 1 := by
        have h2' := congrFun (congrArg (⇑) h2) (-a)
        simpa [two_smul, ← AddChar.map_add_eq_mul, neg_add] using h2'
      calc ψ (-a) = ψ a * ψ (-(a + a)) := by rw [← AddChar.map_add_eq_mul]; congr 1; abel
        _ = ψ a := by rw [h2a, mul_one]
    have hsum : charSum A ψ = ((charSum A ψ).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simp [charSum, Complex.im_sum, hreal]
    have hcard : charSum A (-(2 • ψ)) = #A := by simp [h2]
    rw [hsum, hcard]
    norm_cast
    have hnonneg : 0 ≤ (charSum A ψ).re ^ 2 * #A := by positivity
    exact (neg_nonpos.mpr hnonneg).trans (by positivity)
  · have hle : ‖charSum A (-(2 • ψ))‖ ≤ M := by
      simpa [charSum_neg] using hM (2 • ψ) h2
    calc -(charSum A ψ ^ 2 * charSum A (-(2 • ψ))).re
        ≤ ‖charSum A ψ ^ 2 * charSum A (-(2 • ψ))‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ = ‖charSum A ψ‖ ^ 2 * ‖charSum A (-(2 • ψ))‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖charSum A ψ‖ ^ 2 * M := by gcongr
      _ = M * ‖charSum A ψ‖ ^ 2 := mul_comm _ _

/-- **The counting lemma**: if every nontrivial character sum of `A` has modulus at most `M ≥ 0`,
then `|A|³ ≤ |G| (N₃(A) + M |A|)`. -/
theorem card_pow_three_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖charSum A ψ‖ ≤ M) :
    (#A : ℝ) ^ 3 ≤ Fintype.card G * (threeAPCount A + M * #A) := by
  have hre := congrArg Complex.re (card_mul_threeAPCount A)
  rw [← Nat.cast_mul, Complex.natCast_re, Nat.cast_mul, Complex.re_sum] at hre
  rw [← add_sum_erase _ _ (mem_univ (0 : AddChar G ℂ))] at hre
  have h0 : (charSum A (0 : AddChar G ℂ) ^ 2 * ∑ y ∈ A, (0 : AddChar G ℂ) (-(y + y))).re =
      (#A : ℝ) ^ 3 := by
    simp only [charSum_zero, AddChar.zero_apply, sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  rw [h0] at hre
  have hbound : -∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
      (charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y))).re ≤
      M * (Fintype.card G * #A) := by
    rw [← sum_neg_distrib, ← sum_norm_charSum_sq A, mul_sum]
    refine (sum_le_sum fun ψ _ ↦ neg_re_charSum_mul_le A hM₀ hM ψ).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun ψ _ _ ↦ by positivity
  linarith

/-- A set without nontrivial three-term progressions in a nontrivial finite abelian group has a
nontrivial character sum of modulus at least `|A|² / |G| - 1`. -/
theorem exists_ne_zero_norm_charSum_ge {G : Type*} [AddCommGroup G] [Fintype G] [Nontrivial G]
    (A : Finset G) (hA : ThreeAPFree (A : Set G)) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧ (#A : ℝ) ^ 2 / Fintype.card G - 1 ≤ ‖charSum A ψ‖ := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨ψ₁, hψ₁⟩ := AddChar.exists_apply_ne_zero.mpr hg
  have hne : (univ.erase (0 : AddChar G ℂ)).Nonempty :=
    ⟨ψ₁, mem_erase.mpr ⟨fun h ↦ hψ₁ (by simp [h]), mem_univ ψ₁⟩⟩
  obtain ⟨ψ, hψ_mem, hψ_max⟩ := (univ.erase (0 : AddChar G ℂ)).exists_max_image
    (fun φ ↦ ‖charSum A φ‖) hne
  have hψ : ψ ≠ 0 := (mem_erase.mp hψ_mem).1
  refine ⟨ψ, hψ, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [card_empty, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, zero_sub]
    linarith [norm_nonneg (charSum (∅ : Finset G) ψ)]
  have hcount : threeAPCount A = #A := by
    refine card_nbij' (fun t ↦ t.1) (fun a ↦ (a, a, a))
      (fun t ht ↦ (mem_product.mp (mem_filter.mp ht).1).1)
      (fun a ha ↦ mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨ha, ha⟩⟩, rfl⟩)
      (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨htmem, hteq⟩ := mem_filter.mp ht
    obtain ⟨h1, h23⟩ := mem_product.mp htmem
    obtain ⟨h2, h3⟩ := mem_product.mp h23
    have h12 : t.1 = t.2.1 := hA h1 h2 h3 hteq
    have h13 : t.2.2 = t.1 := add_left_cancel (hteq.trans (by rw [h12]))
    exact Prod.ext rfl (Prod.ext h12 h13.symm)
  have hM : (#A : ℝ) ^ 3 ≤ Fintype.card G * (#A + ‖charSum A ψ‖ * #A) := by
    have h := card_pow_three_le A (norm_nonneg (charSum A ψ))
      fun φ hφ ↦ hψ_max φ (mem_erase.mpr ⟨hφ, mem_univ φ⟩)
    rwa [hcount] at h
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hAne.card_pos
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (#A : ℝ) ^ 2 ≤ Fintype.card G * (1 + ‖charSum A ψ‖) :=
    le_of_mul_le_mul_right (by linarith [hM]) hApos
  linarith [(div_le_iff₀' hGpos).mpr hsq]

end Finset
