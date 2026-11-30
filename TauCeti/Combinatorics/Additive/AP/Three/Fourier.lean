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

* `Finset.threeAPCount_def`: defining formula for `threeAPCount`.
* `Finset.card_le_threeAPCount`: `#A ≤ threeAPCount A` via the trivial triples `(a, a, a)`.
* `ThreeAPFree.threeAPCount_eq_card` and `Finset.threeAPCount_eq_card_iff`: `threeAPCount A = #A`
  characterizes `ThreeAPFree` sets in left-cancellative additive monoids.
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

/-- The number of triples `(x, y, z) ∈ A³` with `x + z = y + y`, trivial ones included; when `G`
is an additive commutative group, this equals the number of pairs `(x, d)` with
`x, x + d, x + d + d ∈ A`. -/
def threeAPCount {G : Type*} [Add G] [DecidableEq G] (A : Finset G) : ℕ :=
  #{t ∈ A ×ˢ A ×ˢ A | t.1 + t.2.2 = t.2.1 + t.2.1}

/-- Defining formula for `Finset.threeAPCount`. -/
theorem threeAPCount_def {G : Type*} [Add G] [DecidableEq G] (A : Finset G) :
    threeAPCount A = #{t ∈ A ×ˢ A ×ˢ A | t.1 + t.2.2 = t.2.1 + t.2.1} := by
  rfl

private theorem mem_threeAPFilter_iff {G : Type*} [Add G] [DecidableEq G] {A : Finset G}
    {t : G × G × G} :
    t ∈ ({t ∈ A ×ˢ A ×ˢ A | t.1 + t.2.2 = t.2.1 + t.2.1}) ↔
      t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 + t.2.2 = t.2.1 + t.2.1 := by
  simp only [mem_filter, mem_product, and_assoc]

private theorem diag_subset_threeAPFilter {G : Type*} [Add G] [DecidableEq G] (A : Finset G) :
    A.image (fun x ↦ (x, x, x)) ⊆ {t ∈ A ×ˢ A ×ˢ A | t.1 + t.2.2 = t.2.1 + t.2.1} := by
  intro t ht
  rcases mem_image.mp ht with ⟨x, hx, rfl⟩
  exact mem_threeAPFilter_iff.mpr ⟨hx, hx, hx, rfl⟩

private theorem card_diag_eq {G : Type*} [DecidableEq G] (A : Finset G) :
    #(A.image fun x ↦ (x, x, x)) = #A :=
  card_image_of_injective A fun _ _ h ↦ (Prod.ext_iff.mp h).1

/-- Every element `a ∈ A` contributes the trivial progression `(a, a, a)` to `threeAPCount A`. -/
theorem card_le_threeAPCount {G : Type*} [Add G] [DecidableEq G] (A : Finset G) :
    #A ≤ threeAPCount A := by
  rw [threeAPCount_def, ← card_diag_eq A]
  exact card_le_card (diag_subset_threeAPFilter A)

/-- A `ThreeAPFree` subset of a left-cancellative additive monoid has only trivial three-term
progressions, so `threeAPCount A = #A`. -/
theorem _root_.ThreeAPFree.threeAPCount_eq_card {G : Type*} [AddMonoid G] [IsLeftCancelAdd G]
    [DecidableEq G] {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    threeAPCount A = #A := by
  rw [threeAPCount_def, ← card_diag_eq A]
  refine congrArg card (Subset.antisymm ?_ (diag_subset_threeAPFilter A))
  intro t ht
  obtain ⟨h1, h2, h3, hteq⟩ := mem_threeAPFilter_iff.mp ht
  have h12 : t.1 = t.2.1 := hA h1 h2 h3 hteq
  have h13 : t.2.2 = t.1 := add_left_cancel (hteq.trans (by rw [h12]))
  exact mem_image.mpr ⟨t.1, h1, Prod.ext rfl (Prod.ext h12 h13.symm)⟩

/-- In a left-cancellative additive monoid, `threeAPCount A = #A` if and only if `A` is free of
nontrivial three-term progressions. -/
theorem threeAPCount_eq_card_iff {G : Type*} [AddMonoid G] [IsLeftCancelAdd G] [DecidableEq G]
    (A : Finset G) :
    threeAPCount A = #A ↔ ThreeAPFree (A : Set G) := by
  refine ⟨fun hcount a ha b hb c hc habc ↦ ?_, fun hA ↦ hA.threeAPCount_eq_card⟩
  have hle : #{t ∈ A ×ˢ A ×ˢ A | t.1 + t.2.2 = t.2.1 + t.2.1} ≤
      #(A.image fun x ↦ (x, x, x)) := by
    rw [card_diag_eq, ← threeAPCount_def, hcount]
  have heq := eq_of_subset_of_card_le (diag_subset_threeAPFilter A) hle
  have hmem : (a, b, c) ∈ A.image (fun x ↦ (x, x, x)) := by
    rw [heq]
    exact mem_threeAPFilter_iff.mpr ⟨ha, hb, hc, habc⟩
  rcases mem_image.mp hmem with ⟨x, _, hx⟩
  have h1 := (Prod.ext_iff.mp hx).1
  have h2 := (Prod.ext_iff.mp (Prod.ext_iff.mp hx).2).1
  exact h1.symm.trans h2

/-- **The counting identity for three-term progressions**:
`|G| · N₃(A) = ∑ ψ, charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y))`. -/
theorem card_mul_threeAPCount {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    (Fintype.card G : ℂ) * threeAPCount A =
      ∑ ψ : AddChar G ℂ, charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y)) := by
  have hterm (ψ : AddChar G ℂ) :
      charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y)) =
        ∑ t ∈ A ×ˢ A ×ˢ A, ψ (t.1 + t.2.2 - (t.2.1 + t.2.1)) := by
    rw [charSum_def, sq]
    calc (∑ x ∈ A, ψ x) * (∑ x ∈ A, ψ x) * ∑ y ∈ A, ψ (-(y + y))
        = (∑ x ∈ A, ψ x) * ∑ p ∈ A ×ˢ A, ψ (-(p.1 + p.1)) * ψ p.2 := by
          rw [mul_assoc]
          congr 1
          rw [mul_comm, sum_mul_sum, ← sum_product']
      _ = ∑ t ∈ A ×ˢ A ×ˢ A, ψ (t.1 + t.2.2 - (t.2.1 + t.2.1)) := by
          rw [sum_mul_sum, ← sum_product']
          refine sum_congr rfl fun t _ ↦ ?_
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1
          abel
  simp_rw [hterm]
  rw [sum_sum_addChar_eq_card_mul_card_filter, threeAPCount_def]
  simp only [sub_eq_zero]

private def negDoubleChar {G : Type*} [AddGroup G] (ψ : AddChar G ℂ) : AddChar G ℂ where
  toFun y := ψ (-(y + y))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [neg_add_rev, AddChar.map_add_eq_mul]
    ring

@[simp]
private theorem negDoubleChar_apply {G : Type*} [AddGroup G] (ψ : AddChar G ℂ) (y : G) :
    negDoubleChar ψ y = ψ (-(y + y)) := by
  rfl

private theorem neg_re_charSum_mul_le {G : Type*} [AddGroup G] (A : Finset G)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖charSum A ψ‖ ≤ M)
    (ψ : AddChar G ℂ) :
    -(charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y))).re ≤ M * ‖charSum A ψ‖ ^ 2 := by
  have hchar : ∑ y ∈ A, ψ (-(y + y)) = charSum A (negDoubleChar ψ) := by
    rw [charSum_def]
    simp only [negDoubleChar_apply]
  rw [hchar]
  by_cases hφ : negDoubleChar ψ = 0
  · have h2 : 2 • ψ = 0 := by
      ext a
      have ha := DFunLike.congr_fun hφ a
      rw [negDoubleChar_apply, AddChar.zero_apply, AddChar.map_neg_eq_inv, inv_eq_one] at ha
      simpa [two_smul, AddChar.add_apply, ← AddChar.map_add_eq_mul] using ha
    have hsum : charSum A ψ = ((charSum A ψ).re : ℂ) := by
      apply Complex.ext
      · exact (Complex.ofReal_re _).symm
      · rw [Complex.ofReal_im, charSum_def, Complex.im_sum]
        exact sum_eq_zero fun a _ ↦ AddChar.im_apply_eq_zero_of_two_nsmul_eq_zero h2 a
    have hcard : charSum A (negDoubleChar ψ) = #A := by rw [hφ, charSum_zero]
    rw [hsum, hcard]
    norm_cast
    have hnonneg : 0 ≤ (charSum A ψ).re ^ 2 * #A := by positivity
    exact (neg_nonpos.mpr hnonneg).trans (by positivity)
  · have hle : ‖charSum A (negDoubleChar ψ)‖ ≤ M := hM (negDoubleChar ψ) hφ
    calc -(charSum A ψ ^ 2 * charSum A (negDoubleChar ψ)).re
        ≤ ‖charSum A ψ ^ 2 * charSum A (negDoubleChar ψ)‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ = ‖charSum A ψ‖ ^ 2 * ‖charSum A (negDoubleChar ψ)‖ := by rw [norm_mul, norm_pow]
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
    calc -∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
          (charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y))).re
        = ∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
            -(charSum A ψ ^ 2 * ∑ y ∈ A, ψ (-(y + y))).re := by rw [sum_neg_distrib]
      _ ≤ ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), M * ‖charSum A ψ‖ ^ 2 :=
          sum_le_sum fun ψ _ ↦ neg_re_charSum_mul_le A hM₀ hM ψ
      _ = M * ((Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2) := by
          rw [← mul_sum, sum_erase_zero_norm_charSum_sq]
      _ ≤ M * (Fintype.card G * #A) := by
          gcongr
          exact sub_le_self _ (sq_nonneg _)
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
  · simp
  have hM : (#A : ℝ) ^ 3 ≤ Fintype.card G * (#A + ‖charSum A ψ‖ * #A) := by
    have h := card_pow_three_le A (norm_nonneg (charSum A ψ))
      fun φ hφ ↦ hψ_max φ (mem_erase.mpr ⟨hφ, mem_univ φ⟩)
    rwa [hA.threeAPCount_eq_card] at h
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hAne.card_pos
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (#A : ℝ) ^ 2 ≤ Fintype.card G * (1 + ‖charSum A ψ‖) :=
    le_of_mul_le_mul_right (by linarith [hM]) hApos
  linarith [(div_le_iff₀' hGpos).mpr hsq]

end Finset
