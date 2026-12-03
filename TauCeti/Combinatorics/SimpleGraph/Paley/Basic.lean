/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Fin.Tuple.Embedding
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Paley graphs

The Paley graph `TauCeti.paleyGraph F` of a field `F` has the elements of `F` as vertices, two
distinct elements `x`, `y` being adjacent when `x - y` or `y - x` is a square (Mathlib's
`SimpleGraph.fromRel` of the relation "`x - y` is a square"). When `-1` is a square, which for a
finite field with `q` elements means `q ≢ 3 (mod 4)`, the two conditions agree, and `x ~ y` exactly
when `x - y` is a nonzero square. For a finite field with `-1` not a square, one of `x - y`,
`y - x` is always a square, and the Paley graph is complete.

Translations and multiplications by nonzero squares are automorphisms of the Paley graph of every
field. For a finite field with `q ≡ 1 (mod 4)` elements, the quadratic character `η` turns the
combinatorics of the graph into character sums: `x ~ y` exactly when `η(x - y) = 1`, every vertex
has `(q - 1)/2` neighbours since `∑ η = 0`, and two distinct vertices `x`, `y` have
`(q - 3 - 2 η(x - y))/4` common neighbours, since the autocorrelation `∑_z η(z - x) η(z - y)` of
`η` is `-1`. So the Paley graph is strongly regular with parameters
`(q, (q - 1)/2, (q - 5)/4, (q - 1)/4)`. Multiplication by a non-square maps it onto its complement,
and its automorphisms act transitively on ordered pairs of adjacent vertices.

Statements about finite fields take `[Finite F]`, with `q = Nat.card F`, and read `F` as a
`Fintype` through `Fintype.ofFinite`, which is how `SimpleGraph.IsSRGWith` and the quadratic
character are evaluated.

## Main definitions

* `TauCeti.paleyGraph`: the Paley graph of a field.
* `TauCeti.paleyGraphAddRight`, `TauCeti.paleyGraphMulLeft`: translation by an element and
  multiplication by a nonzero square, as automorphisms of the Paley graph.

## Main results

* `TauCeti.paleyGraph_adj_iff_of_isSquare_neg_one`: when `-1` is a square, `x ~ y` exactly when
  `x ≠ y` and `x - y` is a square.
* `TauCeti.paleyGraph_eq_top`: for a finite field in which `-1` is not a square, the Paley graph
  is complete.
* `TauCeti.paleyGraph_adj_iff_quadraticChar_eq_one`: in a finite field in which `-1` is a square,
  for instance when `q ≡ 1 (mod 4)`, `x ~ y` exactly when `η(x - y) = 1`.
* `TauCeti.paleyGraph_isSRGWith`: for `q ≡ 1 (mod 4)`, the Paley graph is strongly regular with
  parameters `(q, (q - 1)/2, (q - 5)/4, (q - 1)/4)`.
* `TauCeti.exists_iso_compl_mul`: for `q ≡ 1 (mod 4)` and a non-square `c`, multiplication by `c`
  is an isomorphism from the Paley graph onto its complement.
* `TauCeti.exists_iso_apply_eq_apply_eq`: for every finite field, any ordered pair of adjacent
  vertices is mapped onto any other by an automorphism of the Paley graph.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §9.1,
  Examples (v) and (viii) and Proposition 9.1.1, pp. 113–114.
* A. Bonato, *The search for n-e.c. graphs*, Contributions to Discrete Mathematics 4 (2009), §3
  and Theorem 3, p. 6.
* C. Godsil, *Association Schemes*, lecture notes, 2010, §10.2, pp. 100–102.
-/

public section

open Finset SimpleGraph

namespace TauCeti

/-- The **Paley graph** of a field `F`: two distinct elements `x`, `y` are adjacent when `x - y`
or `y - x` is a square. When `-1` is a square in `F`, for instance in a finite field with
`q ≡ 1 (mod 4)` elements, this says that `x - y` is a nonzero square. -/
def paleyGraph (F : Type*) [Field F] : SimpleGraph F :=
  SimpleGraph.fromRel fun x y ↦ IsSquare (x - y)

/-- Adjacency in the Paley graph of a finite field is decidable, since squares in a finite field
are. -/
noncomputable instance instDecidableRelPaleyGraphAdj (F : Type*) [Field F] [Finite F]
    [DecidableEq F] : DecidableRel (paleyGraph F).Adj :=
  haveI := Fintype.ofFinite F
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (IsSquare (x - y) ∨ IsSquare (y - x))))

section Field

variable {F : Type*} [Field F] {x y : F}

/-- Two elements are adjacent in the Paley graph when they are distinct and one of their two
differences is a square. -/
@[simp]
theorem paleyGraph_adj :
    (paleyGraph F).Adj x y ↔ x ≠ y ∧ (IsSquare (x - y) ∨ IsSquare (y - x)) :=
  Iff.rfl

/-- When `-1` is a square, two elements are adjacent in the Paley graph exactly when they are
distinct and their difference is a square. -/
theorem paleyGraph_adj_iff_of_isSquare_neg_one (h : IsSquare (-1 : F)) :
    (paleyGraph F).Adj x y ↔ x ≠ y ∧ IsSquare (x - y) := by
  have : IsSquare (y - x) ↔ IsSquare (x - y) := by
    constructor <;> intro hs <;> simpa [neg_sub] using h.mul hs
  rw [paleyGraph_adj, this, or_self]

/-- Multiplication by a nonzero square preserves adjacency in the Paley graph. -/
theorem paleyGraph_adj_mul_left {s : F} (hs : IsSquare s) (hs₀ : s ≠ 0) :
    (paleyGraph F).Adj (s * x) (s * y) ↔ (paleyGraph F).Adj x y := by
  have key (a : F) : IsSquare (s * a) ↔ IsSquare a := by
    refine ⟨fun h ↦ ?_, hs.mul⟩
    simpa [hs₀] using (hs.inv).mul h
  simp only [paleyGraph_adj, ← mul_sub, key, ne_eq, mul_right_inj' hs₀]

variable (F) in
/-- Translation by `b` as an automorphism of the Paley graph. -/
def paleyGraphAddRight (b : F) : paleyGraph F ≃g paleyGraph F where
  toEquiv := Equiv.addRight b
  map_rel_iff' := by simp

@[simp]
theorem paleyGraphAddRight_apply (b x : F) : paleyGraphAddRight F b x = x + b :=
  (rfl)

variable (F) in
/-- Multiplication by a nonzero square `s` as an automorphism of the Paley graph. -/
def paleyGraphMulLeft (s : F) (hs : IsSquare s) (hs₀ : s ≠ 0) : paleyGraph F ≃g paleyGraph F where
  toEquiv := Equiv.mulLeft₀ s hs₀
  map_rel_iff' := paleyGraph_adj_mul_left hs hs₀

@[simp]
theorem paleyGraphMulLeft_apply (s : F) (hs : IsSquare s) (hs₀ : s ≠ 0) (x : F) :
    paleyGraphMulLeft F s hs hs₀ x = s * x :=
  (rfl)

end Field

section FiniteField

variable {F : Type*} [Field F] [Finite F]

/-- In a finite field in which `-1` is not a square, the Paley graph is complete: for `x ≠ y`, one
of `x - y` and `y - x = -(x - y)` is a square. -/
theorem paleyGraph_eq_top (h : ¬IsSquare (-1 : F)) : paleyGraph F = ⊤ := by
  classical
  have := Fintype.ofFinite F
  have hF : ringChar F ≠ 2 := fun h2 ↦ h (FiniteField.isSquare_of_char_two h2 _)
  ext x y
  simp only [paleyGraph_adj, top_adj, and_iff_left_iff_imp]
  intro hxy
  rw [← quadraticChar_neg_one_iff_not_isSquare] at h
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hneg : quadraticChar F (y - x) = -quadraticChar F (x - y) := by
    rw [← neg_sub, ← neg_one_mul, map_mul, h, neg_one_mul]
  rcases quadraticChar_dichotomy hne with h1 | h1
  · exact .inl ((quadraticChar_one_iff_isSquare hne).mp h1)
  · refine .inr ((quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy.symm)).mp ?_)
    rw [hneg, h1, neg_neg]

/-- **Arc-transitivity.** For every finite field, if `u ~ v` and `u' ~ v'` in the Paley graph,
some automorphism of the Paley graph maps `u` to `u'` and `v` to `v'`. When `-1` is a square, the
map `x ↦ s (x - u) + u'` with `s = (v' - u') / (v - u)` a nonzero square does this; otherwise the
graph is complete and a suitable permutation does. -/
theorem exists_iso_apply_eq_apply_eq {u v u' v' : F} (h : (paleyGraph F).Adj u v)
    (h' : (paleyGraph F).Adj u' v') :
    ∃ e : paleyGraph F ≃g paleyGraph F, e u = u' ∧ e v = v' := by
  classical
  by_cases hsq : IsSquare (-1 : F)
  · obtain ⟨hvu, hs⟩ := (paleyGraph_adj_iff_of_isSquare_neg_one hsq).mp h.symm
    obtain ⟨hvu', hs'⟩ := (paleyGraph_adj_iff_of_isSquare_neg_one hsq).mp h'.symm
    rw [ne_eq, ← sub_eq_zero] at hvu hvu'
    set s := (v' - u') / (v - u)
    have hs : IsSquare s := hs'.div hs
    have hs₀ : s ≠ 0 := div_ne_zero hvu' hvu
    refine ⟨(paleyGraphAddRight F (-u)).trans
      ((paleyGraphMulLeft F s hs hs₀).trans (paleyGraphAddRight F u')), ?_, ?_⟩
    · simp
    · simp only [RelIso.trans_apply, paleyGraphAddRight_apply, paleyGraphMulLeft_apply,
        ← sub_eq_add_neg, s, div_mul_cancel₀ _ hvu, sub_add_cancel]
  · -- The graph is complete, and every permutation is an automorphism.
    have htop := paleyGraph_eq_top hsq
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Function.Embedding.embFinTwo h.ne)
      (Function.Embedding.embFinTwo h'.ne) (Function.Embedding.injective _)
      (Function.Embedding.injective _)
    exact ⟨⟨σ, by simp [htop, σ.injective.ne_iff]⟩, hσ 0, hσ 1⟩

variable [DecidableEq F]

attribute [local instance] Fintype.ofFinite

/-- In a finite field in which `-1` is a square, for instance one with `q ≡ 1 (mod 4)` elements,
two elements are adjacent in the Paley graph exactly when the quadratic character of their
difference is `1`; this forces them to be distinct. -/
theorem paleyGraph_adj_iff_quadraticChar_eq_one (h : IsSquare (-1 : F)) {x y : F} :
    (paleyGraph F).Adj x y ↔ quadraticChar F (x - y) = 1 := by
  rw [paleyGraph_adj_iff_of_isSquare_neg_one h]
  constructor
  · rintro ⟨hxy, hs⟩
    exact (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy)).mpr hs
  · intro hx
    have hxy : x - y ≠ 0 := fun h0 ↦ by simp [h0] at hx
    exact ⟨sub_ne_zero.mp hxy, (quadraticChar_one_iff_isSquare hxy).mp hx⟩

omit [DecidableEq F] in
/-- **Self-complementarity.** For `q ≡ 1 (mod 4)` and a non-square `c`, multiplication by `c` is
an isomorphism from the Paley graph onto its complement, since `η(c (x - y)) = -η(x - y)`. -/
theorem exists_iso_compl_mul (hF : Nat.card F % 4 = 1) {c : F} (hc : ¬IsSquare c) :
    ∃ e : paleyGraph F ≃g (paleyGraph F)ᶜ, ∀ x, e x = c * x := by
  classical
  have hsq : IsSquare (-1 : F) :=
    FiniteField.isSquare_neg_one_iff.mpr (by simp [← Nat.card_eq_fintype_card, hF])
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact hc .zero
  refine ⟨⟨Equiv.mulLeft₀ c hc₀, fun {x y} ↦ ?_⟩, fun _ ↦ rfl⟩
  rw [← quadraticChar_neg_one_iff_not_isSquare] at hc
  simp only [Equiv.mulLeft₀_apply, compl_adj, paleyGraph_adj_iff_quadraticChar_eq_one hsq, ne_eq,
    mul_right_inj' hc₀]
  rw [← mul_sub, map_mul, hc]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rcases quadraticChar_dichotomy (sub_ne_zero.mpr hxy) with h | h <;> simp [h, hxy]

/-- The indicator of `η(a) = 1` is `(1 + η(a) - [a = 0]) / 2`, since `η` takes the values `±1` away
from `0`. -/
private theorem two_mul_ite_quadraticChar_eq_one (a : F) :
    2 * (if quadraticChar F a = 1 then 1 else 0 : ℤ) =
      1 + quadraticChar F a - if a = 0 then 1 else 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h, ha]

/-- In odd characteristic with `-1` a square, twice the number of neighbours of `x` in the Paley
graph is `q - 1`, counted in `ℤ` through the quadratic character. -/
private theorem two_mul_card_neighbors (hsq : IsSquare (-1 : F)) (hF2 : ringChar F ≠ 2) (x : F) :
    2 * (#{z | (paleyGraph F).Adj x z} : ℤ) = Nat.card F - 1 := by
  simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    paleyGraph_adj_iff_quadraticChar_eq_one hsq, mul_sum, two_mul_ite_quadraticChar_eq_one,
    sum_sub_distrib, sum_add_distrib, sub_eq_zero, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
  rw [show ∑ z : F, quadraticChar F (x - z) = 0 from
    (Equiv.sum_comp (Equiv.subLeft x) _).trans (quadraticChar_sum_zero hF2)]
  ring

/-- In odd characteristic with `-1` a square, for distinct `x`, `y`, four times the number of
common neighbours of `x` and `y` in the Paley graph is `q - 3 - 2 η(x - y)`. -/
private theorem four_mul_card_commonNeighbors (hsq : IsSquare (-1 : F)) (hF2 : ringChar F ≠ 2)
    {x y : F} (hxy : x ≠ y) :
    4 * (Fintype.card ((paleyGraph F).commonNeighbors x y) : ℤ) =
      Nat.card F - 3 - 2 * quadraticChar F (x - y) := by
  rw [← Set.toFinset_card, show ((paleyGraph F).commonNeighbors x y).toFinset =
    ({z | (paleyGraph F).Adj x z ∧ (paleyGraph F).Adj y z} : Finset F) by
      ext; simp [mem_commonNeighbors]]
  have hη : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
  have hsymm (a b : F) : quadraticChar F (a - b) = quadraticChar F (b - a) := by
    rw [← neg_sub, ← neg_one_mul, map_mul, hη, one_mul]
  have hsum (a : F) : ∑ z : F, quadraticChar F (z - a) = 0 :=
    (Equiv.sum_comp (Equiv.subRight a) _).trans (quadraticChar_sum_zero hF2)
  have hcorr : ∑ z : F, quadraticChar F (z - x) * quadraticChar F (z - y) = -1 := by
    simpa [sub_eq_add_neg, hxy] using sum_quadraticChar_add_mul_add hF2 (-x) (-y)
  simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    paleyGraph_adj_iff_quadraticChar_eq_one hsq, hsymm x, hsymm y, ite_and, mul_sum]
  -- Each summand is `(1 + η(z - x) - [z = x]) (1 + η(z - y) - [z = y])`, expanded.
  have hterm (z : F) :
      4 * (if quadraticChar F (z - x) = 1 then if quadraticChar F (z - y) = 1 then 1 else 0
        else 0 : ℤ) =
        1 + quadraticChar F (z - x) + quadraticChar F (z - y) +
          quadraticChar F (z - x) * quadraticChar F (z - y) -
          (if z = x then 1 + quadraticChar F (x - y) else 0) -
          (if z = y then 1 + quadraticChar F (y - x) else 0) := by
    have h4 : 4 * (if quadraticChar F (z - x) = 1 then if quadraticChar F (z - y) = 1 then 1 else 0
        else 0 : ℤ) = (2 * if quadraticChar F (z - x) = 1 then 1 else 0) *
          (2 * if quadraticChar F (z - y) = 1 then 1 else 0) := by
      split_ifs <;> norm_num
    rw [h4, two_mul_ite_quadraticChar_eq_one, two_mul_ite_quadraticChar_eq_one]
    by_cases hzx : z = x
    · subst hzx
      simp [hxy]
    · by_cases hzy : z = y
      · subst hzy
        simp [hzx]
      · simp [sub_eq_zero, hzx, hzy]
        ring
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hsum, hcorr,
    sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, ← hsymm x y]
  ring

/-- **The Paley graph is strongly regular.** For a finite field with `q ≡ 1 (mod 4)` elements,
the Paley graph is strongly regular with parameters `(q, (q - 1)/2, (q - 5)/4, (q - 1)/4)`. -/
theorem paleyGraph_isSRGWith (hF : Nat.card F % 4 = 1) :
    (paleyGraph F).IsSRGWith (Nat.card F) ((Nat.card F - 1) / 2)
      ((Nat.card F - 5) / 4) ((Nat.card F - 1) / 4) := by
  have hsq : IsSquare (-1 : F) :=
    FiniteField.isSquare_neg_one_iff.mpr (by simp [← Nat.card_eq_fintype_card, hF])
  have hF2 : ringChar F ≠ 2 :=
    FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hF))
  refine ⟨Nat.card_eq_fintype_card.symm, fun x ↦ ?_, fun x y hxy ↦ ?_, fun x y hne hxy ↦ ?_⟩
  · have h := two_mul_card_neighbors hsq hF2 x
    rw [← neighborFinset_eq_filter, card_neighborFinset_eq_degree] at h
    have := Nat.card_pos (α := F)
    omega
  · have h := four_mul_card_commonNeighbors hsq hF2 hxy.ne
    rw [(paleyGraph_adj_iff_quadraticChar_eq_one hsq).mp hxy] at h
    omega
  · have h := four_mul_card_commonNeighbors hsq hF2 hne
    rw [(quadraticChar_dichotomy (sub_ne_zero.mpr hne)).resolve_left
      ((paleyGraph_adj_iff_quadraticChar_eq_one hsq).not.mp hxy)] at h
    omega

end FiniteField

end TauCeti
