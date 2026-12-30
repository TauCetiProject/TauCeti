/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.GroupTheory.Coxeter.Matsumoto
public import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# The Demazure product of words and of elements

Let `cs : CoxeterSystem M W` be a Coxeter system. The **Demazure product** `δ(ω)` of a word
`ω = i₁ ⋯ iᵣ` in the simple reflections is the product of its letters in the *0-Hecke monoid*,
where a simple reflection that would shorten the element is absorbed instead of multiplied:

`δ([]) = 1`, and `δ(i :: ω) = δ(ω)` if `sᵢ` is a left descent of `δ(ω)`, `sᵢ δ(ω)` otherwise.

For a reduced word it is the ordinary product `s_{i₁} ⋯ s_{iᵣ}`. For an arbitrary word, reduced
or not, Demazure showed that the Bott–Samelson variety of the word maps onto the Schubert variety
of `δ(ω)`, and that the composite of the Demazure operators of the letters is the Demazure operator
of `δ(ω)`. This file proves the combinatorial side of both statements; no variety is constructed
here.

The combinatorial content of the first statement is the **subword characterization**: `δ(ω)` is
the greatest element, in the Bruhat order, among the products `π σ` of the subwords `σ` of `ω`,
and the Bruhat interval below `δ(ω)` consists exactly of those products
(`CoxeterSystem.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq`). For a reduced word this is
the subword property `CoxeterSystem.bruhatLE_iff_exists_sublist_wordProd_eq`. The second
statement is the universal property of the 0-Hecke monoid: generators of any monoid satisfying
the braid relations and `f i * f i = f i` have the same product along `ω` as along any reduced
word for `δ(ω)` (`CoxeterSystem.prod_map_eq_of_wordProd_eq_demazureProd`). It extends
Matsumoto's theorem `TauCeti.matsumoto` from reduced words to all words.

The Demazure product of a concatenation `ω ++ ω'` depends on the two parts only through `δ(ω)` and
`δ(ω')`, so it defines the **Demazure product of two elements**, `u ⋆ v = δ(ω ++ ω')` for any words
`ω`, `ω'` with `δ(ω) = u` and `δ(ω') = v` (`CoxeterSystem.demazureMul`). This is the product of
the 0-Hecke monoid on the set `W`: it is associative with unit `1`, `sᵢ ⋆ sᵢ = sᵢ`, and
`u ⋆ v = u v` exactly when lengths add. By the subword characterization, `u ⋆ v` is the greatest
element, in the Bruhat order, among the products `x y` with `x ≤ u` and `y ≤ v`; the product is
monotone in both factors. It is a length-additive multiple of each factor, `u ⋆ v = u y` with
`y ≤ v` and `ℓ(u y) = ℓ u + ℓ y`, so `ℓ(u ⋆ v) = ℓ u + ℓ(u⁻¹ (u ⋆ v))`. A standard parabolic
subgroup contains `u ⋆ v` exactly when it contains `u` and `v`, which says that the support of
`u ⋆ v` is the union of the supports of `u` and `v`, and the homomorphisms induced by maps of
index types, such as inclusions of standard parabolic subgroups and diagram automorphisms,
preserve the product. These are the properties of the Demazure product used by He to factor
elements of Iwahori–Weyl groups in the study of affine Deligne–Lusztig varieties.

## Main definitions

* `CoxeterSystem.demazureProd`: the Demazure product `δ(ω)` of a word `ω`.
* `CoxeterSystem.demazureMul`: the Demazure product `u ⋆ v` of two elements.

## Main results

* `CoxeterSystem.demazureProd_cons_of_isLeftDescent`,
  `CoxeterSystem.demazureProd_cons_of_not_isLeftDescent` and their right-hand counterparts
  `CoxeterSystem.demazureProd_append_singleton_of_isRightDescent`,
  `CoxeterSystem.demazureProd_append_singleton_of_not_isRightDescent`: the recursion on either end.
* `CoxeterSystem.demazureProd_eq_wordProd_of_isReduced`: on a reduced word, `δ(ω) = π ω`.
* `CoxeterSystem.exists_sublist_isReduced_wordProd_eq_demazureProd`: `δ(ω)` is spelled by a
  reduced subword of `ω`; hence `CoxeterSystem.length_demazureProd_le`, and
  `CoxeterSystem.length_demazureProd_eq_length_iff`: `ℓ(δ(ω)) = |ω|` exactly when `ω` is reduced.
* `CoxeterSystem.bruhatLE_demazureProd_of_sublist`: `δ` is monotone for the sublist order.
* `CoxeterSystem.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq`: **the subword
  characterization**, `u ≤ δ(ω)` exactly when some subword of `ω` spells `u`.
* `CoxeterSystem.demazureProd_reverse`: `δ(ω.reverse) = δ(ω)⁻¹`.
* `CoxeterSystem.mul_prod_map_eq_of_isLeftDescent`: a 0-Hecke generator `f i` is absorbed into
  the product along a reduced word whose element has `sᵢ` as a left descent.
* `CoxeterSystem.prod_map_eq_of_wordProd_eq_demazureProd`: **the universal property of the
  0-Hecke monoid**.
* `CoxeterSystem.demazureProd_append`: `δ(ω ++ ω') = δ(ω) ⋆ δ(ω')` for arbitrary words.
* `CoxeterSystem.one_demazureMul`, `CoxeterSystem.demazureMul_one`,
  `CoxeterSystem.demazureMul_assoc` and `CoxeterSystem.simple_demazureMul_simple_self`: the
  0-Hecke monoid laws; `CoxeterSystem.demazureMul_inv_rev`: `(u ⋆ v)⁻¹ = v⁻¹ ⋆ u⁻¹`.
* `CoxeterSystem.demazureMul_eq_mul_iff`: `u ⋆ v = u v` exactly when `ℓ(u v) = ℓ u + ℓ v`.
* `CoxeterSystem.mul_demazureMul_of_length_mul`: `(u v) ⋆ w = u ⋆ (v ⋆ w)` when
  `ℓ(u v) = ℓ u + ℓ v`.
* `CoxeterSystem.bruhatLE_demazureMul_iff` and `CoxeterSystem.eq_demazureMul_iff`: **`u ⋆ v` is
  the greatest product `x y` with `x ≤ u` and `y ≤ v`**; `CoxeterSystem.demazureMul_mono`: it is
  monotone in both factors.
* `CoxeterSystem.exists_bruhatLE_demazureMul_eq_mul_right` and
  `CoxeterSystem.length_demazureMul`: `u ⋆ v = u y` with `y ≤ v` and lengths adding, so
  `ℓ(u ⋆ v) = ℓ u + ℓ(u⁻¹ (u ⋆ v))`.
* `CoxeterSystem.demazureMul_mem_parabolic_iff`: **the support of `u ⋆ v` is the union of the
  supports of `u` and `v`**.
* `CoxeterSystem.parabolicHom_demazureMul`: the homomorphisms `CoxeterSystem.parabolicHom`
  induced by maps of index types, among them the inclusions of standard parabolic subgroups,
  preserve the Demazure product; in particular so do diagram automorphisms
  (`CoxeterSystem.diagramAut_demazureMul`).
* `CoxeterSystem.map_demazureMul_of_injective`: so do the injective homomorphisms that send simple
  reflections to simple reflections.

## References

* M. Demazure, *Désingularisation des variétés de Schubert généralisées*, Ann. Sci. École
  Norm. Sup. (4) 7 (1974).
* A. Knutson, E. Miller, *Subword complexes in Coxeter groups*, Adv. Math. 184 (2004), 161–176,
  Section 3.
* U. Görtz, X. He, *Dimension of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5 (the Demazure product of two elements and its support).
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "ℓ " => cs.length
local prefix:100 "π " => cs.wordProd

open scoped Classical in
/-- The **Demazure product** of a word `ω` in the simple reflections: the product of its letters
in the 0-Hecke monoid. Reading the word from the right, a letter `i` multiplies the product `w`
of the letters after it on the left by `sᵢ`, unless `sᵢ` is a left descent of `w`, in which case
`w` is kept. -/
noncomputable def demazureProd (ω : List B) : W :=
  ω.foldr (fun i w ↦ if cs.IsLeftDescent w i then w else cs.simple i * w) 1

@[simp]
theorem demazureProd_nil : cs.demazureProd [] = 1 :=
  (rfl)

/-- A letter `i` is absorbed when `sᵢ` is a left descent of the Demazure product of the rest. -/
@[simp]
theorem demazureProd_cons_of_isLeftDescent {i : B} {ω : List B}
    (h : cs.IsLeftDescent (cs.demazureProd ω) i) :
    cs.demazureProd (i :: ω) = cs.demazureProd ω := by
  classical
  simp only [demazureProd, List.foldr_cons] at h ⊢
  simp [h]

/-- A letter `i` multiplies on the left when `sᵢ` is not a left descent of the Demazure product of
the rest. -/
@[simp]
theorem demazureProd_cons_of_not_isLeftDescent {i : B} {ω : List B}
    (h : ¬cs.IsLeftDescent (cs.demazureProd ω) i) :
    cs.demazureProd (i :: ω) = cs.simple i * cs.demazureProd ω := by
  classical
  simp only [demazureProd, List.foldr_cons] at h ⊢
  simp [h]

@[simp]
theorem demazureProd_singleton (i : B) : cs.demazureProd [i] = cs.simple i := by
  rw [cs.demazureProd_cons_of_not_isLeftDescent (by simpa using cs.not_isLeftDescent_one i),
    demazureProd_nil, mul_one]

/-- The first letter of a word is always a left descent of its Demazure product. -/
theorem isLeftDescent_demazureProd_cons (i : B) (ω : List B) :
    cs.IsLeftDescent (cs.demazureProd (i :: ω)) i := by
  by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
  · rwa [cs.demazureProd_cons_of_isLeftDescent h]
  · rwa [cs.demazureProd_cons_of_not_isLeftDescent h, cs.isLeftDescent_iff_not_isLeftDescent_mul,
      cs.simple_mul_simple_cancel_left]

/-- A repeated letter is absorbed: `δ(i i ω) = δ(i ω)`. -/
@[simp]
theorem demazureProd_cons_cons_self (i : B) (ω : List B) :
    cs.demazureProd (i :: i :: ω) = cs.demazureProd (i :: ω) :=
  cs.demazureProd_cons_of_isLeftDescent (cs.isLeftDescent_demazureProd_cons i ω)

/-- **The Demazure product of a reduced word is its product.** -/
theorem demazureProd_eq_wordProd_of_isReduced {ω : List B} (hω : cs.IsReduced ω) :
    cs.demazureProd ω = π ω := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have h : ¬cs.IsLeftDescent (cs.demazureProd ω) i := by
      rw [ih hω', cs.not_isLeftDescent_iff, ← cs.wordProd_cons, hω.eq, hω'.eq, List.length_cons]
    rw [cs.demazureProd_cons_of_not_isLeftDescent h, ih hω', cs.wordProd_cons]

/-- Reading a word `ω` letter by letter on the left of `δ(ω')` multiplies `δ(ω')` on the left by
the product of a subword `σ` of `ω`, adding the length of `σ`. -/
private theorem exists_sublist_demazureProd_append_eq_mul (ω ω' : List B) :
    ∃ σ : List B, σ.Sublist ω ∧ cs.demazureProd (ω ++ ω') = π σ * cs.demazureProd ω' ∧
      ℓ (cs.demazureProd (ω ++ ω')) = σ.length + ℓ (cs.demazureProd ω') := by
  induction ω with
  | nil => exact ⟨[], List.Sublist.slnil, by simp, by simp⟩
  | cons i ω ih =>
    obtain ⟨σ, hσω, hσ, hσℓ⟩ := ih
    rw [List.cons_append]
    by_cases hd : cs.IsLeftDescent (cs.demazureProd (ω ++ ω')) i
    · exact ⟨σ, hσω.cons i, by rw [cs.demazureProd_cons_of_isLeftDescent hd, hσ],
        by rw [cs.demazureProd_cons_of_isLeftDescent hd, hσℓ]⟩
    · refine ⟨i :: σ, hσω.cons_cons i, ?_, ?_⟩
      · rw [cs.demazureProd_cons_of_not_isLeftDescent hd, hσ, cs.wordProd_cons, mul_assoc]
      · rw [cs.demazureProd_cons_of_not_isLeftDescent hd, cs.not_isLeftDescent_iff.mp hd, hσℓ,
          List.length_cons]
        omega

/-- **The Demazure product is spelled by a reduced subword.** -/
theorem exists_sublist_isReduced_wordProd_eq_demazureProd (ω : List B) :
    ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = cs.demazureProd ω := by
  obtain ⟨σ, hσω, hσ, hℓ⟩ := cs.exists_sublist_demazureProd_append_eq_mul ω []
  simp only [List.append_nil, demazureProd_nil, mul_one, length_one, add_zero] at hσ hℓ
  exact ⟨σ, hσω, by rw [IsReduced, ← hσ, hℓ], hσ.symm⟩

/-- The Demazure product of a word is no longer than the word. -/
theorem length_demazureProd_le (ω : List B) : ℓ (cs.demazureProd ω) ≤ ω.length := by
  obtain ⟨σ, hσω, hσ, hσprod⟩ := cs.exists_sublist_isReduced_wordProd_eq_demazureProd ω
  rw [← hσprod, hσ.eq]
  exact hσω.length_le

/-- The Demazure product of a word has the length of the word exactly when the word is
reduced. -/
theorem length_demazureProd_eq_length_iff {ω : List B} :
    ℓ (cs.demazureProd ω) = ω.length ↔ cs.IsReduced ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [cs.demazureProd_eq_wordProd_of_isReduced h, h.eq]⟩
  obtain ⟨σ, hσω, hσ, hσprod⟩ := cs.exists_sublist_isReduced_wordProd_eq_demazureProd ω
  rw [← hσprod, hσ.eq] at h
  rwa [← hσω.eq_of_length h]

/-! ### The Bruhat order -/

/-- Prepending a letter moves the Demazure product up in the Bruhat order. -/
theorem bruhatLE_demazureProd_cons (i : B) (ω : List B) :
    cs.BruhatLE (cs.demazureProd ω) (cs.demazureProd (i :: ω)) := by
  by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
  · rw [cs.demazureProd_cons_of_isLeftDescent h]
  · rw [cs.demazureProd_cons_of_not_isLeftDescent h]
    exact (cs.bruhatStep_simple_mul i (by simp [cs.not_isLeftDescent_iff.mp h])).bruhatLE

/-- **The Demazure product is monotone for the sublist order.** -/
theorem bruhatLE_demazureProd_of_sublist {σ ω : List B} (h : σ.Sublist ω) :
    cs.BruhatLE (cs.demazureProd σ) (cs.demazureProd ω) := by
  induction h with
  | slnil => exact cs.bruhatLE_refl _
  | cons i _ ih => exact ih.trans (cs.bruhatLE_demazureProd_cons i _)
  | @cons_cons σ ω i _ ih =>
    -- `sᵢ` is a left descent of `δ(i ω) ≥ δ(ω) ≥ δ(σ)`, and `δ(i σ)` is `δ(σ)` or `sᵢ δ(σ)`.
    have hle := ih.trans (cs.bruhatLE_demazureProd_cons i ω)
    by_cases h : cs.IsLeftDescent (cs.demazureProd σ) i
    · rwa [cs.demazureProd_cons_of_isLeftDescent h]
    · rw [cs.demazureProd_cons_of_not_isLeftDescent h]
      exact hle.simple_mul_of_isLeftDescent i (cs.isLeftDescent_demazureProd_cons i ω)

/-- The product of a word lies below its Demazure product. -/
theorem bruhatLE_wordProd_demazureProd (ω : List B) :
    cs.BruhatLE (π ω) (cs.demazureProd ω) := by
  induction ω with
  | nil => exact cs.bruhatLE_refl _
  | cons i ω ih =>
    rw [cs.wordProd_cons]
    by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
    · rw [cs.demazureProd_cons_of_isLeftDescent h]
      exact ih.simple_mul_of_isLeftDescent i h
    · rw [cs.demazureProd_cons_of_not_isLeftDescent h]
      exact ih.simple_mul_of_not_isLeftDescent i h

/-- **The subword characterization of the Demazure product.** An element lies below `δ(ω)` in the
Bruhat order exactly when some subword of `ω`, reduced or not, spells it. Together with
`CoxeterSystem.exists_sublist_isReduced_wordProd_eq_demazureProd` this says that `δ(ω)` is the
greatest of the products of the subwords of `ω`. -/
theorem bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq {u : W} {ω : List B} :
    cs.BruhatLE u (cs.demazureProd ω) ↔ ∃ σ : List B, σ.Sublist ω ∧ π σ = u := by
  constructor
  · intro h
    obtain ⟨τ, hτω, hτ, hτprod⟩ := cs.exists_sublist_isReduced_wordProd_eq_demazureProd ω
    obtain ⟨σ, hστ, hσprod⟩ := (cs.bruhatLE_iff_exists_sublist_wordProd_eq hτ).mp (hτprod ▸ h)
    exact ⟨σ, hστ.trans hτω, hσprod⟩
  · rintro ⟨σ, hσω, rfl⟩
    exact (cs.bruhatLE_wordProd_demazureProd σ).trans (cs.bruhatLE_demazureProd_of_sublist hσω)

/-- **The Demazure product of the reversed word is the inverse.** -/
@[simp]
theorem demazureProd_reverse (ω : List B) :
    cs.demazureProd ω.reverse = (cs.demazureProd ω)⁻¹ := by
  -- Both sides have the same Bruhat lower set, the inverses of the subword products of `ω`.
  have key (u : W) : cs.BruhatLE u (cs.demazureProd ω.reverse) ↔
      cs.BruhatLE u (cs.demazureProd ω)⁻¹ := by
    rw [cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq, ← cs.bruhatLE_inv_iff, inv_inv,
      cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.reverse, by simpa using hσ.reverse, by simp⟩
    · rintro ⟨σ, hσ, hσprod⟩
      exact ⟨σ.reverse, hσ.reverse, by simp [hσprod]⟩
  exact ((key _).mp (cs.bruhatLE_refl _)).antisymm ((key _).mpr (cs.bruhatLE_refl _))

/-- Appending a letter is prepending it to the reversed word, up to inversion. -/
private theorem demazureProd_append_singleton_eq_inv (ω : List B) (i : B) :
    cs.demazureProd (ω ++ [i]) = (cs.demazureProd (i :: ω.reverse))⁻¹ := by
  rw [← demazureProd_reverse]
  simp

/-- A last letter `i` is absorbed when `sᵢ` is a right descent of the Demazure product of the
rest. -/
@[simp]
theorem demazureProd_append_singleton_of_isRightDescent {i : B} {ω : List B}
    (h : cs.IsRightDescent (cs.demazureProd ω) i) :
    cs.demazureProd (ω ++ [i]) = cs.demazureProd ω := by
  rw [← cs.isLeftDescent_inv_iff, ← demazureProd_reverse] at h
  rw [demazureProd_append_singleton_eq_inv, cs.demazureProd_cons_of_isLeftDescent h]
  simp

/-- A last letter `i` multiplies on the right when `sᵢ` is not a right descent of the Demazure
product of the rest. -/
@[simp]
theorem demazureProd_append_singleton_of_not_isRightDescent {i : B} {ω : List B}
    (h : ¬cs.IsRightDescent (cs.demazureProd ω) i) :
    cs.demazureProd (ω ++ [i]) = cs.demazureProd ω * cs.simple i := by
  rw [← cs.isLeftDescent_inv_iff, ← demazureProd_reverse] at h
  rw [demazureProd_append_singleton_eq_inv, cs.demazureProd_cons_of_not_isLeftDescent h]
  simp

/-! ### The universal property of the 0-Hecke monoid -/

/-- **A 0-Hecke generator absorbs into a product along a word it can start.** Let `f` assign to
each simple reflection an element of a monoid, satisfying the braid relations, and let
`f i * f i = f i`. If `ω` is a reduced word and `sᵢ` is a left descent of `π ω`, then
`f i * f(ω) = f(ω)`: some reduced word for `π ω` starts with `i`. -/
theorem mul_prod_map_eq_of_isLeftDescent {G : Type*} [Monoid G] (f : B → G)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)
    {i : B} (hidem : f i * f i = f i) {ω : List B} (hω : cs.IsReduced ω)
    (hi : cs.IsLeftDescent (π ω) i) : f i * (ω.map f).prod = (ω.map f).prod := by
  obtain ⟨σ, _, h⟩ := cs.exists_isReduced_prod_map_eq_mul_of_isLeftDescent f hbraid hω hi
  rw [h, ← mul_assoc, hidem]

/-- **The universal property of the 0-Hecke monoid.** Let `f` assign to each simple reflection
an element of a monoid, satisfying the braid relations and `f i * f i = f i`. Then the product of
`f` along an arbitrary word `ω` equals its product along any reduced word `σ` for the Demazure
product `δ(ω)`. For reduced `ω` this is Matsumoto's theorem `TauCeti.matsumoto`. -/
theorem prod_map_eq_of_wordProd_eq_demazureProd {G : Type*} [Monoid G] (f : B → G)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)
    (hidem : ∀ i, f i * f i = f i) {ω σ : List B} (hσ : cs.IsReduced σ)
    (h : π σ = cs.demazureProd ω) : (ω.map f).prod = (σ.map f).prod := by
  induction ω generalizing σ with
  | nil =>
    have hσnil : σ = [] := List.eq_nil_of_length_eq_zero (by
      rw [← hσ.eq, h, demazureProd_nil, length_one])
    simp [hσnil]
  | cons i ω ih =>
    obtain ⟨τ, hτ, hτprod⟩ := cs.exists_isReduced (cs.demazureProd ω)
    rw [List.map_cons, List.prod_cons, ih hτ hτprod.symm]
    by_cases hd : cs.IsLeftDescent (cs.demazureProd ω) i
    · -- `f i` is absorbed into the product along the reduced word `τ` for `δ(ω) = δ(i ω)`.
      rw [cs.demazureProd_cons_of_isLeftDescent hd] at h
      rw [cs.mul_prod_map_eq_of_isLeftDescent f hbraid (hidem i) hτ (hτprod ▸ hd),
        TauCeti.matsumoto cs f hbraid hτ hσ (by rw [h, hτprod])]
    · -- `i :: τ` is a reduced word for `sᵢ δ(ω) = δ(i ω)`.
      rw [cs.demazureProd_cons_of_not_isLeftDescent hd] at h
      have hiτ := cs.isReduced_cons_of_not_isLeftDescent hd hτ hτprod.symm
      rw [← List.prod_cons, ← List.map_cons,
        TauCeti.matsumoto cs f hbraid hiτ hσ (by rw [h, cs.wordProd_cons, hτprod])]

/-! ### The Demazure product of two elements -/

/-- The Demazure product of a concatenation depends on its second part only through the Demazure
product of that part. -/
private theorem demazureProd_append_congr_right {ω₁ ω₂ : List B}
    (h : cs.demazureProd ω₁ = cs.demazureProd ω₂) (ω : List B) :
    cs.demazureProd (ω ++ ω₁) = cs.demazureProd (ω ++ ω₂) := by
  simp only [demazureProd, List.foldr_append] at h ⊢
  rw [h]

/-- The Demazure product of a concatenation depends on its first part only through the Demazure
product of that part. -/
private theorem demazureProd_append_congr_left {ω₁ ω₂ : List B}
    (h : cs.demazureProd ω₁ = cs.demazureProd ω₂) (ω : List B) :
    cs.demazureProd (ω₁ ++ ω) = cs.demazureProd (ω₂ ++ ω) := by
  have h' : cs.demazureProd ω₁.reverse = cs.demazureProd ω₂.reverse := by simp [h]
  rw [← inv_inj, ← demazureProd_reverse, ← demazureProd_reverse, List.reverse_append,
    List.reverse_append, cs.demazureProd_append_congr_right h']

/-- The Demazure product of the chosen reduced word of `w` is `w`. -/
private theorem demazureProd_reducedWord (w : W) : cs.demazureProd (cs.reducedWord w) = w :=
  (cs.demazureProd_eq_wordProd_of_isReduced (cs.isReduced_reducedWord w)).trans
    (cs.wordProd_reducedWord w)

/-- Every element is the Demazure product of a word, for instance of any reduced word for it. -/
theorem demazureProd_surjective : Function.Surjective cs.demazureProd := fun w ↦
  ⟨cs.reducedWord w, cs.demazureProd_reducedWord w⟩

/-- The **Demazure product** `u ⋆ v` of two elements: the Demazure product `δ(ω ++ ω')` of the
concatenation of words with `δ(ω) = u` and `δ(ω') = v`; the definition uses the chosen reduced
words `CoxeterSystem.reducedWord`. It does not depend on the words
(`CoxeterSystem.demazureProd_append`), and it is the greatest element, in the Bruhat order,
among the products `x y` with `x ≤ u` and `y ≤ v` (`CoxeterSystem.eq_demazureMul_iff`). It is an
associative product with unit `1`, the product of the 0-Hecke monoid of `W`. -/
noncomputable def demazureMul (u v : W) : W :=
  cs.demazureProd (cs.reducedWord u ++ cs.reducedWord v)

/-- **The Demazure product of a concatenation is the Demazure product of the Demazure products of
its parts**: `δ(ω ++ ω') = δ(ω) ⋆ δ(ω')` for arbitrary words, reduced or not. In other words `δ`
is a monoid homomorphism from the free monoid on the simple reflections to the Demazure
product. -/
theorem demazureProd_append (ω ω' : List B) :
    cs.demazureProd (ω ++ ω') = cs.demazureMul (cs.demazureProd ω) (cs.demazureProd ω') := by
  rw [eq_comm, demazureMul, cs.demazureProd_append_congr_left (cs.demazureProd_reducedWord _),
    cs.demazureProd_append_congr_right (cs.demazureProd_reducedWord _)]

/-- The Demazure product of the elements spelled by two reduced words is the Demazure product of
the concatenated word. -/
theorem demazureMul_wordProd_of_isReduced {ω ω' : List B} (hω : cs.IsReduced ω)
    (hω' : cs.IsReduced ω') :
    cs.demazureMul (π ω) (π ω') = cs.demazureProd (ω ++ ω') := by
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hω, ← cs.demazureProd_eq_wordProd_of_isReduced hω',
    demazureProd_append]

/-- The identity is a left unit for the Demazure product. -/
@[simp]
theorem one_demazureMul (w : W) : cs.demazureMul 1 w = w := by
  obtain ⟨ω, rfl⟩ := cs.demazureProd_surjective w
  rw [← cs.demazureProd_nil, ← demazureProd_append, List.nil_append]

/-- The identity is a right unit for the Demazure product. -/
@[simp]
theorem demazureMul_one (w : W) : cs.demazureMul w 1 = w := by
  obtain ⟨ω, rfl⟩ := cs.demazureProd_surjective w
  rw [← cs.demazureProd_nil, ← demazureProd_append, List.append_nil]

/-- **The Demazure product is associative.** -/
theorem demazureMul_assoc (u v w : W) :
    cs.demazureMul (cs.demazureMul u v) w = cs.demazureMul u (cs.demazureMul v w) := by
  obtain ⟨α, rfl⟩ := cs.demazureProd_surjective u
  obtain ⟨β, rfl⟩ := cs.demazureProd_surjective v
  obtain ⟨γ, rfl⟩ := cs.demazureProd_surjective w
  simp only [← demazureProd_append, List.append_assoc]

/-- Inversion reverses the Demazure product: `(u ⋆ v)⁻¹ = v⁻¹ ⋆ u⁻¹`. -/
@[simp]
theorem demazureMul_inv_rev (u v : W) :
    (cs.demazureMul u v)⁻¹ = cs.demazureMul v⁻¹ u⁻¹ := by
  obtain ⟨α, rfl⟩ := cs.demazureProd_surjective u
  obtain ⟨β, rfl⟩ := cs.demazureProd_surjective v
  rw [← demazureProd_append, ← demazureProd_reverse, ← demazureProd_reverse,
    ← demazureProd_reverse, ← demazureProd_append, List.reverse_append]

/-- A simple reflection that is a left descent of `w` is absorbed: `sᵢ ⋆ w = w`. -/
@[simp]
theorem simple_demazureMul_of_isLeftDescent {i : B} {w : W} (h : cs.IsLeftDescent w i) :
    cs.demazureMul (cs.simple i) w = w := by
  obtain ⟨ω, rfl⟩ := cs.demazureProd_surjective w
  simpa [cs.demazureProd_cons_of_isLeftDescent h] using (cs.demazureProd_append [i] ω).symm

/-- A simple reflection that is not a left descent of `w` multiplies it: `sᵢ ⋆ w = sᵢ w`. -/
@[simp]
theorem simple_demazureMul_of_not_isLeftDescent {i : B} {w : W} (h : ¬cs.IsLeftDescent w i) :
    cs.demazureMul (cs.simple i) w = cs.simple i * w := by
  obtain ⟨ω, rfl⟩ := cs.demazureProd_surjective w
  simpa [cs.demazureProd_cons_of_not_isLeftDescent h] using (cs.demazureProd_append [i] ω).symm

/-- A simple reflection that is a right descent of `w` is absorbed: `w ⋆ sᵢ = w`. -/
@[simp]
theorem demazureMul_simple_of_isRightDescent {i : B} {w : W} (h : cs.IsRightDescent w i) :
    cs.demazureMul w (cs.simple i) = w := by
  obtain ⟨ω, rfl⟩ := cs.demazureProd_surjective w
  simpa [cs.demazureProd_append_singleton_of_isRightDescent h] using
    (cs.demazureProd_append ω [i]).symm

/-- A simple reflection that is not a right descent of `w` multiplies it: `w ⋆ sᵢ = w sᵢ`. -/
@[simp]
theorem demazureMul_simple_of_not_isRightDescent {i : B} {w : W}
    (h : ¬cs.IsRightDescent w i) :
    cs.demazureMul w (cs.simple i) = w * cs.simple i := by
  obtain ⟨ω, rfl⟩ := cs.demazureProd_surjective w
  simpa [cs.demazureProd_append_singleton_of_not_isRightDescent h] using
    (cs.demazureProd_append ω [i]).symm

/-- Simple reflections are idempotent for the Demazure product: `sᵢ ⋆ sᵢ = sᵢ`. -/
@[simp]
theorem simple_demazureMul_simple_self (i : B) :
    cs.demazureMul (cs.simple i) (cs.simple i) = cs.simple i := by
  simpa using (cs.demazureProd_append [i] [i]).symm

/-- **Where lengths add, the Demazure product is the product.** -/
theorem demazureMul_eq_mul_of_length_mul {u v : W} (h : ℓ (u * v) = ℓ u + ℓ v) :
    cs.demazureMul u v = u * v := by
  obtain ⟨α, hα, rfl⟩ := cs.exists_isReduced u
  obtain ⟨β, hβ, rfl⟩ := cs.exists_isReduced v
  rw [cs.demazureMul_wordProd_of_isReduced hα hβ,
    cs.demazureProd_eq_wordProd_of_isReduced (hα.append_of_length_mul hβ h), cs.wordProd_append]

/-- If the lengths of `u` and `v` add up to that of `u v`, then `(u v) ⋆ w = u ⋆ (v ⋆ w)`. -/
theorem mul_demazureMul_of_length_mul {u v : W} (h : ℓ (u * v) = ℓ u + ℓ v) (w : W) :
    cs.demazureMul (u * v) w = cs.demazureMul u (cs.demazureMul v w) := by
  rw [← cs.demazureMul_eq_mul_of_length_mul h, demazureMul_assoc]

/-! ### The Demazure product and the Bruhat order -/

/-- **The Bruhat lower set of a Demazure product**: `w ≤ u ⋆ v` exactly when `w = x y` for some
`x ≤ u` and `y ≤ v`. This is the subword characterization
`CoxeterSystem.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq` for a concatenation of
reduced words. -/
theorem bruhatLE_demazureMul_iff {u v w : W} :
    cs.BruhatLE w (cs.demazureMul u v) ↔
      ∃ x y, cs.BruhatLE x u ∧ cs.BruhatLE y v ∧ x * y = w := by
  obtain ⟨α, hα, rfl⟩ := cs.exists_isReduced u
  obtain ⟨β, hβ, rfl⟩ := cs.exists_isReduced v
  rw [cs.demazureMul_wordProd_of_isReduced hα hβ,
    bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := List.sublist_append_iff.mp hσ
    exact ⟨π σ₁, π σ₂, cs.bruhatLE_wordProd_of_sublist hα hσ₁,
      cs.bruhatLE_wordProd_of_sublist hβ hσ₂, (cs.wordProd_append σ₁ σ₂).symm⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    obtain ⟨σ₁, hσ₁, rfl⟩ := (cs.bruhatLE_iff_exists_sublist_wordProd_eq hα).mp hx
    obtain ⟨σ₂, hσ₂, rfl⟩ := (cs.bruhatLE_iff_exists_sublist_wordProd_eq hβ).mp hy
    exact ⟨σ₁ ++ σ₂, hσ₁.append hσ₂, cs.wordProd_append σ₁ σ₂⟩

/-- A product of elements below `u` and `v` lies below `u ⋆ v`. -/
theorem mul_bruhatLE_demazureMul {u v x y : W} (hx : cs.BruhatLE x u) (hy : cs.BruhatLE y v) :
    cs.BruhatLE (x * y) (cs.demazureMul u v) :=
  cs.bruhatLE_demazureMul_iff.mpr ⟨x, y, hx, hy, rfl⟩

/-- **Where lengths add, the product is monotone for the Bruhat order**: if `x ≤ u`, `y ≤ v` and
`ℓ(u v) = ℓ(u) + ℓ(v)`, then `x y ≤ u v`. -/
theorem mul_bruhatLE_mul_of_length_mul {u v x y : W} (hx : cs.BruhatLE x u) (hy : cs.BruhatLE y v)
    (h : ℓ (u * v) = ℓ u + ℓ v) : cs.BruhatLE (x * y) (u * v) :=
  cs.demazureMul_eq_mul_of_length_mul h ▸ cs.mul_bruhatLE_demazureMul hx hy

/-- The Demazure product is itself a product `x y` with `x ≤ u` and `y ≤ v`. -/
theorem exists_bruhatLE_mul_eq_demazureMul (u v : W) :
    ∃ x y, cs.BruhatLE x u ∧ cs.BruhatLE y v ∧ x * y = cs.demazureMul u v :=
  cs.bruhatLE_demazureMul_iff.mp (cs.bruhatLE_refl _)

/-- The left factor lies below the Demazure product: `u ≤ u ⋆ v`. -/
@[simp]
theorem bruhatLE_demazureMul_left (u v : W) : cs.BruhatLE u (cs.demazureMul u v) := by
  simpa using cs.mul_bruhatLE_demazureMul (cs.bruhatLE_refl u) (cs.one_bruhatLE v)

/-- The right factor lies below the Demazure product: `v ≤ u ⋆ v`. -/
@[simp]
theorem bruhatLE_demazureMul_right (u v : W) : cs.BruhatLE v (cs.demazureMul u v) := by
  simpa using cs.mul_bruhatLE_demazureMul (cs.one_bruhatLE u) (cs.bruhatLE_refl v)

/-- **The Demazure product is monotone in both factors** for the Bruhat order. -/
theorem demazureMul_mono {u u' v v' : W} (hu : cs.BruhatLE u u') (hv : cs.BruhatLE v v') :
    cs.BruhatLE (cs.demazureMul u v) (cs.demazureMul u' v') := by
  obtain ⟨x, y, hx, hy, hxy⟩ := cs.exists_bruhatLE_mul_eq_demazureMul u v
  exact hxy ▸ cs.mul_bruhatLE_demazureMul (hx.trans hu) (hy.trans hv)

/-- **The Demazure product is the greatest product of Bruhat-lower factors**: `w = u ⋆ v` exactly
when `w = x y` for some `x ≤ u` and `y ≤ v`, and `x y ≤ w` for all such `x` and `y`. -/
theorem eq_demazureMul_iff {u v w : W} :
    w = cs.demazureMul u v ↔
      (∃ x y, cs.BruhatLE x u ∧ cs.BruhatLE y v ∧ x * y = w) ∧
        ∀ x y, cs.BruhatLE x u → cs.BruhatLE y v → cs.BruhatLE (x * y) w := by
  refine ⟨?_, fun ⟨hmem, hge⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨cs.exists_bruhatLE_mul_eq_demazureMul u v,
      fun x y hx hy ↦ cs.mul_bruhatLE_demazureMul hx hy⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := cs.exists_bruhatLE_mul_eq_demazureMul u v
    exact (cs.bruhatLE_demazureMul_iff.mpr hmem).antisymm (hxy ▸ hge x y hx hy)

/-! ### Lengths -/

/-- **The Demazure product is a length-additive left multiple of the right factor**: `u ⋆ v = x v`
for some `x ≤ u` with `ℓ(x v) = ℓ x + ℓ v`. -/
theorem exists_bruhatLE_demazureMul_eq_mul_left (u v : W) :
    ∃ x, cs.BruhatLE x u ∧ cs.demazureMul u v = x * v ∧ ℓ (x * v) = ℓ x + ℓ v := by
  obtain ⟨α, hα, rfl⟩ := cs.exists_isReduced u
  obtain ⟨β, rfl⟩ := cs.demazureProd_surjective v
  obtain ⟨σ, hσα, hσ, hσℓ⟩ := cs.exists_sublist_demazureProd_append_eq_mul α β
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hα, ← demazureProd_append, hσ]
  rw [hσ] at hσℓ
  have h₁ := cs.length_wordProd_le σ
  have h₂ := cs.length_mul_le (π σ) (cs.demazureProd β)
  refine ⟨π σ, ?_, rfl, by omega⟩
  rw [cs.demazureProd_eq_wordProd_of_isReduced hα]
  exact cs.bruhatLE_wordProd_of_sublist hα hσα

/-- **The Demazure product is a length-additive right multiple of the left factor**: `u ⋆ v = u y`
for some `y ≤ v` with `ℓ(u y) = ℓ u + ℓ y`. -/
theorem exists_bruhatLE_demazureMul_eq_mul_right (u v : W) :
    ∃ y, cs.BruhatLE y v ∧ cs.demazureMul u v = u * y ∧ ℓ (u * y) = ℓ u + ℓ y := by
  obtain ⟨x, hx, hxu, hℓ⟩ := cs.exists_bruhatLE_demazureMul_eq_mul_left v⁻¹ u⁻¹
  refine ⟨x⁻¹, by simpa using hx.inv, ?_, ?_⟩
  · rw [← inv_inv (cs.demazureMul u v), demazureMul_inv_rev, hxu, mul_inv_rev, inv_inv]
  · rw [← cs.length_inv (u * x⁻¹), mul_inv_rev, inv_inv, hℓ, cs.length_inv, cs.length_inv,
      add_comm]

/-- **The length of a Demazure product**: `ℓ(u ⋆ v) = ℓ u + ℓ(u⁻¹ (u ⋆ v))`. -/
theorem length_demazureMul (u v : W) :
    ℓ (cs.demazureMul u v) = ℓ u + ℓ (u⁻¹ * cs.demazureMul u v) := by
  obtain ⟨y, -, hy, hℓ⟩ := cs.exists_bruhatLE_demazureMul_eq_mul_right u v
  rw [hy, inv_mul_cancel_left, hℓ]

/-- The length of a Demazure product is at most the sum of the lengths of its factors. -/
theorem length_demazureMul_le (u v : W) : ℓ (cs.demazureMul u v) ≤ ℓ u + ℓ v := by
  obtain ⟨y, hy, hyu, hℓ⟩ := cs.exists_bruhatLE_demazureMul_eq_mul_right u v
  rw [hyu, hℓ]
  exact Nat.add_le_add_left hy.length_le _

/-- **The Demazure product is the product exactly where lengths add.** -/
theorem demazureMul_eq_mul_iff {u v : W} :
    cs.demazureMul u v = u * v ↔ ℓ (u * v) = ℓ u + ℓ v := by
  refine ⟨fun h ↦ ?_, cs.demazureMul_eq_mul_of_length_mul⟩
  obtain ⟨y, -, hyu, hℓ⟩ := cs.exists_bruhatLE_demazureMul_eq_mul_right u v
  rwa [mul_left_cancel (hyu.symm.trans h)] at hℓ

/-! ### Parabolic subgroups and homomorphisms induced by maps of index types -/

/-- **The support of a Demazure product is the union of the supports of the factors**: `u ⋆ v`
lies in the standard parabolic subgroup `W_J` exactly when `u` and `v` both do. -/
@[simp]
theorem demazureMul_mem_parabolic_iff {J : Set B} {u v : W} :
    cs.demazureMul u v ∈ cs.parabolic J ↔ u ∈ cs.parabolic J ∧ v ∈ cs.parabolic J := by
  refine ⟨fun h ↦ ⟨(cs.bruhatLE_demazureMul_left u v).mem_parabolic h,
    (cs.bruhatLE_demazureMul_right u v).mem_parabolic h⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  obtain ⟨y, hy, hyu, -⟩ := cs.exists_bruhatLE_demazureMul_eq_mul_right u v
  exact hyu ▸ mul_mem hu (hy.mem_parabolic hv)

section ParabolicHom

variable {B' W' : Type*} [Group W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'}
  {f : B → B'} (hf : ∀ i j, M i j = M' (f i) (f j))

/-- The homomorphism `CoxeterSystem.parabolicHom` induced by a map `f` of index types sends the
Demazure product of a word to the Demazure product of its image under `f`. -/
@[simp]
theorem parabolicHom_demazureProd (ω : List B) :
    cs.parabolicHom cs' hf (cs.demazureProd ω) = cs'.demazureProd (ω.map f) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons]
    by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
    · have h' : cs'.IsLeftDescent (cs'.demazureProd (ω.map f)) (f i) := by
        rwa [← ih, isLeftDescent_parabolicHom_iff]
      rw [cs.demazureProd_cons_of_isLeftDescent h, cs'.demazureProd_cons_of_isLeftDescent h', ih]
    · have h' : ¬cs'.IsLeftDescent (cs'.demazureProd (ω.map f)) (f i) := by
        rwa [← ih, isLeftDescent_parabolicHom_iff]
      rw [cs.demazureProd_cons_of_not_isLeftDescent h,
        cs'.demazureProd_cons_of_not_isLeftDescent h', map_mul, parabolicHom_simple, ih]

/-- **The homomorphism `CoxeterSystem.parabolicHom` preserves the Demazure product**:
`φ(u ⋆ v) = φ(u) ⋆ φ(v)`. It covers the inclusion of a standard parabolic subgroup, such as the
finite Weyl group in an affine Weyl group, and isomorphisms between Coxeter systems. -/
@[simp]
theorem parabolicHom_demazureMul (u v : W) :
    cs.parabolicHom cs' hf (cs.demazureMul u v) =
      cs'.demazureMul (cs.parabolicHom cs' hf u) (cs.parabolicHom cs' hf v) := by
  obtain ⟨α, rfl⟩ := cs.demazureProd_surjective u
  obtain ⟨β, rfl⟩ := cs.demazureProd_surjective v
  rw [← demazureProd_append, parabolicHom_demazureProd, List.map_append, demazureProd_append,
    parabolicHom_demazureProd, parabolicHom_demazureProd]

/-- An injective homomorphism `φ` which sends every simple reflection `s i` to a simple reflection
`s' (f i)` preserves the Demazure product: `φ(u ⋆ v) = φ(u) ⋆ φ(v)`. This applies to isomorphisms
that match the simple reflections. -/
theorem map_demazureMul_of_injective {φ : W →* W'} (hφ : Function.Injective φ)
    (h : ∀ i, φ (cs.simple i) = cs'.simple (f i)) (u v : W) :
    φ (cs.demazureMul u v) = cs'.demazureMul (φ u) (φ v) := by
  have hf (i j : B) : M i j = M' (f i) (f j) := by
    rw [← cs.orderOf_simple_mul_simple, ← cs'.orderOf_simple_mul_simple, ← h, ← h, ← map_mul,
      orderOf_injective φ hφ]
  obtain rfl : φ = cs.parabolicHom cs' hf := cs.ext_simple fun i ↦ by
    rw [h, parabolicHom_simple]
  exact cs.parabolicHom_demazureMul hf u v

end ParabolicHom

section DiagramAut

variable (e : B ≃ B) (he : ∀ i i', M (e i) (e i') = M i i')

/-- The automorphism induced by a diagram automorphism `e` sends the Demazure product of a word to
the Demazure product of the word with its letters permuted by `e`. -/
@[simp]
theorem diagramAut_demazureProd (ω : List B) :
    cs.diagramAut e he (cs.demazureProd ω) = cs.demazureProd (ω.map e) := by
  rw [diagramAut_apply, parabolicHom_demazureProd]

/-- **Diagram automorphisms preserve the Demazure product**: `e(u ⋆ v) = e(u) ⋆ e(v)`. -/
@[simp]
theorem diagramAut_demazureMul (u v : W) :
    cs.diagramAut e he (cs.demazureMul u v) =
      cs.demazureMul (cs.diagramAut e he u) (cs.diagramAut e he v) := by
  simp only [diagramAut_apply, parabolicHom_demazureMul]

end DiagramAut

end CoxeterSystem
