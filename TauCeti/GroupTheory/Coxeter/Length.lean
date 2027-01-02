/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.List

/-!
# The parity and the functoriality of the length function of a Coxeter system

Let `cs : CoxeterSystem M W` be a Coxeter system. A simple reflection has length one, so it is not
the identity and has order exactly two (`CoxeterSystem.orderOf_simple`).

Left multiplication by a fixed simple reflection changes the length of an element by exactly one
(`CoxeterSystem.length_mul_mod_two`), so it flips the parity of the length. This file packages
that pairing as an explicit equivalence `CoxeterSystem.lengthParityEquiv` between the elements of
even length and the elements of odd length, and records its two immediate consequences: the two
parity classes are equinumerous, and a Coxeter group with at least one simple reflection has even
order. The same fact shows that an element of maximal length in a finite Coxeter group has every
simple reflection as a left descent.

Finally, the length function is transported along the two canonical constructions on Coxeter
systems, `CoxeterSystem.reindex` and `CoxeterSystem.map`: relabelling the simple reflections or
pushing the system through a group isomorphism leaves lengths unchanged. Both follow from the
fact that a homomorphism carrying simple reflections to simple reflections does not increase
length. More generally, length depends only on the indexed simple reflections, even across
different Coxeter matrices. So a group isomorphism also matches the left and right descents of the
two systems. These facts feed the Poincaré polynomial in
`TauCeti/GroupTheory/Coxeter/Poincare.lean`.

## Main definitions

* `CoxeterSystem.lengthParityEquiv`: left multiplication by a simple reflection, as an
  equivalence between the even-length and the odd-length elements.
* `CoxeterSystem.reducedWord`: a chosen reduced word for each element. The identity has
  the empty word (`CoxeterSystem.reducedWord_one`).
* `CoxeterSystem.lengthPowHom`: raising an element `a` with `a ^ 2 = 1` to the Coxeter length, as a
  homomorphism `W →* G`.

## Main results

* `CoxeterSystem.IsReduced.map_wordProd_eq_prod_map`: a function to a monoid that is multiplicative
  where a simple reflection on the left adds one to the length is a product along every reduced
  word.
* `CoxeterSystem.simple_ne_one` and `CoxeterSystem.orderOf_simple`: a simple reflection has
  order exactly two.
* `CoxeterSystem.length_le_one_of_subsingleton` and
  `CoxeterSystem.length_eq_one_iff_of_subsingleton`: with at most one simple reflection, every
  element has length at most one, and the simple reflection is the only element of length one.
* `CoxeterSystem.finite_setOf_length_le`: with finitely many simple reflections, only finitely many
  elements have bounded length.
* `CoxeterSystem.natCard_length_even_eq_natCard_length_odd`: as many elements have even length
  as odd length, provided there is at least one simple reflection.
* `CoxeterSystem.even_natCard_of_nonempty_index`: hence a Coxeter group of positive rank has even
  order.
* `CoxeterSystem.exists_forall_isLeftDescent`: a finite Coxeter group has an element of which
  every simple reflection is a left descent.
* `CoxeterSystem.induction_on_rightDescent`: induction on elements along right descents.
* `CoxeterSystem.induction_on_simple_mul`: induction on elements along left multiplications by
  simple reflections that increase the length.
* `CoxeterSystem.length_apply_le_of_map_simple`: a homomorphism carrying simple reflections to
  simple reflections does not increase length.
* `CoxeterSystem.length_apply_of_mem_range_simple_iff`: an isomorphism matching the sets of simple
  reflections preserves length.
* `CoxeterSystem.wordProd_map`: a word for `CoxeterSystem.map` is the image of the word for the
  original system.
* `CoxeterSystem.length_reindex` and `CoxeterSystem.length_map`: the length function is unchanged
  by `CoxeterSystem.reindex` and by `CoxeterSystem.map`.
* `CoxeterSystem.isLeftDescent_map` and `CoxeterSystem.isRightDescent_map`: the descents are
  transported by `CoxeterSystem.map`.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 1.4.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 1.11.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Length additivity for three factors is independent of parenthesization. -/
theorem length_mul_add_and_iff (u v w : W) :
    (cs.length (v * w) = cs.length v + cs.length w ∧
      cs.length (u * (v * w)) = cs.length u + cs.length (v * w)) ↔
    (cs.length (u * v) = cs.length u + cs.length v ∧
      cs.length (u * (v * w)) = cs.length (u * v) + cs.length w) := by
  have h₁ := cs.length_mul_le u v
  have h₂ := cs.length_mul_le v w
  have h₃ := cs.length_mul_le (u * v) w
  have h₄ := cs.length_mul_le u (v * w)
  rw [mul_assoc] at h₃
  omega

/-- Concatenating reduced words gives a reduced word when their products have additive length. -/
theorem IsReduced.append_of_length_mul {cs : CoxeterSystem M W} {α β : List B}
    (hα : cs.IsReduced α) (hβ : cs.IsReduced β)
    (h : cs.length (cs.wordProd α * cs.wordProd β) =
      cs.length (cs.wordProd α) + cs.length (cs.wordProd β)) :
    cs.IsReduced (α ++ β) := by
  simp only [IsReduced, cs.wordProd_append, List.length_append, h, hα.eq, hβ.eq]

/-- **Length-additive functions along reduced words.** Let `F` be a function from a Coxeter group to
a monoid with `F 1 = 1` and with `F (s * w) = F s * F w` for every simple reflection `s` and every
`w` such that `s * w` is longer than `w`. Then the value of `F` at an element is the product of its
values at the letters of every reduced word for this element. -/
theorem IsReduced.map_wordProd_eq_prod_map {N : Type*} [Monoid N] {cs : CoxeterSystem M W}
    {F : W → N} (hone : F 1 = 1)
    (hmul : ∀ i w, cs.length (cs.simple i * w) = cs.length w + 1 →
      F (cs.simple i * w) = F (cs.simple i) * F w)
    {ω : List B} (hω : cs.IsReduced ω) :
    F (cs.wordProd ω) = (ω.map fun i ↦ F (cs.simple i)).prod := by
  induction ω with
  | nil => simpa using hone
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    rw [List.map_cons, List.prod_cons, ← ih hω', cs.wordProd_cons]
    refine hmul _ _ ?_
    rw [← cs.wordProd_cons, hω.eq, hω'.eq, List.length_cons]

/-! ### Simple reflections are involutions -/

/-- **A simple reflection is not the identity**: it has length one. -/
@[simp]
theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h => by
  simpa [h] using cs.length_simple i

/-- **Each simple reflection has order exactly two.** -/
@[simp]
theorem orderOf_simple (i : B) : orderOf (cs.simple i) = 2 :=
  orderOf_eq_prime (cs.simple_sq i) (cs.simple_ne_one i)

/-- With at most one simple reflection, every element has length at most one: a reduced word
cannot repeat a simple reflection twice in a row. -/
theorem length_le_one_of_subsingleton [Subsingleton B] (w : W) : cs.length w ≤ 1 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [IsReduced] at hω
  rcases ω with _ | ⟨i, _ | ⟨j, ω⟩⟩
  · simp
  · simp
  · obtain rfl := Subsingleton.elim i j
    have := cs.length_wordProd_le ω
    rw [cs.wordProd_cons, cs.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul] at hω
    simp only [List.length_cons] at hω
    omega

/-- With at most one simple reflection `sᵢ`, an element has length one exactly when it is `sᵢ`. -/
theorem length_eq_one_iff_of_subsingleton [Subsingleton B] (i : B) {w : W} :
    cs.length w = 1 ↔ w = cs.simple i := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, cs.length_simple]⟩
  obtain ⟨j, rfl⟩ := cs.length_eq_one_iff.mp hw
  rw [Subsingleton.elim j i]

/-- A Coxeter group with finitely many simple reflections has only finitely many elements of
bounded length. -/
theorem finite_setOf_length_le [Finite B] (n : ℕ) : {w | cs.length w ≤ n}.Finite := by
  refine ((List.finite_length_le B n).image cs.wordProd).subset fun w hw ↦ ?_
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  exact ⟨ω, hω.eq.symm.trans_le hw, rfl⟩

/-! ### Left multiplication by a simple reflection flips the parity of the length -/

/-- Multiplying on the left by a simple reflection changes the length by one, hence changes its
residue modulo two. -/
theorem length_simple_mul_mod_two (i : B) (w : W) :
    cs.length (cs.simple i * w) % 2 = (cs.length w + 1) % 2 := by
  rw [cs.length_mul_mod_two, cs.length_simple, Nat.add_comm]

/-- Left multiplication by a simple reflection turns an element of even length into one of odd
length, and only those. -/
@[simp]
theorem odd_length_simple_mul_iff (i : B) (w : W) :
    Odd (cs.length (cs.simple i * w)) ↔ Even (cs.length w) := by
  rw [Nat.odd_iff, Nat.even_iff, length_simple_mul_mod_two]
  omega

/-- Left multiplication by a simple reflection turns an element of odd length into one of even
length, and only those. -/
@[simp]
theorem even_length_simple_mul_iff (i : B) (w : W) :
    Even (cs.length (cs.simple i * w)) ↔ Odd (cs.length w) := by
  rw [Nat.even_iff, Nat.odd_iff, length_simple_mul_mod_two]
  omega

/-- **Left multiplication by a simple reflection matches the two parity classes.** It is an
involution of `W` exchanging the elements of even length with those of odd length. -/
def lengthParityEquiv (i : B) :
    {w : W // Even (cs.length w)} ≃ {w : W // Odd (cs.length w)} :=
  (Equiv.mulLeft (cs.simple i)).subtypeEquiv fun w => (cs.odd_length_simple_mul_iff i w).symm

/-- `lengthParityEquiv` is left multiplication by the simple reflection. -/
@[simp]
theorem lengthParityEquiv_apply_coe (i : B) (x : {w : W // Even (cs.length w)}) :
    (cs.lengthParityEquiv i x : W) = cs.simple i * (x : W) := (rfl)

/-- The inverse of `lengthParityEquiv` is again left multiplication by the simple reflection: the
simple reflection is its own inverse. -/
@[simp]
theorem lengthParityEquiv_symm_apply_coe (i : B) (x : {w : W // Odd (cs.length w)}) :
    ((cs.lengthParityEquiv i).symm x : W) = cs.simple i * (x : W) := by
  conv_rhs => rw [← (cs.lengthParityEquiv i).apply_symm_apply x, lengthParityEquiv_apply_coe,
    simple_mul_simple_cancel_left]

/-- **The two parity classes of a Coxeter group of positive rank are equinumerous**: there are as
many elements of even length as of odd length. No finiteness is needed, since the two classes are
matched by an explicit bijection. -/
theorem natCard_length_even_eq_natCard_length_odd [Nonempty B] :
    Nat.card {w : W // Even (cs.length w)} = Nat.card {w : W // Odd (cs.length w)} :=
  Nat.card_congr (cs.lengthParityEquiv (Classical.arbitrary B))

include cs in
/-- **A Coxeter group of positive rank has even order**: a simple reflection is an element of order
two, so two divides the order of the group. (For infinite `W` this reads `Even 0`, since
`Nat.card W = 0`; the content is the finite case.) -/
theorem even_natCard_of_nonempty_index [Nonempty B] : Even (Nat.card W) :=
  even_iff_two_dvd.mpr <|
    cs.orderOf_simple (Classical.arbitrary B) ▸ orderOf_dvd_natCard _

/-- **Raising an involution to the Coxeter length is a group homomorphism.** If `a ^ 2 = 1` in a
monoid `G`, then `w ↦ a ^ cs.length w` is a monoid homomorphism `W →* G`: by
`CoxeterSystem.length_mul_mod_two`, `cs.length (u * v)` and `cs.length u + cs.length v` have the
same parity, and powers of `a` depend only on the exponent modulo two. -/
noncomputable def lengthPowHom {G : Type*} [Monoid G] (a : G) (ha : a ^ 2 = 1) : W →* G where
  toFun w := a ^ cs.length w
  map_one' := by simp
  map_mul' u v := by
    rw [pow_eq_pow_mod (cs.length (u * v)) ha, cs.length_mul_mod_two,
      ← pow_eq_pow_mod (cs.length u + cs.length v) ha, pow_add]

/-- `CoxeterSystem.lengthPowHom` raises `a` to the Coxeter length. -/
@[simp]
theorem lengthPowHom_apply {G : Type*} [Monoid G] (a : G) (ha : a ^ 2 = 1) (w : W) :
    cs.lengthPowHom a ha w = a ^ cs.length w := (rfl)

/-- On the identity of `G`, `CoxeterSystem.lengthPowHom` is the trivial homomorphism. -/
@[simp]
theorem lengthPowHom_one {G : Type*} [Monoid G] (h : (1 : G) ^ 2 = 1 := one_pow 2) :
    cs.lengthPowHom (1 : G) h = 1 := by
  ext w
  simp

/-- In a commutative monoid, `CoxeterSystem.lengthPowHom` squares to the trivial homomorphism. -/
@[simp]
theorem lengthPowHom_mul_self {G : Type*} [CommMonoid G] (a : G) (ha : a ^ 2 = 1) :
    cs.lengthPowHom a ha * cs.lengthPowHom a ha = 1 := by
  ext w
  simp [← sq, pow_right_comm _ _ 2, ha]

/-- Postcomposing `CoxeterSystem.lengthPowHom` with a monoid homomorphism pushes the base element
forward. -/
theorem comp_lengthPowHom {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) (a : G)
    (ha : a ^ 2 = 1) :
    f.comp (cs.lengthPowHom a ha) =
      cs.lengthPowHom (f a) (by rw [← map_pow, ha, map_one]) := by
  ext w
  simp

/-! ### An element with every simple reflection as a left descent -/

/-- **A finite Coxeter group has an element of which every simple reflection is a left descent.**
Any element of maximal length will do: left multiplication by a simple reflection changes the
length by one, so it cannot raise it. (There is exactly one such element, the longest element `w₀`,
but uniqueness is not proved here.) -/
theorem exists_forall_isLeftDescent [Finite W] : ∃ w : W, ∀ i, cs.IsLeftDescent w i := by
  obtain ⟨w, hw⟩ := Finite.exists_max cs.length
  refine ⟨w, fun i ↦ ?_⟩
  rcases cs.length_simple_mul w i with h | h
  · have := hw (cs.simple i * w)
    omega
  · exact cs.isLeftDescent_iff.mpr h

/-! ### Induction on the length -/

/-- **Induction along right descents.** A property holding at the identity, and passing from
`w * s i` to `w` whenever `i` is a right descent of `w`, holds at every element. The induction
is on the length, which drops by one across a right descent. -/
@[elab_as_elim]
theorem induction_on_rightDescent {P : W → Prop} (w : W) (one : P 1)
    (step : ∀ w i, cs.IsRightDescent w i → P (w * cs.simple i) → P w) : P w := by
  induction h : cs.length w using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hw : w = 1
    · exact hw ▸ one
    · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
      have hlen := cs.isRightDescent_iff.mp hi
      exact step w i hi (ih _ (by omega) _ rfl)

/-- **Induction along length-increasing left multiplications.** A property holding at the identity,
and passing from `w` to `s i * w` whenever this increases the length by one, holds at every
element. -/
@[elab_as_elim]
theorem induction_on_simple_mul {P : W → Prop} (w : W) (one : P 1)
    (simple_mul : ∀ i w, cs.length (cs.simple i * w) = cs.length w + 1 → P w →
      P (cs.simple i * w)) : P w := by
  rw [← inv_inv w]
  induction w⁻¹ using cs.induction_on_rightDescent with
  | one => rwa [inv_one]
  | step w i hi ih =>
    have h : cs.simple i * (w * cs.simple i)⁻¹ = w⁻¹ := by simp
    rw [← h]
    refine simple_mul i _ ?_ ih
    rw [h, cs.length_inv, cs.length_inv, cs.isRightDescent_iff.mp hi]

/-! ### A chosen reduced word -/

/-- A chosen reduced word for each element of a Coxeter group. -/
noncomputable def reducedWord (w : W) : List B :=
  Classical.choose (cs.exists_isReduced w)

/-- The chosen reduced word is reduced. -/
theorem isReduced_reducedWord (w : W) : cs.IsReduced (cs.reducedWord w) :=
  (Classical.choose_spec (cs.exists_isReduced w)).1

/-- The chosen reduced word of `w` is a word for `w`. -/
@[simp]
theorem wordProd_reducedWord (w : W) : cs.wordProd (cs.reducedWord w) = w :=
  (Classical.choose_spec (cs.exists_isReduced w)).2.symm

/-- The chosen reduced word of `w` has length `ℓ(w)`. -/
@[simp]
theorem length_reducedWord (w : W) : (cs.reducedWord w).length = cs.length w := by
  rw [← (cs.isReduced_reducedWord w).eq, wordProd_reducedWord]

variable {cs} in
/-- A reduced word representing the identity is empty. -/
theorem IsReduced.eq_nil_of_wordProd_eq_one {ω : List B} (hω : cs.IsReduced ω)
    (h : cs.wordProd ω = 1) : ω = [] := by
  rw [← List.length_eq_zero_iff, ← hω.eq, h, cs.length_one]

/-- The chosen reduced word of the identity is empty. -/
@[simp]
theorem reducedWord_one : cs.reducedWord 1 = [] :=
  (cs.isReduced_reducedWord 1).eq_nil_of_wordProd_eq_one (cs.wordProd_reducedWord 1)

/-! ### Transport along a reindexing or a group isomorphism -/

section Transport

variable {B' H : Type*} [Group H] {M' : CoxeterMatrix B'}

/-- **Length does not increase along a homomorphism matching simple reflections**: if
`φ : W →* H` carries each simple reflection of `cs` to a simple reflection of `cs'`, then it
carries a word for `w` to a word of the same length for `φ w`. -/
theorem length_apply_le_of_map_simple (cs' : CoxeterSystem M' H) (φ : W →* H) (f : B → B')
    (hφ : ∀ i, φ (cs.simple i) = cs'.simple (f i)) (w : W) :
    cs'.length (φ w) ≤ cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hmap : φ (cs.wordProd ω) = cs'.wordProd (ω.map f) := by
    simp only [wordProd, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => hφ i)
  rw [hmap, hω.eq, ← List.length_map f]
  exact cs'.length_wordProd_le _

/-- **Length is preserved by an isomorphism matching the sets of simple reflections**: if
`e : W ≃* H` sends the simple reflections of `cs`, and no other elements, to simple reflections of
`cs'`, then it preserves lengths. The indexing of the simple reflections plays no role. -/
theorem length_apply_of_mem_range_simple_iff (cs' : CoxeterSystem M' H) (e : W ≃* H)
    (h : ∀ w, e w ∈ Set.range cs'.simple ↔ w ∈ Set.range cs.simple) (w : W) :
    cs'.length (e w) = cs.length w := by
  choose f hf using fun i ↦ (h (cs.simple i)).2 ⟨i, rfl⟩
  choose f' hf' using fun i ↦ (h (e.symm (cs'.simple i))).1 ⟨i, by simp⟩
  refine le_antisymm
    (cs.length_apply_le_of_map_simple cs' e.toMonoidHom f (fun i ↦ (hf i).symm) w) ?_
  simpa using
    cs'.length_apply_le_of_map_simple cs e.symm.toMonoidHom f' (fun i ↦ (hf' i).symm) (e w)

/-- Pushing a word through the isomorphism computes the corresponding word for the transported
Coxeter system. -/
@[simp]
theorem wordProd_map (e : W ≃* H) (ω : List B) :
    (cs.map e).wordProd ω = e (cs.wordProd ω) := by
  rw [wordProd, wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => cs.map_simple e i)

/-- **The length function is unchanged by reindexing the simple reflections**: a bijection of the
indexing set carries words to words of the same length. -/
@[simp]
theorem length_reindex (e : B ≃ B') (w : W) : (cs.reindex e).length w = cs.length w :=
  cs.length_apply_of_mem_range_simple_iff (cs.reindex e) (.refl W)
    (fun _ ↦ by simp [Set.mem_range, e.symm.exists_congr_left]) w

/-- **The length function is transported by a group isomorphism**: an isomorphism `e : W ≃* H`
matches the simple reflections of `cs` with those of `cs.map e`, hence their lengths. -/
@[simp]
theorem length_map (e : W ≃* H) (w : W) : (cs.map e).length (e w) = cs.length w :=
  cs.length_apply_of_mem_range_simple_iff (cs.map e) e (fun _ ↦ by simp) w

/-- The simple reflection `sᵢ` is a left descent of `e w` for the transported system exactly when
it is one of `w`. -/
@[simp]
theorem isLeftDescent_map (e : W ≃* H) (w : W) (i : B) :
    (cs.map e).IsLeftDescent (e w) i ↔ cs.IsLeftDescent w i := by
  rw [IsLeftDescent, IsLeftDescent, map_simple, ← map_mul, length_map, length_map]

/-- The simple reflection `sᵢ` is a right descent of `e w` for the transported system exactly when
it is one of `w`. -/
@[simp]
theorem isRightDescent_map (e : W ≃* H) (w : W) (i : B) :
    (cs.map e).IsRightDescent (e w) i ↔ cs.IsRightDescent w i := by
  rw [IsRightDescent, IsRightDescent, map_simple, ← map_mul, length_map, length_map]

end Transport

/-- Coxeter systems on the same group with the same indexed simple reflections have the same
length function, even if their Coxeter matrices differ. -/
theorem length_eq_of_simple_eq {M' : CoxeterMatrix B} (cs' : CoxeterSystem M' W)
    (h : ∀ i, cs.simple i = cs'.simple i) (w : W) : cs.length w = cs'.length w :=
  cs'.length_apply_of_mem_range_simple_iff cs (.refl W) (fun _ ↦ by simp [h]) w

end CoxeterSystem
