/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import TauCeti.GroupTheory.Coxeter.ExchangeCondition
public import TauCeti.GroupTheory.Coxeter.Geometric.Basic
import Mathlib.Data.Set.List

/-!
# Standard parabolic subgroups are Coxeter groups

Let `cs : CoxeterSystem M W` and `cs' : CoxeterSystem M' W'` be Coxeter systems with simple
reflections indexed by `B` and `B'`, and let `f : B → B'` be a map along which the Coxeter matrices
agree, `M i j = M' (f i) (f j)`. Sending `s i` to `s' (f i)` respects the Coxeter relations of `M`,
so it defines a homomorphism `CoxeterSystem.parabolicHom cs cs' hf : W →* W'` onto the standard
parabolic subgroup `cs'.parabolic (Set.range f)`.

The main theorem is that this homomorphism is injective and preserves lengths. In other words, the
standard parabolic subgroup of `W'` attached to a set `J` of indices is the Coxeter group of the
restriction of `M'` to `J`, and its length function is the restriction of the length function of
`W'` (Bourbaki, Chapter IV, §1, no. 8, Theorem 2). For instance, the symmetric group on the first
`n` letters sits inside the group of finitary permutations of `ℕ` with the same lengths.

The proof applies the characterization of Coxeter systems by the exchange condition
(`CoxeterSystem.injective_of_exchange`): a reduced word in `W'` for an element of the parabolic
subgroup has all of its letters in `Set.range f`
(`CoxeterSystem.simple_mem_parabolic_of_isReduced` with `CoxeterSystem.simple_mem_parabolic_iff`),
so the length in `W'` is computed by words in `B`, and the exchange condition of `W'` then gives the
exchange condition for these words. The orders of the products of two generators are the entries
of the Coxeter matrix (`CoxeterSystem.orderOf_simple_mul_simple`).

The homomorphism `CoxeterSystem.parabolicHom`, with its action on words and its functoriality, is
defined in `TauCeti/GroupTheory/Coxeter/Basic.lean`.

A left descent of `w` is a letter of every word for `w`, so `w` has finitely many left descents,
even when `B` is infinite. They form the finset `CoxeterSystem.leftDescents`.

## Main definitions

* `CoxeterSystem.leftDescents`: the finite set of the left descents of an element.

## Main results

* `CoxeterSystem.simple_mem_parabolic_iff`: a simple reflection lies in the standard parabolic
  subgroup of `J` exactly when its index lies in `J`.
* `CoxeterSystem.parabolic_inf_parabolic`: the intersection of two standard parabolic subgroups is
  the one of the intersection of the sets of indices.
* `CoxeterSystem.isReduced_of_nodup`: a word without repeated letters is reduced.
* `CoxeterSystem.map_parabolic_parabolicHom`, `CoxeterSystem.parabolicHom_mem_parabolic_image_iff`:
  `CoxeterSystem.parabolicHom` carries the standard parabolic subgroup of `J` onto that of `f '' J`,
  and only the elements of the former are sent into the latter.
* `CoxeterSystem.range_parabolicHom`: the image of `CoxeterSystem.parabolicHom` is the standard
  parabolic subgroup of `Set.range f`.
* `CoxeterSystem.length_parabolicHom`: **it preserves lengths.**
* `CoxeterSystem.isLeftDescent_parabolicHom_iff`, `CoxeterSystem.isRightDescent_parabolicHom_iff`:
  `f i` is a descent of the image of `w` exactly when `i` is a descent of `w`.
* `CoxeterSystem.parabolicHom_injective`: **it is injective.**
* `CoxeterSystem.card_parabolic_range`: so the standard parabolic subgroup of `Set.range f` has the
  order of `W`.
* `CoxeterSystem.isReduced_map_iff`: a word is reduced exactly when its image is.
* `CoxeterSystem.bruhatLE_parabolicHom_iff`: **it embeds the Bruhat order as an induced
  suborder.**

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §1, no. 8, Theorem 2.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29 (1990), Section 5.5.
-/

public section

namespace CoxeterSystem

variable {B B' W W' : Type*} [Group W] [Group W'] {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}

/-- **A simple reflection lies in a standard parabolic subgroup exactly when its index lies in the
defining set.** -/
@[simp]
theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ cs.parabolic J ↔ i ∈ J := by
  -- A reduced word for `s i` inside `cs.parabolic J` has a single letter `j ∈ J`, and distinct
  -- indices give distinct simple reflections.
  refine ⟨fun h ↦ ?_, cs.simple_mem_parabolic⟩
  obtain ⟨ω, hred, hωJ, hω⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic h
  obtain rfl := hred.eq_singleton_of_wordProd_eq_simple hω
  exact hωJ i (List.mem_singleton_self i)

/-- **The intersection of two standard parabolic subgroups is standard parabolic**, attached to the
intersection of the two sets of indices. -/
@[simp]
theorem parabolic_inf_parabolic (cs : CoxeterSystem M W) (I J : Set B) :
    cs.parabolic I ⊓ cs.parabolic J = cs.parabolic (I ∩ J) := by
  refine le_antisymm (fun w ⟨hI, hJ⟩ ↦ ?_) (le_inf (cs.parabolic_mono Set.inter_subset_left)
    (cs.parabolic_mono Set.inter_subset_right))
  -- The letters of a reduced word for `w` lie in both sets.
  obtain ⟨ω, hred, hωI, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hI
  exact cs.wordProd_mem_parabolic fun i hi ↦
    ⟨hωI i hi, cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isReduced ω hred hJ i hi)⟩

/-- Every left descent of an element of `cs.parabolic J` has its index in `J`. -/
theorem mem_of_isLeftDescent_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ cs.parabolic J) {i : B} (hi : cs.IsLeftDescent w i) : i ∈ J :=
  cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isLeftDescent hw hi)

/-- A letter that does not occur in a word is not a left descent of its product. -/
theorem not_isLeftDescent_wordProd_of_notMem (cs : CoxeterSystem M W) {l : List B} {i : B}
    (hi : i ∉ l) : ¬ cs.IsLeftDescent (cs.wordProd l) i := fun h ↦
  hi (cs.mem_of_isLeftDescent_of_mem_parabolic (J := {j | j ∈ l})
    (cs.wordProd_mem_parabolic fun _ hj ↦ hj) h)

/-- **A word without repeated letters is reduced.** -/
theorem isReduced_of_nodup (cs : CoxeterSystem M W) {l : List B} (hl : l.Nodup) :
    cs.IsReduced l := by
  induction l with
  | nil => simp [IsReduced]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    exact cs.isReduced_cons_of_not_isLeftDescent (cs.not_isLeftDescent_wordProd_of_notMem hi)
      (ih hl) rfl

/-- An element of `W_I` has minimal length in its coset modulo `W_J` when the two sets
of nodes are disjoint. -/
theorem isMinimalCosetRep_of_mem_parabolic_of_disjoint (cs : CoxeterSystem M W) {I J : Set B}
    {u : W} (hu : u ∈ cs.parabolic I) (hIJ : Disjoint I J) : cs.IsMinimalCosetRep J u := by
  refine cs.isMinimalCosetRep_iff.mpr fun j hj hd ↦ Set.disjoint_left.mp hIJ ?_ hj
  exact cs.mem_of_isLeftDescent_of_mem_parabolic (inv_mem hu) (cs.isLeftDescent_inv_iff.mpr hd)

/-! ### Left descent sets -/

/-- An element of a Coxeter group has finitely many left descents: they are among the letters of any
word for it. -/
theorem finite_setOf_isLeftDescent (cs : CoxeterSystem M W) (w : W) :
    {i | cs.IsLeftDescent w i}.Finite := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  exact ω.finite_toSet.subset fun i hi ↦
    cs.mem_of_isLeftDescent_of_mem_parabolic (cs.wordProd_mem_parabolic fun _ h ↦ h) hi

/-- **The left descent set** of `w`: the indices `i` with `ℓ (s i * w) < ℓ w`. -/
noncomputable def leftDescents (cs : CoxeterSystem M W) (w : W) : Finset B :=
  (cs.finite_setOf_isLeftDescent w).toFinset

/-- An index lies in the left descent set of `w` exactly when it is a left descent of `w`. -/
@[simp]
theorem mem_leftDescents {cs : CoxeterSystem M W} {w : W} {i : B} :
    i ∈ cs.leftDescents w ↔ cs.IsLeftDescent w i := by
  rw [leftDescents, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The identity has no left descents. -/
@[simp]
theorem leftDescents_one (cs : CoxeterSystem M W) : cs.leftDescents 1 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi ↦ cs.not_isLeftDescent_one i (mem_leftDescents.mp hi)

/-- The only left descent of a simple reflection is its own index. -/
@[simp]
theorem leftDescents_simple (cs : CoxeterSystem M W) (i : B) :
    cs.leftDescents (cs.simple i) = {i} := by
  ext j
  -- `s j * s i` is shorter than `s i` exactly when it is the identity.
  rw [mem_leftDescents, IsLeftDescent, length_simple, Nat.lt_one_iff, length_eq_zero_iff,
    mul_eq_one_iff_eq_inv, inv_simple, cs.simple_injective.eq_iff, Finset.mem_singleton]

/-! ### The homomorphism onto a standard parabolic subgroup -/

variable (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') {f : B → B'}

variable {cs'} (hf : ∀ i j, M i j = M' (f i) (f j))

/-- **The homomorphism `CoxeterSystem.parabolicHom` carries the standard parabolic subgroup of `J`
onto the standard parabolic subgroup of `f '' J`.** -/
theorem map_parabolic_parabolicHom (J : Set B) :
    (cs.parabolic J).map (cs.parabolicHom cs' hf) = cs'.parabolic (f '' J) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (cs.parabolic_le_iff.mpr fun i hi ↦ ?_))
    (cs'.parabolic_le_iff.mpr ?_)
  · rw [Subgroup.mem_comap, parabolicHom_simple]
    exact cs'.simple_mem_parabolic (Set.mem_image_of_mem f hi)
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨cs.simple i, cs.simple_mem_parabolic hi, cs.parabolicHom_simple hf i⟩

/-- The image of `CoxeterSystem.parabolicHom` is the standard parabolic subgroup of
`Set.range f`. -/
theorem range_parabolicHom :
    (cs.parabolicHom cs' hf).range = cs'.parabolic (Set.range f) := by
  rw [MonoidHom.range_eq_map, ← cs.parabolic_univ, map_parabolic_parabolicHom, Set.image_univ]

/-- The length in `W'` of the image of `w` is the least length of a word in `B` spelling it: a
reduced word for it in `W'` has all of its letters in `Set.range f`. -/
private theorem isLeast_length_parabolicHom (w : W) :
    IsLeast {n | ∃ ω : List B, cs.parabolicHom cs' hf (cs.wordProd ω) = cs.parabolicHom cs' hf w ∧
      ω.length = n} (cs'.length (cs.parabolicHom cs' hf w)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ, hσw⟩ := cs'.exists_isReduced (cs.parabolicHom cs' hf w)
    have hmem : cs'.wordProd σ ∈ cs'.parabolic (Set.range f) := by
      rw [← hσw, ← range_parabolicHom cs hf]
      exact ⟨w, rfl⟩
    obtain ⟨τ, rfl⟩ : σ ∈ Set.range (List.map f) := by
      rw [Set.range_list_map]
      exact fun i hi ↦
        cs'.simple_mem_parabolic_iff.mp (cs'.simple_mem_parabolic_of_isReduced σ hσ hmem i hi)
    refine ⟨τ, by rw [parabolicHom_wordProd, ← hσw], ?_⟩
    rw [hσw, hσ.eq, List.length_map]
  · rintro n ⟨ω, hω, rfl⟩
    rw [← hω, parabolicHom_wordProd]
    exact (cs'.length_wordProd_le _).trans_eq (List.length_map _)

/-- The exchange condition of `W'`, read on words in `B`: deleting a letter of a word in `B` that is
reduced in `W'` realizes right multiplication by a right descent. -/
private theorem exchange_parabolicHom (ω : List B) (i : B)
    (hlen : cs'.length (cs.parabolicHom cs' hf (cs.wordProd ω)) = ω.length)
    (hle : cs'.length (cs.parabolicHom cs' hf (cs.wordProd ω * cs.simple i)) ≤ ω.length) :
    ∃ j < ω.length, cs.parabolicHom cs' hf (cs.wordProd (ω.eraseIdx j)) =
      cs.parabolicHom cs' hf (cs.wordProd ω * cs.simple i) := by
  rw [parabolicHom_wordProd] at hlen
  rw [map_mul, parabolicHom_wordProd, parabolicHom_simple] at hle ⊢
  have hred : cs'.IsReduced (ω.map f) := by rw [IsReduced, hlen, List.length_map]
  have hdesc : cs'.IsRightDescent (cs'.wordProd (ω.map f)) (f i) := by
    rcases cs'.length_mul_simple (cs'.wordProd (ω.map f)) (f i) with h | h
    · omega
    · rw [IsRightDescent]
      omega
  obtain ⟨j, hj, hje, -⟩ := cs'.exchangeCondition_right hred hdesc
  refine ⟨j, by simpa using hj, ?_⟩
  rw [parabolicHom_wordProd, hje, List.eraseIdx_map]

/-- **The homomorphism `CoxeterSystem.parabolicHom` preserves lengths.** -/
@[simp]
theorem length_parabolicHom (w : W) : cs'.length (cs.parabolicHom cs' hf w) = cs.length w :=
  length_eq_of_exchange (cs := cs) _ cs'.length
    (fun i j ↦ by rw [parabolicHom_simple, parabolicHom_simple, orderOf_simple_mul_simple, hf])
    (isLeast_length_parabolicHom cs hf) (exchange_parabolicHom cs hf) w

/-- The index `f i` is a left descent of the image of `w` under `CoxeterSystem.parabolicHom`
exactly when `i` is a left descent of `w`. -/
@[simp]
theorem isLeftDescent_parabolicHom_iff {w : W} {i : B} :
    cs'.IsLeftDescent (cs.parabolicHom cs' hf w) (f i) ↔ cs.IsLeftDescent w i := by
  rw [IsLeftDescent, IsLeftDescent, ← parabolicHom_simple cs hf, ← map_mul, length_parabolicHom,
    length_parabolicHom]

/-- The index `f i` is a right descent of the image of `w` under `CoxeterSystem.parabolicHom`
exactly when `i` is a right descent of `w`. -/
@[simp]
theorem isRightDescent_parabolicHom_iff {w : W} {i : B} :
    cs'.IsRightDescent (cs.parabolicHom cs' hf w) (f i) ↔ cs.IsRightDescent w i := by
  rw [IsRightDescent, IsRightDescent, ← parabolicHom_simple cs hf, ← map_mul, length_parabolicHom,
    length_parabolicHom]

/-- **The homomorphism `CoxeterSystem.parabolicHom` is injective**: the Coxeter relations of `M`
are the only relations among the simple reflections `s' (f i)` of `W'`. -/
theorem parabolicHom_injective : Function.Injective (cs.parabolicHom cs' hf) :=
  injective_of_exchange (cs := cs) _ cs'.length
    (fun i j ↦ by rw [parabolicHom_simple, parabolicHom_simple, orderOf_simple_mul_simple, hf])
    (isLeast_length_parabolicHom cs hf) (exchange_parabolicHom cs hf)

/-- The image of `w` under `CoxeterSystem.parabolicHom` lies in the standard parabolic subgroup of
`f '' J` exactly when `w` lies in that of `J`. -/
@[simp]
theorem parabolicHom_mem_parabolic_image_iff {J : Set B} {w : W} :
    cs.parabolicHom cs' hf w ∈ cs'.parabolic (f '' J) ↔ w ∈ cs.parabolic J := by
  rw [← map_parabolic_parabolicHom cs hf]
  exact Subgroup.mem_map_iff_mem (parabolicHom_injective cs hf)

include cs hf in
/-- **The standard parabolic subgroup of `Set.range f` has the order of `W`**: it is the injective
image of `CoxeterSystem.parabolicHom`. -/
theorem card_parabolic_range : Nat.card (cs'.parabolic (Set.range f)) = Nat.card W := by
  rw [← range_parabolicHom cs hf]
  exact (Nat.card_congr (MonoidHom.ofInjective (parabolicHom_injective cs hf)).toEquiv).symm

include hf in
/-- A word in `B` is reduced exactly when its image under `f` is reduced in `W'`. -/
theorem isReduced_map_iff {ω : List B} : cs'.IsReduced (ω.map f) ↔ cs.IsReduced ω := by
  rw [IsReduced, IsReduced, ← parabolicHom_wordProd cs hf, length_parabolicHom, List.length_map]

/-- **The homomorphism `CoxeterSystem.parabolicHom` preserves and reflects the Bruhat order.** -/
@[simp]
theorem bruhatLE_parabolicHom_iff {u w : W} :
    cs'.BruhatLE (cs.parabolicHom cs' hf u) (cs.parabolicHom cs' hf w) ↔ cs.BruhatLE u w :=
  cs.bruhatLE_apply_iff_of_length_eq cs' _ (length_parabolicHom cs hf)

end CoxeterSystem
