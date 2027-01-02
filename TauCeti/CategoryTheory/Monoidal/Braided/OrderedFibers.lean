/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.ListTensor
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
public import TauCeti.CategoryTheory.Monoidal.ListTensor.Const
public import TauCeti.Data.List.Flatten

/-!
# Multiplying the factors of a tensor power along ordered fibers

Let `M` be a monoid object of a symmetric monoidal category. A map of finite sets
`{0, …, n - 1} → {0, …, m - 1}` with a linear ordering of each fiber induces a map

```text
M^{⊗ n} ⟶ M^{⊗ m}
```

which multiplies the factors over each fiber, in the order of the fiber. The symmetry brings the
factors into the required order. We give the map of finite sets by the lists
`L 0, …, L (m - 1)` of elements of its fibers, which together contain each element of
`{0, …, n - 1}` once.

These maps are compatible with composition (`TauCeti.tensorPowMulFibers_comp`): the category of
finite sets and maps with ordered fibers acts on the tensor powers of `M`. This is the coherence
needed to construct cyclic and symmetric bar constructions, as the category `Δ`, Connes' cyclic
category and the symmetric groups all map to it. It follows from the coherence theorem for ordered
tensor products, `TauCeti.listTensorPermIso`. For commutative `M`, multiplying along the fibers and
then multiplying the results is multiplying all factors
(`TauCeti.tensorPowMulFibers_tensorPowLift_id`).

## Main definitions

* `TauCeti.tensorPowMulFibers M L h`: multiplication along the fibers `L`.

## Main results

* `TauCeti.tensorPowMulFibers_comp`: compatibility with composition.
* `TauCeti.tensorPowMulFibers_naturality`: compatibility with homomorphisms of monoid objects.
* `TauCeti.tensorPowMulFibers_succ`, `TauCeti.tensorPowMulFibers_eq_mul_whiskerRight`,
  `TauCeti.tensorPowMulFibers_eq_one_whiskerRight`: the maps for order-preserving maps of sets, in
  terms of the multiplication and the unit of `M`.
* `TauCeti.tensorPowMulFibers_rotate`: the map for a cyclic rotation is the cyclic shift.

## References

* J.-L. Loday, *Cyclic homology*, 2nd ed., Grundlehren der mathematischen Wissenschaften 301,
  Springer, 1998, §6.1.
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  Appendix B.
-/

public section

open CategoryTheory MonoidalCategory MonObj

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (M : C) [MonObj M] {m n p : ℕ}

/-- The map `tensorPow M n ⟶ tensorPow M m` whose `j`-th component is the product of the factors
with labels in the list `L j`, in the order of that list. -/
noncomputable def tensorPowMulFibers (L : Fin m → List (Fin n))
    (h : (List.finRange n).Perm ((List.finRange m).flatMap L)) : tensorPow M n ⟶ tensorPow M m :=
  (listTensorConstIso M (List.finRange n) List.length_finRange).inv ≫
    (listTensorPermIso (fun _ ↦ M) h).hom ≫ listTensorMulBlocks M L (List.finRange m) ≫
      (listTensorConstIso M (List.finRange m) List.length_finRange).hom

/-- The defining formula of `tensorPowMulFibers`. -/
lemma tensorPowMulFibers_def (L : Fin m → List (Fin n))
    (h : (List.finRange n).Perm ((List.finRange m).flatMap L)) :
    tensorPowMulFibers M L h = (listTensorConstIso M (List.finRange n) List.length_finRange).inv ≫
      (listTensorPermIso (fun _ ↦ M) h).hom ≫ listTensorMulBlocks M L (List.finRange m) ≫
        (listTensorConstIso M (List.finRange m) List.length_finRange).hom :=
  (rfl)

/-- Multiplying along equal families of fibers gives equal maps. -/
lemma tensorPowMulFibers_congr {L L' : Fin m → List (Fin n)} (e : L = L')
    (h : (List.finRange n).Perm ((List.finRange m).flatMap L)) :
    tensorPowMulFibers M L h = tensorPowMulFibers M L' (e ▸ h) := by
  subst e
  rfl

/-- If the concatenation of the fibers is in increasing order, no factors are permuted. -/
lemma tensorPowMulFibers_eq_tensorPowMulBlocks (L : Fin m → List (Fin n))
    (h : List.finRange n = (List.finRange m).flatMap L) :
    tensorPowMulFibers M L (.of_eq h) =
      tensorPowMulBlocks M L (List.finRange m) (by rw [← h, List.length_finRange])
        List.length_finRange := by
  rw [tensorPowMulFibers_def, tensorPowMulBlocks_def, listTensorPermIso_of_eq _ h, Iso.inv_comp_eq,
    eqToIso.hom,
    ← eqToHom_comp_listTensorConstIso_hom_assoc M h (by rw [← h, List.length_finRange]),
    Iso.hom_inv_id_assoc]

/-- Multiplying along the one-element fibers `[j]` is the identity. -/
@[simp]
lemma tensorPowMulFibers_singleton (h : (List.finRange n).Perm ((List.finRange n).flatMap ([·]))) :
    tensorPowMulFibers M (fun j : Fin n ↦ [j]) h = 𝟙 _ :=
  (tensorPowMulFibers_eq_tensorPowMulBlocks M _ (List.flatMap_singleton' _).symm).trans
    (tensorPowMulBlocks_eq_id M _ _ (fun _ _ ↦ rfl) _ _)

/-- **Functoriality**: multiplying along the fibers `L` and then along the fibers `K` is multiplying
along the fibers `(K k).flatMap L`. -/
@[reassoc]
lemma tensorPowMulFibers_comp {L : Fin m → List (Fin n)} {K : Fin p → List (Fin m)}
    (h : (List.finRange n).Perm ((List.finRange m).flatMap L))
    (h' : (List.finRange m).Perm ((List.finRange p).flatMap K)) :
    tensorPowMulFibers M L h ≫ tensorPowMulFibers M K h' =
      tensorPowMulFibers M (fun k ↦ (K k).flatMap L) (h.trans_flatMap h') := by
  have hL : ∀ j ∈ List.finRange m, ∀ k ∈ List.finRange m, j ≠ k →
      ∀ a ∈ L j, a ∈ L k → (β_ M M).hom = 𝟙 _ := fun j hj k hk hjk a ha ha' ↦
    ((List.nodup_flatMap.1 (h.nodup (List.nodup_finRange n))).2.forall hj hk hjk ha ha').elim
  have key : listTensorMulBlocks M L (List.finRange m) ≫ (listTensorPermIso (fun _ ↦ M) h').hom =
      (listTensorPermIso (fun _ ↦ M) (h'.flatMap_right L)).hom ≫
        listTensorMulBlocks M L ((List.finRange p).flatMap K) := by
    rw [listTensorMulBlocks_def, listTensorMulBlocks_def, Category.assoc,
      listTensorPermIso_hom_naturality, listTensorPermIso_flatMap_right_hom_assoc _ L h' hL]
  simp only [tensorPowMulFibers_def, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% key,
    listTensorMulBlocks_listTensorMulBlocks_assoc,
    listTensorPermIso_hom_listTensorPermIso_hom_assoc]
  rw [listTensorPermIso_hom_eqToHom_assoc _ _ List.flatMap_assoc]

/-- Homomorphisms of monoid objects commute with multiplication along ordered fibers. -/
@[reassoc]
lemma tensorPowMulFibers_naturality {M N : C} [MonObj M] [MonObj N] (f : M ⟶ N) [IsMonHom f]
    (L : Fin m → List (Fin n)) (h : (List.finRange n).Perm ((List.finRange m).flatMap L)) :
    tensorPowMap f n ≫ tensorPowMulFibers N L h = tensorPowMulFibers M L h ≫ tensorPowMap f m := by
  rw [tensorPowMulFibers_def, tensorPowMulFibers_def, ← cancel_epi
    (listTensorConstIso M (List.finRange n) List.length_finRange).hom,
    ← listTensorConstIso_hom_naturality_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, listTensorPermIso_hom_naturality_assoc,
    listTensorMulBlocks_naturality_assoc, listTensorConstIso_hom_naturality]

/-- In a commutative monoid object, multiplying along ordered fibers and then multiplying the
results is multiplying all factors. -/
@[reassoc (attr := simp)]
lemma tensorPowMulFibers_tensorPowLift_id [IsCommMonObj M] (L : Fin m → List (Fin n))
    (h : (List.finRange n).Perm ((List.finRange m).flatMap L)) :
    tensorPowMulFibers M L h ≫ tensorPowLift (𝟙 M) m = tensorPowLift (𝟙 M) n := by
  rw [tensorPowMulFibers_def, Category.assoc, Iso.inv_comp_eq]
  simp

/-! ### Order-preserving fibers and the cyclic rotation -/

/-- The first fiber and the other ones together have `n` elements. -/
private lemma length_zero_add_length_flatMap_succ {L : Fin (m + 1) → List (Fin n)}
    (h : List.finRange n = (List.finRange (m + 1)).flatMap L) :
    (L 0).length + (((List.finRange m).map Fin.succ).flatMap L).length = n := by
  rw [← List.length_append, ← List.flatMap_cons, ← List.finRange_succ, ← h, List.length_finRange]

/-- Let the fibers `L` and the fibers `L₀` each concatenate to `0, 1, 2, …` in increasing order. If
the fibers of `L` other than the first one have the lengths of the fibers `L₀`, the first one has
one element, and multiplying along `L` leaves the first factor unchanged and multiplies the others
along `L₀`. -/
lemma tensorPowMulFibers_succ {L : Fin (m + 1) → List (Fin (n + 1))} {L₀ : Fin m → List (Fin n)}
    (h : List.finRange (n + 1) = (List.finRange (m + 1)).flatMap L)
    (h₀ : List.finRange n = (List.finRange m).flatMap L₀)
    (hL₀ : ∀ j, (L j.succ).length = (L₀ j).length) :
    tensorPowMulFibers M L (.of_eq h) = M ◁ tensorPowMulFibers M L₀ (.of_eq h₀) := by
  have hl : ((List.finRange m).flatMap L₀).length = n := by rw [← h₀, List.length_finRange]
  have e : (((List.finRange m).map Fin.succ).flatMap L).length = n := by
    refine Eq.trans ?_ hl
    simp only [List.flatMap_map, List.length_flatMap, hL₀]
  have hL : (L 0).length = 1 := by
    have := length_zero_add_length_flatMap_succ h
    omega
  rw [tensorPowMulFibers_eq_tensorPowMulBlocks M L h,
    tensorPowMulFibers_eq_tensorPowMulBlocks M L₀ h₀,
    ← tensorPowMulBlocks_congr M (N := (List.finRange m).map Fin.succ) (L := L) _ e (by simp) hl,
    ← tensorPowMulBlocks_cons_of_length_eq_one M L (j := 0) _ hL]
  · simp only [← List.finRange_succ]
  · exact List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun j _ ↦ hL₀ j)

/-- If the fibers concatenate to `0, …, n + 1` in increasing order and all but the first one have
one element, the first one has two, and multiplying along the fibers multiplies the first two
factors. -/
lemma tensorPowMulFibers_eq_mul_whiskerRight {L : Fin (n + 1) → List (Fin (n + 2))}
    (h : List.finRange (n + 2) = (List.finRange (n + 1)).flatMap L)
    (hL' : ∀ j : Fin n, (L j.succ).length = 1) :
    tensorPowMulFibers M L (.of_eq h) = (α_ M M (tensorPow M n)).inv ≫ μ ▷ tensorPow M n := by
  have e : (((List.finRange n).map Fin.succ).flatMap L).length = n := by
    simp [List.flatMap_map, List.length_flatMap, hL']
  have hL : (L 0).length = 2 := by
    have := length_zero_add_length_flatMap_succ h
    omega
  rw [tensorPowMulFibers_eq_tensorPowMulBlocks M L h, ← tensorHom_id,
    ← tensorPowMulBlocks_eq_id M L ((List.finRange n).map Fin.succ)
      (List.forall_mem_map.2 fun j _ ↦ hL' j) e (by simp),
    ← tensorPowMulBlocks_cons_of_length_eq_two M L (j := 0) _ hL]
  simp only [← List.finRange_succ]

/-- If the fibers concatenate to `0, …, n - 1` in increasing order and all but the first one have
one element, the first one is empty, and multiplying along the fibers inserts the unit of `M` as the
first factor. -/
lemma tensorPowMulFibers_eq_one_whiskerRight {L : Fin (n + 1) → List (Fin n)}
    (h : List.finRange n = (List.finRange (n + 1)).flatMap L)
    (hL' : ∀ j : Fin n, (L j.succ).length = 1) :
    tensorPowMulFibers M L (.of_eq h) = (λ_ (tensorPow M n)).inv ≫ η ▷ tensorPow M n := by
  have e : (((List.finRange n).map Fin.succ).flatMap L).length = n := by
    simp [List.flatMap_map, List.length_flatMap, hL']
  have hL : (L 0).length = 0 := by
    have := length_zero_add_length_flatMap_succ h
    omega
  rw [tensorPowMulFibers_eq_tensorPowMulBlocks M L h,
    ← Category.id_comp ((λ_ (tensorPow M n)).inv ≫ _),
    ← tensorPowMulBlocks_eq_id M L ((List.finRange n).map Fin.succ)
      (List.forall_mem_map.2 fun j _ ↦ hL' j) e (by simp),
    ← tensorPowMulBlocks_cons_of_length_eq_zero M L (j := 0) _ hL]
  simp only [← List.finRange_succ]

/-- Forgetting the labels turns moving the first factor to the end into the cyclic shift of a tensor
power. -/
lemma listTensorPermIso_perm_append_singleton_hom_listTensorConstIso_hom {ι : Type*} (A : C)
    {a : ι} {l : List ι} (ha : a ∉ l) (h : l.length = n) :
    (listTensorPermIso (fun _ ↦ A) (List.perm_append_singleton a l).symm).hom ≫
        (listTensorConstIso A (l ++ [a]) (by simp [h])).hom =
      (listTensorConstIso A (a :: l) (by simp [h])).hom ≫ (tensorPowShiftIso A n).hom := by
  rw [← listTensorAppendIso_hom_listTensorConstIso_hom_tensorPowSuccIso_hom A l a h, tensorHom_def',
    Category.assoc, listTensorPermIso_perm_append_singleton_hom_assoc _ fun h ↦ (ha h).elim,
    tensorPowShiftIso_hom, listTensorConstIso_cons, whiskerLeftIso_hom,
    BraidedCategory.braiding_naturality_right_assoc]

/-- **The cyclic rotation.** If the fibers after the first one are `[0], …, [n - 1]`, the first one
is `[n]`, and multiplying along the fibers is the inverse of the cyclic shift
`tensorPowShiftIso M n`: the last factor becomes the first one. -/
lemma tensorPowMulFibers_rotate {L : Fin (n + 1) → List (Fin (n + 1))}
    (hL : ∀ j : Fin n, L j.succ = [j.castSucc])
    (h : (List.finRange (n + 1)).Perm ((List.finRange (n + 1)).flatMap L)) :
    tensorPowMulFibers M L h = (tensorPowShiftIso M n).inv := by
  have h₀ : L 0 = [Fin.last n] := by
    have h' := (List.Perm.of_eq List.finRange_succ_last.symm).trans h
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map] at h'
    simp only [hL, ← List.map_eq_flatMap] at h'
    exact List.perm_singleton.1 ((List.perm_append_right_iff _).1
      (List.perm_append_comm.trans h')).symm
  have e : (List.finRange (n + 1)).flatMap L =
      Fin.last n :: (List.finRange n).map Fin.castSucc := by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, h₀, List.singleton_append,
      List.map_eq_flatMap]
    simp only [hL]
  have hl : ((List.finRange (n + 1)).flatMap L).length = n + 1 := by simp [e]
  have hmul := tensorPowMulBlocks_eq_id M L (List.finRange (n + 1))
    (fun j _ ↦ by cases j using Fin.cases <;> simp [h₀, hL]) hl List.length_finRange
  rw [tensorPowMulBlocks_def, Iso.inv_comp_eq, Category.comp_id] at hmul
  rw [tensorPowMulFibers_def, hmul]
  clear hmul
  -- Generalize the proofs about the two lists, in order to rewrite the lists in the types.
  generalize_proofs h₁
  revert h h₁ hl
  rw [e, List.finRange_succ_last]
  intro h h₁ hl
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv, Category.assoc,
    ← listTensorPermIso_perm_append_singleton_hom_listTensorConstIso_hom M (by simp) (by simp),
    listTensorPermIso_hom_listTensorPermIso_hom_assoc, listTensorPermIso_self, Iso.refl_hom,
    Category.id_comp]

end TauCeti
