/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Tuple
import TauCeti.AlgebraicTopology.CyclicCategory.Relations
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The windows of a morphism of the paracyclic category

A morphism `f : [m] ⟶ [n]` of the paracyclic category `Λ_∞` divides the integers into the intervals
`(f (j - 1), f j]`. Modulo `n + 1`, the intervals for `0 ≤ j ≤ m` become lists of elements of
`{0, …, n}`, the *windows* of `f`, which together contain each element once. The action
`TauCeti.ParacyclicCategory.barMap` of `f` on tuples of elements of a monoid multiplies the entries
over each window.

The windows determine the action of `f` on cyclic bar constructions also where there are no elements
to speak of, as for a monoid object of a symmetric monoidal category. They encode the description of
Connes' cyclic category `Λ` by maps of finite sets with an ordering of their fibers. Here they are
studied as the universal case of the action on tuples, that of the tuple of generators of a free
monoid (`TauCeti.ParacyclicCategory.toList_barMap_of`).

## Main definitions

* `TauCeti.ParacyclicCategory.window f j`: the window of `f` at `j`.

## Main results

* `TauCeti.ParacyclicCategory.window_comp`: the windows of a composite.
* `TauCeti.ParacyclicCategory.window_eq_of_homRel`: the windows only depend on the image in `Λ`.
* `TauCeti.ParacyclicCategory.perm_flatMap_window`: the windows contain every element once.
* `TauCeti.ParacyclicCategory.window_τ`, `TauCeti.ParacyclicCategory.length_window_δ`,
  `TauCeti.ParacyclicCategory.length_window_σ`: the windows of the cyclic operator, and the lengths
  of the windows of the coface and codegeneracy maps.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  Appendix B.
-/

public section

open CategoryTheory

namespace TauCeti.ParacyclicCategory

variable {n : ℕ} {a b c : ParacyclicCategory}

/-- The window of a morphism `f : [m] ⟶ [n]` of the paracyclic category at `j`: the list of the
residues modulo `n + 1` of the integers `i` with `f (j - 1) < i ≤ f j`, in increasing order of
`i`. -/
def window (f : a ⟶ b) (j : Fin (a.len + 1)) : List (Fin (b.len + 1)) :=
  (Int.range (f ((j : ℕ) - 1) + 1) (f (j : ℕ) + 1)).map (periodicExtension id)

/-- The defining formula of `window`. -/
lemma window_apply (f : a ⟶ b) (j : Fin (a.len + 1)) : window f j =
    (Int.range (f ((j : ℕ) - 1) + 1) (f (j : ℕ) + 1)).map (periodicExtension id) :=
  (rfl)

/-- The action of `f` on tuples multiplies the entries over each window. -/
lemma barMap_eq_prod_map_window {M : Type*} [Monoid M] (f : a ⟶ b) (x : Fin (b.len + 1) → M)
    (j : Fin (a.len + 1)) : barMap f x j = ((window f j).map x).prod := by
  rw [window_apply, List.map_map, comp_periodicExtension, Function.comp_id, barMap_apply]

/-- The number of elements of a window. -/
lemma length_window (f : a ⟶ b) (j : Fin (a.len + 1)) :
    (window f j).length = (f (j : ℕ) - f ((j : ℕ) - 1)).toNat := by
  rw [window_apply, List.length_map, Int.range, List.length_map, List.length_range,
    add_sub_add_right_eq_sub]

/-- The product of generators of a free monoid is the word formed by them. -/
private lemma toList_prod_map_of {α β : Type*} (g : α → β) (l : List α) :
    (l.map fun i ↦ FreeMonoid.of (g i)).prod.toList = l.map g := by
  -- `List.flatMap` is the concatenation of `List.map` by definition.
  rw [FreeMonoid.toList_prod, List.map_map]
  exact List.map_eq_flatMap.symm

/-- The windows are the value of the action of `f` on the tuple of generators of a free monoid. -/
lemma toList_barMap_of (f : a ⟶ b) (j : Fin (a.len + 1)) :
    (barMap f FreeMonoid.of j).toList = window f j := by
  rw [barMap_eq_prod_map_window, toList_prod_map_of, List.map_id']

/-- The windows of the identity have one element. -/
@[simp]
lemma window_id (j : Fin (a.len + 1)) : window (𝟙 a) j = [j] := by
  rw [← toList_barMap_of, barMap_id, FreeMonoid.toList_of]

/-- The windows of a composite are the concatenations of windows. -/
lemma window_comp (f : a ⟶ b) (g : b ⟶ c) (j : Fin (a.len + 1)) :
    window (f ≫ g) j = (window f j).flatMap (window g) := by
  rw [← toList_barMap_of, barMap_comp, barMap_eq_prod_map_window, FreeMonoid.toList_prod,
    List.map_map, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun i _ ↦ toList_barMap_of g i)

/-- Morphisms of `Λ_∞` with the same image in `Λ` have the same windows. -/
lemma window_eq_of_homRel {f g : a ⟶ b} (h : homRel f g) : window f = window g :=
  funext fun j ↦ by rw [← toList_barMap_of, barMap_eq_of_homRel h, toList_barMap_of]

/-- The windows of the cyclic operator `τ_n` have one element. -/
@[simp]
lemma window_τ (j : Fin (n + 1)) : window (τ n) j = [(finRotate (n + 1)).symm j] :=
  (toList_barMap_of (τ n) j).symm.trans (by
    rw [barMap_τ, Function.comp_apply, FreeMonoid.toList_of])

/-- The concatenation of all windows of `f` lists the residues of `f (-1) + 1, …, f m`. -/
lemma flatMap_window (f : a ⟶ b) : (List.finRange (a.len + 1)).flatMap (window f) =
    (Int.range (f (-1) + 1) (f (-1) + 1 + (b.len + 1 : ℕ))).map (periodicExtension id) := by
  have h := congrArg FreeMonoid.toList
    (prod_map_intRange_periodicExtension_barMap f FreeMonoid.of (-1) (a.len : ℤ))
  have hf : f (a.len : ℤ) + 1 = f (-1) + 1 + (b.len + 1 : ℕ) := by
    have := map_add_mul_len f (-1) 1
    rw [show (-1 : ℤ) + 1 * ((a.len : ℤ) + 1) = a.len by ring] at this
    rw [this]
    push_cast
    ring
  rw [hf, neg_add_cancel, ← Nat.cast_succ, map_intRange_zero_periodicExtension (barMap f _),
    List.ofFn_eq_map, FreeMonoid.toList_prod, List.map_map] at h
  have h' := toList_prod_map_of (periodicExtension (d := b.len + 1) id)
    (Int.range (f (-1) + 1) (f (-1) + 1 + (b.len + 1 : ℕ)))
  rw [show periodicExtension FreeMonoid.of = fun i ↦ FreeMonoid.of (periodicExtension id i) from
    (comp_periodicExtension (d := b.len + 1) FreeMonoid.of id).symm, h'] at h
  refine Eq.trans ?_ h
  exact congrArg List.flatten (List.map_congr_left fun j _ ↦ (toList_barMap_of f j).symm)

/-- The windows of `f` enumerate all residues, each of them once. -/
lemma perm_flatMap_window (f : a ⟶ b) :
    (List.finRange (b.len + 1)).Perm ((List.finRange (a.len + 1)).flatMap (window f)) := by
  have h := (periodic_periodicExtension (d := b.len + 1) id).isRotated_map_intRange_add (f (-1) + 1)
  rw [flatMap_window]
  refine .trans (.of_eq ?_) h.perm.symm
  rw [← List.ofFn_id]
  exact congrArg List.ofFn (funext fun r ↦ (periodicExtension_natCast id r).symm)

/-- If `f (-1) = -1`, for example for a morphism of the simplex category preserving the greatest
element, the windows enumerate the residues in increasing order. -/
lemma finRange_eq_flatMap_window (f : a ⟶ b) (hf : f (-1) = -1) :
    List.finRange (b.len + 1) = (List.finRange (a.len + 1)).flatMap (window f) := by
  rw [flatMap_window, hf, neg_add_cancel, zero_add, map_intRange_zero_periodicExtension,
    List.ofFn_id]

/-- The first window of `τ_n` consists of the last residue. -/
lemma window_τ_zero : window (τ n) (0 : Fin (n + 1)) = [Fin.last n] :=
  (window_τ 0).trans (by rw [Fin.finRotate_symm_zero])

/-- The window of `τ_n` at `j + 1` consists of `j`. -/
lemma window_τ_succ (j : Fin n) : window (τ n) j.succ = [j.castSucc] :=
  (window_τ j.succ).trans (by rw [Fin.finRotate_symm_succ])

/-- The windows of a coface map other than the last one are in increasing order. -/
lemma finRange_eq_flatMap_window_δ (i : Fin (n + 1)) : List.finRange (n + 2) =
    (List.finRange (n + 1)).flatMap (window (fromSimplex.map (SimplexCategory.δ i.castSucc))) :=
  finRange_eq_flatMap_window _ (δ_apply_neg_one _ (Nat.le_of_lt_succ i.isLt))

/-- The `i`-th window of the coface map `δ i`, for `i` not the last index, has two elements; its
other windows have one element. -/
lemma length_window_δ (i j : Fin (n + 1)) :
    (window (fromSimplex.map (SimplexCategory.δ i.castSucc)) j).length =
      if j = i then 2 else 1 := by
  have h₁ := fromSimplex_map_δ_apply_natCast_sub_one i.castSucc (Nat.le_of_lt_succ i.isLt) j.isLt.le
  have h₂ := fromSimplex_map_δ_apply_natCast i.castSucc (Nat.le_of_lt_succ j.isLt)
  refine (length_window _ _).trans ?_
  rw [h₁, h₂, Fin.val_castSucc]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- The windows of a codegeneracy map are in increasing order. -/
lemma finRange_eq_flatMap_window_σ (i : Fin (n + 1)) : List.finRange (n + 1) =
    (List.finRange (n + 2)).flatMap (window (fromSimplex.map (SimplexCategory.σ i))) :=
  finRange_eq_flatMap_window _ (σ_apply_neg_one i)

/-- The window of the codegeneracy map `σ i` at `i + 1` is empty; its other windows have one
element. -/
lemma length_window_σ (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (window (fromSimplex.map (SimplexCategory.σ i)) j).length = if j = i.succ then 0 else 1 := by
  have h₁ := fromSimplex_map_σ_apply_natCast_sub_one i j.isLt.le
  have h₂ := fromSimplex_map_σ_apply_natCast i (Nat.le_of_lt_succ j.isLt)
  refine (length_window _ _).trans ?_
  rw [h₁, h₂]
  simp only [Fin.ext_iff, Fin.val_succ]
  split_ifs <;> omega

end TauCeti.ParacyclicCategory
