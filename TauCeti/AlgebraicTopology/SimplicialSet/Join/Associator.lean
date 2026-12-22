/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Triple

/-!
# The associator of the join

Maps to the two bracketings `(K ⋆ L) ⋆ M` and `K ⋆ (L ⋆ M)` of a triple join are both described by
triple join data (`SSet.TripleJoinData`). Comparing the two descriptions gives the natural
isomorphism `(K ⋆ L) ⋆ M ≅ K ⋆ (L ⋆ M)`, which lies over `Δ[2]` and is compatible with the
inclusions of the three factors and of the partial joins `K ⋆ L` and `L ⋆ M`. It is used to compare
iterated slices with slices over a join.

## Main definitions

* `SSet.join.associator`: the isomorphism `(K ⋆ L) ⋆ M ≅ K ⋆ (L ⋆ M)`.

## Main results

* `SSet.join.rightTripleHomEquiv_comp_associator_hom`: composing a map to `(K ⋆ L) ⋆ M` with the
  associator does not change its triple join data.
* `SSet.join.inl_inl_associator_hom`, `SSet.join.inr_inl_associator_hom`,
  `SSet.join.inr_associator_hom`: the associator carries the inclusions of `K`, `L` and `M` to the
  inclusions of `K`, `L` and `M`.
* `SSet.join.inl_associator_hom`, `SSet.join.inr_associator_inv`,
  `SSet.join.map_inl_id_associator_hom`: the associator on the joins `K ⋆ L`, `L ⋆ M` and `K ⋆ M` of
  two of the factors.
* `SSet.join.map_associator_hom`: the associator is natural in the three factors.
* `SSet.join.associator_hom_comp_stdSimplexIso`: for `K = L = M = Δ[0]`, the associator corresponds
  to the identity of `Δ[2]`, so it preserves the three vertices in their order.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.8 (the simplicial join).
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet.join

variable {X K L M K' L' M' : SSet.{u}}

variable (K L M) in
/-- The associator of the join, `(K ⋆ L) ⋆ M ≅ K ⋆ (L ⋆ M)`: both sides represent triple join
data. -/
noncomputable def associator : join (join K L) M ≅ join K (join L M) where
  hom := rightTripleHomEquiv.symm (leftTripleHomEquiv (𝟙 _))
  inv := leftTripleHomEquiv.symm (rightTripleHomEquiv (𝟙 _))
  hom_inv_id := by
    apply leftTripleHomEquiv.injective
    rw [leftTripleHomEquiv_comp, Equiv.apply_symm_apply, ← rightTripleHomEquiv_comp,
      Category.comp_id, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply rightTripleHomEquiv.injective
    rw [rightTripleHomEquiv_comp, Equiv.apply_symm_apply, ← leftTripleHomEquiv_comp,
      Category.comp_id, Equiv.apply_symm_apply]

/-- Composing a map to `(K ⋆ L) ⋆ M` with the associator does not change its triple join data. -/
@[simp high]
lemma rightTripleHomEquiv_comp_associator_hom (F : X ⟶ join (join K L) M) :
    rightTripleHomEquiv (F ≫ (associator K L M).hom) = leftTripleHomEquiv F := by
  rw [rightTripleHomEquiv_comp, associator, Equiv.apply_symm_apply, ← leftTripleHomEquiv_comp,
    Category.comp_id]

/-- Composing a map to `K ⋆ (L ⋆ M)` with the inverse of the associator does not change its triple
join data. -/
@[simp high]
lemma leftTripleHomEquiv_comp_associator_inv (F : X ⟶ join K (join L M)) :
    leftTripleHomEquiv (F ≫ (associator K L M).inv) = rightTripleHomEquiv F := by
  rw [← rightTripleHomEquiv_comp_associator_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (K L M) in
/-- The associator lies over `Δ[2]`. -/
@[reassoc (attr := simp)]
lemma associator_hom_rightTripleπ :
    (associator K L M).hom ≫ rightTripleπ K L M = leftTripleπ K L M := by
  rw [← rightTripleHomEquiv_p, ← Category.id_comp (associator K L M).hom,
    rightTripleHomEquiv_comp_associator_hom, leftTripleHomEquiv_p, Category.id_comp]

variable (K L M) in
/-- The inverse of the associator lies over `Δ[2]`. -/
@[reassoc (attr := simp)]
lemma associator_inv_leftTripleπ :
    (associator K L M).inv ≫ leftTripleπ K L M = rightTripleπ K L M := by
  rw [Iso.inv_comp_eq, associator_hom_rightTripleπ]

/-- The associator is natural in the three factors. -/
@[reassoc (attr := simp)]
lemma map_associator_hom (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    map (map f g) h ≫ (associator K' L' M').hom = (associator K L M).hom ≫ map f (map g h) := by
  apply rightTripleHomEquiv.injective
  rw [rightTripleHomEquiv_comp_associator_hom, rightTripleHomEquiv_comp_map,
    ← Category.id_comp (map (map f g) h), leftTripleHomEquiv_comp_map,
    ← rightTripleHomEquiv_comp_associator_hom, Category.id_comp]

/-- The inverse of the associator is natural in the three factors. -/
@[reassoc (attr := simp)]
lemma map_associator_inv (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    map f (map g h) ≫ (associator K' L' M').inv = (associator K L M).inv ≫ map (map f g) h := by
  rw [Iso.comp_inv_eq, Category.assoc, map_associator_hom, Iso.inv_hom_id_assoc]

/-- If the inclusion `i` of a factor lies over the vertex `e`, and on the part of `(K ⋆ L) ⋆ M` over
`e` the associator is the composite of a retraction `r` of `i` and the inclusion `j`, then the
associator carries `i` to `j`. -/
private lemma comp_associator_hom_of_fiber {A : SSet.{u}} (i : A ⟶ join (join K L) M) [Mono i]
    (j : A ⟶ join K (join L M)) {p : join (join K L) M ⟶ Δ[2]} {e : Fin 3}
    (hi : i ≫ p = const (stdSimplex.const 2 e _)) (r : (joinFiber p e : SSet) ⟶ A)
    (hr : r ≫ i = (joinFiber p e).ι)
    (hj : (joinFiber p e).ι ≫ (associator K L M).hom = r ≫ j) :
    i ≫ (associator K L M).hom = j := by
  have h := Subcomplex.lift_ι i ((range_le_joinFiber_iff i p e).2 hi)
  have hr' : Subcomplex.lift i ((range_le_joinFiber_iff i p e).2 hi) ≫ r = 𝟙 A := by
    rw [← cancel_mono i, Category.assoc, hr, h, Category.id_comp]
  rw [← h, Category.assoc, hj, reassoc_of% hr']

variable (K L M) in
/-- The associator carries the inclusion of `K` into `(K ⋆ L) ⋆ M` to its inclusion into
`K ⋆ (L ⋆ M)`. -/
@[reassoc (attr := simp)]
lemma inl_inl_associator_hom :
    inl K L ≫ inl (join K L) M ≫ (associator K L M).hom = inl K (join L M) := by
  rw [← Category.assoc]
  exact comp_associator_hom_of_fiber (inl K L ≫ inl (join K L) M) (inl K (join L M))
    (p := (leftTripleHomEquiv (𝟙 _)).p) (by simp)
    (leftTripleHomEquiv (𝟙 _)).left
    ((leftTripleHomEquiv_left_comp _).trans (Category.comp_id _))
    (ι_comp_rightTripleHomEquiv_symm_left _)

variable (K L M) in
/-- The associator carries the inclusion of `L` into `(K ⋆ L) ⋆ M` to its inclusion into
`K ⋆ (L ⋆ M)`. -/
@[reassoc (attr := simp)]
lemma inr_inl_associator_hom :
    inr K L ≫ inl (join K L) M ≫ (associator K L M).hom = inl L M ≫ inr K (join L M) := by
  rw [← Category.assoc]
  exact comp_associator_hom_of_fiber (inr K L ≫ inl (join K L) M) (inl L M ≫ inr K (join L M))
    (p := (leftTripleHomEquiv (𝟙 _)).p) (by simp)
    (leftTripleHomEquiv (𝟙 _)).middle
    ((leftTripleHomEquiv_middle_comp _).trans (Category.comp_id _))
    (ι_comp_rightTripleHomEquiv_symm_middle _)

variable (K L M) in
/-- The associator carries the inclusion of `M` into `(K ⋆ L) ⋆ M` to its inclusion into
`K ⋆ (L ⋆ M)`. -/
@[reassoc (attr := simp)]
lemma inr_associator_hom :
    inr (join K L) M ≫ (associator K L M).hom = inr L M ≫ inr K (join L M) :=
  comp_associator_hom_of_fiber (inr (join K L) M) (inr L M ≫ inr K (join L M))
    (p := (leftTripleHomEquiv (𝟙 _)).p) (by simp)
    (leftTripleHomEquiv (𝟙 _)).right
    ((leftTripleHomEquiv_right_comp _).trans (Category.comp_id _))
    (ι_comp_rightTripleHomEquiv_symm_right _)

variable (K L M) in
/-- The inverse of the associator carries the inclusion of `K` into `K ⋆ (L ⋆ M)` to its inclusion
into `(K ⋆ L) ⋆ M`. -/
@[reassoc (attr := simp)]
lemma inl_associator_inv :
    inl K (join L M) ≫ (associator K L M).inv = inl K L ≫ inl (join K L) M := by
  simp [← cancel_mono (associator K L M).hom]

variable (K L M) in
/-- The inverse of the associator carries the inclusion of `L` into `K ⋆ (L ⋆ M)` to its inclusion
into `(K ⋆ L) ⋆ M`. -/
@[reassoc (attr := simp)]
lemma inl_inr_associator_inv :
    inl L M ≫ inr K (join L M) ≫ (associator K L M).inv = inr K L ≫ inl (join K L) M := by
  simp [← cancel_mono (associator K L M).hom]

variable (K L M) in
/-- The inverse of the associator carries the inclusion of `M` into `K ⋆ (L ⋆ M)` to its inclusion
into `(K ⋆ L) ⋆ M`. -/
@[reassoc (attr := simp)]
lemma inr_inr_associator_inv :
    inr L M ≫ inr K (join L M) ≫ (associator K L M).inv = inr (join K L) M := by
  simp [← cancel_mono (associator K L M).hom]

variable (K L M) in
/-- The associator carries the inclusion of `K ⋆ L` to the join of `K` with the inclusion of `L`. -/
@[reassoc]
lemma inl_associator_hom :
    inl (join K L) M ≫ (associator K L M).hom = map (𝟙 K) (inl L M) :=
  hom_ext_of_comp_π (hom_ext_stdSimplex (by simp) (by simp)) (by simp) (by simp)

variable (K L M) in
/-- The inverse of the associator carries the inclusion of `L ⋆ M` to the join of the inclusion of
`L` with `M`. -/
@[reassoc]
lemma inr_associator_inv :
    inr K (join L M) ≫ (associator K L M).inv = map (inr K L) (𝟙 M) :=
  hom_ext_of_comp_π (hom_ext_stdSimplex (by simp) (by simp)) (by simp) (by simp)

variable (K L M) in
/-- The associator carries the join of the inclusion of `K` with `M` to the join of `K` with the
inclusion of `M`. -/
@[reassoc]
lemma map_inl_id_associator_hom :
    map (inl K L) (𝟙 M) ≫ (associator K L M).hom = map (𝟙 K) (inr L M) :=
  hom_ext_of_comp_π (hom_ext_stdSimplex (by simp) (by simp)) (by simp) (by simp)

/-- For three points, the associator corresponds to the identity of `Δ[2]` under the isomorphisms
of both bracketings with `Δ[2]`. The three factors are the vertices `0`, `1` and `2` in this order,
by `SSet.join.inl_inl_leftTripleπ`, `SSet.join.inr_inl_leftTripleπ` and
`SSet.join.inr_leftTripleπ`, and by the corresponding statements for the other bracketing. -/
theorem associator_hom_comp_stdSimplexIso :
    (associator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).hom ≫
        map (𝟙 _) (stdSimplexIso 0 0).hom ≫ (stdSimplexIso 0 1).hom =
      map (stdSimplexIso 0 0).hom (𝟙 _) ≫ (stdSimplexIso 1 0).hom := by
  -- The two sides have the same type up to the equality `0 + 1 + 1 = 1 + 0 + 1`.
  exact (congrArg ((associator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).hom ≫ ·)
    rightTripleπ_stdSimplex_zero.symm).trans
      ((associator_hom_rightTripleπ _ _ _).trans leftTripleπ_stdSimplex_zero)

end SSet.join
