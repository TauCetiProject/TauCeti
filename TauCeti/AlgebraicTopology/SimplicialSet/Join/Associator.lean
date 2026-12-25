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

The associator also identifies the isomorphism `Δ[n] ⋆ Δ[1] ≅ Δ[n + 2]` with two successive joins
with a final vertex. The resulting formulas for its naturality in `Δ[n]` and for its restrictions
to the edge and to the two faces through its endpoints compute the composition triangles in the
dg nerve.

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
* `SSet.join.stdSimplexIso_one_hom_eq`: the isomorphism `Δ[n] ⋆ Δ[1] ≅ Δ[n + 2]` is the associator
  followed by two successive joins with a final vertex.
* `SSet.join.map_comp_stdSimplexIso_one_hom`: this isomorphism is natural in `Δ[n]`.
* `SSet.join.inr_comp_stdSimplexIso_one_hom`: it carries the edge `Δ[1]` to the final edge.
* `SSet.join.map_δ_one_comp_stdSimplexIso_one_hom`,
  `SSet.join.map_δ_zero_comp_stdSimplexIso_one_hom`: it carries the joins of `Δ[n]` with the first
  and the second endpoint of the edge to the faces opposite to the vertices `n + 2` and `n + 1`.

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

open SimplexCategory

-- The second inclusion into the associated form of the join with an edge.
private theorem inr_comp_associator_inv (m : SimplexCategory) :
    join.inr (stdSimplex.obj m) (Δ[1] : SSet.{u}) ≫ join.map (𝟙 _) (join.coneIso 0).inv ≫
        (join.associator (stdSimplex.obj m) Δ[0] Δ[0]).inv ≫
          join.map (join.joinVertexIso m).hom (𝟙 _) ≫
            (join.joinVertexIso (joinVertex.obj m)).hom =
      stdSimplex.map (joinVertex.map (joinVertexInr m)) := by
  have h : join.map (join.inr (stdSimplex.obj m) Δ[0]) (𝟙 Δ[0]) ≫
      join.map (join.joinVertexIso.{u} m).hom (𝟙 Δ[0]) =
      join.map (stdSimplex.map (joinVertexInr m)) (𝟙 Δ[0]) := by
    rw [← join.map_comp, Category.id_comp, join.inr_comp_joinVertexIso_hom]
  simp only [join.inr_map_assoc, join.inr_associator_inv_assoc,
    reassoc_of% h, join.map_comp_joinVertexIso_hom, join.joinVertexIso_zero]
  exact Iso.inv_hom_id_assoc (join.coneIso 0) (stdSimplex.map (joinVertex.map (joinVertexInr m)))

-- This and the next statements write the target `Δ[m.len + 2]` as
-- `stdSimplex.obj (joinVertex.obj (joinVertex.obj m))`, which agrees with it only by unfolding.
-- For this reason `reassoc` does not produce usable associated forms of them.
/-- The isomorphism `Δ[n] ⋆ Δ[1] ≅ Δ[n + 2]` splits the edge, reassociates, and adjoins its two
vertices one after the other as final vertices. -/
theorem stdSimplexIso_one_hom_eq (m : SimplexCategory) :
    (stdSimplexIso.{u} m.len 1).hom =
      (join.map (𝟙 _) (join.coneIso 0).inv ≫
        (join.associator (stdSimplex.obj m) Δ[0] Δ[0]).inv ≫
          join.map (join.joinVertexIso m).hom (𝟙 _) ≫
            (join.joinVertexIso (joinVertex.obj m)).hom :
        join (stdSimplex.obj m) Δ[1] ⟶ stdSimplex.obj (joinVertex.obj (joinVertex.obj m))) := by
  symm
  induction m using SimplexCategory.rec with | _ n
  apply hom_ext_stdSimplex (k := n + 2)
  · have hl : inl (stdSimplex.obj ⦋n⦌) (Δ[1] : SSet.{u}) ≫
        join.map (𝟙 _) (join.coneIso 0).inv ≫
          (join.associator (stdSimplex.obj ⦋n⦌) Δ[0] Δ[0]).inv ≫
            join.map (join.joinVertexIso ⦋n⦌).hom (𝟙 _) ≫
              (join.joinVertexIso (joinVertex.obj ⦋n⦌)).hom =
        stdSimplex.map (joinVertexInl ⦋n⦌ ≫ joinVertexInl (joinVertex.obj ⦋n⦌)) := by
      simp only [inl_map_assoc, Category.id_comp, inl_associator_inv_assoc,
        inl_comp_joinVertexIso_hom_assoc, inl_comp_joinVertexIso_hom, ← Functor.map_comp]
    refine hl.trans ?_
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun i ↦ ?_
    refine (stdSimplex.yonedaEquiv_map_apply (d := n) (a := n + 2) _ i).trans ?_
    refine Eq.trans ?_ (yonedaEquiv_inl_comp_stdSimplexIso_hom (n := n) (m := 1) i).symm
    exact (joinVertexInl_apply (joinVertex.obj ⦋n⦌)
      ((joinVertexInl ⦋n⦌).toOrderHom i)).trans
        ((congrArg Fin.castSucc (joinVertexInl_apply ⦋n⦌ i)).trans (Fin.ext rfl))
  · refine (inr_comp_associator_inv ⦋n⦌).trans ?_
    rw [joinVertex_map_joinVertexInr]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun i ↦ ?_
    refine (stdSimplex.yonedaEquiv_map_apply (d := 1) (a := n + 2) _ i).trans ?_
    refine Eq.trans ?_ (yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) (m := 1) i).symm
    fin_cases i
    · exact (mkOfSucc_homToOrderHom_zero _).trans (Fin.ext rfl)
    · exact (mkOfSucc_homToOrderHom_one _).trans (Fin.ext rfl)

/-- The isomorphism `Δ[n] ⋆ Δ[1] ≅ Δ[n + 2]` is natural in the simplex to the left of the edge. -/
theorem map_comp_stdSimplexIso_one_hom {m n : SimplexCategory} (f : m ⟶ n) :
    (join.map (stdSimplex.map f) (𝟙 (Δ[1] : SSet.{u})) ≫ (stdSimplexIso n.len 1).hom :
        _ ⟶ stdSimplex.obj (joinVertex.obj (joinVertex.obj n))) =
      (stdSimplexIso m.len 1).hom ≫ stdSimplex.map (joinVertex.map (joinVertex.map f)) := by
  rw [stdSimplexIso_one_hom_eq n]
  -- On the right, rewrite with the middle object in the form used by `joinVertex`.
  refine Eq.trans ?_ (congrArg
    (fun k : _ ⟶ stdSimplex.obj (joinVertex.obj (joinVertex.obj m)) ↦
      k ≫ stdSimplex.map (joinVertex.map (joinVertex.map f))) (stdSimplexIso_one_hom_eq m).symm)
  have h₁ : join.map (stdSimplex.map f) (𝟙 (Δ[1] : SSet.{u})) ≫
      join.map (𝟙 _) (join.coneIso 0).inv =
      join.map (𝟙 _) (join.coneIso 0).inv ≫
        join.map (stdSimplex.map f) (join.map (𝟙 Δ[0]) (𝟙 Δ[0])) := by
    rw [join.map_id_comp_id_map, join.map_id]
  have h₂ : join.map (join.map (stdSimplex.map f) (𝟙 Δ[0])) (𝟙 Δ[0]) ≫
      join.map (join.joinVertexIso.{u} n).hom (𝟙 _) =
      join.map (join.joinVertexIso m).hom (𝟙 _) ≫
        join.map (stdSimplex.map (joinVertex.map f)) (𝟙 _) := by
    rw [← join.map_comp, Category.id_comp, join.map_comp_joinVertexIso_hom,
      ← join.map_comp, Category.id_comp]
  simp only [Category.assoc, reassoc_of% h₁,
    join.map_associator_inv_assoc, reassoc_of% h₂, join.map_comp_joinVertexIso_hom]

/-- Under `Δ[n] ⋆ Δ[1] ≅ Δ[n + 2]`, the edge `Δ[1]` is the final edge. -/
theorem inr_comp_stdSimplexIso_one_hom (m : SimplexCategory) :
    (join.inr (stdSimplex.obj m) (Δ[1] : SSet.{u}) ≫ (stdSimplexIso m.len 1).hom :
        _ ⟶ stdSimplex.obj (joinVertex.obj (joinVertex.obj m))) =
      stdSimplex.map (joinVertex.map (joinVertexInr m)) := by
  rw [stdSimplexIso_one_hom_eq]
  exact inr_comp_associator_inv m

/-- Under `Δ[n] ⋆ Δ[1] ≅ Δ[n + 2]`, the join of `Δ[n]` with the first endpoint of the edge is the
face opposite to the last vertex. -/
theorem map_δ_one_comp_stdSimplexIso_one_hom (m : SimplexCategory) :
    (join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 1) ≫ (stdSimplexIso.{u} m.len 1).hom :
        _ ⟶ stdSimplex.obj (joinVertex.obj (joinVertex.obj m))) =
      (join.joinVertexIso m).hom ≫ stdSimplex.map (joinVertexInl (joinVertex.obj m)) := by
  rw [stdSimplexIso_one_hom_eq]
  have h : stdSimplex.δ 1 ≫ (join.coneIso.{u} 0).inv = join.inl _ _ := by
    rw [join.coneIso_zero, join.δ_one_comp_stdSimplexIso_inv]
  have hc : join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 1) ≫
      join.map (𝟙 _) (join.coneIso.{u} 0).inv =
      join.map (𝟙 _) (join.inl Δ[0] Δ[0]) := by
    rw [← join.map_comp, Category.id_comp, h]
  simp only [reassoc_of% hc, ← join.inl_associator_hom,
    Category.assoc, Iso.hom_inv_id_assoc, join.inl_map_assoc,
    join.inl_comp_joinVertexIso_hom]

/-- Under `Δ[n] ⋆ Δ[1] ≅ Δ[n + 2]`, the join of `Δ[n]` with the second endpoint of the edge is the
face opposite to the vertex `n + 1`. -/
theorem map_δ_zero_comp_stdSimplexIso_one_hom (m : SimplexCategory) :
    (join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 0) ≫ (stdSimplexIso.{u} m.len 1).hom :
        _ ⟶ stdSimplex.obj (joinVertex.obj (joinVertex.obj m))) =
      (join.joinVertexIso m).hom ≫ stdSimplex.map (joinVertex.map (joinVertexInl m)) := by
  rw [stdSimplexIso_one_hom_eq]
  have h₁ : join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 0) ≫
      join.map (𝟙 _) (join.coneIso.{u} 0).inv =
      join.map (𝟙 _) (join.inr Δ[0] Δ[0]) := by
    rw [← join.map_comp, Category.id_comp, join.δ_zero_comp_coneIso_inv]
  have h₂ : join.map (join.inl (stdSimplex.obj m) Δ[0]) (𝟙 Δ[0]) ≫
      join.map (join.joinVertexIso.{u} m).hom (𝟙 Δ[0]) =
      join.map (stdSimplex.map (joinVertexInl m)) (𝟙 Δ[0]) := by
    rw [← join.map_comp, Category.id_comp, join.inl_comp_joinVertexIso_hom]
  simp only [reassoc_of% h₁, ← join.map_inl_id_associator_hom,
    Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h₂, join.map_comp_joinVertexIso_hom]

end SSet.join
