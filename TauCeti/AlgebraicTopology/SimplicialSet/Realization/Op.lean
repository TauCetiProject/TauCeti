/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Edge

/-!
# The geometric realization of the opposite of a simplicial set

The covariant involution `SSet.opFunctor` reverses the order of the vertices of every simplex of a
simplicial set `X`. Its geometric realization `|X.op|` is canonically homeomorphic to `|X|`
(`SSet.toTopOpIso`): the point of an `n`-simplex `x` of `X.op` with barycentric coordinates `w` is
sent to the point of the same simplex of `X` with the reversed coordinates `w ∘ Fin.rev`
(`SSet.toTopOpIso_hom_toTopObjMk`). These homeomorphisms are natural in `X`
(`SSet.opFunctorCompToTopIso`), fix the points of vertices (`SSet.toTopOpIso_hom_toTopPoint`,
`SSet.toTopOpIso_inv_toTopPoint`) and traverse the path of every edge backwards
(`SSet.toTopOpIso_hom_opEquiv_toTopPath`, `SSet.toTopOpIso_inv_toTopPath`).

Applied to nerves, this identifies the classifying space of the opposite of a category with the
classifying space of the category, without choosing any functor between them.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, formula (3).
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, p. IV.25.
-/

public section

open CategoryTheory Simplicial Convexity

universe u

namespace Convexity.StdSimplex

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]

/-- Reversing the vertices of a point of a standard simplex intertwines the action of a map `f`
of the simplex category with the action of its reverse `SimplexCategory.rev.map f`. -/
lemma map_rev_map_fin_rev {m n : SimplexCategory} (f : m ⟶ n) (w : StdSimplex R (Fin (m.len + 1))) :
    (w.map Fin.rev).map (SimplexCategory.rev.map f) = (w.map f).map Fin.rev := by
  rw [map_map, map_map]
  congr 1
  funext i
  -- A map of the simplex category acts on vertices through its `toOrderHom`, the form in which
  -- Mathlib states `SimplexCategory.rev_map_apply`.
  exact (SimplexCategory.rev_map_apply f i.rev).trans
    (congrArg (fun j ↦ (f.toOrderHom j).rev) i.rev_rev)

end Convexity.StdSimplex

namespace SSet

variable (X : SSet.{u})

/-- The map from `X.op` to the singular simplicial set of `|X|` sending an `n`-simplex `x` of
`X.op` to the singular simplex `w ↦ toTopObjMk x (w.map Fin.rev)` of `|X|`. -/
private noncomputable def opToToSSetObjToTop : X.op ⟶ TopCat.toSSet.obj |X| where
  app n := ↾fun x ↦ (TopCat.toSSetObjEquiv |X| n).symm
    ⟨fun w ↦ toTopObjMk (n := n.unop.len) (X.opObjEquiv x) (w.map Fin.rev),
      (continuous_toTopObjMk _).comp (StdSimplex.continuous_map ℝ _)⟩
  naturality n m f := by
    induction n using Opposite.rec with | op n => ?_
    induction m using Opposite.rec with | op m => ?_
    induction n using SimplexCategory.rec with | _ n => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    obtain ⟨θ⟩ := f
    ext x
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext w
    simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
      Equiv.apply_symm_apply, ContinuousMap.coe_mk, X.op_map]
    rw [toTopObjMk_map, StdSimplex.map_rev_map_fin_rev]
    -- The singular simplicial set acts by precomposition with `StdSimplex.map θ`
    -- (`TopCat.toSSetObjEquiv_symm_naturality`, which holds by `rfl`), and `opObjEquiv` is the
    -- identity of simplices.
    rfl

/-- The continuous map `|X.op| ⟶ |X|` sending the point of an `n`-simplex `x` of `X.op` with
barycentric coordinates `w` to the point of `x`, as a simplex of `X`, with the reversed
coordinates `w.map Fin.rev`. -/
private noncomputable def toTopOpHom : |X.op| ⟶ |X| :=
  (sSetTopAdj.homEquiv _ _).symm (opToToSSetObjToTop X)

private lemma toTopOpHom_toTopObjMk {n : ℕ} (x : X.op _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopOpHom X (toTopObjMk x w) = toTopObjMk (X.opObjEquiv x) (w.map Fin.rev) := by
  rw [toTopOpHom, apply_toTopObjMk, Equiv.apply_symm_apply]
  dsimp only [opToToSSetObjToTop]
  rw [TypeCat.ofHom_apply, Equiv.apply_symm_apply, ContinuousMap.coe_mk]

/-- The continuous map `|X| ⟶ |X.op|` sending the point of an `n`-simplex `x` of `X` with
barycentric coordinates `w` to the point of `x`, as a simplex of `X.op`, with the reversed
coordinates: the map `|X.op.op| ⟶ |X.op|` of the same kind, after identifying `X` with
`X.op.op`. -/
private noncomputable def toTopOpInv : |X| ⟶ |X.op| :=
  SSet.toTop.map (opFunctorCompOpFunctorIso.inv.app X) ≫ toTopOpHom X.op

private lemma toTopOpInv_toTopObjMk {n : ℕ} (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopOpInv X (toTopObjMk x w) = toTopObjMk (X.opObjEquiv.symm x) (w.map Fin.rev) := by
  rw [toTopOpInv, ConcreteCategory.comp_apply, toTop_map_toTopObjMk]
  -- The simplex of `X.op.op` given by `x` is `x` itself, through identities of simplices.
  exact toTopOpHom_toTopObjMk X.op _ w

/-- The geometric realization of the opposite `X.op` of a simplicial set is homeomorphic to the
geometric realization of `X`: the point of a simplex of `X.op` with barycentric coordinates `w`
corresponds to the point of the same simplex of `X` with the reversed coordinates. -/
noncomputable def toTopOpIso : |X.op| ≅ |X| where
  hom := toTopOpHom X
  inv := toTopOpInv X
  hom_inv_id := toTop_hom_ext fun n x w ↦ by
    simp [toTopOpHom_toTopObjMk, toTopOpInv_toTopObjMk]
  inv_hom_id := toTop_hom_ext fun n x w ↦ by
    simp [toTopOpHom_toTopObjMk, toTopOpInv_toTopObjMk]

/-- The homeomorphism `|X.op| ≅ |X|` sends the point of a simplex `x` of `X.op` with barycentric
coordinates `w` to the point of `x`, as a simplex of `X`, with the reversed coordinates. -/
@[simp]
lemma toTopOpIso_hom_toTopObjMk {n : ℕ} (x : X.op _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpIso X).hom (toTopObjMk x w) = toTopObjMk (X.opObjEquiv x) (w.map Fin.rev) :=
  toTopOpHom_toTopObjMk X x w

/-- The inverse homeomorphism `|X| ≅ |X.op|` sends the point of a simplex `x` of `X` with
barycentric coordinates `w` to the point of `x`, as a simplex of `X.op`, with the reversed
coordinates. -/
@[simp]
lemma toTopOpIso_inv_toTopObjMk {n : ℕ} (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpIso X).inv (toTopObjMk x w) = toTopObjMk (X.opObjEquiv.symm x) (w.map Fin.rev) :=
  toTopOpInv_toTopObjMk X x w

/-- The homeomorphism `|X.op| ≅ |X|` fixes the points of vertices. -/
@[simp]
lemma toTopOpIso_hom_toTopPoint (x : X.op _⦋0⦌) :
    (toTopOpIso X).hom (toTopPoint x) = toTopPoint (X.opObjEquiv x) := by
  rw [toTopPoint_eq_toTopObjMk _ default, toTopOpIso_hom_toTopObjMk,
    ← toTopPoint_eq_toTopObjMk]

/-- The homeomorphism `|X.op| ≅ |X|` sends the path of the opposite of an edge `e` of `X` to the
path of `e` traversed backwards. -/
-- Not a simp lemma: `SSet.Edge.toTopPath_apply` rewrites the edge path first.
lemma toTopOpIso_hom_opEquiv_toTopPath {x₀ x₁ : X _⦋0⦌} (e : X.Edge x₀ x₁) (t : unitInterval) :
    (toTopOpIso X).hom ((Edge.opEquiv e).toTopPath t) = e.toTopPath.symm t := by
  rw [Edge.toTopPath_apply, toTopOpIso_hom_toTopObjMk, StdSimplex.map_fin_rev_homeomorphI_symm,
    _root_.Path.symm_apply, Function.comp_apply, Edge.toTopPath_apply, Edge.opEquiv_edge,
    Equiv.apply_symm_apply]

/-- The inverse homeomorphism `|X| ≅ |X.op|` fixes the points of vertices. -/
@[simp]
lemma toTopOpIso_inv_toTopPoint (x : X _⦋0⦌) :
    (toTopOpIso X).inv (toTopPoint x) = toTopPoint (X.opObjEquiv.symm x) := by
  rw [toTopPoint_eq_toTopObjMk _ default, toTopOpIso_inv_toTopObjMk,
    ← toTopPoint_eq_toTopObjMk]

/-- The inverse homeomorphism `|X| ≅ |X.op|` sends the path of an edge `e` of `X` to the path of
the opposite edge traversed backwards. -/
-- Not a simp lemma: `SSet.Edge.toTopPath_apply` rewrites the edge path first.
lemma toTopOpIso_inv_toTopPath {x₀ x₁ : X _⦋0⦌} (e : X.Edge x₀ x₁) (t : unitInterval) :
    (toTopOpIso X).inv (e.toTopPath t) = (Edge.opEquiv e).toTopPath.symm t := by
  have h := toTopOpIso_hom_opEquiv_toTopPath X e (unitInterval.symm t)
  rw [_root_.Path.symm_apply, Function.comp_apply, unitInterval.symm_symm] at h
  rw [_root_.Path.symm_apply, Function.comp_apply, ← h, Iso.hom_inv_id_apply]

variable {X} in
/-- The homeomorphisms `|X.op| ≅ |X|` are natural in `X`. -/
@[reassoc (attr := simp)]
lemma toTopOpIso_hom_naturality {Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.toTop.map (opFunctor.map f) ≫ (toTopOpIso Y).hom =
      (toTopOpIso X).hom ≫ SSet.toTop.map f :=
  toTop_hom_ext fun n x w ↦ by
    simp only [ConcreteCategory.comp_apply, toTop_map_toTopObjMk, toTopOpIso_hom_toTopObjMk,
      opFunctor_map, Equiv.apply_symm_apply]

/-- The geometric realization of the opposite of a simplicial set is naturally homeomorphic to the
geometric realization of the simplicial set. -/
noncomputable def opFunctorCompToTopIso : opFunctor ⋙ SSet.toTop ≅ SSet.toTop.{u} :=
  NatIso.ofComponents toTopOpIso fun f ↦ toTopOpIso_hom_naturality f

/-- The components of the natural homeomorphism `opFunctor ⋙ toTop ≅ toTop` are the
homeomorphisms `|X.op| ≅ |X|`. -/
@[simp]
lemma opFunctorCompToTopIso_app : opFunctorCompToTopIso.app X = toTopOpIso X :=
  (rfl)

end SSet
