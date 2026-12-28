/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial

/-!
# Maps out of the diagonal of a bisimplicial set

Let `P` be a simplicial set. The simplicial sets `Fun(Δ[m], P)` form a simplicial object of
simplicial sets, and maps from a bisimplicial set `Y` to it correspond to maps from the diagonal
of `Y` to `P`: a map `h` out of the diagonal gives the maps `Δ[m] ⊗ Y_m ⟶ P` which send a pair
`(a, y)` in degree `k` to the value of `h` at the restriction of `y` along `a : [k] ⟶ [m]`.

## Main declarations

* `SSet.simplexDiagrams`: the simplicial object `m ↦ Fun(Δ[m], P)`, functorially in `P`.
* `SSet.simplexDiagrams.ofDiag`: the map `Y ⟶ simplexDiagrams.obj P` of a map out of the diagonal.
* `SSet.simplexDiagrams.toDiag`: the map in the other direction, given by evaluation at the
  universal simplices.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

universe u

namespace SSet

/-- The simplicial object `m ↦ Fun(Δ[m], P)` of simplicial sets, functorially in `P`. -/
@[expose, simps! obj map_app]
def simplexDiagrams : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  (internalHom (C := SSet.{u})).flip ⋙ (Functor.whiskeringLeft _ _ _).obj stdSimplex.op

namespace simplexDiagrams

variable {X Y : SimplicialObject SSet.{u}} {P R : SSet.{u}}

lemma obj_obj (P : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    (simplexDiagrams.obj P).obj m = (ihom (stdSimplex.obj m.unop)).obj P := rfl

lemma obj_map (P : SSet.{u}) {m k : SimplexCategoryᵒᵖ} (f : m ⟶ k) :
    (simplexDiagrams.obj P).map f = (pre (stdSimplex.map f.unop)).app P := rfl

lemma map_app' (p : P ⟶ R) (m : SimplexCategoryᵒᵖ) :
    (simplexDiagrams.map p).app m = (ihom (stdSimplex.obj m.unop)).map p := rfl

/-- The map `Δ[m] ⊗ Y_m ⟶ P` given by a map from the diagonal of `Y` to `P`. -/
private def ofDiagApp (h : (SimplicialObject.diag _).obj Y ⟶ P) (m : SimplexCategoryᵒᵖ) :
    stdSimplex.obj m.unop ⊗ Y.obj m ⟶ P where
  app k := ↾fun x ↦ h.app k ((Y.map (stdSimplex.objEquiv x.1).op).app k x.2)
  naturality k l f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    have e := ConcreteCategory.congr_hom (h.naturality f)
      ((Y.map (stdSimplex.objEquiv x.1).op).app k x.2)
    refine Eq.trans ?_ e
    change h.app l ((Y.map (f.unop ≫ stdSimplex.objEquiv x.1).op).app l ((Y.obj m).map f x.2)) =
      h.app l ((Y.obj l).map f ((Y.map f).app k ((Y.map (stdSimplex.objEquiv x.1).op).app k x.2)))
    rw [NatTrans.naturality_apply, op_comp, Functor.map_comp]
    rfl

private lemma ofDiagApp_app (h : (SimplicialObject.diag _).obj Y ⟶ P) (m k : SimplexCategoryᵒᵖ)
    (x : (stdSimplex.obj m.unop ⊗ Y.obj m).obj k) :
    (ofDiagApp h m).app k x = h.app k ((Y.map (stdSimplex.objEquiv x.1).op).app k x.2) := rfl

/-- The map to the simplicial object of diagrams on simplices given by a map out of the
diagonal. -/
def ofDiag (h : (SimplicialObject.diag _).obj Y ⟶ P) : Y ⟶ simplexDiagrams.obj P where
  app m := curry (ofDiagApp h m)
  naturality m k f := by
    refine (curry_natural_left (Y.map f) (ofDiagApp h k)).symm.trans
      (Eq.trans (congrArg curry ?_) (curry_pre_app (stdSimplex.map f.unop) (ofDiagApp h m)).symm)
    refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    change h.app l ((Y.map (stdSimplex.objEquiv x.1).op).app l ((Y.map f).app l x.2)) =
      h.app l ((Y.map (stdSimplex.objEquiv x.1 ≫ f.unop).op).app l x.2)
    rw [op_comp, Functor.map_comp]
    rfl

private lemma ofDiag_app (h : (SimplicialObject.diag _).obj Y ⟶ P) (m : SimplexCategoryᵒᵖ) :
    (ofDiag h).app m = curry (ofDiagApp h m) := rfl

/-- The map `Δ[m] ⊗ Y_m ⟶ P` underlying a map to diagrams on simplices. -/
private def toDiagApp (t : Y ⟶ simplexDiagrams.obj P) (m : SimplexCategoryᵒᵖ) :
    stdSimplex.obj m.unop ⊗ Y.obj m ⟶ P :=
  uncurry (t.app m)

private lemma toDiagApp_naturality (t : Y ⟶ simplexDiagrams.obj P) {m k : SimplexCategoryᵒᵖ}
    (f : m ⟶ k) :
    stdSimplex.obj k.unop ◁ Y.map f ≫ toDiagApp t k =
      stdSimplex.map f.unop ▷ Y.obj m ≫ toDiagApp t m := by
  exact (uncurry_natural_left (Y.map f) _).symm.trans
    ((congrArg uncurry (t.naturality f)).trans
      (uncurry_pre_app (A := stdSimplex.obj m.unop) (X := P) (t.app m) _))

private def universal (n : SimplexCategoryᵒᵖ) (y : (Y.obj n).obj n) :
    (stdSimplex.obj n.unop ⊗ Y.obj n).obj n :=
  (stdSimplex.objEquiv.symm (𝟙 n.unop), y)

/-- The map out of the diagonal given by evaluation at the universal simplices. -/
def toDiag (t : Y ⟶ simplexDiagrams.obj P) : (SimplicialObject.diag _).obj Y ⟶ P where
  app n := ↾fun y : (Y.obj n).obj n ↦ (toDiagApp t n).app n (universal n y)
  naturality n k f := by
    refine ConcreteCategory.hom_ext _ _ fun (y : (Y.obj n).obj n) ↦ ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (toDiagApp t n) f (universal n y))
    let z : (stdSimplex.obj k.unop ⊗ Y.obj n).obj k :=
      (stdSimplex.objEquiv.symm (𝟙 k.unop), (Y.obj n).map f y)
    have e : (toDiagApp t k).app k ((stdSimplex.obj k.unop ◁ Y.map f).app k z) =
        (toDiagApp t n).app k ((stdSimplex.map f.unop ▷ Y.obj n).app k z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (toDiagApp_naturality t f) k) z
    refine Eq.trans ?_ (e.trans ?_)
    · refine congrArg ((toDiagApp t k).app k) (Prod.ext rfl ?_)
      exact (NatTrans.naturality_apply (Y.map f) f y).symm
    · refine congrArg ((toDiagApp t n).app k) (Prod.ext ?_ rfl)
      apply stdSimplex.objEquiv.injective
      change 𝟙 k.unop ≫ f.unop = f.unop ≫ 𝟙 n.unop
      simp

private lemma toDiag_app (t : Y ⟶ simplexDiagrams.obj P) (n : SimplexCategoryᵒᵖ)
    (y : (Y.obj n).obj n) :
    (toDiag t).app n y = (toDiagApp t n).app n (universal n y) := rfl

@[simp]
lemma toDiag_ofDiag (h : (SimplicialObject.diag _).obj Y ⟶ P) : toDiag (ofDiag h) = h := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun (y : (Y.obj _).obj _) ↦ ?_)
  have e : toDiagApp (ofDiag h) n = ofDiagApp h n := uncurry_curry _
  refine (toDiag_app _ n y).trans ?_
  rw [e, ofDiagApp_app, universal, Equiv.apply_symm_apply, op_id, Y.map_id]
  rfl

lemma toDiag_comp (t : Y ⟶ simplexDiagrams.obj P) (p : P ⟶ R) :
    toDiag (t ≫ simplexDiagrams.map p) = toDiag t ≫ p := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun (y : (Y.obj _).obj _) ↦ ?_)
  have e : toDiagApp (t ≫ simplexDiagrams.map p) n = toDiagApp t n ≫ p :=
    uncurry_natural_right _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e n) (universal n y)

lemma diag_map_comp_toDiag (f : X ⟶ Y) (t : Y ⟶ simplexDiagrams.obj P) :
    (SimplicialObject.diag _).map f ≫ toDiag t = toDiag (f ≫ t) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun (y : (X.obj _).obj _) ↦ ?_)
  have e : toDiagApp (f ≫ t) n = stdSimplex.obj n.unop ◁ f.app n ≫ toDiagApp t n :=
    uncurry_natural_left _ _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e n) (universal n y)).symm

lemma ofDiag_comp (h : (SimplicialObject.diag _).obj Y ⟶ P) (p : P ⟶ R) :
    ofDiag (h ≫ p) = ofDiag h ≫ simplexDiagrams.map p :=
  NatTrans.ext (funext fun m ↦ curry_natural_right (ofDiagApp h m) p)

lemma comp_ofDiag (f : X ⟶ Y) (h : (SimplicialObject.diag _).obj Y ⟶ P) :
    f ≫ ofDiag h = ofDiag ((SimplicialObject.diag _).map f ≫ h) := by
  refine NatTrans.ext (funext fun m ↦ ?_)
  refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  change h.app k ((Y.map (stdSimplex.objEquiv x.1).op).app k ((f.app m).app k x.2)) =
    h.app k ((f.app k).app k ((X.map (stdSimplex.objEquiv x.1).op).app k x.2))
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.naturality (stdSimplex.objEquiv x.1).op) k) x.2
  exact congrArg (h.app k) e.symm

end simplexDiagrams

end SSet
