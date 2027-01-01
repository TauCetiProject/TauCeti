/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Map
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Constructions

/-!
# The pseudofunctor of the restriction of a groupoid object

Let `P : D ⥤ C` be a functor, `G = (X, R)` a groupoid object in presheaves of sets on `C` and
`G.precomp P = (X ∘ P, R ∘ P)` its restriction to `D`. The groupoid of sections of `G.precomp P`
over `U` is the groupoid of sections of `G` over `P U`
(`TauCeti.CategoryTheory.GroupoidObject.precompFiberFunctor`), compatibly with restriction. This
file assembles these functors into a strong transformation from the pseudofunctor of
`G.precomp P` to the restriction along `P` of the pseudofunctor of `G`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.toPseudofunctorPrecomp G P`: the identification of the
  groupoid-valued pseudofunctor of `G.precomp P` with the restriction of that of `G`.
* `TauCeti.CategoryTheory.GroupoidObject.isPrestack_toPseudofunctor_precomp`: the restriction
  along a continuous functor of a groupoid object whose presheaf of arrows is a sheaf is a prestack.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
-/

public section

universe w' w v' v u' u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (G : GroupoidObject.{w} C) (P : D ⥤ C)

/-- The unit comparisons of the restriction of the pseudofunctor of `G` along `P` are identity
arrows. -/
lemma comp_toPseudofunctor_mapId_hom_app_arr (a : LocallyDiscrete Dᵒᵖ)
    (x : (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).obj a) :
    (((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).mapId a).hom.toNatTrans.app x).arr =
      G.e.app (P.op.obj a.as)
        (((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).map (𝟙 a)).toFunctor.obj x).as := by
  rw [comp_mapId_eq_mapId']
  exact toPseudofunctor_mapId'_hom_app_arr _ _ x

/-- The composition comparisons of the restriction of the pseudofunctor of `G` along `P` are
identity arrows. -/
lemma comp_toPseudofunctor_mapComp_hom_app_arr {a b c : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).obj a) :
    (((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).mapComp f g).hom.toNatTrans.app
      x).arr =
      G.e.app (P.op.obj c.as)
        (((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).map (f ≫ g)).toFunctor.obj
          x).as := by
  rw [comp_mapComp_eq_mapComp']
  exact toPseudofunctor_mapComp'_hom_app_arr _ _ _ _ x

/-- The two composites of `precompFiberFunctor` with restriction along `f` are equal: both induce
the same restriction maps on the underlying sections of objects and arrows. -/
lemma precompFiberFunctor_comp_map_eq {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b) :
    ((toPseudofunctor.{w'} (G.precomp P)).map f).toFunctor ⋙ precompFiberFunctor G P b.as =
      precompFiberFunctor G P a.as ⋙
        ((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).map f).toFunctor :=
  Fiber.functor_ext
    (fun x ↦ (toPseudofunctor_map_obj_as f x).trans
      (toPseudofunctor_map_obj_as (G := G) (P.op.toPseudofunctor.map f) ⟨x.as⟩).symm)
    (fun _ _ φ ↦ (toPseudofunctor_map_map_arr f φ).trans
      (toPseudofunctor_map_map_arr (G := G) (P.op.toPseudofunctor.map f)
        ((precompFiberFunctor G P a.as).map φ)).symm)

/-- The naturality isomorphisms of `toPseudofunctorPrecomp`: both composites induce the same
restriction maps on the underlying sections, so these are identities between equal functors. -/
private def toPseudofunctorPrecompNatIso {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b) :
    ((toPseudofunctor.{w'} (G.precomp P)).map f).toFunctor ⋙ precompFiberFunctor G P b.as ≅
      precompFiberFunctor G P a.as ⋙
        ((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).map f).toFunctor :=
  eqToIso (precompFiberFunctor_comp_map_eq G P f)

/-- The naturality isomorphisms of `toPseudofunctorPrecomp` are identity arrows. -/
private lemma toPseudofunctorPrecompNatIso_hom_app_arr {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b)
    (x : (toPseudofunctor.{w'} (G.precomp P)).obj a) :
    ((toPseudofunctorPrecompNatIso G P f).hom.app x).arr =
      G.e.app (P.op.obj b.as) ((precompFiberFunctor G P b.as).obj
        (((toPseudofunctor.{w'} (G.precomp P)).map f).toFunctor.obj x)).as :=
  (congrArg Fiber.Hom.arr (eqToHom_app (precompFiberFunctor_comp_map_eq G P f) x)).trans
    (Fiber.eqToHom_arr _)

/-- **The pseudofunctor of the restriction of `G` along `P` is the restriction of the pseudofunctor
of `G`.** The components are the functors `precompFiberFunctor`, which keep the underlying
sections, and the naturality isomorphisms are identities. -/
-- As in `TauCeti.CategoryTheory.GroupoidObject.strongTransMk`, on which this construction is
-- modelled, both sides of each coherence condition are identity arrows of `G`: the comparison
-- isomorphisms of the two pseudofunctors and the naturality isomorphisms are identity arrows.
def toPseudofunctorPrecomp :
    toPseudofunctor.{w'} (G.precomp P) ⟶ P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G) :=
  StrongTrans.ofComponents (fun a ↦ precompFiberFunctor G P a.as)
    (fun f ↦ toPseudofunctorPrecompNatIso G P f)
    (fun a M ↦ Fiber.hom_ext_of_arr_eq_e
      (Fiber.comp_arr_of_arr_eq_e (toPseudofunctorPrecompNatIso_hom_app_arr G P _ M)
        (comp_toPseudofunctor_mapId_hom_app_arr G P a _))
      (toPseudofunctor_mapId_hom_app_arr (G := G.precomp P) M))
    (fun f g M ↦ Fiber.hom_ext_of_arr_eq_e
      (Fiber.comp_arr_of_arr_eq_e (toPseudofunctorPrecompNatIso_hom_app_arr G P _ M)
        (comp_toPseudofunctor_mapComp_hom_app_arr G P f g _))
      (Fiber.comp_arr_of_arr_eq_e (toPseudofunctor_mapComp_hom_app_arr (G := G.precomp P) f g M)
        (Fiber.comp_arr_of_arr_eq_e (toPseudofunctorPrecompNatIso_hom_app_arr G P g _)
          (toPseudofunctor_map_map_arr_of_eq (G := G) (P.op.toPseudofunctor.map g)
            (toPseudofunctorPrecompNatIso_hom_app_arr G P f M)))))

/-- The components of `toPseudofunctorPrecomp` are the functors `precompFiberFunctor`. -/
@[simp]
lemma toPseudofunctorPrecomp_app_toFunctor (a : LocallyDiscrete Dᵒᵖ) :
    ((toPseudofunctorPrecomp.{w'} G P).app a).toFunctor = precompFiberFunctor G P a.as :=
  (rfl)

/-- The naturality isomorphisms of `toPseudofunctorPrecomp` are identity arrows. -/
@[simp]
lemma toPseudofunctorPrecomp_naturality_hom_toNatTrans_app_arr {a b : LocallyDiscrete Dᵒᵖ}
    (f : a ⟶ b) (x : (toPseudofunctor.{w'} (G.precomp P)).obj a) :
    (((toPseudofunctorPrecomp.{w'} G P).naturality f).hom.toNatTrans.app x).arr =
      G.e.app (P.op.obj b.as) (((toPseudofunctor.{w'} (G.precomp P)).map f).toFunctor.obj x).as :=
  toPseudofunctorPrecompNatIso_hom_app_arr G P f x

variable {G P} in
/-- The restriction of `G` along a continuous functor is a prestack if the presheaf of arrows of `G`
is a sheaf, since its presheaf of arrows is then a sheaf. -/
theorem isPrestack_toPseudofunctor_precomp (K : GrothendieckTopology D)
    (J : GrothendieckTopology C) [P.IsContinuous K J] (hR : Presieve.IsSheaf J G.R) :
    (toPseudofunctor.{w'} (G.precomp P)).IsPrestack K :=
  isPrestack_toPseudofunctor (P.op_comp_isSheaf_of_isSheaf_type (J := K) (K := J) hR)

end TauCeti.CategoryTheory.GroupoidObject
