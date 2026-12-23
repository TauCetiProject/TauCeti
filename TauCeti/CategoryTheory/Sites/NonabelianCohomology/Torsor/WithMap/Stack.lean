/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic

/-!
# The stack of torsors with an equivariant map

Let `G` be a sheaf of groups on a site `(C, J)` and `X` a sheaf of sets with an action of `G`, both
with values in `Type (max u v w)`, for `C : Type u` with morphisms in `Type v`. This file proves
that the pseudofunctor `MulActionSheaf.torsorWithMapPseudofunctor X` of torsors with an equivariant
map to `X` (`TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic`) is
a stack for `J` (`CategoryTheory.Sheaf.MulActionSheaf.isStack_torsorWithMapPseudofunctor`).

This is the site-theoretic analogue of Lemma 95.15.2 (0370) of the Stacks Project, which concerns a
group algebraic space acting on an algebraic space, for the fppf topology; its proof of effective
descent also glues first the torsor and then the map. The theorem here does not contain that lemma:
on the big fppf site of a scheme `S : Scheme.{u}` it applies to sheaves with values in
`Type (u + 1)`, and the sheaves represented by algebraic spaces have values in `Type u`.

The proof writes no new gluing. Let `f i : Y i ⟶ S` be a family generating a covering sieve and `D`
a descent datum of torsors with a map to `X` along `f`. Forgetting the maps gives a descent datum of
torsors (`StrongTrans.mapDescentData` of `MulActionSheaf.torsorWithMapForget X`), which is effective
because torsors form a stack (`CategoryTheory.Sheaf.isStack_torsorPseudofunctor`): it is the
descent datum of a torsor `P`. The maps of `D`, composed with the identifications of the
restrictions of `P` with the torsors of `D`, are then a morphism from the descent datum of the sheaf
of `P` to that of `X.over S`, which glues to a morphism of sheaves `P ⟶ X.over S` because sheaves on
slices form a stack (`GrothendieckTopology.isStack_pseudofunctorOver`). This morphism is equivariant
because it is so after restriction along the covering family. Morphisms glue in the same way: a
morphism of descent data glues to a morphism of torsors, which commutes with the maps to `X` because
it does so after restriction.

The comparison of the gluing morphisms with those of the underlying descent data, the proofs that
the functor to descent data is faithful and full, and the final assembly of the stack property adapt
the proofs for torsors in `TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack`, with
torsors and their maps to `X` in place of sheaves and their actions.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.isStack_torsorWithMapPseudofunctor`: torsors with an
  equivariant map to `X` form a stack, for sheaves with values in `Type (max u v w)`, with an
  instance for sheaves of groups with values in `Type (max u v)`.

## References

* [Stacks Project, Lemma 95.15.2](https://stacks.math.columbia.edu/tag/0370)
-/

public section

universe w t v u

namespace CategoryTheory.Sheaf.MulActionSheaf

open Opposite Bicategory Pseudofunctor GrothendieckTopology pseudofunctorOver TorsorWithMap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace torsorWithMapPseudofunctor

variable {G : Sheaf J GrpCat.{w}} {X : MulActionSheaf G} {ι : Type t} {S : C} {Y : ι → C}
  {f : ∀ i, Y i ⟶ S}

variable (X f) in
/-- The descent datum of torsors underlying a descent datum of torsors with a map to `X`. -/
abbrev toTorsorDescentData : (torsorWithMapPseudofunctor X).DescentData f ⥤
    (torsorPseudofunctor G).DescentData f :=
  (torsorWithMapForget X).mapDescentData f

/-- The gluing morphisms of the descent datum of torsors underlying a descent datum of torsors with
a map to `X` are those of the torsors. -/
@[simp]
lemma toTorsorDescentData_obj_hom (D : (torsorWithMapPseudofunctor X).DescentData f) ⦃Z : C⦄
    (q : Z ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Z ⟶ Y i₁) (f₂ : Z ⟶ Y i₂) (hf₁ : f₁ ≫ f i₁ = q)
    (hf₂ : f₂ ≫ f i₂ = q) :
    ((toTorsorDescentData X f).obj D).hom q f₁ f₂ hf₁ hf₂ = (D.hom q f₁ f₂ hf₁ hf₂).left := by
  rw [StrongTrans.mapDescentData_obj_hom, StrongTrans.mapPullHom_def]
  -- The forgetful transformation has identity naturality maps and sends maps to their torsor maps.
  exact (congrArg₂ (· ≫ _ ≫ ·)
    (torsorWithMapForget_naturality_inv_toNatTrans_app X f₁.op.toLoc (D.obj i₁))
    (torsorWithMapForget_naturality_hom_toNatTrans_app X f₂.op.toLoc (D.obj i₂))).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- The gluing morphisms of the descent datum of a torsor with a map to `X` are those of the
descent datum of its torsor. -/
private lemma toDescentData_obj_hom_left (A : TorsorWithMap X S) ⦃Z : C⦄ (q : Z ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Z ⟶ Y i₁) (f₂ : Z ⟶ Y i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ((((torsorWithMapPseudofunctor X).toDescentData f).obj A).hom q f₁ f₂ hf₁ hf₂).left =
      (((torsorPseudofunctor G).toDescentData f).obj A.left).hom q f₁ f₂ hf₁ hf₂ := by
  refine (CostructuredArrow.comp_left _ _).trans ?_
  exact congrArg₂ (· ≫ ·)
    (torsorWithMapPseudofunctor_mapComp'_inv_app_left X (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc
      (by rw [← hf₁, op_comp, Quiver.Hom.comp_toLoc]) A)
    (torsorWithMapPseudofunctor_mapComp'_hom_app_left X (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
      (by rw [← hf₂, op_comp, Quiver.Hom.comp_toLoc]) A)

/-- A morphism of sheaves `φ` from a torsor `P` over `S` to `X.over S` is equivariant over the
objects `(Over.map a).obj Z` if its restriction along `a : V ⟶ S` is the composite of a morphism of
torsors `e` with the map to `X` of a torsor over `V`. -/
private lemma map_smul_of_comp_eq {V : C} (a : V ⟶ S) {P : Torsor (G.over S)}
    {A : TorsorWithMap X V} (e : (Torsor.overMapPullback a).obj P ⟶ A.left)
    (φ : P.sheaf ⟶ (X.over S).sheaf)
    (h : ∀ (Z : Over V) (x : P.sheaf.obj.obj (op ((Over.map a).obj Z))),
      φ.hom.app (op ((Over.map a).obj Z)) x = A.hom.hom.hom.app (op Z) (e.hom.hom.app (op Z) x))
    (Z : Over V) (g : (G.over S).obj.obj (op ((Over.map a).obj Z)))
    (p : P.sheaf.obj.obj (op ((Over.map a).obj Z))) :
    φ.hom.app _ (g • p) = g • φ.hom.app _ p := by
  -- `g` acts on `p` as on a section of the restriction of `P` to `V`.
  have hg := (congrArg (e.hom.hom.app (op Z)) (Torsor.overMapPullback_obj_smul a P g p).symm).trans
    (e.map_smul (op Z) g p)
  refine (h Z _).trans ((congrArg (A.hom.hom.hom.app (op Z)) hg).trans
    ((A.hom.map_smul (op Z) g _).trans ?_))
  -- The actions on the sections of `X.over V` and of `X.over S` are both that of `X`.
  exact (over_smul X (U := V) (T := op Z) g _).trans
    ((congrArg (fun x : X.sheaf.obj.obj (op Z.left) ↦
      (show G.obj.obj (op Z.left) from g) • x) (h Z p).symm).trans
        (over_smul X (U := S) (T := op ((Over.map a).obj Z)) g _).symm)

variable {G : Sheaf J GrpCat.{max t u v w}} {X : MulActionSheaf G}

/-- For a covering family, the functor from torsors with a map to `X` over `S` to their descent
data is faithful, because the functor from torsors to descent data of torsors is. -/
private lemma faithful_toDescentData (hf : Sieve.ofArrows Y f ∈ J S) :
    ((torsorWithMapPseudofunctor X).toDescentData f).Faithful := by
  have := isStack_torsorPseudofunctor.{max t w} G
  have := (torsorPseudofunctor G).isEquivalence_toDescentData f hf
  let : ((torsorWithMapForget X).app (.mk (op S))).toFunctor.Faithful :=
    inferInstanceAs (toTorsor X S).Faithful
  exact Functor.Faithful.of_comp_iso
    ((torsorWithMapForget X).toDescentDataCompMapDescentDataIso f)

/-- For a covering family, the functor from torsors with a map to `X` over `S` to their descent
data is full: a morphism of descent data glues to a morphism of torsors, which commutes with the
maps to `X` because it does so after restriction to the `Y i`. -/
private lemma full_toDescentData (hf : Sieve.ofArrows Y f ∈ J S) :
    ((torsorWithMapPseudofunctor X).toDescentData f).Full where
  map_surjective {A B} Φ := by
    -- `A'` and `B'` are `A` and `B` typed as torsors with a map to `X`.
    let A' : TorsorWithMap X S := A
    let B' : TorsorWithMap X S := B
    have := isStack_torsorPseudofunctor.{max t w} G
    have := (torsorPseudofunctor G).isEquivalence_toDescentData f hf
    -- Glue the underlying morphism of descent data of torsors.
    obtain ⟨α, hα⟩ := ((torsorPseudofunctor G).toDescentData f).map_surjective
      (((torsorWithMapForget X).toDescentDataCompMapDescentDataIso f).inv.app A ≫
        (toTorsorDescentData X f).map Φ ≫
          ((torsorWithMapForget X).toDescentDataCompMapDescentDataIso f).hom.app B)
    have hα' (i : ι) : ((torsorPseudofunctor G).map (f i).op.toLoc).toFunctor.map α =
        (Φ.hom i).left := by
      have h := congr(($hα).hom i)
      rw [DescentData.comp_hom, DescentData.comp_hom] at h
      exact h.trans ((congrArg₂ (· ≫ _ ≫ ·)
        (torsorWithMapForget_naturality_inv_toNatTrans_app X (f i).op.toLoc A)
        (torsorWithMapForget_naturality_hom_toNatTrans_app X (f i).op.toLoc B)).trans
          ((Category.id_comp _).trans (Category.comp_id _)))
    refine ⟨CostructuredArrow.homMk α (hom_ext
      ((X.over S).sheaf.hom_ext_of_restrict hf fun i Z ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)),
        DescentData.hom_ext fun i ↦ CostructuredArrow.hom_ext _ _ (hα' i)⟩
    -- After restriction, `α` is the morphism `Φ.hom i`, which commutes with the maps to `X`.
    have key :
        α.hom.hom.app (op ((Over.map (f i)).obj Z)) p = (Φ.hom i).left.hom.hom.app (op Z) p :=
      (Torsor.overMapPullback_map_hom_hom_app (f i) α (op Z) p).symm.trans
        (congrArg (fun χ : (Torsor.overMapPullback (f i)).obj A'.left ⟶
          (Torsor.overMapPullback (f i)).obj B'.left ↦ χ.hom.hom.app (op Z) p) (hα' i))
    exact (congrArg (B'.hom.hom.hom.app (op ((Over.map (f i)).obj Z))) key).trans
      (congrArg (fun χ : ((TorsorWithMap.overMapPullback (f i)).obj A').left.sheaf ⟶
        (X.over (Y i)).sheaf ↦ χ.hom.app (op Z) p) (left_hom_comp_hom_hom (Φ.hom i)))

/-- The maps to `X` of the objects of a descent datum `D` of torsors with a map to `X`, as a
morphism from the underlying descent datum of sheaves to the descent datum of `X.over S`, whose
gluing morphisms are identities. -/
private def toOverDescentData (D : (torsorWithMapPseudofunctor X).DescentData f) :
    (torsorPseudofunctor.toSheafDescentData f).obj ((toTorsorDescentData X f).obj D) ⟶
      ((J.pseudofunctorOver (Type (max t u v w))).toDescentData f).obj (X.over S).sheaf where
  hom i := (D.obj i).hom.hom
  comm Z q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
    refine (congrArg (_ ≫ ·) (J.pseudofunctorOver_toDescentData_obj_over_hom f X.sheaf q f₁ f₂
      hf₁ hf₂)).trans
      ((Category.comp_id _).trans (Eq.trans ?_ (congrArg (· ≫ _)
        ((torsorPseudofunctor.toSheafDescentData_obj_hom _ q f₁ f₂ hf₁ hf₂).trans
          (congrArg Torsor.Hom.hom (toTorsorDescentData_obj_hom D q f₁ f₂ hf₁ hf₂)))).symm))
    exact (left_hom_comp_hom_hom (D.hom q f₁ f₂ hf₁ hf₂)).symm

/-- For a covering family, every descent datum of torsors with a map to `X` is effective: the
underlying descent datum of torsors is the descent datum of a torsor `P`, and the maps to `X` glue
to a morphism of sheaves from `P` to `X.over S`, which is equivariant because it is so after
restriction to the `Y i`. -/
private lemma essSurj_toDescentData (hf : Sieve.ofArrows Y f ∈ J S) :
    ((torsorWithMapPseudofunctor X).toDescentData f).EssSurj where
  mem_essImage D := by
    have := isStack_torsorPseudofunctor.{max t w} G
    have := (torsorPseudofunctor G).isEquivalence_toDescentData f hf
    have := isStack_pseudofunctorOver.{max t w} J
    have := (J.pseudofunctorOver (Type (max t u v w))).isEquivalence_toDescentData f hf
    -- The torsor `P` glued from the underlying descent datum of torsors.
    let P : Torsor (G.over S) :=
      ((torsorPseudofunctor G).toDescentData f).objPreimage ((toTorsorDescentData X f).obj D)
    let eP := ((torsorPseudofunctor G).toDescentData f).objObjPreimageIso
      ((toTorsorDescentData X f).obj D)
    -- Glue the maps to `X`.
    obtain ⟨φ, hφ⟩ := ((J.pseudofunctorOver (Type (max t u v w))).toDescentData f).map_surjective
      (((torsorPseudofunctorForget G).toDescentDataCompMapDescentDataIso f).inv.app P ≫
        (torsorPseudofunctor.toSheafDescentData f).map eP.hom ≫ toOverDescentData D)
    have hφ' (i : ι) : ((J.pseudofunctorOver _).map (f i).op.toLoc).toFunctor.map φ =
        (eP.hom.hom i).hom ≫ (D.obj i).hom.hom := by
      have h := congr(($hφ).hom i)
      rw [DescentData.comp_hom, DescentData.comp_hom] at h
      exact h.trans ((congrArg (· ≫ _)
        (torsorPseudofunctorForget_naturality_inv_toNatTrans_app G (f i).op.toLoc P)).trans
          (Category.id_comp _))
    have key (i : ι) (Z : Over (Y i)) (x : P.sheaf.obj.obj (op ((Over.map (f i)).obj Z))) :
        φ.hom.app (op ((Over.map (f i)).obj Z)) x =
          (D.obj i).hom.hom.hom.app (op Z) ((eP.hom.hom i).hom.hom.app (op Z) x) :=
      congrArg (fun χ : (J.overMapPullback _ (f i)).obj P.sheaf ⟶
        (J.overMapPullback _ (f i)).obj (X.over S).sheaf ↦ χ.hom.app (op Z) x) (hφ' i)
    let A : TorsorWithMap X S :=
      CostructuredArrow.mk (Y := P) ⟨φ, map_smul_of_restrict hf
        (Y := (Torsor.toMulActionSheaf _).obj P) φ fun i ↦
          map_smul_of_comp_eq (f i) (eP.hom.hom i) φ (key i)⟩
    refine ⟨A, ⟨DescentData.isoMk (fun i ↦ CostructuredArrow.isoMk (DescentData.isoApp eP i)
      (hom_ext ((congrArg (fun k ↦ Torsor.Hom.hom k ≫ (D.obj i).hom.hom)
        (DescentData.isoApp_hom eP i)).trans (hφ' i).symm)))
      (fun Z q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ CostructuredArrow.hom_ext _ _ ?_)⟩⟩
    refine (CostructuredArrow.comp_left _ _).trans
      (Eq.trans ?_ (CostructuredArrow.comp_left _ _).symm)
    rw [toDescentData_obj_hom_left]
    have h := DescentData.isoApp_hom_comm eP q f₁ f₂ hf₁ hf₂
    rw [toTorsorDescentData_obj_hom] at h
    exact h

/-- **Descent of torsors with a map to `X`.** For a family `f` generating a covering sieve, the
functor from torsors with a map to `X` over `S` to their descent data along `f` is an
equivalence. -/
private theorem isEquivalence_toDescentData_aux (hf : Sieve.ofArrows Y f ∈ J S) :
    ((torsorWithMapPseudofunctor X).toDescentData f).IsEquivalence :=
  have := faithful_toDescentData (X := X) hf
  have := full_toDescentData (X := X) hf
  have := essSurj_toDescentData (X := X) hf
  { }

end torsorWithMapPseudofunctor

variable {G : Sheaf J GrpCat.{max u v w}} (X : MulActionSheaf G)

/-- **Torsors with an equivariant map to `X` form a stack**: if `G` and `X` have values in
`Type (max u v w)`, for `C : Type u` with morphisms in `Type v`, the pseudofunctor
`U ↦ TorsorWithMap X U` is a stack for `J`. The underlying torsors descend because torsors form a
stack (`CategoryTheory.Sheaf.isStack_torsorPseudofunctor`), and the maps to `X` descend because
sheaves on slices form a stack (`GrothendieckTopology.isStack_pseudofunctorOver`). -/
theorem isStack_torsorWithMapPseudofunctor : (torsorWithMapPseudofunctor X).IsStack J :=
  IsStack.of_isStackFor fun _ R hR ↦ ⟨torsorWithMapPseudofunctor.isEquivalence_toDescentData_aux
    (X := X) (f := fun (f : R.arrows.category) ↦ f.obj.hom) (by rwa [Sieve.ofArrows_category])⟩

/-- `isStack_torsorWithMapPseudofunctor` for sheaves of groups with values in `Type (max u v)`, as
an instance: for the big site of a scheme `S : Scheme.{u}`, these are the sheaves of groups with
values in `Type (u + 1)`. The universe of `isStack_torsorWithMapPseudofunctor` cannot be inferred
from `Type (max u v)` by instance search. -/
instance {G : Sheaf J GrpCat.{max u v}} (X : MulActionSheaf G) :
    (torsorWithMapPseudofunctor X).IsStack J :=
  isStack_torsorWithMapPseudofunctor.{0} X

end CategoryTheory.Sheaf.MulActionSheaf
