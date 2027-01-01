/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.AssociatedModule.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Action

/-!
# Change of group for associated modules

Let `f : X ⟶ S` be a morphism of schemes, `P` a torsor under a group scheme `G` over `S` and `Q` a
torsor under a group scheme `H` over `X`. Let `φ` be a homomorphism from the points of `H` to those
of `G` and `t : Q ⟶ P` a morphism over `f` with `t (b • q) = φ b • t q`. For a representation `V` of
`G`, the pullback to `X` of the module on `S` associated with `P` and `V` is the module associated
with `Q` and the representation `f^* V` of `H`. In symbols `f^* (P ×^G V) ≅ Q ×^H f^* V`.

The torsor topologies `J` for `P` and `K` for `Q` may differ, with `J ≤ Scheme.fpqcTopology` and
`K ≤ Scheme.fpqcTopology`. For `f = 𝟙 S` this is change of group. For base change take `H = f^* G`,
`Q = X ×_S P` with the pulled-back action, `φ` the canonical map on points induced by `H ⟶ G`
and `t` the projection `X ×_S P ⟶ P`.

## Main declarations

* `TauCeti.GroupScheme.associatedModuleChangeOfGroupIso`: the isomorphism, naturally in `V`.
* `TauCeti.GroupScheme.map_associatedModuleChangeOfGroupIso_hom_app_comp`: on `Q`, the comparison
  followed by the frame of `Q` gives the frame of `P` pulled back along `t`. This determines the
  comparison by `TauCeti.GroupScheme.associatedModule_hom_ext`.
* `TauCeti.GroupScheme.associatedModuleChangeOfGroupIso_comp`: compatibility with composition.

## References

* J. C. Jantzen, *Representations of Algebraic Groups I*, MPIM preprint 1985/9, 5.16(1), for the
  torsors `G ⟶ G/H` and `G' ⟶ G'/H'` and a homomorphism `G' ⟶ G` that maps `H'` to `H`.
-/

public noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonObj

namespace TauCeti.GroupScheme

variable {S X : Scheme.{u}} {G : Grp (Over S)} {H : Grp (Over X)} {f : X ⟶ S}

section

variable {φ : yonedaGrp.obj H ⟶ (Over.map f).op ⋙ yonedaGrp.obj G}
  {J K : GrothendieckTopology Scheme.{u}} {P : Over S} {Q : Over X}
  [ModObj G.X P] [ModObj H.X Q] (h : (J.over S).IsTorsor G P) (hJ : J ≤ Scheme.fpqcTopology)
  (h' : (K.over X).IsTorsor H Q) (hK : K ≤ Scheme.fpqcTopology)
  {t : (Over.map f).obj Q ⟶ P}
  (ht : Over.IsEquivariantAlong (G := G.toMon) (H := H.toMon)
    (Functor.whiskerRight φ (forget₂ GrpCat MonCat)) t)
  (V : qcohPseudofunctor.{u}.Representation (yonedaGrp.obj G))

include ht in
/-- The identification of the associated module with `V` on `P`, pulled
back along the equivariant morphism `t : Q ⟶ P`, is equivariant for `H`. -/
theorem pullHom_pullHomMapObj_associatedModulePullbackIso_hom_app_comp_action_hom
    ⦃T : Scheme.{u}⦄ (q : T ⟶ X) (p₁ p₂ : Over.mk q ⟶ Q) (g : Over.mk q ⟶ H.X)
    (hg : g • p₁ = p₂) :
    pullHom (pullHomMapObj f (N := V.obj) ((associatedModulePullbackIso h hJ).hom.app V)
        t.left Q.hom Q.hom (Over.w t) (Over.w t))
          p₁.left q q (Over.w p₁) (Over.w p₁) ≫
        (((Representation.pullback f φ).obj V).action q g).hom =
      pullHom (pullHomMapObj f (N := V.obj) ((associatedModulePullbackIso h hJ).hom.app V)
        t.left Q.hom Q.hom (Over.w t) (Over.w t))
        p₂.left q q (Over.w p₂) (Over.w p₂) :=
  Representation.pullHom_pullHomMapObj_comp_action_hom f φ t V _ q p₁ p₂ g
    (pullHom_associatedModulePullbackIso_hom_app_comp_action_hom h hJ V (q ≫ f)
      (by rw [← hg]; exact (ht.map_smul_comp g p₁).symm))

/-- The components of `associatedModuleChangeOfGroupIso`. -/
private def changeOfGroupIsoApp :
    (qcohPseudofunctor.map f.op.toLoc).toFunctor.obj ((associatedModule h hJ).obj V) ≅
      (associatedModule h' hK).obj ((Representation.pullback f φ).obj V) :=
  isoAssociatedModule h' hK ((Representation.pullback f φ).obj V)
    (pullHomMapObjIso f (N := V.obj) ((associatedModulePullbackIso h hJ).app V)
      t.left Q.hom Q.hom (Over.w t) (Over.w t))
    (pullHom_pullHomMapObj_associatedModulePullbackIso_hom_app_comp_action_hom h hJ ht V)

/-- The local characterization of the component. -/
private theorem map_changeOfGroupIsoApp_hom_comp :
    (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map
          (changeOfGroupIsoApp h hJ h' hK ht V).hom ≫
        (associatedModulePullbackIso h' hK).hom.app ((Representation.pullback f φ).obj V) =
      pullHomMapObj f (N := V.obj) ((associatedModulePullbackIso h hJ).hom.app V)
        t.left Q.hom Q.hom (Over.w t) (Over.w t) :=
  map_isoAssociatedModule_hom_comp h' hK _ _ _

/-- For torsors `P` under `G` over `S` and `Q` under `H` over `X`, and a
morphism `Q ⟶ P` over `f : X ⟶ S` that is equivariant along a homomorphism `φ` from `H` to `G`, the
pullback along `f` of the module associated with `P` and `V` is the module associated with `Q` and
the representation `f^* V` of `H`, naturally in `V`. The torsor topologies `J` for `P` and `K` for
`Q` satisfy `J ≤ Scheme.fpqcTopology` and `K ≤ Scheme.fpqcTopology`. -/
def associatedModuleChangeOfGroupIso :
    associatedModule h hJ ⋙ (qcohPseudofunctor.map f.op.toLoc).toFunctor ≅
      Representation.pullback f φ ⋙ associatedModule h' hK :=
  NatIso.ofComponents (changeOfGroupIsoApp h hJ h' hK ht) fun {V W} a ↦
    associatedModule_hom_ext h' hK (by
      have pullSourceComp := pullHomMapObj_comp f (F := qcohPseudofunctor) (L := W.obj)
        ((qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map ((associatedModule h hJ).map a))
        ((associatedModulePullbackIso h hJ).hom.app W)
        t.left Q.hom Q.hom Q.hom (Over.w t) (Over.w t) (Over.w t)
      have pullTargetComp := pullHomMapObj_comp f (F := qcohPseudofunctor) (N := V.obj) (L := W.obj)
        ((associatedModulePullbackIso h hJ).hom.app V)
        ((qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map a.hom)
        t.left Q.hom Q.hom Q.hom (Over.w t) (Over.w t) (Over.w t)
      rw [pullHomMapObj_map f (F := qcohPseudofunctor) (f₁ := P.hom)
        ((associatedModule h hJ).map a) t.left Q.hom (Over.w t)] at pullSourceComp
      rw [pullHomMapObj_map f (F := qcohPseudofunctor) (f₁ := P.hom) a.hom
        t.left Q.hom (Over.w t)] at pullTargetComp
      have pullNaturality := congrArg (fun k ↦ pullHomMapObj f (F := qcohPseudofunctor)
        (M := (associatedModule h hJ).obj V) (N := W.obj) k t.left Q.hom Q.hom
        (Over.w t) (Over.w t)) ((associatedModulePullbackIso h hJ).hom.naturality a)
      have targetNaturality := (associatedModulePullbackIso h' hK).hom.naturality
        ((Representation.pullback f φ).map a)
      have projection := congrArg (fun k ↦ (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map k)
        (Representation.pullback_map_hom f φ a)
      have comparisonV := map_changeOfGroupIsoApp_hom_comp h hJ h' hK ht V
      have comparisonW := map_changeOfGroupIsoApp_hom_comp h hJ h' hK ht W
      -- Pull back naturality on `P` along `t`, then use naturality on `Q`.
      -- Congruence avoids dependent rewriting between sheaves and pseudofunctor values.
      exact (Functor.map_comp_assoc _ _ _ _).trans <|
        (congrArg _ comparisonW).trans <| pullSourceComp.trans <| pullNaturality.trans <|
        pullTargetComp.symm.trans <| (congrArg₂ (· ≫ ·) comparisonV.symm projection.symm).trans <|
        (Category.assoc _ _ _).trans <| (congrArg _ targetNaturality.symm).trans
          (Functor.map_comp_assoc _ _ _ _).symm)

/-- On `Q`, composing the pullback of `associatedModuleChangeOfGroupIso` with the frame
`associatedModulePullbackIso` of `Q` gives the frame of `P` pulled back along `t : Q ⟶ P`. -/
@[reassoc (attr := simp)]
theorem map_associatedModuleChangeOfGroupIso_hom_app_comp :
    (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map
          ((associatedModuleChangeOfGroupIso h hJ h' hK ht).hom.app V) ≫
        (associatedModulePullbackIso h' hK).hom.app ((Representation.pullback f φ).obj V) =
      pullHomMapObj f (N := V.obj) ((associatedModulePullbackIso h hJ).hom.app V)
        t.left Q.hom Q.hom (Over.w t) (Over.w t) :=
  map_changeOfGroupIsoApp_hom_comp h hJ h' hK ht V

/-- On `Q`, composing the pulled-back inverse comparison with the frame of `P` pulled back along
`t : Q ⟶ P` gives the frame of `Q`. -/
@[reassoc (attr := simp)]
theorem map_associatedModuleChangeOfGroupIso_inv_app_comp :
    (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map
          ((associatedModuleChangeOfGroupIso h hJ h' hK ht).inv.app V) ≫
        pullHomMapObj f (N := V.obj) ((associatedModulePullbackIso h hJ).hom.app V)
          t.left Q.hom Q.hom (Over.w t) (Over.w t) =
      (associatedModulePullbackIso h' hK).hom.app ((Representation.pullback f φ).obj V) := by
  rw [← map_associatedModuleChangeOfGroupIso_hom_app_comp h hJ h' hK ht]
  exact ((associatedModuleChangeOfGroupIso h hJ h' hK ht).app V).inv_hom_id_map_assoc
    (qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor _

end

section Comp

variable {Y : Scheme.{u}} {L : Grp (Over Y)} {g : Y ⟶ X}
  {φ : yonedaGrp.obj H ⟶ (Over.map f).op ⋙ yonedaGrp.obj G}
  {ψ : yonedaGrp.obj L ⟶ (Over.map g).op ⋙ yonedaGrp.obj H}
  {χ : yonedaGrp.obj L ⟶ (Over.map (g ≫ f)).op ⋙ yonedaGrp.obj G}
  (hχ : ∀ ⦃T : Over Y⦄ (b : (yonedaGrp.obj L).obj (op T)),
    φ.app (op ((Over.map g).obj T)) (ψ.app (op T) b) =
      (yonedaGrp.obj G).map ((Over.mapComp g f).inv.app T).op (χ.app (op T) b))
  {J K I : GrothendieckTopology Scheme.{u}} {P : Over S} {Q : Over X} {O : Over Y}
  [ModObj G.X P] [ModObj H.X Q] [ModObj L.X O]
  (h : (J.over S).IsTorsor G P) (hJ : J ≤ Scheme.fpqcTopology)
  (h' : (K.over X).IsTorsor H Q) (hK : K ≤ Scheme.fpqcTopology)
  (h'' : (I.over Y).IsTorsor L O) (hI : I ≤ Scheme.fpqcTopology)
  {t : (Over.map f).obj Q ⟶ P} {t' : (Over.map g).obj O ⟶ Q}

/-- Change of group respects composition of equivariant morphisms via the composition
isomorphisms `(g ≫ f)^* ≅ g^* f^*` of modules and `Representation.pullbackCompIso` of
representations. The torsor topologies `J` for `P`, `K` for `Q` and `I` for `O` are each bounded by
`Scheme.fpqcTopology`. The chosen composite must agree with the composite on points for the groups
and on total spaces for the torsors. -/
theorem associatedModuleChangeOfGroupIso_comp
    (ht : Over.IsEquivariantAlong (G := G.toMon) (H := H.toMon)
      (Functor.whiskerRight φ (forget₂ GrpCat MonCat)) t)
    (ht' : Over.IsEquivariantAlong (G := H.toMon) (H := L.toMon)
      (Functor.whiskerRight ψ (forget₂ GrpCat MonCat)) t') {t'' : (Over.map (g ≫ f)).obj O ⟶ P}
    (hc : t''.left = t'.left ≫ t.left)
    (V : qcohPseudofunctor.{u}.Representation (yonedaGrp.obj G)) :
    have hcomp : ∀ ⦃T : Over Y⦄ (b : (yonedaGrp.obj L).obj (op T)),
        φ.app (op ((Over.map g).obj T)) (ψ.app (op T) b) =
          (yonedaGrp.obj G).map
            ((Over.mapCompOfHom (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f)).inv.app T).op
            (χ.app (op T) b) := by
      simpa only [Over.mapCompOfHom, Over.mk_hom, Over.homMk_left, Over.mapCongr_rfl,
        Iso.refl_trans] using hχ
    (associatedModuleChangeOfGroupIso h hJ h'' hI (φ := χ) (t := t'')
      (ht.comp_of_left_eq hχ ht' hc)).hom.app V ≫
        (associatedModule h'' hI).map
          ((Representation.pullbackCompIso f φ g ψ rfl χ hcomp).hom.app V) =
      (qcohPseudofunctor.compIso f.op g.op (g ≫ f).op rfl ((associatedModule h hJ).obj V)).hom ≫
        (qcohPseudofunctor.map g.op.toLoc).toFunctor.map
          ((associatedModuleChangeOfGroupIso h hJ h' hK ht).hom.app V) ≫
        (associatedModuleChangeOfGroupIso h' hK h'' hI ht').hom.app
          ((Representation.pullback f φ).obj V) := by
  intro hcomp
  apply associatedModule_hom_ext h'' hI
  · have targetNaturality := (associatedModulePullbackIso h'' hI).hom.naturality
      ((Representation.pullbackCompIso f φ g ψ rfl χ hcomp).hom.app V)
    have pullCompBases :=
      pullHomMapObj_comp_map_mapComp'_hom f (F := qcohPseudofunctor) (N := V.obj)
        ((associatedModulePullbackIso h hJ).hom.app V) t.left Q.hom Q.hom (Over.w t) (Over.w t)
        g t'.left O.hom O.hom (Over.w t') (Over.w t')
    have hw : (t'.left ≫ t.left) ≫ P.hom = O.hom ≫ g ≫ f := by
      rw [← hc]
      exact Over.w t''
    have he := pullHomMapObj_congr (g ≫ f) (F := qcohPseudofunctor) (N := V.obj)
      ((associatedModulePullbackIso h hJ).hom.app V) O.hom O.hom
      (Over.w t'') (Over.w t'') hw hw hc
    rw [← he] at pullCompBases
    simp only [← qcohPseudofunctor.compIso_hom f.op g.op (g ≫ f).op rfl] at pullCompBases
    have pullComp := pullHomMapObj_comp g (F := qcohPseudofunctor)
      (L := ((Representation.pullback f φ).obj V).obj)
      ((qcohPseudofunctor.map Q.hom.op.toLoc).toFunctor.map
        ((associatedModuleChangeOfGroupIso h hJ h' hK ht).hom.app V))
      ((associatedModulePullbackIso h' hK).hom.app ((Representation.pullback f φ).obj V))
      t'.left O.hom O.hom O.hom (Over.w t') (Over.w t') (Over.w t')
    rw [pullHomMapObj_map] at pullComp
    have pullComparison := congrArg (fun k ↦ pullHomMapObj g (F := qcohPseudofunctor)
      (M := (qcohPseudofunctor.map f.op.toLoc).toFunctor.obj ((associatedModule h hJ).obj V))
      (N := ((Representation.pullback f φ).obj V).obj) k t'.left O.hom O.hom
      (Over.w t') (Over.w t')) (map_associatedModuleChangeOfGroupIso_hom_app_comp h hJ h' hK ht V)
    have secondComparison := map_associatedModuleChangeOfGroupIso_hom_app_comp h' hK h'' hI ht'
      ((Representation.pullback f φ).obj V)
    have compositeComparison :=
      map_associatedModuleChangeOfGroupIso_hom_app_comp h hJ h'' hI (φ := χ) (t := t'')
        (ht.comp_of_left_eq hχ ht' hc) V
    have pullbackCompHom := Representation.pullbackCompIso_hom_app_hom f φ g ψ rfl χ hcomp V
    -- Compare the single pullback with the two successive pullbacks. Congruence
    -- avoids dependent rewriting between sheaves and pseudofunctor values.
    exact (Functor.map_comp_assoc _ _ _ _).trans <| (congrArg _ targetNaturality).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg₂ (· ≫ ·) compositeComparison (congrArg _ pullbackCompHom)).trans <|
      pullCompBases.trans <|
      (congrArg _ (pullComparison.symm.trans <| pullComp.symm.trans <|
        congrArg _ secondComparison.symm)).trans <|
      (congrArg _ (Functor.map_comp_assoc _ _ _ _).symm).trans
        (Functor.map_comp_assoc _ _ _ _).symm

end Comp

end TauCeti.GroupScheme
