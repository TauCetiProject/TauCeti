/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Hom.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Morphisms in the quasi-coherent Hom presheaf on affine inverse limits

For a cofiltered diagram over any scheme with affine underlying stages, morphisms out of a
finitely presented source descend to a stage. Two morphisms out of a finite-type source that
agree on the limit agree at a later stage. The restriction maps are those of the quasi-coherent
Hom presheaf.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open Limits hiding pullback
open TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace CategoryTheory.Functor

noncomputable section

local notation "presheafHom" => qcohPseudofunctor.presheafHom

open Scheme.Modules

variable {S : Scheme.{u}} (M N : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S)

variable {I : Type u} [Category.{u} I] [IsFiltered I]
  (D : Iᵒᵖ ⥤ Over S) [∀ j, IsAffine (D.obj j).left] (c : Cone D)
  (hc : IsLimit ((Over.forget S).mapCone c)) (i : I)

include hc in
/-- Two Hom-presheaf sections at a finite stage of an affine inverse limit agree
at a later stage if they agree on the limit and the source has finite type. -/
theorem exists_presheafHom_eq_of_affine_limit [M.obj.IsFiniteType]
    {x y : (presheafHom M N).obj (op (D.obj (op i)))}
    (h : (presheafHom M N).map (c.π.app (op i)).op x =
      (presheafHom M N).map (c.π.app (op i)).op y) :
    ∃ (j : I) (a : i ⟶ j),
      (presheafHom M N).map (D.map a.op).op x =
        (presheafHom M N).map (D.map a.op).op y := by
  have (j : Iᵒᵖ) : IsAffine ((D ⋙ Over.forget S).obj j) :=
    inferInstanceAs (IsAffine (D.obj j).left)
  have : M.obj.IsQuasicoherent := M.property
  have : N.obj.IsQuasicoherent := N.property
  let f := (D.obj (op i)).hom
  have : ((pullback f).obj M.obj).IsFiniteType := isFiniteType_pullback f M.obj
  have : ((pullback f).obj M.obj).IsQuasicoherent := isQuasicoherent_pullback f M.obj
  have : ((pullback f).obj N.obj).IsQuasicoherent := isQuasicoherent_pullback f N.obj
  obtain ⟨j, a, ha⟩ := exists_hom_eq_of_affine_limit (D ⋙ Over.forget S)
    ((Over.forget S).mapCone c) hc i (M := (pullback f).obj M.obj)
    (N := (pullback f).obj N.obj) ((qcohPseudofunctor.presheafHom_map_eq_iff M N _ x y).1 h)
  exact ⟨j, a, (qcohPseudofunctor.presheafHom_map_eq_iff M N _ x y).2 ha⟩

/-- Recovering a section after a change of base commutes with a commuting square in a slice. -/
private theorem recover_over_map {T : Scheme.{u}} (q : T ⟶ S)
    {L K : Over T} {V W : Over S}
    (eL : (Over.map q).obj L ≅ V) (eK : (Over.map q).obj K ≅ W)
    (t : L ⟶ K) (p : V ⟶ W)
    (w : p ≫ eK.inv = eL.inv ≫ (Over.map q).map t)
    (x : (presheafHom M N).obj (op V))
    (y : (presheafHom ((qcohPseudofunctor.map q.op.toLoc).toFunctor.obj M)
      ((qcohPseudofunctor.map q.op.toLoc).toFunctor.obj N)).obj (op K))
    (h : (presheafHom ((qcohPseudofunctor.map q.op.toLoc).toFunctor.obj M)
      ((qcohPseudofunctor.map q.op.toLoc).toFunctor.obj N)).map t.op y =
        (qcohPseudofunctor.overMapCompPresheafHomIso M N q).hom.app (op L)
          ((presheafHom M N).map eL.hom.op x)) :
    (presheafHom M N).map p.op ((presheafHom M N).map eK.inv.op
      ((qcohPseudofunctor.overMapCompPresheafHomIso M N q).inv.app (op K) y)) = x := by
  let P := presheafHom M N
  let e := qcohPseudofunctor.overMapCompPresheafHomIso M N q
  have hn := e.inv.naturality_apply t.op y
  -- Write the inverse comparison's naturality using the actual slice morphisms.
  change _ = P.map ((Over.map q).map t).op (e.inv.app (op K) y) at hn
  -- Expose the common presheaf and comparison used in the naturality equation.
  change P.map p.op (P.map eK.inv.op (e.inv.app (op K) y)) = x
  rw [← P.map_comp_apply, ← op_comp, w, op_comp, P.map_comp_apply, ← hn, h]
  -- Regard the comparison at the limit object as an isomorphism of types.
  change P.map eL.inv.op ((e.app (op L)).inv ((e.app (op L)).hom (P.map eL.hom.op x))) = x
  rw [Iso.hom_inv_id_apply]
  rw [← P.map_comp_apply, ← op_comp, eL.inv_hom_id, op_id, P.map_id_apply]

include hc in
/-- A Hom-presheaf section on an affine inverse limit descends to a finite stage
if its source is finitely presented. -/
theorem exists_presheafHom_lift_of_affine_limit [M.obj.IsFinitePresentation]
    (x : (presheafHom M N).obj (op c.pt)) :
    ∃ (j : I) (_ : i ⟶ j) (y : (presheafHom M N).obj (op (D.obj (op j)))),
      (presheafHom M N).map (c.π.app (op j)).op y = x := by
  let f := (D.obj (op i)).hom
  let P := presheafHom M N
  let e := qcohPseudofunctor.overMapCompPresheafHomIso M N f
  let L := Over.mk (c.π.app (op i)).left
  let eL : (Over.map f).obj L ≅ c.pt :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (c.π.app (op i)).w.symm)
  let x' := e.hom.app (op L) (P.map eL.hom.op x)
  have (j : Iᵒᵖ) : IsAffine ((D ⋙ Over.forget S).obj j) :=
    inferInstanceAs (IsAffine (D.obj j).left)
  have : M.obj.IsQuasicoherent := M.property
  have : N.obj.IsQuasicoherent := N.property
  have : ((pullback f).obj M.obj).IsFinitePresentation := isFinitePresentation_pullback f M.obj
  have : ((pullback f).obj N.obj).IsQuasicoherent := isQuasicoherent_pullback f N.obj
  obtain ⟨j, a, y, hy⟩ := exists_hom_of_affine_limit (D ⋙ Over.forget S)
    ((Over.forget S).mapCone c) hc i (M := (pullback f).obj M.obj)
    (N := (pullback f).obj N.obj) x'.hom
  let K := Over.mk (D.map a.op).left
  let eK : (Over.map f).obj K ≅ D.obj (op j) :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (D.map a.op).w.symm)
  let t : L ⟶ K := Over.homMk (c.π.app (op j)).left
    (congrArg Over.Hom.left (c.w a.op))
  let M' := (qcohPseudofunctor.map f.op.toLoc).toFunctor.obj M
  let N' := (qcohPseudofunctor.map f.op.toLoc).toFunctor.obj N
  -- The quasicoherent pullback functor has the native module pullback as its underlying object.
  let y' : (presheafHom M' N').obj (op K) := ObjectProperty.homMk y
  have ht : c.π.app (op j) ≫ eK.inv = eL.inv ≫ (Over.map f).map t := by
    ext
    -- Both comparison isomorphisms act by the identity on the underlying schemes.
    change (c.π.app (op j)).left ≫ 𝟙 _ = 𝟙 _ ≫ (c.π.app (op j)).left
    simp only [Category.comp_id, Category.id_comp]
  refine ⟨j, a, P.map eK.inv.op (e.inv.app (op K) y'), ?_⟩
  refine recover_over_map M N f eL eK t _ ht x y' ?_
  apply ObjectProperty.hom_ext
  -- The slice maps were built from the very cone legs used in the affine factorization.
  refine (qcohPseudofunctor.presheafHom_map_hom M' N' t y').trans ?_
  let e' := pullbackComp (c.π.app (op j)).left (D.map a.op).left ≪≫
    pullbackCongr (congrArg Over.Hom.left (c.w a.op))
  -- These slice maps are the underlying scheme maps of the cone and diagram.
  have he : pullbackComp t.left K.hom ≪≫ pullbackCongr t.w = e' := rfl
  -- The affine lift uses the same underlying modules as M' and N'.
  have hy' : (pullback t.left).map y ≫ e'.hom.app N'.obj =
      e'.hom.app M'.obj ≫ x'.hom := hy
  rw [he]
  exact (congrArg (fun z ↦ e'.inv.app M'.obj ≫ z) hy').trans
    (Iso.inv_hom_id_app_assoc e' _ _)

end

end CategoryTheory.Functor
