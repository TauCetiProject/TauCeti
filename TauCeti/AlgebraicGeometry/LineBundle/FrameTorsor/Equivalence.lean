/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor

/-!
# The equivalence between line bundles and frame torsors

On the big site of a scheme, for a topology between the Zariski and fpqc topologies,
taking frames is an equivalence from the core of invertible sheaves to the category of
`𝔾_m`-torsors. It acts on an isomorphism of sheaves by postcomposition with its pullback.
Full faithfulness is descent of morphisms of invertible sheaves, and essential surjectivity
is descent of the line bundle associated to a unit cocycle.
-/

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
  (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)

/-- Taking frames as a functor on the groupoid of line bundles. -/
-- The object projection must compute to the frame torsor in section types.
@[expose]
def frameTorsorFunctor : Core (InvertibleSheaf S) ⥤ Sheaf.Torsor (GmGrp S J hJ) where
  obj M := frameTorsor M.of.obj hJ hZ
  map {M N} e := (frameTorsorIsoOfIso (M := M.of.obj) (N := N.of.obj) hJ hZ
    ((SheafOfModules.isInvertible S).ι.mapIso e.iso)).hom
  map_id M := by
    refine Sheaf.Torsor.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨T⟩ ↦
      ConcreteCategory.hom_ext _ _ fun p ↦ (frameSheafObjEquiv M.of.obj T).injective ?_)))
    have h : (SheafOfModules.isInvertible S).ι.mapIso (𝟙 M : M ⟶ M).iso = Iso.refl M.of.obj :=
      Functor.mapIso_refl _ _
    rw [frameTorsorIsoOfIso_hom_hom_hom_app, frameSheafObjEquiv_frameMapOfIso, h,
      Functor.mapIso_refl, Iso.trans_refl, Sheaf.Torsor.id_hom,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, types_id_apply]
  map_comp {M N K} e f := by
    refine Sheaf.Torsor.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨T⟩ ↦
      ConcreteCategory.hom_ext _ _ fun p ↦ (frameSheafObjEquiv K.of.obj T).injective ?_)))
    rw [Sheaf.Torsor.comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      types_comp_apply, frameTorsorIsoOfIso_hom_hom_hom_app, frameTorsorIsoOfIso_hom_hom_hom_app,
      frameTorsorIsoOfIso_hom_hom_hom_app]
    simp only [frameSheafObjEquiv_frameMapOfIso, coreCategory_comp_iso, Functor.mapIso_trans,
      Iso.trans_assoc]

@[simp]
lemma frameTorsorFunctor_obj (M : Core (InvertibleSheaf S)) :
    (frameTorsorFunctor hJ hZ).obj M = frameTorsor M.of.obj hJ hZ := (rfl)

/-- On a frame the functor acts by postcomposition with the pulled back isomorphism. -/
@[simp]
lemma frameTorsorFunctor_map_hom_app {M N : Core (InvertibleSheaf S)} (e : M ⟶ N)
    (T : (Over S)ᵒᵖ) (p : (frameSheaf M.of.obj hJ).obj.obj T) :
    ((frameTorsorFunctor hJ hZ).map e).hom.hom.app T p =
      frameMapOfIso (M := M.of.obj) (N := N.of.obj)
        ((SheafOfModules.isInvertible S).ι.mapIso e.iso) T.unop p := by
  cases T with | op T =>
  exact frameTorsorIsoOfIso_hom_hom_hom_app hJ hZ _ T p

instance : (frameTorsorFunctor (S := S) hJ hZ).Faithful where
  map_injective {M N} e f h := by
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    refine Hom.ext_of_coversTop hJ _ _ (coversTop_frameSheaf (hJ := hJ) M.of.obj hZ)
      fun ⟨T, ⟨p⟩⟩ ↦ ?_
    have hp := congrArg (fun a ↦ a.hom.hom.app (op T) p) h
    rw [frameTorsorFunctor_map_hom_app, frameTorsorFunctor_map_hom_app] at hp
    have he := congrArg (frameSheafObjEquiv N.of.obj T) hp
    simp only [frameSheafObjEquiv_frameMapOfIso] at he
    have hh := congrArg Iso.hom he
    simp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map] at hh
    exact (cancel_epi (frameSheafObjEquiv M.of.obj T p).hom).mp hh

instance : (frameTorsorFunctor (S := S) hJ hZ).Full where
  map_surjective {M N} a := by
    obtain ⟨φ, hφ⟩ := exists_pullback_map_eq_of_frameTorsor_hom hJ hZ a
    let I := {T : Over S // Nonempty ((frameSheaf M.of.obj hJ).obj.obj (op T))}
    have hc : (J.over S).CoversTop (fun i : I ↦ i.val) := coversTop_frameSheaf M.of.obj hZ
    have hcover : Sieve.ofArrows (fun i : I ↦ i.val.left) (fun i ↦ i.val.hom) ∈ fpqcTopology S :=
      hJ _ ((J.coversTop_over_mk_iff (fun i : I ↦ i.val.hom)).mp hc)
    have : IsIso φ := Hom.isIso_of_fpqc φ (fun i : I ↦ i.val.hom) hcover fun i ↦ by
      rw [hφ i.val i.property.some]
      infer_instance
    refine ⟨⟨(SheafOfModules.isInvertible S).isoMk (asIso φ)⟩, ?_⟩
    refine Sheaf.Torsor.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨T⟩ ↦
      ConcreteCategory.hom_ext _ _ fun (p : (frameSheaf M.of.obj hJ).obj.obj (op T)) ↦
        (frameSheafObjEquiv N.of.obj T).injective (Iso.ext ?_))))
    rw [frameTorsorFunctor_map_hom_app, frameSheafObjEquiv_frameMapOfIso, Iso.trans_hom,
      Functor.mapIso_hom, Functor.mapIso_hom, ObjectProperty.ι_map, ObjectProperty.isoMk_hom,
      ObjectProperty.homMk_hom, asIso_hom]
    exact ((Iso.inv_comp_eq _).mp (hφ T p).symm).symm

instance : (frameTorsorFunctor (S := S) hJ hZ).EssSurj where
  mem_essImage P := by
    obtain ⟨M, ⟨e⟩⟩ := exists_invertibleSheaf_nonempty_iso_frameTorsor P hZ
    exact ⟨⟨M⟩, ⟨e.symm⟩⟩

instance : (frameTorsorFunctor (S := S) hJ hZ).IsEquivalence where

/-- The groupoid of invertible sheaves is equivalent to the category of `𝔾_m`-torsors. -/
def frameTorsorEquivalence : Core (InvertibleSheaf S) ≌ Sheaf.Torsor (GmGrp S J hJ) :=
  (frameTorsorFunctor hJ hZ).asEquivalence

@[simp]
lemma frameTorsorEquivalence_functor : (frameTorsorEquivalence (S := S) hJ hZ).functor =
    frameTorsorFunctor hJ hZ := (rfl)

end AlgebraicGeometry.Scheme.Modules
