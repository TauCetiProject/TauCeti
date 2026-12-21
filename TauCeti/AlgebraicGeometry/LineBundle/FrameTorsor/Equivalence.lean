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
    ext T p
    cases T with | op T =>
    -- Read the equality of concrete morphisms as an equality of frame sections.
    change (frameTorsorIsoOfIso (M := M.of.obj) (N := M.of.obj) hJ hZ
      ((SheafOfModules.isInvertible S).ι.mapIso ((𝟙 M : M ⟶ M)).iso)).hom.hom.hom.app (op T) p = p
    rw [coreCategory_id_iso, Functor.mapIso_refl, frameTorsorIsoOfIso_hom_hom_hom_app]
    apply (frameSheafObjEquiv M.of.obj T).injective
    rw [frameSheafObjEquiv_frameMapOfIso]
    exact (congrArg (_ ≪≫ ·) ((pullback T.hom).mapIso_refl M.of.obj)).trans (Iso.trans_refl _)
  map_comp {M N K} e f := by
    ext T p
    cases T with | op T =>
    -- The concrete composition is evaluation of the two successive maps of frames.
    change (frameTorsorIsoOfIso (M := M.of.obj) (N := K.of.obj) hJ hZ
      ((SheafOfModules.isInvertible S).ι.mapIso (e ≫ f).iso)).hom.hom.hom.app (op T) p =
      (frameTorsorIsoOfIso (M := N.of.obj) (N := K.of.obj) hJ hZ
        ((SheafOfModules.isInvertible S).ι.mapIso f.iso)).hom.hom.hom.app (op T)
        ((frameTorsorIsoOfIso (M := M.of.obj) (N := N.of.obj) hJ hZ
          ((SheafOfModules.isInvertible S).ι.mapIso e.iso)).hom.hom.hom.app (op T) p)
    let i : M.of.obj ≅ N.of.obj := (SheafOfModules.isInvertible S).ι.mapIso e.iso
    let j : N.of.obj ≅ K.of.obj := (SheafOfModules.isInvertible S).ι.mapIso f.iso
    rw [coreCategory_comp_iso, Functor.mapIso_trans]
    refine (frameTorsorIsoOfIso_hom_hom_hom_app hJ hZ (i ≪≫ j) T p).trans ?_
    refine Eq.trans ?_ (congrArg _ (frameTorsorIsoOfIso_hom_hom_hom_app hJ hZ i T p).symm)
    refine Eq.trans ?_ (frameTorsorIsoOfIso_hom_hom_hom_app hJ hZ j T
      (frameMapOfIso i T p)).symm
    apply (frameSheafObjEquiv K.of.obj T).injective
    simp only [frameSheafObjEquiv_frameMapOfIso, Functor.mapIso_trans, Iso.trans_assoc]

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
    ext T p
    cases T with | op T =>
    -- Use the section type of the frame sheaf to apply the formula for the descended map.
    let p' : (frameSheaf M.of.obj hJ).obj.obj (op T) := p
    have hp := frameTorsorFunctor_map_hom_app hJ hZ
      (M := M) (N := N) ⟨(SheafOfModules.isInvertible S).isoMk (asIso φ)⟩ (op T) p'
    refine hp.trans ((frameSheafObjEquiv N.of.obj T).injective (Iso.ext ?_))
    rw [frameSheafObjEquiv_frameMapOfIso, Iso.trans_hom, Functor.mapIso_hom,
      Functor.mapIso_hom, ObjectProperty.ι_map]
    simp [hφ T p']
    rfl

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
