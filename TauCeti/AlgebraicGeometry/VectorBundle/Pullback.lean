/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Dense-open faithfulness for finite locally free sheaves

Morphisms into a finite locally free sheaf are determined by restriction along a quasi-compact,
scheme-theoretically dominant open immersion. In particular, pullback of finite locally free
sheaves along such an immersion is faithful.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- Morphisms from an `𝒪_X`-module into the structure sheaf are uniquely determined by their
restriction to a quasi-compact, scheme-theoretically dominant open immersion. -/
theorem hom_eq_of_restrictFunctor_map_eq_unit {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {M : X.Modules} {ψ₁ ψ₂ : M ⟶ unit X}
    (h : (restrictFunctor j).map ψ₁ = (restrictFunctor j).map ψ₂) : ψ₁ = ψ₂ := by
  let e := (restrictFunctorIsoPullback j).hom
  have hp := e.naturality ψ₁
  rw [h, e.naturality ψ₂] at hp
  have heq := (cancel_epi (e.app M)).mp hp.symm
  have htrans := congrArg ((pullbackPushforwardAdjunction j).homEquiv M (unit U))
    (congrArg (· ≫ (pullbackObjUnitIso j).hom) heq)
  let m : unit X ⟶ (pushforward j).obj (unit U) :=
    SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  have : Mono m := j.mono_unitToPushforwardObjUnit
  have hunit : (pullbackPushforwardAdjunction j).homEquiv (unit X) (unit U)
      (pullbackObjUnitIso j).hom = m :=
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom j
  apply (cancel_mono m).mp
  simpa only [Adjunction.homEquiv_naturality_left, hunit] using htrans

/-- Morphisms into a finite free `𝒪_X`-module are uniquely determined by their restriction to a
quasi-compact, scheme-theoretically dominant open immersion. -/
private theorem hom_eq_of_restrictFunctor_map_eq_free {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {I : Type u} [Finite I] {M : X.Modules}
    {φ₁ φ₂ : M ⟶ (FiniteLocallyFreeSheaf.free X I).obj}
    (h : (restrictFunctor j).map φ₁ = (restrictFunctor j).map φ₂) : φ₁ = φ₂ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let e : (FiniteLocallyFreeSheaf.free X I).obj ≅ ⨁ fun _ : I ↦ unit X :=
    eqToIso (FiniteLocallyFreeSheaf.free_obj X I) ≪≫
      (TauCeti.SheafOfModules.biproductIsoFree I).symm
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro i
  apply hom_eq_of_restrictFunctor_map_eq_unit j
  simp only [Functor.map_comp, h]

/-- Morphisms into a finite locally free `𝒪_X`-module are uniquely determined by their restriction
along a quasi-compact, scheme-theoretically dominant open immersion. -/
theorem hom_eq_of_restrictFunctor_map_eq {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {M N : X.Modules} (hN : isFiniteLocallyFree X N) {φ₁ φ₂ : M ⟶ N}
    (h : (restrictFunctor j).map φ₁ = (restrictFunctor j).map φ₂) : φ₁ = φ₂ := by
  obtain ⟨𝒰, h𝒰⟩ := (isFiniteLocallyFree_iff_exists_openCover N).mp hN
  refine hom_ext_of_iSup_eq_top (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange fun i ↦ ?_
  obtain ⟨I, hI, ⟨e⟩⟩ := h𝒰 i
  let W := (𝒰.f i).opensRange
  let jW : (j ⁻¹ᵁ W).toScheme ⟶ W.toScheme := j ∣_ W
  have H := (isPullback_morphismRestrict j W).flip
  have : IsOpenImmersion jW := MorphismProperty.of_isPullback H inferInstance
  have : QuasiCompact jW := MorphismProperty.of_isPullback H inferInstance
  have : IsSchemeTheoreticallyDominant jW := IsSchemeTheoreticallyDominant.of_isPullback H
  let isoN : (restrictFunctor W.ι).obj N ≅ (FiniteLocallyFreeSheaf.free W.toScheme I).obj :=
    restrictOpensRangeIsoFree N (𝒰.f i) e ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj W.toScheme I).symm
  have hres : (restrictFunctor jW).map ((restrictFunctor W.ι).map φ₁ ≫ isoN.hom) =
      (restrictFunctor jW).map ((restrictFunctor W.ι).map φ₂ ≫ isoN.hom) := by
    simp only [Functor.map_comp]
    congr 1
    have hcomp := (restrictFunctorComp jW W.ι).symm ≪≫
      restrictFunctorCongr (morphismRestrict_ι j W) ≪≫ restrictFunctorComp (j ⁻¹ᵁ W).ι j
    rw [← cancel_mono (hcomp.hom.app N)]
    have hnat₁ := hcomp.hom.naturality φ₁
    have hnat₂ := hcomp.hom.naturality φ₂
    simp only [Functor.comp_map] at hnat₁ hnat₂
    rw [hnat₁, hnat₂, h]
  exact (cancel_mono isoN.hom).mp (hom_eq_of_restrictFunctor_map_eq_free jW hres)

end

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

/-- Pullback of finite locally free sheaves along a quasi-compact, scheme-theoretically dominant
open immersion is faithful. -/
theorem pullback_faithful_of_isSchemeTheoreticallyDominant {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsSchemeTheoreticallyDominant j] [QuasiCompact j] :
    (pullback j).Faithful where
  map_injective {E F} φ₁ φ₂ h := by
    apply ObjectProperty.hom_ext
    refine Scheme.Modules.hom_eq_of_restrictFunctor_map_eq j F.property ?_
    have hnat₁ := (Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality φ₁.hom
    have hnat₂ := (Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality φ₂.hom
    rw [← cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app F.obj), hnat₁, hnat₂]
    have h' : (Scheme.Modules.pullback j).map φ₁.hom = (Scheme.Modules.pullback j).map φ₂.hom := by
      have hh := congrArg (fun x : (pullback j).obj E ⟶ (pullback j).obj F ↦ x.hom) h
      simpa only [pullback_map_hom, cancel_epi, cancel_mono] using hh
    rw [h']

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
