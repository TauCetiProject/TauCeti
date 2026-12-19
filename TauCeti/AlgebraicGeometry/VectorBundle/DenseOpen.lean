/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Dense-open faithfulness for finite locally free sheaves

Morphisms into a finite locally free sheaf are determined by restriction along a quasi-compact,
scheme-theoretically dominant open immersion. In particular, pullback of finite locally free
sheaves along such an immersion is faithful. This applies to restriction from an open
containing the complement of an effective Cartier divisor to that complement.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- Morphisms into a finite free `𝒪_X`-module are uniquely determined by their pullback along a
quasi-compact, scheme-theoretically dominant morphism. -/
private theorem free_hom_ext_of_pullback_map_eq {U X : Scheme.{u}} (j : U ⟶ X)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {I : Type u} [Finite I] {M : X.Modules}
    {φ₁ φ₂ : M ⟶ (FiniteLocallyFreeSheaf.free X I).obj}
    (h : (pullback j).map φ₁ = (pullback j).map φ₂) : φ₁ = φ₂ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let e : (FiniteLocallyFreeSheaf.free X I).obj ≅ ⨁ fun _ : I ↦ unit X :=
    eqToIso (FiniteLocallyFreeSheaf.free_obj X I) ≪≫
      (TauCeti.SheafOfModules.biproductIsoFree I).symm
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro i
  apply unit_hom_ext_of_pullback_map_eq j
  simp only [Functor.map_comp, h]

/-- Morphisms into a finite locally free `𝒪_X`-module are uniquely determined by their restriction
along a quasi-compact, scheme-theoretically dominant open immersion. -/
theorem hom_ext_of_restrictFunctor_map_eq {U X : Scheme.{u}} (j : U ⟶ X)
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
    -- Both sides postcompose with the same pullback of isoN.hom.
    congr 1
    exact restrictFunctor_map_eq_of_commSq (morphismRestrict_ι j W) h
  apply (cancel_mono isoN.hom).mp
  exact free_hom_ext_of_pullback_map_eq jW
    ((Functor.map_eq_map_iff_of_iso (restrictFunctorIsoPullback jW)).mp hres)

end

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

/-- Pullback of finite locally free sheaves along a quasi-compact, scheme-theoretically dominant
open immersion is faithful. -/
instance pullback_faithful_of_isSchemeTheoreticallyDominant {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsSchemeTheoreticallyDominant j] [QuasiCompact j] :
    (pullback j).Faithful where
  map_injective {E F} φ₁ φ₂ h := by
    apply ObjectProperty.hom_ext
    refine Scheme.Modules.hom_ext_of_restrictFunctor_map_eq j F.property ?_
    have h' : (Scheme.Modules.pullback j).map φ₁.hom = (Scheme.Modules.pullback j).map φ₂.hom := by
      have hh := congrArg (fun x : (pullback j).obj E ⟶ (pullback j).obj F ↦ x.hom) h
      simpa only [pullback_map_hom, cancel_epi, cancel_mono] using hh
    exact (Functor.map_eq_map_iff_of_iso (Scheme.Modules.restrictFunctorIsoPullback j)).mpr h'

/-- Restriction from any open containing the complement of an effective Cartier divisor
to that complement is faithful. -/
theorem pullback_homOfLE_faithful_of_isEffectiveCartier {X : Scheme.{u}}
    {I' : X.IdealSheafData} {V : X.Opens}
    (h : I'.support.compl ≤ V) (hI' : I'.IsEffectiveCartier) :
    (pullback (X.homOfLE h)).Faithful := by
  have : IsAffineHom (Scheme.Opens.ι I'.support.compl) :=
    I'.isAffineHom_support_compl_ι_of_locallyPrincipal hI'.locallyPrincipal
  have := hI'.isSchemeTheoreticallyDominant_homOfLE_compl_support h
  infer_instance

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
