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
import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Faithfulness of pullback for finite locally free sheaves

Morphisms into a finite locally free sheaf are determined by pullback along a quasi-compact,
scheme-theoretically dominant morphism. In particular, pullback of finite locally free
sheaves along such a morphism is faithful. This applies to restriction from an open
containing the complement of an effective Cartier divisor to that complement.
For such a quasi-compact, scheme-theoretically dominant morphism `j`, the adjunction unit
`M ⟶ j_* j^* M` is mono for every finite locally free module `M`.
A morphism into a finite locally free module vanishes on the kernel of every morphism whose
pullback along `j` is a monomorphism, so it factors through the image of that morphism.
In particular, a morphism from a finite locally free module is a monomorphism if its pullback along
`j` is one.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- Morphisms into a finite locally free `𝒪_X`-module are uniquely determined by their pullback
along a quasi-compact, scheme-theoretically dominant morphism. -/
theorem hom_ext_of_pullback_map_eq {U X : Scheme.{u}} (j : U ⟶ X)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {M N : X.Modules} (hN : isFiniteLocallyFree X N) {φ₁ φ₂ : M ⟶ N}
    (h : (pullback j).map φ₁ = (pullback j).map φ₂) : φ₁ = φ₂ := by
  obtain ⟨𝒰, h𝒰⟩ := (isFiniteLocallyFree_iff_exists_openCover N).mp hN
  refine hom_ext_of_iSup_eq_top (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange fun i ↦ ?_
  obtain ⟨I, hI, ⟨e⟩⟩ := h𝒰 i
  let W := (𝒰.f i).opensRange
  let jW : (j ⁻¹ᵁ W).toScheme ⟶ W.toScheme := j ∣_ W
  have H := (isPullback_morphismRestrict j W).flip
  have : QuasiCompact jW := MorphismProperty.of_isPullback H inferInstance
  have : IsSchemeTheoreticallyDominant jW := IsSchemeTheoreticallyDominant.of_isPullback H
  let isoN : (restrictFunctor W.ι).obj N ≅ (FiniteLocallyFreeSheaf.free W.toScheme I).obj :=
    restrictOpensRangeIsoFree N (𝒰.f i) e ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj W.toScheme I).symm
  have hres : (pullback jW).map ((restrictFunctor W.ι).map φ₁ ≫ isoN.hom) =
      (pullback jW).map ((restrictFunctor W.ι).map φ₂ ≫ isoN.hom) := by
    simp only [Functor.map_comp]
    -- Both sides postcompose with the same pullback of isoN.hom.
    congr 1
    exact restrictFunctor_map_eq_of_pullback_map_eq (morphismRestrict_ι j W) h
  apply (cancel_mono isoN.hom).mp
  exact free_hom_ext_of_pullback_map_eq jW (I := I) hres

/-- Let `j : U ⟶ X` be quasi-compact and scheme-theoretically dominant and `e : A ⟶ B` a morphism
of `𝒪_X`-modules whose pullback along `j` is a monomorphism. Then every morphism from `A` to a
finite locally free `𝒪_X`-module vanishes on the kernel of `e`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.kernel_ι_comp_eq_zero_of_mono_pullback_map
    {U X : Scheme.{u}} (j : U ⟶ X)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] {A B N : X.Modules}
    (hN : isFiniteLocallyFree X N) (e : A ⟶ B) [Mono ((pullback j).map e)] (g : A ⟶ N) :
    kernel.ι e ≫ g = 0 := by
  refine hom_ext_of_pullback_map_eq j hN ?_
  have h : (pullback j).map (kernel.ι e) = 0 := by
    rw [← cancel_mono ((pullback j).map e), ← Functor.map_comp, kernel.condition, zero_comp,
      Functor.map_zero]
  rw [Functor.map_comp, h, zero_comp, Functor.map_zero]

/-- Let `j : U ⟶ X` be quasi-compact and scheme-theoretically dominant. A morphism from a finite
locally free `𝒪_X`-module is a monomorphism if its pullback along `j` is. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.mono_of_mono_pullback_map
    {U X : Scheme.{u}} (j : U ⟶ X) [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {A B : X.Modules} (hA : isFiniteLocallyFree X A) (e : A ⟶ B) [Mono ((pullback j).map e)] :
    Mono e :=
  Abelian.mono_of_kernel_ι_eq_zero e <| by
    simpa using j.kernel_ι_comp_eq_zero_of_mono_pullback_map hA e (𝟙 A)

/-- For a quasi-compact scheme-theoretically dominant morphism `j : U ⟶ X`, the unit of
`j^* ⊣ j_*` on any finite locally free `𝒪_X`-module is a monomorphism. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.mono_pullbackPushforwardAdjunction_unit
    {U X : Scheme.{u}} (j : U ⟶ X) [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {M : X.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree X M) :
    Mono ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M) where
  right_cancellation _ _ hfg := Scheme.Modules.hom_ext_of_pullback_map_eq j hM <| by
    have htri : (Scheme.Modules.pullback j).map
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction j).counit.app
          ((Scheme.Modules.pullback j).obj M) = 𝟙 _ :=
      (Scheme.Modules.pullbackPushforwardAdjunction j).left_triangle_components M
    simpa only [Functor.map_comp, Category.assoc, htri, Category.comp_id] using
      congrArg (fun k ↦ (Scheme.Modules.pullback j).map k ≫
        (Scheme.Modules.pullbackPushforwardAdjunction j).counit.app _) hfg

end

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

/-- Pullback of finite locally free sheaves along a quasi-compact, scheme-theoretically dominant
morphism is faithful. -/
instance pullback_faithful_of_isSchemeTheoreticallyDominant {U X : Scheme.{u}} (j : U ⟶ X)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] :
    (pullback j).Faithful where
  map_injective {E F} φ₁ φ₂ h := by
    apply ObjectProperty.hom_ext
    refine Scheme.Modules.hom_ext_of_pullback_map_eq j F.property ?_
    have hh := congrArg (fun x : (pullback j).obj E ⟶ (pullback j).obj F ↦ x.hom) h
    simpa only [pullback_map_hom, cancel_epi, cancel_mono] using hh

/-- Restriction to the complement of an effective Cartier divisor is faithful. -/
theorem pullback_ι_faithful_of_isEffectiveCartier {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) : (pullback (Scheme.Opens.ι I.support.compl)).Faithful := by
  have : IsAffineHom (Scheme.Opens.ι I.support.compl) :=
    I.isAffineHom_support_compl_ι_of_locallyPrincipal hI.locallyPrincipal
  have := hI.isSchemeTheoreticallyDominant_support_compl_ι
  infer_instance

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
