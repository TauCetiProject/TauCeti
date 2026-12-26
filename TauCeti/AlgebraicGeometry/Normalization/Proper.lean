/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Finite
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Proper.Basic
import TauCeti.AlgebraicGeometry.Scheme.GlobalFunctions

/-!
# Relative normalization of a proper morphism

For a proper morphism `f : X ⟶ Y`, the canonical map from `X` to the normalization of
`Y` in `X` is a contraction. The second map is finite when `Y` is locally Noetherian,
by finiteness of coherent cohomology. For normal integral `X`, the intermediate
scheme is normal and integral. Zariski's main theorem makes the source map an
isomorphism near the image of each quasi-finite point. When just one fibre is
positive-dimensional and it is connected, the source map has a singleton centre.

## References

* [The Stacks Project, Theorem 37.53.4](https://stacks.math.columbia.edu/tag/03H0)
  for the proper–finite factorization.
* The section isomorphisms, normality and centre arguments adapt
  `QPainleve/AlgebraicGeometry/Normalization/Proper.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- For a universally closed morphism, the relative normalization has all source sections
on the inverse image of an affine open. -/
private theorem isIso_toNormalization_app_preimage [UniversallyClosed f] {U : Y.Opens}
    (hU : IsAffineOpen U) : IsIso (f.toNormalization.app (f.fromNormalization ⁻¹ᵁ U)) := by
  let := (f.app U).hom.toAlgebra
  have : IsIso (CommRingCat.ofHom
      (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)).val.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨Subtype.val_injective, fun s ↦ ⟨⟨s, f.isIntegral_app_of_universallyClosed hU s⟩, rfl⟩⟩
  have h := f.toNormalization_app_preimage ⟨U, hU⟩
  dsimp only at h
  rw [h]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ‹_› inferInstance)

/-- The source map of the relative normalization of a universally closed morphism induces
isomorphisms on sections over every open. -/
theorem isIso_app_toNormalization [UniversallyClosed f] (W : f.normalization.Opens) :
    IsIso (f.toNormalization.app W) := by
  let ι := {UV : f.normalization.affineOpens × Y.affineOpens //
    (UV.1 : f.normalization.Opens) ≤ f.fromNormalization ⁻¹ᵁ UV.2}
  refine f.toNormalization.isIso_app_of_isBasis (B := fun i : ι ↦ i.val.1)
    f.fromNormalization.isBasis_range_affineOpens_le_preimage (fun i ↦ ?_) W
  obtain ⟨⟨V, U⟩, hVU⟩ := i
  let U' := f.fromNormalization ⁻¹ᵁ U
  have hU' : IsAffineOpen U' := U.property.preimage _
  have : IsAffine U' := hU'
  have := f.isIso_toNormalization_app_preimage U.property
  have : CompactSpace (f.toNormalization ⁻¹ᵁ U') :=
    isCompact_iff_compactSpace.mp (f.toNormalization.isCompact_preimage hU'.isCompact)
  have : QuasiSeparatedSpace (f.toNormalization ⁻¹ᵁ U') :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (f.toNormalization ⁻¹ᵁ U').isOpen).mp
      (f.toNormalization.isQuasiSeparated_preimage hU'.isQuasiSeparated)
  -- Over the affine open `U'`, the restriction is an isomorphism on global sections.
  have : IsIso (f.toNormalization ∣_ U').appTop := by
    rw [appTop, morphismRestrict_app']
    refine (f.toNormalization.appLE_congr _ U'.ι_image_top
      ((image_morphismRestrict_preimage _ _ _).trans (congrArg _ U'.ι_image_top))
      (fun {_ _} a ↦ IsIso a)).mpr ?_
    rw [← app_eq_appLE]
    infer_instance
  have h := (f.toNormalization ∣_ U').isIso_app_of_isIso_appTop_of_isAffine (U'.ι ⁻¹ᵁ V)
  have hV : U'.ι ''ᵁ U'.ι ⁻¹ᵁ V = V := by
    rw [image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hVU]
  rw [morphismRestrict_app'] at h
  rw [app_eq_appLE]
  exact (f.toNormalization.appLE_congr _ hV
    ((image_morphismRestrict_preimage _ _ _).trans (congrArg _ hV)) (fun {_ _} a ↦ IsIso a)).mp h

/-- The source map in the relative normalization of a proper morphism is a contraction. -/
instance isContraction_toNormalization [IsProper f] : IsContraction f.toNormalization where
  toIsProper := by
    have : IsProper (f.toNormalization ≫ f.fromNormalization) :=
      f.toNormalization_fromNormalization.symm ▸ ‹IsProper f›
    exact IsProper.of_comp _ f.fromNormalization
  isIso_app := f.isIso_app_toNormalization

/-- The relative normalization of a universally closed morphism from a normal integral scheme
is normal. -/
theorem isNormalScheme_normalization_of_isNormalScheme [UniversallyClosed f]
    [IsIntegral X] [IsNormalScheme X] : IsNormalScheme f.normalization := by
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.fromNormalization x))
      isOpen_univ
  let V := f.fromNormalization ⁻¹ᵁ U
  have hxV : x ∈ V := f.fromNormalization.mem_preimage.mpr hxU
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  obtain ⟨y, rfl⟩ := f.toNormalization.surjective x
  have : Nonempty (f.toNormalization ⁻¹ᵁ V) := ⟨⟨y, f.toNormalization.mem_preimage.mpr hxV⟩⟩
  have := X.isIntegrallyClosedIn_functionField (f.toNormalization ⁻¹ᵁ V)
    fun _ _ ↦ inferInstance
  have : IsIntegrallyClosed Γ(X, f.toNormalization ⁻¹ᵁ V) :=
    .of_isIntegrallyClosedIn _ X.functionField
  have := f.isIso_app_toNormalization V
  have : IsIntegrallyClosed Γ(f.normalization, V) :=
    .of_equiv (asIso (f.toNormalization.app V)).commRingCatIsoToRingEquiv.symm
  exact ⟨⟨V, hU.preimage _⟩, hxV, inferInstance⟩

/-- The second map in the relative normalization of a proper morphism over a locally
Noetherian scheme is finite. -/
instance isFinite_fromNormalization_of_isProper [IsProper f] [IsLocallyNoetherian Y] :
    IsFinite f.fromNormalization := by
  refine f.isFinite_fromNormalization_iff.mpr fun U hU ↦ ?_
  let := (f.app U).hom.toAlgebra
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
    RingHom.finite_algebraMap.mp (f.finite_app_of_isProper hU)
  exact Module.Finite.of_injective (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)).val.toLinearMap
    Subtype.val_injective

/-- Taking preimages along the two maps of the relative normalization gives the preimage
along the original morphism. -/
theorem preimage_toNormalization_preimage_fromNormalization (s : Set Y) :
    f.toNormalization ⁻¹' (f.fromNormalization ⁻¹' s) = f ⁻¹' s := by
  ext x
  simp [← Scheme.Hom.comp_apply]

section Proper

variable [IsProper f]

/-- For a proper morphism from an irreducible scheme, one quasi-finite point suffices for
the source map of the relative normalization to be a modification. -/
theorem isModification_toNormalization_of_quasiFiniteAt [IrreducibleSpace X] {x : X}
    (hx : f.QuasiFiniteAt x) : IsModification f.toNormalization := by
  have : IrreducibleSpace f.normalization :=
    f.toNormalization.surjective.irreducibleSpace f.toNormalization.continuous
  obtain ⟨U, hxU, hU⟩ := f.exists_mem_and_isIso_morphismRestrict_toNormalization x hx
  exact ⟨⟨U, U.isOpen.dense ⟨_, hxU⟩,
    (f.toNormalization ⁻¹ᵁ U).isOpen.dense ⟨x, hxU⟩, hU⟩⟩

/-- A connected fibre of a proper morphism lies over a unique point of the relative
normalization if the latter is locally quasi-finite over the original target. -/
theorem exists_preimage_fromNormalization_eq_singleton [LocallyQuasiFinite f.fromNormalization]
    {p : Y} (hp : _root_.IsConnected (f ⁻¹' {p})) :
    ∃ q : f.normalization, f.fromNormalization ⁻¹' {p} = {q} := by
  have himage : f.toNormalization '' (f ⁻¹' {p}) = f.fromNormalization ⁻¹' {p} := by
    rw [← f.preimage_toNormalization_preimage_fromNormalization,
      Set.image_preimage_eq _ f.toNormalization.surjective]
  have hC := hp.image f.toNormalization f.toNormalization.continuous.continuousOn
  rw [himage] at hC
  obtain ⟨q, hq⟩ := hC.nonempty
  have hs := hC.isPreconnected.isDiscrete_iff_subsingleton.mp
    (f.fromNormalization.isDiscrete_preimage_singleton p)
  exact ⟨q, hs.eq_singleton_of_mem hq⟩

/-- If a proper morphism is quasi-finite off a connected fibre with more than one point,
the source map of its relative normalization has a singleton centre, with the original
fibre over that point. -/
theorem exists_centre_toNormalization_eq_singleton [LocallyQuasiFinite f.fromNormalization]
    {p : Y} (hp : _root_.IsConnected (f ⁻¹' {p})) (hn : ¬ (f ⁻¹' {p}).Subsingleton)
    (hquasi : ∀ x, f x ≠ p → f.QuasiFiniteAt x) :
    ∃ q : f.normalization, f.fromNormalization q = p ∧
      f.toNormalization ⁻¹' {q} = f ⁻¹' {p} ∧ f.toNormalization.centre = {q} := by
  obtain ⟨q, hq⟩ := f.exists_preimage_fromNormalization_eq_singleton hp
  have hpq : f.fromNormalization q = p := by
    simpa using hq.ge (Set.mem_singleton q)
  have hfiber : f.toNormalization ⁻¹' {q} = f ⁻¹' {p} := by
    rw [← hq, f.preimage_toNormalization_preimage_fromNormalization]
  refine ⟨q, hpq, hfiber, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · rw [centre_def, Set.mem_compl_iff]
    intro hqIso
    apply hn
    rw [← hfiber]
    intro x hx y hy
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    exact f.toNormalization.injOn_preimage_isoLocus
      (Set.mem_preimage.mpr (by rwa [hx])) (Set.mem_preimage.mpr (by rwa [hy])) (hx.trans hy.symm)
  · intro y hy
    obtain ⟨x, rfl⟩ := f.toNormalization.surjective y
    by_contra hne
    have hx : f x ≠ p := by
      intro h
      have hxq : x ∈ f.toNormalization ⁻¹' {q} := by
        rw [hfiber, Set.mem_preimage, Set.mem_singleton_iff, h]
      exact hne (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hxq))
    obtain ⟨U, hxU, hU⟩ := f.exists_mem_and_isIso_morphismRestrict_toNormalization x
      (hquasi x hx)
    rw [centre_def, Set.mem_compl_iff] at hy
    exact hy ((f.toNormalization.le_isoLocus_iff.mpr hU) hxU)

end Proper

end AlgebraicGeometry.Scheme.Hom
