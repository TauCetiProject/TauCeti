/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Normalization.Finite
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Scheme.GlobalFunctions
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Stein factorization via relative normalization

For a proper morphism `f : X ⟶ Y`, sections over the inverse image of an affine open
are integral over the base sections. Thus the map from `X` to the relative normalization
is a contraction. Over a locally Noetherian target, coherent direct image makes the map
from the relative normalization to `Y` finite. For normal integral `X`, the intermediate
scheme is normal.

## References

* [The Stacks Project, Stein factorization](https://stacks.math.columbia.edu/tag/03GX).
* The section comparison, normality and modification arguments are adapted from
  `QPainleve/AlgebraicGeometry/Normalization/Proper.lean` in
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]

/-- Over an affine open of the base, the relative normalization of a proper morphism has
the same sections as the preimage in the source. -/
private theorem isIso_toNormalization_app_preimage {U : Y.Opens} (hU : IsAffineOpen U) :
    IsIso (f.toNormalization.app (f.fromNormalization ⁻¹ᵁ U)) := by
  let := (f.app U).hom.toAlgebra
  have : IsIso (CommRingCat.ofHom
      (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)).val.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨Subtype.val_injective, fun s ↦ ⟨⟨s, f.isIntegral_app_of_universallyClosed hU s⟩, rfl⟩⟩
  have h := f.toNormalization_app_preimage ⟨U, hU⟩
  dsimp only at h
  rw [h]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ‹_› inferInstance)

/-- The map from the source of a proper morphism to its relative normalization is a
contraction. In particular it induces an isomorphism on sections over every open. -/
instance isContraction_toNormalization : IsContraction f.toNormalization where
  toIsProper := by
    have : IsProper (f.toNormalization ≫ f.fromNormalization) :=
      f.toNormalization_fromNormalization.symm ▸ ‹IsProper f›
    exact IsProper.of_comp f.toNormalization f.fromNormalization
  isIso_app W := by
    let g := f.toNormalization
    let η : 𝟙_ f.normalization.Modules ⟶ (Scheme.Modules.pushforward g).obj (𝟙_ X.Modules) :=
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
    have hcover : ⨆ U : Y.affineOpens, f.fromNormalization ⁻¹ᵁ U.val = ⊤ :=
      TopologicalSpace.IsOpenCover.comap (iSup_affineOpens_eq_top Y) _
    have hη : IsIso η := Scheme.Modules.Hom.isIso_of_bijective_app η
      (fun U : Y.affineOpens ↦ U.property.preimage f.fromNormalization) hcover (fun U ↦ by
        have := f.isIso_toNormalization_app_preimage U.property
        exact ConcreteCategory.bijective_of_isIso (g.app (f.fromNormalization ⁻¹ᵁ U.val)))
    have := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hη W
    -- On sections the unit of the structure sheaf is the ring map of the morphism.
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso
      (η.app W))

/-- The relative normalization along a proper morphism to a locally Noetherian scheme
is finite over the base. -/
theorem isFinite_fromNormalization_of_isProper [IsLocallyNoetherian Y] :
    IsFinite f.fromNormalization := by
  let M := 𝟙_ X.Modules
  have : M.IsFinitePresentation := (Scheme.Modules.isMonoidal_isFiniteLocallyFree X).prop_unit.2
  have hM := f.isFinitePresentation_higherDirectImage_of_isProper M 0
  have hpush : ((Scheme.Modules.pushforward f).obj M).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso
      (f.higherDirectImageZeroIso.app M) hM
  refine f.isFinite_fromNormalization_iff.mpr fun U hU ↦ ?_
  let := (f.app U).hom.toAlgebra
  have := IsLocallyNoetherian.component_noetherian (X := Y) ⟨U, hU⟩
  have hfinite := Scheme.Modules.finite_sections_of_isAffineOpen
    ((Scheme.Modules.pushforward f).obj M) U hU
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
    Module.Finite.equiv (Scheme.Modules.pushforwardUnitSectionsLinearEquiv f U)
  exact Module.Finite.of_injective (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)).val.toLinearMap
    Subtype.val_injective

/-- Relative normalization along a proper morphism with normal integral source
produces a normal scheme. -/
theorem isNormalScheme_normalization_of_isProper [IsIntegral X] [IsNormalScheme X] :
    IsNormalScheme f.normalization := by
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun z ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hz, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.fromNormalization z))
      isOpen_univ
  let V := f.fromNormalization ⁻¹ᵁ U
  refine ⟨⟨V, hU.preimage _⟩, hz, ?_⟩
  have : Nonempty V := ⟨⟨z, hz⟩⟩
  obtain ⟨x, rfl⟩ := f.toNormalization.surjective z
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x, by
    rw [← f.toNormalization_fromNormalization, comp_preimage]
    exact f.toNormalization.mem_preimage.mpr hz⟩⟩
  have h := X.isIntegrallyClosedIn_functionField (f ⁻¹ᵁ U) fun _ _ ↦ inferInstance
  have : IsIntegrallyClosed Γ(X, f.toNormalization ⁻¹ᵁ V) := by
    rw [← comp_preimage, f.toNormalization_fromNormalization]
    exact .of_isIntegrallyClosedIn _ X.functionField
  have : IsIntegrallyClosed Γ(f.normalization, V) :=
    .of_equiv (asIso (f.toNormalization.app V)).commRingCatIsoToRingEquiv.symm
  exact isNormalScheme_Spec _

/-- For a proper morphism with irreducible source, a quasi-finite point makes the source
map to the relative normalization a modification. -/
theorem isModification_toNormalization_of_quasiFiniteAt [IrreducibleSpace X]
    {x : X} (hx : f.QuasiFiniteAt x) : IsModification f.toNormalization := by
  have : IrreducibleSpace f.normalization :=
    f.toNormalization.surjective.irreducibleSpace f.toNormalization.continuous
  obtain ⟨U, hxU, hU⟩ := f.exists_mem_and_isIso_morphismRestrict_toNormalization x hx
  have hxV := f.toNormalization.mem_preimage.mpr hxU
  exact ⟨⟨U, U.isOpen.dense ⟨_, hxU⟩,
    (f.toNormalization ⁻¹ᵁ U).isOpen.dense ⟨x, hxV⟩, hU⟩⟩

/-- A nonempty connected fibre over `p` maps onto a single point of the relative
normalization when the map from the normalization to the base is finite. -/
theorem exists_preimage_singleton_toNormalization_of_isConnected
    [IsFinite f.fromNormalization] {p : Y} (hp : _root_.IsConnected (f ⁻¹' {p})) :
    ∃ q : f.normalization, f.fromNormalization q = p ∧
      f.toNormalization ⁻¹' {q} = f ⁻¹' {p} := by
  have hpre : f ⁻¹' {p} = f.toNormalization ⁻¹' (f.fromNormalization ⁻¹' {p}) := by
    exact congrArg (fun g : X ⟶ Y ↦ g ⁻¹' ({p} : Set Y))
      f.toNormalization_fromNormalization.symm
  have himage : f.toNormalization '' (f ⁻¹' {p}) = f.fromNormalization ⁻¹' {p} := by
    rw [hpre, Set.image_preimage_eq _ f.toNormalization.surjective]
  have hC := hp.image f.toNormalization f.toNormalization.continuous.continuousOn
  rw [himage] at hC
  obtain ⟨q, hq⟩ := hC.nonempty
  have hs := hC.isPreconnected.isDiscrete_iff_subsingleton.mp
    (f.fromNormalization.isDiscrete_preimage_singleton p)
  exact ⟨q, hq, by rw [hpre, hs.eq_singleton_of_mem hq]⟩

/-- If a proper morphism is quasi-finite away from a connected fibre with more than
one point, the source map in its finite normalization has centre the single point
under that fibre. -/
theorem exists_centre_eq_singleton_toNormalization [IsFinite f.fromNormalization]
    {p : Y} (hp : _root_.IsConnected (f ⁻¹' {p})) (hn : ¬ (f ⁻¹' {p}).Subsingleton)
    (hf : ∀ x, f x ≠ p → f.QuasiFiniteAt x) :
    ∃ q : f.normalization, f.fromNormalization q = p ∧
      f.toNormalization ⁻¹' {q} = f ⁻¹' {p} ∧ f.toNormalization.centre = {q} := by
  obtain ⟨q, hq, hfibre⟩ := f.exists_preimage_singleton_toNormalization_of_isConnected hp
  refine ⟨q, hq, hfibre, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · rw [centre_def, Set.mem_compl_iff]
    intro h
    apply hn
    rw [← hfibre]
    intro a ha b hb
    have ha' := Set.mem_singleton_iff.mp ha
    have hb' := Set.mem_singleton_iff.mp hb
    exact f.toNormalization.injOn_preimage_isoLocus
      (Set.mem_preimage.mpr (ha'.symm ▸ h)) (Set.mem_preimage.mpr (hb'.symm ▸ h))
      (ha'.trans hb'.symm)
  · intro y hy
    by_contra hne
    obtain ⟨x, rfl⟩ := f.toNormalization.surjective y
    have hx : f x ≠ p := by
      intro h
      have hm : x ∈ f ⁻¹' ({p} : Set Y) := Set.mem_singleton_iff.mpr h
      have hm' : x ∈ f.toNormalization ⁻¹' ({q} : Set f.normalization) := hfibre.symm ▸ hm
      exact hne (Set.mem_singleton_iff.mp hm')
    obtain ⟨U, hxU, hU⟩ := f.exists_mem_and_isIso_morphismRestrict_toNormalization x (hf x hx)
    rw [centre_def, Set.mem_compl_iff] at hy
    exact hy ((f.toNormalization.le_isoLocus_iff.mpr hU) hxU)

end AlgebraicGeometry.Scheme.Hom
