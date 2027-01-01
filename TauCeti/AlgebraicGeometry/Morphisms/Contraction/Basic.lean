/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.Topology.Sets.Opens
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Contractions of schemes

A contraction is a proper morphism `f : X ⟶ Y` whose canonical map
`𝒪_Y ⟶ f_*𝒪_X` is an isomorphism. We express this on sections over every open of `Y`.
In particular this is not a condition only on global functions or on the underlying fibres.

Contractions are surjective epimorphisms, compose, and remain contractions after flat base change.
Being a contraction is local on the target.
An affine contraction is an isomorphism, and so is a locally quasi-finite one, by Zariski's main
theorem (`isContraction_iff_isIso_of_locallyQuasiFinite`). No Noetherianity,
reducedness or connectedness assumptions on either scheme are needed for these results.
These elementary properties provide the cancellation and locality needed when descending maps
along contractions. Descent of a map constant on fibres can use
`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_universallyClosed` from
`TauCeti.AlgebraicGeometry.Descent.Contraction.Basic`, with `IsContraction.isIso_app`, and
descent of a map to a scheme affine over the base can use
`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isAffineHom` from the same file.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Annals of Mathematics 197
  (2023), §1, for the convention that a contraction is proper with `f_*𝒪_X = 𝒪_Y`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

/-- A **contraction** is a proper morphism whose canonical structure-sheaf map is an
isomorphism, expressed by its maps on sections over all opens of the target. -/
@[mk_iff]
class IsContraction (f : X ⟶ Y) : Prop extends IsProper f where
  /-- The canonical map on sections over each open of the target is an isomorphism. -/
  isIso_app (U : Y.Opens) : IsIso (f.app U)

attribute [instance] IsContraction.isIso_app

namespace IsContraction

/-- An isomorphism is a contraction. -/
instance (priority := 100) of_isIso (f : X ⟶ Y) [IsIso f] : IsContraction f where
  isIso_app _ := inferInstance

/-- The composite of two contractions is a contraction. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsContraction f] [IsContraction g] :
    IsContraction (f ≫ g) where
  isIso_app U := by
    rw [Scheme.Hom.comp_app]
    exact IsIso.comp_isIso' (isIso_app (f := g) U) (isIso_app (f := f) (g ⁻¹ᵁ U))

/-- A contraction is scheme-theoretically dominant, including when its target is nonreduced. -/
instance (priority := 100) isSchemeTheoreticallyDominant (f : X ⟶ Y) [IsContraction f] :
    IsSchemeTheoreticallyDominant f where
  ker_eq_bot := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
      ← RingHom.injective_iff_ker_eq_bot]
    exact (ConcreteCategory.bijective_of_isIso (f.app U)).1

/-- A contraction is an epimorphism of schemes, without a separatedness hypothesis on the
schemes to which maps are compared. -/
instance (priority := 100) epi (f : X ⟶ Y) [IsContraction f] : Epi f :=
  f.epi_of_surjective_of_app_injective fun U ↦
    (ConcreteCategory.bijective_of_isIso (f.app U)).1

/-- Restricting a contraction over an open of its target gives a contraction. -/
instance morphismRestrict (f : X ⟶ Y) [IsContraction f] (U : Y.Opens) :
    IsContraction (f ∣_ U) where
  isIso_app V := by
    rw [morphismRestrict_app]
    refine IsIso.comp_isIso' (isIso_app (f := f) (U.ι ''ᵁ V)) ?_
    apply Functor.map_isIso

/-- Being a contraction is local on the target. -/
instance isZariskiLocalAtTarget : IsZariskiLocalAtTarget @IsContraction.{u} := by
  have : MorphismProperty.IsStableUnderComposition @IsContraction.{u} :=
    ⟨fun f g _ _ ↦ comp f g⟩
  have : MorphismProperty.RespectsIso @IsContraction.{u} :=
    MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦ of_isIso f
  refine .mk' (fun f U _ ↦ morphismRestrict f U) fun {X Y} f ι U hU h ↦ ?_
  have : IsProper f := IsZariskiLocalAtTarget.of_iSup_eq_top U hU fun i ↦ (h i).toIsProper
  -- The opens contained in some `U i` form a basis of `Y`.
  refine ⟨f.isIso_app_of_isBasis (B := fun V : {V : Y.Opens // ∃ i, V ≤ U i} ↦ V.val)
    (by rw [Subtype.range_coe_subtype]; exact TopologicalSpace.Opens.IsBasis.of_iSup_eq_top U hU)
    fun ⟨V, i, hV⟩ ↦ ?_⟩
  have h' := (h i).isIso_app ((U i).ι ⁻¹ᵁ V)
  rw [morphismRestrict_app] at h'
  have : IsIso (f.app ((U i).ι ''ᵁ (U i).ι ⁻¹ᵁ V)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Functor.map_isIso _ _) h'
  rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr hV] at this

/-- A flat base change of a contraction is a contraction. -/
instance pullback_snd (f : X ⟶ Y) (g : Z ⟶ Y) [IsContraction f] [Flat g] :
    IsContraction (pullback.snd f g) where
  toIsProper := inferInstance
  isIso_app U := isIso_app_pullback_snd_of_flat f g (fun V ↦ isIso_app V.val) U

end IsContraction

/-- An affine morphism is a contraction exactly when it is an isomorphism. In particular,
a finite birational morphism need not be a contraction. -/
theorem isContraction_iff_isIso (f : X ⟶ Y) [IsAffineHom f] :
    IsContraction f ↔ IsIso f :=
  ⟨fun hf ↦ isIso_of_forall_isIso_app_preimage f (𝟙 Y) fun _ ↦ hf.isIso_app _,
    fun _ ↦ inferInstance⟩

/-- A locally quasi-finite morphism is a contraction exactly when it is an isomorphism. -/
theorem isContraction_iff_isIso_of_locallyQuasiFinite (f : X ⟶ Y) [LocallyQuasiFinite f] :
    IsContraction f ↔ IsIso f := by
  refine ⟨fun hf ↦ ?_, fun _ ↦ inferInstance⟩
  -- By Zariski's main theorem a proper locally quasi-finite morphism is finite, hence affine.
  have : IsFinite f := .of_isProper_of_locallyQuasiFinite f
  exact (isContraction_iff_isIso f).mp hf

/-- If `X` is proper and integral over a field and has a rational point, then the second
projection `X × Y ⟶ Y` is a contraction for every `Y` over that field. -/
theorem isContraction_snd_left_of_isIntegral {K : Type u} [Field K] {X Y : Over (Spec (.of K))}
    [IsProper X.hom] [IsIntegral X.left]
    (x₀ : 𝟙_ _ ⟶ X) : IsContraction (snd X Y).left := by
  have hx : x₀.left ≫ X.hom = 𝟙 (Spec (.of K)) := x₀.w
  have hΓ : IsIso X.hom.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (appTop_bijective_of_section hx)
  rw [Over.snd_left]
  exact ⟨fun U ↦ isIso_app_pullback_snd_of_flat X.hom Y.hom
    (fun V ↦ X.hom.isIso_app_of_isIso_appTop V) U⟩

end TauCeti.AlgebraicGeometry
