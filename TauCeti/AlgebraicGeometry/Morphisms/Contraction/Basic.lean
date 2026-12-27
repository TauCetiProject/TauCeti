/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Contractions of schemes

A contraction is a proper morphism `f : X ⟶ Y` whose canonical map
`𝒪_Y ⟶ f_*𝒪_X` is an isomorphism. We express this on sections over every open of `Y`.
In particular this is not a condition only on global functions or on the underlying fibres.

Contractions are surjective epimorphisms, compose, and remain contractions after flat base change.
An affine contraction is an isomorphism, and a morphism to a scheme affine over the base descends
along every contraction (`IsContraction.existsUnique_comp_eq_of_isAffineHom`). No Noetherianity,
reducedness or connectedness assumptions on either scheme are needed for these results.
These elementary properties provide the cancellation and locality needed when descending maps
along contractions. Descent of a map constant on fibres can use
`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_universallyClosed` from
`TauCeti.AlgebraicGeometry.Descent.Contraction.Basic`, with `IsContraction.isIso_app`.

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

/-- A flat base change of a contraction is a contraction. -/
instance pullback_snd (f : X ⟶ Y) (g : Z ⟶ Y) [IsContraction f] [Flat g] :
    IsContraction (pullback.snd f g) where
  toIsProper := inferInstance
  isIso_app U := isIso_app_pullback_snd_of_flat f g (fun V ↦ isIso_app V.val) U

/-- **Morphisms to a scheme affine over the base descend along a contraction.** Let `f : X ⟶ Y` be a
contraction, `p : Y ⟶ S` a morphism and `q : Z ⟶ S` an affine one. Every morphism `g : X ⟶ Z` over
`S` factors uniquely through `f`, because `X` and `Y` have the same functions over every open
of `Y`. -/
theorem existsUnique_comp_eq_of_isAffineHom {S : Scheme.{u}} (f : X ⟶ Y)
    [IsContraction f] (p : Y ⟶ S) (q : Z ⟶ S) [IsAffineHom q] (g : X ⟶ Z)
    (hg : f ≫ p = g ≫ q) : ∃! h : Y ⟶ Z, f ≫ h = g := by
  let φ := pullback.lift f g hg
  let π := φ.imageι ≫ pullback.fst p q
  have hφ : φ.toImage ≫ π = f := by simp [π, φ]
  have : QuasiCompact (φ ≫ pullback.fst p q) := by simp only [φ, pullback.lift_fst]; infer_instance
  have : QuasiCompact φ := .of_comp φ (pullback.fst p q)
  have : IsAffineHom (pullback.fst p q) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p q).flip inferInstance
  have : IsAffineHom π := inferInstanceAs (IsAffineHom (φ.imageι ≫ pullback.fst p q))
  have : IsIso π := isIso_of_forall_isIso_app_preimage π (𝟙 Y) fun U ↦ by
    have key : IsIso (π.app U ≫ φ.toImage.app (π ⁻¹ᵁ U)) := by
      have h : IsIso ((φ.toImage ≫ π).app U) := by rw [hφ]; infer_instance
      rwa [Scheme.Hom.comp_app] at h
    have : Mono (φ.toImage.app (π ⁻¹ᵁ U)) :=
      ConcreteCategory.mono_of_injective _ (φ.toImage.app_injective _)
    have : IsSplitEpi (φ.toImage.app (π ⁻¹ᵁ U)) :=
      .mk' ⟨inv (π.app U ≫ φ.toImage.app (π ⁻¹ᵁ U)) ≫ π.app U, by simp⟩
    have : IsIso (φ.toImage.app (π ⁻¹ᵁ U)) := isIso_of_mono_of_isSplitEpi _
    exact IsIso.of_isIso_comp_right (π.app U) (φ.toImage.app (π ⁻¹ᵁ U))
  refine ⟨inv π ≫ φ.imageι ≫ pullback.snd p q, ?_, fun h hh ↦ ?_⟩
  · rw [← hφ]
    simp [φ]
  · rw [← cancel_epi f, hh, ← hφ]
    simp [φ]

end IsContraction

/-- An affine morphism is a contraction exactly when it is an isomorphism. In particular,
a finite birational morphism need not be a contraction. -/
theorem isContraction_iff_isIso (f : X ⟶ Y) [IsAffineHom f] :
    IsContraction f ↔ IsIso f := by
  constructor
  · intro hf
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := .isomorphisms _) fun y ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
    exact ⟨U, hyU, (isIso_morphismRestrict_iff_isIso_app f hU).mpr (hf.isIso_app U)⟩
  · intro hf
    infer_instance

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
