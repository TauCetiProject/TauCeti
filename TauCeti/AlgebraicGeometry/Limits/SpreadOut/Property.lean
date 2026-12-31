/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.Limits.SpreadingOut
import TauCeti.CategoryTheory.MorphismProperty.Limits.Cofiltered

/-!
# Spreading out smooth and proper models over a principal localization

A scheme of finite presentation over a localization `K` of a ring `R` at a submonoid `M` has a
model over some `R[1/f]` with `f ∈ M` preserving any property that descends to a finite stage
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_localizationAway_of_property`). This file
applies that theorem to smooth morphisms, to proper morphisms, and to morphisms that are both.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)),
  Lemma 32.8.9 ([Tag 0C0C](https://stacks.math.columbia.edu/tag/0C0C)) and
  Lemma 32.13.1 ([Tag 081F](https://stacks.math.columbia.edu/tag/081F)).
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  {R : Type u} [CommRing R] [Algebra R K] (M : Submonoid R) [IsLocalization M K]

/-- A smooth, quasi-compact and quasi-separated scheme over a localization `K` of `R` at `M` has a
smooth model over some `R[1/f]` with `f ∈ M`. -/
theorem exists_isPullback_over_localizationAway_of_smooth
    [Smooth p] [QuasiCompact p] [QuasiSeparated p] :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      Smooth q ∧ QuasiCompact q ∧ QuasiSeparated q ∧ IsPullback a p q k := by
  have : MorphismProperty.RespectsLeft @Smooth (MorphismProperty.isomorphisms Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso.toRespectsLeft
  obtain ⟨f, Y, q, k, a, hk, -, hqc, hqs, hq, h⟩ :=
    p.exists_isPullback_over_localizationAway_of_property M @Smooth
      (fun q _ _ _ _ ↦ (M.localizationAwaySpecConeIsLimit K).exists_smooth_pullback_snd q) ‹_›
  exact ⟨f, Y, q, k, a, hk, hq, hqc, hqs, h⟩

/-- A proper scheme of finite presentation over a localization `K` of `R` at `M` has a proper model
of finite presentation over some `R[1/f]` with `f ∈ M`. -/
theorem exists_isPullback_over_localizationAway_of_isProper
    [IsProper p] [LocallyOfFinitePresentation p] :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      IsProper q ∧ LocallyOfFinitePresentation q ∧ IsPullback a p q k := by
  have : MorphismProperty.RespectsLeft @IsProper (MorphismProperty.isomorphisms Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso.toRespectsLeft
  obtain ⟨f, Y, q, k, a, hk, hfp, -, -, hq, h⟩ :=
    p.exists_isPullback_over_localizationAway_of_property M @IsProper
      (fun q _ _ _ _ ↦ (M.localizationAwaySpecConeIsLimit K).exists_isProper_pullback_snd q) ‹_›
  exact ⟨f, Y, q, k, a, hk, hq, hfp, h⟩

/-- A smooth proper scheme over a localization `K` of `R` at `M` has a smooth proper model over
some `R[1/f]` with `f ∈ M`. -/
theorem exists_isPullback_over_localizationAway_of_smooth_of_isProper [Smooth p] [IsProper p] :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      Smooth q ∧ IsProper q ∧ IsPullback a p q k := by
  let P : MorphismProperty Scheme.{u} := @Smooth ⊓ @IsProper
  have : P.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨f, Y, q, k, a, hk, -, -, -, hq, h⟩ :=
    p.exists_isPullback_over_localizationAway_of_property M P (fun q _ _ _ hq ↦ by
      have := hq.1
      have := hq.2
      have hc := M.localizationAwaySpecConeIsLimit K
      exact MorphismProperty.exists_inf_pullback_snd_of_cofiltered q
        (fun _ ↦ ⟨fun h ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback h⟩)
        (fun _ ↦ ⟨fun h ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback h⟩)
        (hc.exists_smooth_pullback_snd q) (hc.exists_isProper_pullback_snd q)) ⟨‹_›, ‹_›⟩
  exact ⟨f, Y, q, k, a, hk, hq.1, hq.2, h⟩

end AlgebraicGeometry.Scheme.Hom
