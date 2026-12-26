/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Proper

/-!
# Spreading out models together with a property of the structure morphism

A scheme of finite presentation over a localization `K` of a ring `R` at a submonoid `M` has a
model of finite presentation over some `R[1/f]` with `f ∈ M`
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_localizationAway_of_finitePresentation`).
This file adds a property `P` of the structure morphism: if `P` is inherited from the limit
`Spec K = lim Spec R[1/f]` by a finite stage, then the model can be chosen with `P`. The result is
applied to smooth morphisms, to proper morphisms, and to morphisms that are both.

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

/-- Let `K` be the localization of `R` at `M`, and let `P` be a property of morphisms that passes
from the limit `Spec K = lim Spec R[1/f]` to a finite stage. Then a scheme of finite presentation
over `K` whose structure morphism has `P` is the base change of a scheme of finite presentation
over some `R[1/f]`, with `f ∈ M`, whose structure morphism has `P`. -/
theorem exists_isPullback_over_localizationAway_of_property
    [LocallyOfFinitePresentation p] [QuasiCompact p] [QuasiSeparated p]
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hP : ∀ {s : (Finset M)ᵒᵖ} {Y : Scheme.{u}} (q : Y ⟶ M.localizationAwaySpecDiagram.obj s)
      [LocallyOfFinitePresentation q] [QuasiCompact q] [QuasiSeparated q],
      P (pullback.snd q ((M.localizationAwaySpecCone K).π.app s)) →
        ∃ (t : (Finset M)ᵒᵖ) (a : t ⟶ s),
          P (pullback.snd q (M.localizationAwaySpecDiagram.map a)))
    (hp : P p) :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧ P q ∧
      IsPullback a p q k := by
  have desc :=
    (M.localizationAwaySpecConeIsLimit K).exists_isPullback_of_finitePresentation
      (Opposite.op ∅) (X := X)
  dsimp only [M.localizationAwaySpecCone_pt K] at desc
  obtain ⟨s, _, Y, q, _, _, _, a, h⟩ := desc p
  -- The property holds for the base change of the model to a later stage `t`.
  obtain ⟨t, b, ht⟩ := hP q (by
    rw [← h.isoPullback_inv_snd]
    exact (P.cancel_left_of_respectsIso _ _).mpr hp)
  have hw : (M.localizationAwaySpecCone K).π.app t ≫ M.localizationAwaySpecDiagram.map b =
      (M.localizationAwaySpecCone K).π.app s := (M.localizationAwaySpecCone K).w b
  have hb := IsPullback.of_hasPullback q (M.localizationAwaySpecDiagram.map b)
  -- The given scheme is also the base change of the model over the stage `t`.
  have h' : IsPullback
      (hb.lift a (p ≫ (M.localizationAwaySpecCone K).π.app t) (by
        rw [h.w, Category.assoc, hw])) p
      (pullback.snd q (M.localizationAwaySpecDiagram.map b))
      ((M.localizationAwaySpecCone K).π.app t) :=
    .of_right (by rw [hb.lift_fst, hw]; exact h) (hb.lift_snd _ _ _) hb
  obtain ⟨f, k, hk, Y', q', a', h₁⟩ := M.exists_localizationAway_of_stage K
    (fun A k ↦ ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec (.of A)) (a : X ⟶ Y),
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧ P q ∧
        IsPullback a p q k) t
    ⟨_, _, _, inferInstance, inferInstance, inferInstance, ht, h'⟩
  exact ⟨f, Y', q', k, a', hk, h₁⟩

/-- A smooth, quasi-compact and quasi-separated scheme over a localization `K` of `R` at `M` has a
smooth model over some `R[1/f]` with `f ∈ M`. -/
theorem exists_isPullback_over_localizationAway_of_smooth
    [Smooth p] [QuasiCompact p] [QuasiSeparated p] :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      Smooth q ∧ QuasiCompact q ∧ QuasiSeparated q ∧ IsPullback a p q k := by
  have : MorphismProperty.RespectsIso @Smooth :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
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
    p.exists_isPullback_over_localizationAway_of_property M P (fun {s Y} q _ _ _ hq ↦ by
      have := hq.1
      have := hq.2
      obtain ⟨t₁, a₁, h₁⟩ :=
        (M.localizationAwaySpecConeIsLimit K).exists_smooth_pullback_snd q
      obtain ⟨t₂, a₂, h₂⟩ :=
        (M.localizationAwaySpecConeIsLimit K).exists_isProper_pullback_snd q
      -- Both properties are stable under base change, so they hold at a common later stage.
      obtain ⟨t, b₁, b₂, hb⟩ := IsCofiltered.cospan a₁ a₂
      have hstage (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
          {t' : (Finset M)ᵒᵖ} (a' : t' ⟶ s) (b' : t ⟶ t')
          (hQ : Q (pullback.snd q (M.localizationAwaySpecDiagram.map a'))) :
          Q (pullback.snd q (M.localizationAwaySpecDiagram.map (b' ≫ a'))) := by
        have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := Q)
        rw [Functor.map_comp, ← pullbackLeftPullbackSndIso_inv_snd_snd,
          Q.cancel_left_of_respectsIso]
        exact Q.pullback_snd _ _ hQ
      exact ⟨t, b₁ ≫ a₁, hstage @Smooth a₁ b₁ h₁, hb ▸ hstage @IsProper a₂ b₂ h₂⟩) ⟨‹_›, ‹_›⟩
  exact ⟨f, Y, q, k, a, hk, hq.1, hq.2, h⟩

end AlgebraicGeometry.Scheme.Hom
