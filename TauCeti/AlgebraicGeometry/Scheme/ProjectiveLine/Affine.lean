/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

/-!
# Maps from the projective line to relatively affine schemes

For an affine morphism `q : Y ⟶ S`, every `S`-map from `ℙ¹_S` to `Y`
factors through `ℙ¹_S ⟶ S` via a unique section of `q`
(`Scheme.Hom.existsUnique_section_of_projectiveLine`). The affine-base input is the
global-sections isomorphism `projectiveLine.isIso_appTop_over`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace Scheme

local notation "πℤ" => (projectiveLine (ULift ℤ) ↘ Spec (CommRingCat.of (ULift ℤ)))

/-- Any pullback of `ℙ¹_ℤ ⟶ Spec ℤ` to `Spec A` induces an isomorphism on global sections. -/
private theorem isIso_appTop_of_isPullback_projectiveLine
    {X : AlgebraicGeometry.Scheme.{u}} {A : Type u} [CommRing A]
    {l : X ⟶ projectiveLine (ULift ℤ)} {p : X ⟶ Spec (.of A)}
    {t : Spec (.of A) ⟶ Spec (CommRingCat.of (ULift ℤ))}
    (h : IsPullback l p πℤ t) : IsIso p.appTop := by
  let πA := (projectiveLine A ↘ Spec (.of A))
  let : Algebra (ULift.{u} ℤ) A :=
    ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom).toAlgebra
  have ht : Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) A)) = t :=
    specULiftZIsTerminal.hom_ext _ _
  have hA : IsPullback (projectiveLine.baseChangeProjection (ULift.{u} ℤ) A) πA πℤ t :=
    ht ▸ projectiveLine.isPullback_baseChangeProjection (ULift.{u} ℤ) A
  let e := hA.isoIsPullback _ _ h
  have he : e.hom ≫ p = πA := hA.isoIsPullback_hom_snd _ _ h
  have : IsIso (p.appTop ≫ e.hom.appTop) := by
    rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop, he]
    exact projectiveLine.isIso_appTop_over A
  have : IsIso e.hom.appTop := AlgebraicGeometry.Scheme.Γ.map_isIso e.hom.op
  exact IsIso.of_isIso_comp_right _ e.hom.appTop

/-- Every map over `S` from the relative projective line (the base change of `ℙ¹_ℤ`)
to an affine `S`-scheme factors through a unique section of the target over `S`.
The affine-local input is the degree-zero case of Stacks, Lemma 30.8.1 (01XT). -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.existsUnique_section_of_projectiveLine
    {S Y : AlgebraicGeometry.Scheme.{u}}
    (q : Y ⟶ S) [IsAffineHom q]
    (f : pullback πℤ (specULiftZIsTerminal.from S) ⟶ Y)
    (hf : f ≫ q = pullback.snd πℤ (specULiftZIsTerminal.from S)) :
    ∃! g : S ⟶ Y, g ≫ q = 𝟙 S ∧ pullback.snd πℤ (specULiftZIsTerminal.from S) ≫ g = f := by
  let t := specULiftZIsTerminal.from S
  let p := pullback.snd πℤ t
  let s : S ⟶ pullback πℤ t :=
    pullback.lift (t ≫ projectiveLine.infinitySection _) (𝟙 S)
      (by simp only [Category.assoc, projectiveLine.infinitySection_over,
        Category.comp_id, Category.id_comp])
  have hs : s ≫ p = 𝟙 S := pullback.lift_snd _ _ _
  let g : S ⟶ Y := s ≫ f
  have hg : g ≫ q = 𝟙 S := by simpa only [g, Category.assoc, hf] using hs
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · have hpg : (p ≫ g) ≫ q = p := by simp only [Category.assoc, hg, Category.comp_id]
    let 𝒰 := S.affineOpenCover
    refine AlgebraicGeometry.Scheme.Cover.hom_ext (𝒰.openCover.pullback₁ p) _ _ fun i ↦ ?_
    let A := 𝒰.X i
    let j : Spec (.of A) ⟶ S := 𝒰.f i
    let p' := pullback.snd p j
    let i' := pullback.fst p j
    have hc : i' ≫ p = p' ≫ j := pullback.condition
    let σ : Spec (.of A) ⟶ pullback p j := pullback.lift (j ≫ s) (𝟙 _)
      (by simp only [Category.assoc, hs, Category.comp_id, Category.id_comp])
    have hσ : σ ≫ p' = 𝟙 _ := pullback.lift_snd _ _ _
    have hlift (k : pullback πℤ t ⟶ Y) (hk : k ≫ q = p) :
        (i' ≫ k) ≫ q = p' ≫ j := by rw [Category.assoc, hk, hc]
    let a := pullback.lift (i' ≫ p ≫ g) p' (hlift (p ≫ g) hpg)
    let b := pullback.lift (i' ≫ f) p' (hlift f hf)
    have habσ : σ ≫ a = σ ≫ b := by
      apply pullback.hom_ext
      · simp only [Category.assoc, a, b, pullback.lift_fst, i', σ,
          pullback.lift_fst_assoc, reassoc_of% hs, g]
      · simp only [Category.assoc, a, b, pullback.lift_snd]
    have hcover := (IsPullback.of_hasPullback p j).paste_horiz (IsPullback.of_hasPullback πℤ t)
    have hπ : IsIso p'.appTop := isIso_appTop_of_isPullback_projectiveLine hcover
    have : IsIso σ.appTop := isIso_of_hom_comp_eq_id p'.appTop (by
      rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop, hσ, AlgebraicGeometry.Scheme.Hom.id_appTop])
    have hab : a = b := σ.eq_of_comp_eq_of_mono_appTop habσ
    have hi : i' ≫ p ≫ g = i' ≫ f := by
      simpa only [a, b, pullback.lift_fst] using congrArg (· ≫ pullback.fst q j) hab
    exact hi
  · intro g' hg'
    have h : p ≫ g' = f := hg'.2
    simpa only [← Category.assoc, hs, Category.id_comp, g] using congrArg (s ≫ ·) h

end Scheme

end TauCeti.AlgebraicGeometry
