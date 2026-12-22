/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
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

/-- A pullback of `ℙ¹_ℤ ⟶ Spec ℤ` to an affine scheme induces an isomorphism on
global sections. -/
private theorem isIso_appTop_of_isPullback_projectiveLine
    {X S : AlgebraicGeometry.Scheme.{u}} [IsAffine S]
    {l : X ⟶ projectiveLine (ULift ℤ)} {p : X ⟶ S}
    {t : S ⟶ Spec (CommRingCat.of (ULift ℤ))}
    (h : IsPullback l p πℤ t) : IsIso p.appTop := by
  let e := S.isoSpec
  let A : Type u := Γ(S, ⊤)
  have hSpec :
      IsPullback l (p ≫ e.hom) πℤ (e.inv ≫ t) :=
    h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  let πA := (projectiveLine A ↘ Spec (.of A))
  have hπ : IsIso πA.appTop := by
    dsimp only [πA]
    infer_instance
  let : Algebra (ULift.{u} ℤ) A :=
    ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom).toAlgebra
  have ht : Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) A)) = e.inv ≫ t :=
    specULiftZIsTerminal.hom_ext _ _
  have hA : IsPullback (projectiveLine.baseChangeProjection (ULift.{u} ℤ) A) πA πℤ (e.inv ≫ t) :=
    ht ▸ projectiveLine.isPullback_baseChangeProjection (ULift.{u} ℤ) A
  let i := hA.isoIsPullback _ _ hSpec
  have hi : i.hom ≫ p ≫ e.hom = πA := hA.isoIsPullback_hom_snd _ _ hSpec
  have : IsIso ((p ≫ e.hom).appTop ≫ i.hom.appTop) := by
    rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop, hi]
    exact hπ
  have : IsIso i.hom.appTop := AlgebraicGeometry.Scheme.Γ.map_isIso i.hom.op
  have hcomp : IsIso (p ≫ e.hom).appTop := IsIso.of_isIso_comp_right _ i.hom.appTop
  rw [AlgebraicGeometry.Scheme.Hom.comp_appTop] at hcomp
  have : IsIso e.hom.appTop := AlgebraicGeometry.Scheme.Γ.map_isIso e.hom.op
  exact IsIso.of_isIso_comp_left e.hom.appTop p.appTop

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
  · let U (i : S.affineOpens) : S.Opens := i
    let 𝒰 := (pullback πℤ t).openCoverOfIsOpenCover (fun i ↦ p ⁻¹ᵁ U i)
      (p.iSup_preimage_eq_top (iSup_affineOpens_eq_top S))
    refine AlgebraicGeometry.Scheme.Cover.hom_ext 𝒰 _ _ fun i ↦ ?_
    have hU : IsAffineOpen (U i) := i.property
    have : IsAffine (U i).toScheme := hU
    have : IsIso (p ∣_ U i).appTop :=
      isIso_appTop_of_isPullback_projectiveLine
        ((isPullback_morphismRestrict p (U i)).flip.paste_horiz (IsPullback.of_hasPullback πℤ t))
    have hle : p ⁻¹ᵁ U i ≤ f ⁻¹ᵁ q ⁻¹ᵁ U i := by
      rw [← AlgebraicGeometry.Scheme.Hom.comp_preimage, hf]
    exact (p.comp_eq_comp_section_of_preimage_le hs f (hU.preimage q) hle).symm
  · intro g' hg'
    have h : p ≫ g' = f := hg'.2
    simpa only [← Category.assoc, hs, Category.id_comp, g] using congrArg (s ≫ ·) h

end Scheme

end TauCeti.AlgebraicGeometry
