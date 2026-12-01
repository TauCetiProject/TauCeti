/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

import Mathlib.AlgebraicGeometry.Gluing
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

/-!
# Maps from the projective line to affine schemes

We use `projectiveLine.bijective_baseRingToGlobalSections` and base change of the
projective line to prove `Scheme.Hom.existsUnique_section_of_projectiveLine`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

/-- The pullback on global sections along `ℙ¹_R ⟶ Spec R` is an isomorphism, by the
computation of global sections of the projective line. -/
theorem projectiveLine.isIso_appTop_over (R : Type u) [CommRing R] :
    IsIso ((projectiveLine R ↘ Spec (.of R)).appTop) := by
  let p := (projectiveLine R ↘ Spec (.of R))
  have : IsIso ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (by
      convert projectiveLine.bijective_baseRingToGlobalSections R using 1
      funext r
      simp only [ConcreteCategory.comp_apply, baseRingToGlobalSections_apply, p])
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of R)).inv p.appTop

namespace Scheme

local notation "πℤ" => (projectiveLine (ULift ℤ) ↘ Spec (CommRingCat.of (ULift ℤ)))
/-- After base change along `j : Spec A ⟶ S`, the relative projective line's projection
induces an isomorphism on global sections. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_appTop_pullback_snd_projectiveLine
    {S : AlgebraicGeometry.Scheme.{u}} {A : Type u} [CommRing A] (j : Spec (.of A) ⟶ S) :
    IsIso (pullback.snd (pullback.snd πℤ (specULiftZIsTerminal.from S)) j).appTop := by
  let t := specULiftZIsTerminal.from S
  let p := pullback.snd πℤ t
  let πA := (projectiveLine A ↘ Spec (.of A))
  let : Algebra (ULift.{u} ℤ) A :=
    ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom).toAlgebra
  have hj : Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) A)) = j ≫ t :=
    specULiftZIsTerminal.hom_ext _ _
  have hA : IsPullback (projectiveLine.baseChangeProjection (ULift.{u} ℤ) A) πA πℤ (j ≫ t) :=
    hj ▸ projectiveLine.isPullback_baseChangeProjection (ULift.{u} ℤ) A
  have hcover := (IsPullback.of_hasPullback p j).paste_horiz (IsPullback.of_hasPullback πℤ t)
  let e := hA.isoIsPullback _ _ hcover
  have he : e.hom ≫ pullback.snd p j = πA := hA.isoIsPullback_hom_snd _ _ hcover
  have : IsIso ((pullback.snd p j).appTop ≫ e.hom.appTop) := by
    rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop, he]
    exact projectiveLine.isIso_appTop_over A
  have : IsIso e.hom.appTop := by
    simpa only [Functor.mapIso_hom, Iso.op_hom,
      AlgebraicGeometry.Scheme.Γ_map_op, AlgebraicGeometry.Scheme.Γ_obj_op] using
      (AlgebraicGeometry.Scheme.Γ.mapIso e.op).isIso_hom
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
    apply AlgebraicGeometry.Scheme.Cover.hom_ext (𝒰.openCover.pullback₁ p)
    intro i
    let A := 𝒰.X i
    let j : Spec (.of A) ⟶ S := 𝒰.f i
    let p' := pullback.snd p j
    let i' := pullback.fst p j
    have hc : i' ≫ p = p' ≫ j := pullback.condition
    let σ : Spec (.of A) ⟶ pullback p j :=
      pullback.lift (j ≫ s) (𝟙 _)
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
    have hπ : IsIso p'.appTop := j.isIso_appTop_pullback_snd_projectiveLine
    have : IsIso (p'.appTop ≫ σ.appTop) := by
      rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop, hσ]
      simp only [AlgebraicGeometry.Scheme.Hom.id_appTop]
      infer_instance
    have : IsIso σ.appTop := IsIso.of_isIso_comp_left p'.appTop σ.appTop
    have hab : a = b := by
      apply AlgebraicGeometry.ext_of_isAffine
      apply (cancel_mono σ.appTop).mp
      rw [← AlgebraicGeometry.Scheme.Hom.comp_appTop,
        ← AlgebraicGeometry.Scheme.Hom.comp_appTop, habσ]
    have hi : i' ≫ p ≫ g = i' ≫ f := by
      simpa only [a, b, pullback.lift_fst] using congrArg (· ≫ pullback.fst q j) hab
    -- i is the component map of the pulled-back cover.
    exact hi
  · intro g' hg'
    have h : p ≫ g' = f := hg'.2
    simpa only [← Category.assoc, hs, Category.id_comp, g] using congrArg (s ≫ ·) h

end Scheme

end TauCeti.AlgebraicGeometry
