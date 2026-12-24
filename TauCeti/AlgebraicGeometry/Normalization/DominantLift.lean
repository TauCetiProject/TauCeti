/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.Modification
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Lifting dominant morphisms to the normalization

A dominant map from a normal integral scheme lifts to the normalization of its target.
For a finite normalization this lift is unique, since the normalization is an isomorphism
over a dense open.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

/-- A dominant morphism from a normal integral scheme lifts to the target's normalization
in its function field. -/
theorem exists_lift_toNormalization (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ l : X ⟶ (Y.fromSpecStalk (genericPoint Y)).normalization,
      l ≫ (Y.fromSpecStalk (genericPoint Y)).fromNormalization = f := by
  let ξ := X.fromSpecStalk (genericPoint X)
  let η := Y.fromSpecStalk (genericPoint Y)
  let ν := η.fromNormalization
  let t := (ξ ≫ 𝟙 X).normalizationDesc ξ (𝟙 X) rfl
  have : IsIso t := isIso_normalizationDesc_fromSpecStalk_genericPoint hX (𝟙 X)
  let m := Spec.map f.functionFieldMap ≫ η.toNormalization
  have hm : ξ ≫ f = m ≫ ν := by simp [m, ν, η, ξ]
  let g := pullback.lift ξ m hm
  let p := pullback.fst f ν
  let d := (ξ ≫ 𝟙 X).normalizationDesc g p (by simp [g, p])
  refine ⟨inv t ≫ d ≫ pullback.snd f ν, ?_⟩
  change (inv t ≫ d ≫ pullback.snd f ν) ≫ ν = f
  rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc d]
  have hd : d ≫ p = t := by
    rw [show d ≫ p = (ξ ≫ 𝟙 X).fromNormalization from Scheme.Hom.normalizationDesc_comp ..]
    simpa only [Category.comp_id] using ((ξ ≫ 𝟙 X).normalizationDesc_comp ξ (𝟙 X) rfl).symm
  rw [show d ≫ pullback.fst f ν = t from hd, IsIso.inv_hom_id_assoc]

private theorem lift_ext_of_isModification {Z : Scheme.{u}} (π : Z ⟶ Y) [IsModification π]
    {l m : X ⟶ Z} (hl : l ≫ π = f) (hm : m ≫ π = f) : l = m := by
  obtain ⟨U, hU, _, hi⟩ := IsModification.exists_isIso_morphismRestrict (f := π)
  let V := f ⁻¹ᵁ U
  have : IsDominant V.ι := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range, Scheme.Opens.range_ι]
    exact (f.dense_preimage_of_isDominant (U := U) hU.nonempty).closure_eq
  apply ext_of_isDominant_of_isSeparated π (hl.trans hm.symm) V.ι
  let H := isPullback_morphismRestrict π U
  let v := f ∣_ U
  have el : v ≫ U.ι = (V.ι ≫ l) ≫ π := by rw [Category.assoc, hl, morphismRestrict_ι]
  have em : v ≫ U.ι = (V.ι ≫ m) ≫ π := by rw [Category.assoc, hm, morphismRestrict_ι]
  let a := H.lift v (V.ι ≫ l) el
  let b := H.lift v (V.ι ≫ m) em
  have e : a = b := (cancel_mono (π ∣_ U)).mp ((H.lift_fst ..).trans (H.lift_fst ..).symm)
  exact (H.lift_snd ..).symm.trans ((congrArg (· ≫ (π ⁻¹ᵁ U).ι) e).trans (H.lift_snd ..))

/-- The lift of a dominant morphism from a normal integral scheme to a finite normalization
is unique. -/
theorem existsUnique_lift_toNormalization
    [IsFinite (Y.fromSpecStalk (genericPoint Y)).fromNormalization]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃! l : X ⟶ (Y.fromSpecStalk (genericPoint Y)).normalization,
      l ≫ (Y.fromSpecStalk (genericPoint Y)).fromNormalization = f := by
  obtain ⟨l, hl⟩ := exists_lift_toNormalization f hX
  exact ⟨l, hl, fun m hm ↦ lift_ext_of_isModification f _ hm hl⟩

end TauCeti.AlgebraicGeometry
