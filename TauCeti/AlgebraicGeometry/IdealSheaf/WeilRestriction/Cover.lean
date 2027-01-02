/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestriction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# Closed Weil restrictions on open covers

To test whether a family lies in a closed subscheme it suffices to test each
member of an open cover of the family. The resulting ideal on the base is the
sum of the ideals from the cover. In particular any projection from a product
over a field admits this construction, even when neither factor is affine. For a cover of the
target, representing ideals on each open agree on overlaps and glue to the representing ideal.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {Y S : Scheme.{u}} {g : Y ⟶ S} {I : Y.IdealSheafData}

/-- Restrictions that represent the containment condition on an open cover of the
source combine by scheme-theoretic intersection on the base. -/
theorem isWeilRestriction_iSup_of_openCover (𝒰 : Y.OpenCover)
    (J : 𝒰.I₀ → S.IdealSheafData)
    (h : ∀ i, (J i).IsWeilRestriction (𝒰.f i ≫ g) (I.comap (𝒰.f i))) :
    (⨆ i, J i).IsWeilRestriction g I where
  le_ker_iff {T} t := by
    rw [iSup_le_iff]
    have hi (i : 𝒰.I₀) : J i ≤ t.ker ↔
        I ≤ ((𝒰.pullback₁ (pullback.snd t g)).f i ≫ pullback.snd t g).ker := by
      have hp := (IsPullback.of_hasPullback (pullback.snd t g) (𝒰.f i)).paste_horiz
        (IsPullback.of_hasPullback t g)
      rw [(h i).le_ker_iff_of_isPullback hp, ← le_map_iff_comap_le, map_ker,
        ← pullback.condition]
      rfl
    simp only [hi]
    refine ⟨fun hle ↦ ?_, fun hle i ↦ hle.trans (Scheme.Hom.le_ker_comp _ _)⟩
    exact (Scheme.Hom.le_ker_iff_of_openCover _ _ (𝒰.pullback₁ (pullback.snd t g))).2 hle

variable {X : Scheme.{u}} (f : X ⟶ S) in
/-- If closed Weil restriction represents the containment condition after restriction to
each open of a cover of the target, it represents the condition over the target itself. -/
theorem isWeilRestriction_of_target_openCover (I : X.IdealSheafData) (𝒰 : S.OpenCover)
    (J : ∀ i, (𝒰.X i).IdealSheafData)
    (hJ : ∀ i, (J i).IsWeilRestriction (pullback.fst (𝒰.f i) f)
      (I.comap (pullback.snd (𝒰.f i) f))) :
    (I.weilRestriction f).IsWeilRestriction f I := by
  obtain ⟨K, hK, _⟩ := existsUnique_comap_eq_of_isOpenImmersion 𝒰.f 𝒰.iSup_opensRange J
    fun i j _ a b hab ↦ by
      apply eq_of_forall_le_ker_iff
      intro T t
      rw [← le_map_iff_comap_le, map_ker, ← le_map_iff_comap_le, map_ker,
        (hJ i).le_ker_iff_comp, (hJ j).le_ker_iff_comp,
        Category.assoc, Category.assoc, hab]
  have h : K.IsWeilRestriction f I := by
    constructor
    intro T t
    let 𝒱 := 𝒰.pullback₁ t
    rw [t.le_ker_iff_of_openCover K 𝒱,
      (pullback.snd t f).le_ker_iff_of_openCover I (𝒱.pullback₂ (pullback.fst t f))]
    refine forall_congr' fun i ↦ ?_
    let g := 𝒰.f i
    let p := pullback.fst t g
    let q := pullback.snd t g
    have w : p ≫ t = q ≫ g := pullback.condition
    -- Expand the pulled-back cover maps to expose the composites for the kernel rewrites.
    change K ≤ (p ≫ t).ker ↔ I ≤ (pullback.snd p (pullback.fst t f) ≫ pullback.snd t f).ker
    rw [w, ← map_ker, le_map_iff_comap_le, hK i, (hJ i).le_ker_iff_comp q, ← w,
      ← pullbackRightPullbackFstIso_inv_snd_snd, Scheme.Hom.ker_comp_of_isIso]
  rw [h.weilRestriction_eq]
  exact h

variable {X P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y}

/-- For any product of schemes over a field, closed Weil restriction along
the projection represents the containment condition on every test scheme. -/
theorem isWeilRestriction_of_isPullback_spec_field {k : Type u} [Field k]
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    (H : IsPullback p q a b) (D : P.IdealSheafData) :
    (D.weilRestriction p).IsWeilRestriction p D := by
  let 𝒰 := Y.affineCover
  let 𝒱 := 𝒰.pullback₁ q
  let J := fun i ↦ (D.comap (𝒱.f i)).weilRestriction (𝒱.f i ≫ p)
  have hJ : (⨆ i, J i).IsWeilRestriction p D := by
    refine isWeilRestriction_iSup_of_openCover 𝒱 J fun i ↦ ?_
    have hp := (IsPullback.of_hasPullback q (𝒰.f i)).flip.paste_vert H.flip
    have : IsAffine (𝒰.X i) := isAffine_Spec _
    have : IsAffineHom (𝒰.f i ≫ b) := isAffineHom_of_isAffine _
    have : IsAffineHom (𝒱.f i ≫ p) := MorphismProperty.of_isPullback hp ‹_›
    apply isWeilRestriction_weilRestriction
    apply hp.flip.projective_app
    let : Field Γ(Spec (.of k), ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
        (Field.toIsField k)).toField
    infer_instance
  rw [hJ.weilRestriction_eq]
  exact hJ

end AlgebraicGeometry.Scheme.IdealSheafData
