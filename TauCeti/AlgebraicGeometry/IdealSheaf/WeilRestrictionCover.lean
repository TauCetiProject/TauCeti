/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestriction
import TauCeti.RingTheory.IsTensorProduct.Pushout
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Closed Weil restrictions on an open cover of the source

To test whether a family lies in a closed subscheme it suffices to test each
member of an open cover of the family. The resulting ideal on the base is the
sum of the ideals from the cover. In particular any projection from a product
over a field admits this construction, even when neither factor is affine.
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
    rw [le_ker_iff_comap_eq_bot]
    refine ext_of_comap_openCover (𝒰.pullback₁ (pullback.snd t g)) fun i ↦ ?_
    rw [comap_bot, ← comap_comp]
    exact (le_ker_iff_comap_eq_bot _ _).mp (hle i)

variable {X P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S}

/-- A base change of an affine morphism with projective global sections over an
affine base has projective sections over every affine open. -/
theorem projective_app_of_isPullback [IsAffine S] [IsAffineHom g]
    (H : IsPullback p q f g)
    (hg : letI := (g.app ⊤).hom.toAlgebra
          Module.Projective Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ ⊤))
    (V : X.affineOpens) :
    letI := (p.app V).hom.toAlgebra
    Module.Projective Γ(X, V) Γ(P, p ⁻¹ᵁ V) := by
  have hV : V.val ≤ f ⁻¹ᵁ ⊤ := by simp
  have hw : p ⁻¹ᵁ V.val = q ⁻¹ᵁ (g ⁻¹ᵁ ⊤) ⊓ p ⁻¹ᵁ V.val := by simp
  have hpush := (isIso_pushoutSection_iff H.flip hV le_rfl hw).mp
    (isIso_pushoutSection_of_isAffineOpen H.flip hV le_rfl hw (isAffineOpen_top S)
      V.property ((isAffineOpen_top S).preimage g))
  simp only [Scheme.Hom.appLE_eq_app] at hpush
  algebraize [(g.app ⊤).hom, (f.appLE ⊤ V hV).hom,
    (q.appLE (g ⁻¹ᵁ ⊤) (p ⁻¹ᵁ V) (hw ▸ inf_le_left)).hom, (p.app V).hom,
    (p.app V).hom.comp (f.appLE ⊤ V hV).hom]
  have : IsScalarTower Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) Γ(P, p ⁻¹ᵁ V) :=
    .of_algebraMap_eq' congr($(hpush.w).hom).symm
  have : Algebra.IsPushout Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) Γ(X, V) Γ(P, p ⁻¹ᵁ V) :=
    CommRingCat.isPushout_iff_isPushout.mp hpush
  exact Module.Projective.of_isPushout Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) Γ(X, V) Γ(P, p ⁻¹ᵁ V)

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
    apply projective_app_of_isPullback hp.flip
    let : Field Γ(Spec (.of k), ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
        (Field.toIsField k)).toField
    infer_instance
  rw [hJ.weilRestriction_eq]
  exact hJ

end AlgebraicGeometry.Scheme.IdealSheafData
