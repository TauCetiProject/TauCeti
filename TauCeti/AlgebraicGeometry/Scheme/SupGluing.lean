/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Gluing morphisms on the union of two opens

For opens `U` and `V` of a scheme `X`, a morphism on the open subscheme `U ⊔ V` is the same as a
pair of morphisms on `U` and `V` which agree on `U ⊓ V`.

## Main results

* `AlgebraicGeometry.Scheme.hom_ext_sup`: morphisms on `U ⊔ V` are determined by their
  restrictions to `U` and `V`.
* `AlgebraicGeometry.Scheme.exists_homOfLE_sup_comp_eq`: compatible morphisms on `U` and `V` glue.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- The open cover of the union of two opens of a scheme by the two opens. -/
private noncomputable def openCoverSup (U V : X.Opens) : (U ⊔ V).toScheme.OpenCover where
  I₀ := Bool
  X b := bif b then U.toScheme else V.toScheme
  f b := match b with
    | true => X.homOfLE le_sup_left
    | false => X.homOfLE le_sup_right
  mem₀ := by
    rw [presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun b ↦ by cases b <;> dsimp only [cond] <;> infer_instance⟩
    rcases x.property with hx | hx
    · exact ⟨true, ⟨x.val, hx⟩, Subtype.ext (X.homOfLE_apply le_sup_left _)⟩
    · exact ⟨false, ⟨x.val, hx⟩, Subtype.ext (X.homOfLE_apply le_sup_right _)⟩

/-- Morphisms on the union of two opens of a scheme are equal if they agree on both. -/
theorem hom_ext_sup {U V : X.Opens} {g h : (U ⊔ V).toScheme ⟶ Y}
    (hU : X.homOfLE le_sup_left ≫ g = X.homOfLE le_sup_left ≫ h)
    (hV : X.homOfLE le_sup_right ≫ g = X.homOfLE le_sup_right ≫ h) : g = h :=
  (openCoverSup U V).hom_ext _ _ fun | true => hU | false => hV

/-- Morphisms on two opens of a scheme which agree on the intersection glue to a morphism on the
union. -/
theorem exists_homOfLE_sup_comp_eq {U V : X.Opens} (g : U.toScheme ⟶ Y) (h : V.toScheme ⟶ Y)
    (hgh : X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ g = X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ h) :
    ∃ G : (U ⊔ V).toScheme ⟶ Y,
      X.homOfLE le_sup_left ≫ G = g ∧ X.homOfLE le_sup_right ≫ G = h := by
  let 𝒰 := openCoverSup U V
  have hpb := isPullback_opens_inf_le (le_sup_left : U ≤ U ⊔ V) (le_sup_right : V ≤ U ⊔ V)
  let k : ∀ b : Bool, 𝒰.X b ⟶ Y
    | true => g
    | false => h
  refine ⟨𝒰.glueMorphisms k fun a b ↦ ?_, 𝒰.ι_glueMorphisms k _ true, 𝒰.ι_glueMorphisms k _ false⟩
  match a, b with
  | true, true => exact congr($((cancel_mono (X.homOfLE le_sup_left)).mp pullback.condition) ≫ g)
  | false, false =>
    exact congr($((cancel_mono (X.homOfLE le_sup_right)).mp pullback.condition) ≫ h)
  | true, false =>
    refine (cancel_epi hpb.isoPullback.hom).mp ?_
    exact (hpb.isoPullback_hom_fst_assoc g).trans
      (hgh.trans (hpb.isoPullback_hom_snd_assoc h).symm)
  | false, true =>
    refine (cancel_epi hpb.flip.isoPullback.hom).mp ?_
    exact (hpb.flip.isoPullback_hom_fst_assoc h).trans
      (hgh.symm.trans (hpb.flip.isoPullback_hom_snd_assoc g).symm)

end AlgebraicGeometry.Scheme
