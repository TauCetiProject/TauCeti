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

* `TauCeti.AlgebraicGeometry.hom_ext_sup`: morphisms on `U ⊔ V` are determined by their
  restrictions to `U` and `V`.
* `TauCeti.AlgebraicGeometry.exists_homOfLE_sup_comp_eq`: compatible morphisms on `U` and `V` glue.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- Morphisms on the union of two opens of a scheme are equal if they agree on both. -/
theorem hom_ext_sup {U V : X.Opens} {g h : (U ⊔ V).toScheme ⟶ Y}
    (hU : X.homOfLE le_sup_left ≫ g = X.homOfLE le_sup_left ≫ h)
    (hV : X.homOfLE le_sup_right ≫ g = X.homOfLE le_sup_right ≫ h) : g = h := by
  have e : ⨆ b : Bool, cond b U V = U ⊔ V := iSup_bool_eq
  rw [← cancel_epi (X.isoOfEq e).hom, Scheme.isoOfEq_hom]
  refine (Scheme.Opens.iSupOpenCover fun b ↦ cond b U V).hom_ext _ _ fun b ↦ ?_
  cases b
  · exact (X.homOfLE_homOfLE_assoc (le_iSup _ false) e.le g).trans
      (hV.trans (X.homOfLE_homOfLE_assoc (le_iSup _ false) e.le h).symm)
  · exact (X.homOfLE_homOfLE_assoc (le_iSup _ true) e.le g).trans
      (hU.trans (X.homOfLE_homOfLE_assoc (le_iSup _ true) e.le h).symm)

/-- Morphisms on two opens of a scheme which agree on the intersection glue to a morphism on the
union. -/
theorem exists_homOfLE_sup_comp_eq {U V : X.Opens} (g : U.toScheme ⟶ Y) (h : V.toScheme ⟶ Y)
    (hgh : X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ g = X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ h) :
    ∃ G : (U ⊔ V).toScheme ⟶ Y,
      X.homOfLE le_sup_left ≫ G = g ∧ X.homOfLE le_sup_right ≫ G = h := by
  have e : ⨆ b : Bool, cond b U V = U ⊔ V := iSup_bool_eq
  let 𝒰 := Scheme.Opens.iSupOpenCover fun b ↦ cond b U V
  have hpb := isPullback_opens_inf_le (le_iSup (fun b ↦ cond b U V) true) (le_iSup _ false)
  let k : ∀ b : Bool, 𝒰.X b ⟶ Y
    | true => g
    | false => h
  refine ⟨X.homOfLE e.ge ≫ 𝒰.glueMorphisms k fun a b ↦ ?_,
    (X.homOfLE_homOfLE_assoc _ _ _).trans (𝒰.ι_glueMorphisms k _ true),
    (X.homOfLE_homOfLE_assoc _ _ _).trans (𝒰.ι_glueMorphisms k _ false)⟩
  match a, b with
  | true, true =>
    exact congr($((cancel_mono (X.homOfLE (le_iSup _ true))).mp pullback.condition) ≫ g)
  | false, false =>
    exact congr($((cancel_mono (X.homOfLE (le_iSup _ false))).mp pullback.condition) ≫ h)
  | true, false =>
    refine (cancel_epi hpb.isoPullback.hom).mp ?_
    exact (hpb.isoPullback_hom_fst_assoc g).trans
      (hgh.trans (hpb.isoPullback_hom_snd_assoc h).symm)
  | false, true =>
    refine (cancel_epi hpb.flip.isoPullback.hom).mp ?_
    exact (hpb.flip.isoPullback_hom_fst_assoc h).trans
      (hgh.symm.trans (hpb.flip.isoPullback_hom_snd_assoc g).symm)

end TauCeti.AlgebraicGeometry
