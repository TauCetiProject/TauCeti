/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Pullback
public import TauCeti.CategoryTheory.Sites.PushforwardSheafCompose
public import TauCeti.CategoryTheory.Sites.SheafComposeAdjunction
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Sheaf pullback and change of coefficients

Let `Φ : C ⥤ D` be a continuous functor from a site `(C, J)` to a site `(D, K)`, whose sheaf
pushforwards `Φ_*` have left adjoints `Φ^*`, and let `R : A ⥤ B` be a functor between coefficient
categories which sends sheaves to sheaves on both sites. Since `Φ_*` commutes with `R`, there is a
natural map

  `Φ^* (R F) ⟶ R (Φ^* F)`.

If `R` is a left adjoint, with right adjoint `S`, this map is an isomorphism: its source and target
are left adjoint to `S ∘ Φ_*` and `Φ_* ∘ S`, and these agree. No sheafification with values in `B`
is needed. For a left adjoint `R` which need not send sheaves to sheaves, the corresponding
statement about the sheafified composite is
`CategoryTheory.Functor.composeAndSheafifyCompSheafPullbackIso`.

## Main declarations

* `CategoryTheory.Functor.sheafComposeCompSheafPullbackHom`: the natural map
  `Φ^* (R F) ⟶ R (Φ^* F)`.
* `CategoryTheory.Functor.isIso_sheafComposeCompSheafPullbackHom`: it is an isomorphism if `R` is a
  left adjoint.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (Φ : C ⥤ D) {A B : Type*} [Category* A]
  [Category* B] (R : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [Φ.IsContinuous J K] [J.HasSheafCompose R] [K.HasSheafCompose R]

/-- For an adjunction `R ⊣ S` between coefficient categories, the comparison of the pushforward
`Φ_*` with `S` is the mate of the comparison of `Φ_*` with `R`. -/
lemma mateEquiv_sheafComposeCompSheafPushforwardContinuousIso_inv {R : A ⥤ B} {S : B ⥤ A}
    [J.HasSheafCompose R] [K.HasSheafCompose R] [J.HasSheafCompose S] [K.HasSheafCompose S]
    (adj : R ⊣ S) :
    mateEquiv (Sheaf.sheafComposeAdjunction K adj) (Sheaf.sheafComposeAdjunction J adj)
        (Φ.sheafComposeCompSheafPushforwardContinuousIso R J K).inv =
      (Φ.sheafComposeCompSheafPushforwardContinuousIso S J K).hom := by
  ext F U
  simp only [mateEquiv_apply, comp_obj, sheafCompose_obj_obj, id_obj, rightUnitor_inv_app,
    associator_hom_app, associator_inv_app, comp_map, leftUnitor_hom_app, whiskerLeft_app,
    whiskerRight_app, Category.comp_id, Category.id_comp, ObjectProperty.FullSubcategory.comp_hom,
    Sheaf.sheafComposeAdjunction_unit_app_hom, sheafCompose_map_hom, NatTrans.comp_app,
    Adjunction.whiskerRight_unit_app_app, op_obj, sheafPushforwardContinuous_map_hom_app,
    sheafComposeCompSheafPushforwardContinuousIso_inv_app_hom_app,
    Sheaf.sheafComposeAdjunction_counit_app_hom, Adjunction.whiskerRight_counit_app_app,
    sheafComposeCompSheafPushforwardContinuousIso_hom_app_hom_app]
  -- The identity which is left is on `R (S (F (Φ U)))`, in two forms which agree by definition.
  exact (congrArg (adj.unit.app _ ≫ ·) ((congrArg (· ≫ _) (S.map_id _)).trans
    (Category.id_comp _))).trans (adj.right_triangle_components _)

variable [(Φ.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [(Φ.sheafPushforwardContinuous B J K).IsRightAdjoint]

/-- The natural map `Φ^* (R F) ⟶ R (Φ^* F)` for a functor `R` between coefficient categories. It is
the mate of the isomorphism `R (Φ_* F) ≅ Φ_* (R F)`. -/
noncomputable def sheafComposeCompSheafPullbackHom :
    sheafCompose J R ⋙ Φ.sheafPullback B J K ⟶ Φ.sheafPullback A J K ⋙ sheafCompose K R :=
  (mateEquiv (Φ.sheafAdjunctionContinuous A J K) (Φ.sheafAdjunctionContinuous B J K)).symm
    (Φ.sheafComposeCompSheafPushforwardContinuousIso R J K).inv

/-- The transpose of `Φ^* (R F) ⟶ R (Φ^* F)` is the map `R F ⟶ R (Φ_* Φ^* F) ≅ Φ_* (R (Φ^* F))`
given by the unit. -/
@[reassoc]
theorem unit_sheafComposeCompSheafPullbackHom_app (F : Sheaf J A) :
    (Φ.sheafAdjunctionContinuous B J K).unit.app ((sheafCompose J R).obj F) ≫
        (Φ.sheafPushforwardContinuous B J K).map
          ((Φ.sheafComposeCompSheafPullbackHom R J K).app F) =
      (sheafCompose J R).map ((Φ.sheafAdjunctionContinuous A J K).unit.app F) ≫
        (Φ.sheafComposeCompSheafPushforwardContinuousIso R J K).inv.app
          ((Φ.sheafPullback A J K).obj F) :=
  (unit_mateEquiv_symm (Φ.sheafAdjunctionContinuous A J K)
    (Φ.sheafAdjunctionContinuous B J K) _ F).symm

/-- **Sheaf pullback commutes with a left adjoint change of coefficients.** If `R` is a left adjoint
which sends sheaves to sheaves, then `Φ^* (R F) ⟶ R (Φ^* F)` is an isomorphism. -/
instance isIso_sheafComposeCompSheafPullbackHom [R.IsLeftAdjoint] :
    IsIso (Φ.sheafComposeCompSheafPullbackHom R J K) := by
  let adj := Adjunction.ofIsLeftAdjoint R
  -- The conjugate of the map is the isomorphism between `S ∘ Φ_*` and `Φ_* ∘ S`.
  have : IsIso (conjugateEquiv
      ((Φ.sheafAdjunctionContinuous A J K).comp (Sheaf.sheafComposeAdjunction K adj))
      ((Sheaf.sheafComposeAdjunction J adj).comp (Φ.sheafAdjunctionContinuous B J K))
      (Φ.sheafComposeCompSheafPullbackHom R J K)) := by
    rw [← iterated_mateEquiv_conjugateEquiv, sheafComposeCompSheafPullbackHom,
      Equiv.apply_symm_apply, mateEquiv_sheafComposeCompSheafPushforwardContinuousIso_inv]
    infer_instance
  exact conjugateEquiv_of_iso
    ((Φ.sheafAdjunctionContinuous A J K).comp (Sheaf.sheafComposeAdjunction K adj))
    ((Sheaf.sheafComposeAdjunction J adj).comp (Φ.sheafAdjunctionContinuous B J K)) _

end CategoryTheory.Functor
