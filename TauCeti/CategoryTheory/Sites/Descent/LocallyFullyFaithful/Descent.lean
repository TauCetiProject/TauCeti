/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

/-!
# Descent of local fullness and local faithfulness

Let `α : F ⟶ H` and `β : G ⟶ H` be strong transformations of `Cat`-valued pseudofunctors on
`LocallyDiscrete Cᵒᵖ`, where the fibres of `H` are groupoids, and let `α` be locally essentially
surjective for a Grothendieck topology `J`. If the first projection `F ×_H G ⟶ F` of the 2-fibre
product is full, respectively faithful, on fibres, then `β` is locally full, respectively locally
faithful: over a covering sieve the images under `β` lift along `α`, and there the morphisms of `G`
are second components of morphisms of the 2-fibre product.

When `G` and `H` are prestacks, `β` is then fully faithful on fibres, by
`StrongTrans.faithful_of_isLocallyFaithful` and `StrongTrans.full_of_isLocallyFull`.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyFull_of_twoFiberProduct_fst`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyFaithful_of_twoFiberProduct_fst`: descent of
  fullness and of faithfulness.
-/

public section

open CategoryTheory Opposite Bicategory Limits TauCeti.Stack

namespace CategoryTheory.Pseudofunctor.StrongTrans

universe u v u' v'

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max u' v'}}
  (α : StrongTrans F H) (β : StrongTrans G H) (J : GrothendieckTopology C)

/-- The images under `β` of the pullbacks of `M` along the arrows of a covering sieve lie in the
essential image of the locally essentially surjective `α`. -/
private lemma exists_covering_essImage_app_obj_map [α.IsLocallyEssSurj J] {U : C}
    (M : G.obj (.mk (op U))) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (k : V ⟶ U), R k → (α.app (.mk (op V))).toFunctor.essImage
      ((β.app (.mk (op V))).toFunctor.obj ((G.map k.op.toLoc).toFunctor.obj M)) := by
  obtain ⟨R, hR, hlift⟩ := IsLocallyEssSurj.exists_covering_lift (η := α) (J := J)
    ((β.app _).toFunctor.obj M)
  refine ⟨R, hR, fun V k hk ↦ ?_⟩
  obtain ⟨y, ⟨e⟩⟩ := hlift k hk
  exact ⟨y, ⟨e ≪≫ (β.naturalityObjIso k.op.toLoc M).symm⟩⟩

variable [∀ U : C, IsGroupoid (H.obj (.mk (op U)))] [α.IsLocallyEssSurj J]

/-- **Descent of fullness.** If `α : F ⟶ H` is locally essentially surjective, the fibres of `H` are
groupoids and the projection `F ×_H G ⟶ F` is full on fibres, then `β : G ⟶ H` is locally full. -/
theorem isLocallyFull_of_twoFiberProduct_fst
    [hfull : ∀ U : C, ((twoFiberProduct.fst α β).app (.mk (op U))).toFunctor.Full] :
    β.IsLocallyFull J where
  exists_covering_lift {U M N} z := by
    obtain ⟨R, hR, hM⟩ := exists_covering_essImage_app_obj_map α β J M
    refine ⟨R, hR, fun V k hk ↦ ?_⟩
    have : (CategoricalPullback.π₁ (α.app (.mk (op V))).toFunctor
        (β.app (.mk (op V))).toFunctor).Full :=
      twoFiberProduct.fst_app_toFunctor α β (.mk (op V)) ▸ hfull V
    obtain ⟨w, hw⟩ := CategoricalPullback.map_surjective_of_full_π₁ (hM k hk)
      ((β.naturalityObjIso k.op.toLoc M).hom ≫ (H.map k.op.toLoc).toFunctor.map z ≫
        (β.naturalityObjIso k.op.toLoc N).inv)
    refine ⟨w, ?_⟩
    rw [mapPullHom_def, hw]
    simp

/-- **Descent of faithfulness.** If `α : F ⟶ H` is locally essentially surjective, the fibres of `H`
are groupoids and the projection `F ×_H G ⟶ F` is faithful on fibres, then `β : G ⟶ H` is locally
faithful. -/
theorem isLocallyFaithful_of_twoFiberProduct_fst
    [hfaithful : ∀ U : C, ((twoFiberProduct.fst α β).app (.mk (op U))).toFunctor.Faithful] :
    β.IsLocallyFaithful J where
  exists_covering_map_eq {U M N} z z' hz := by
    obtain ⟨R, hR, hM⟩ := exists_covering_essImage_app_obj_map α β J M
    refine ⟨R, hR, fun V k hk ↦ ?_⟩
    have : (CategoricalPullback.π₁ (α.app (.mk (op V))).toFunctor
        (β.app (.mk (op V))).toFunctor).Faithful :=
      twoFiberProduct.fst_app_toFunctor α β (.mk (op V)) ▸ hfaithful V
    refine CategoricalPullback.map_injective_of_faithful_π₁ (hM k hk) ?_
    rw [← cancel_mono (β.naturalityObjIso k.op.toLoc N).hom, β.naturalityObjIso_hom_naturality,
      β.naturalityObjIso_hom_naturality, hz]

end CategoryTheory.Pseudofunctor.StrongTrans
