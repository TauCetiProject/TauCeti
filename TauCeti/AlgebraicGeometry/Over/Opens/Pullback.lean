/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.Over.Opens
public import TauCeti.CategoryTheory.Comma.Over.FiberProduct
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.CommSq
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Preimages of opens in fibre products

Let `X` and `T` be schemes over `B`. For an open subscheme `V` of `X`, the preimage of `V` in
`T ×_B X` is `T ×_B V`.

## Main declarations

* `TauCeti.AlgebraicGeometry.preimageSndIso`: the isomorphism between the preimage of `V` and
  `T ×_B V`;
* `TauCeti.AlgebraicGeometry.preimageSndIso_hom_comp_map`,
  `TauCeti.AlgebraicGeometry.preimageSndIso_hom_comp_fiberProduct_map_app`: it is compatible with
  the morphisms to `T ×_B X`;
* `TauCeti.AlgebraicGeometry.isSchemeTheoreticallyDominant_fiberProduct_map_overOpensι_app_iff`:
  `T ×_B V` is scheme-theoretically dense in `T ×_B X` if and only if the preimage of `V` is;
* `TauCeti.AlgebraicGeometry.commSq_preimageSndIso`: it is natural in `X` and `V`;
* `TauCeti.AlgebraicGeometry.commSq_preimageSndIso_obj_map`: it is natural in `T`, the preimages of
  `V` being compatible with base change by
  `TauCeti.AlgebraicGeometry.preimage_snd_eq_preimage_fiberProduct_obj_map`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {B : Scheme.{u}} {X : Over B} (T : Over B)

/-- For an open subscheme `V` of `X`, the preimage of `V` in `T ×_B X` is `T ×_B V`. -/
noncomputable def preimageSndIso (V : X.left.Opens) :
    (pullback.snd T.hom X.hom ⁻¹ᵁ V).toScheme ≅ pullback T.hom (V.ι ≫ X.hom) :=
  (isPullback_morphismRestrict (pullback.snd T.hom X.hom) V).flip.isoIsPullback _ _
    (isPullback_mapSnd_snd V.ι X.hom rfl T.hom)

/-- The identification of the preimage of `V` with `T ×_B V` is compatible with the morphisms to
`T ×_B X`. -/
@[reassoc (attr := simp)]
lemma preimageSndIso_hom_comp_map (V : X.left.Opens) :
    (preimageSndIso T V).hom ≫
        pullback.map T.hom (V.ι ≫ X.hom) T.hom X.hom (𝟙 _) V.ι (𝟙 _) (by simp) (by simp) =
      (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι := by
  rw [← pullback.mapSnd_def T.hom X.hom (V.ι ≫ X.hom) V.ι rfl]
  exact (isPullback_morphismRestrict (pullback.snd T.hom X.hom) V).flip.isoIsPullback_hom_fst _ _
    (isPullback_mapSnd_snd V.ι X.hom rfl T.hom)

/-- `preimageSndIso_hom_comp_map` in terms of `Over.fiberProduct`. This is not a `simp` lemma,
because `simp` rewrites the second morphism to `pullback.map` first (`Over.fiberProduct_map_app`).
-/
@[reassoc]
lemma preimageSndIso_hom_comp_fiberProduct_map_app (V : X.left.Opens) :
    (preimageSndIso T V).hom ≫ ((Over.fiberProduct B).map (Scheme.overOpensι X V)).app T =
      (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι := by
  rw [Over.fiberProduct_map_app]
  exact preimageSndIso_hom_comp_map T V

/-- For an open subscheme `V` of `X`, the inclusion of `T ×_B V` in `T ×_B X` is
scheme-theoretically dominant if and only if the inclusion of the preimage of `V` is. -/
lemma isSchemeTheoreticallyDominant_fiberProduct_map_overOpensι_app_iff {V : X.left.Opens} :
    IsSchemeTheoreticallyDominant (((Over.fiberProduct B).map (Scheme.overOpensι X V)).app T) ↔
      IsSchemeTheoreticallyDominant (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι := by
  rw [← preimageSndIso_hom_comp_fiberProduct_map_app T V]
  -- The values of `Over.fiberProduct B` are fibre products only by definition, so the lemma is
  -- applied as a term.
  exact (MorphismProperty.cancel_left_of_respectsIso @IsSchemeTheoreticallyDominant
    (preimageSndIso T V).hom _).symm

section Functoriality

section Right

variable {Y : Over B} (g : Y ⟶ X) {V : X.left.Opens} {W : Y.left.Opens} (h : W ≤ g.left ⁻¹ᵁ V)

include h in
/-- For a morphism `g : Y ⟶ X` over `B` and opens `W ⊆ g⁻¹ V`, the morphism `T ×_B Y ⟶ T ×_B X`
maps the preimage of `W` into that of `V`. -/
lemma preimage_snd_le_preimage_fiberProduct_map_app :
    pullback.snd T.hom Y.hom ⁻¹ᵁ W ≤
      (((Over.fiberProduct B).map g).app T) ⁻¹ᵁ (pullback.snd T.hom X.hom ⁻¹ᵁ V) := by
  have hg : ((Over.fiberProduct B).map g).app T ≫ pullback.snd T.hom X.hom =
      pullback.snd T.hom Y.hom ≫ g.left := by
    rw [← Over.fiberProductSnd_eq, ← Over.fiberProductSnd_eq]
    exact Over.fiberProduct_map_app_comp_fiberProductSnd g T
  exact (CommSq.mk hg).preimage_le_preimage_of_le h

/-- The identification of the preimage of `V` with `T ×_B V` is natural: for a morphism `g : Y ⟶ X`
over `B` and opens `W ⊆ g⁻¹ V`, the restriction of `T ×_B Y ⟶ T ×_B X` to the preimages of `W` and
`V` corresponds to `T ×_B W ⟶ T ×_B V`. -/
lemma commSq_preimageSndIso :
    CommSq (Scheme.Hom.resLE (((Over.fiberProduct B).map g).app T) _ _
        (preimage_snd_le_preimage_fiberProduct_map_app T g h))
      (preimageSndIso T W).hom (preimageSndIso T V).hom
      (((Over.fiberProduct B).map (Scheme.overOpensMap g h)).app T) := by
  have hsq := congr_app (congrArg (Over.fiberProduct B).map
    (Scheme.overOpensMap_comp_overOpensι g h)) T
  simp only [Functor.map_comp, NatTrans.comp_app] at hsq
  exact ⟨CommSq.w_of_vert_comp_w_of_mono
    (d := ((Over.fiberProduct B).map (Scheme.overOpensι X V)).app T) hsq
    (preimageSndIso_hom_comp_fiberProduct_map_app T V)
    (preimageSndIso_hom_comp_fiberProduct_map_app T W) (Scheme.Hom.resLE_comp_ι _ _)⟩

end Right

section Left

variable (X) {T} {T' : Over B} (g : T' ⟶ T) (V : X.left.Opens)

/-- For a morphism `g : T' ⟶ T` over `B`, the preimage of `V` in `T' ×_B X` is the preimage of its
preimage in `T ×_B X`. -/
lemma preimage_snd_eq_preimage_fiberProduct_obj_map :
    pullback.snd T'.hom X.hom ⁻¹ᵁ V =
      (((Over.fiberProduct B).obj X).map g) ⁻¹ᵁ (pullback.snd T.hom X.hom ⁻¹ᵁ V) := by
  have hg : ((Over.fiberProduct B).obj X).map g ≫ pullback.snd T.hom X.hom =
      pullback.snd T'.hom X.hom := by
    rw [← Over.fiberProductSnd_eq, ← Over.fiberProductSnd_eq]
    exact Over.fiberProduct_obj_map_comp_fiberProductSnd X g
  -- The source and target of `((Over.fiberProduct B).obj X).map g` are the fibre products
  -- `pullback T'.hom X.hom` and `pullback T.hom X.hom` by definition.
  exact (congrArg (fun q : pullback T'.hom X.hom ⟶ X.left ↦ q ⁻¹ᵁ V) hg).symm.trans
    (Scheme.Hom.comp_preimage _ _ V)

/-- The identification of the preimage of `V` with `T ×_B V` is natural in `T`: for a morphism
`g : T' ⟶ T` over `B`, the restriction of `T' ×_B X ⟶ T ×_B X` to the preimages of `V` corresponds
to `T' ×_B V ⟶ T ×_B V`. -/
lemma commSq_preimageSndIso_obj_map :
    CommSq (Scheme.Hom.resLE (((Over.fiberProduct B).obj X).map g) _ _
        (preimage_snd_eq_preimage_fiberProduct_obj_map X g V).le)
      (preimageSndIso T' V).hom (preimageSndIso T V).hom
      (((Over.fiberProduct B).obj (Scheme.overOpens X V)).map g) :=
  ⟨CommSq.w_of_vert_comp_w_of_mono (d := ((Over.fiberProduct B).map (Scheme.overOpensι X V)).app T)
    (((Over.fiberProduct B).map (Scheme.overOpensι X V)).naturality g)
    (preimageSndIso_hom_comp_fiberProduct_map_app T V)
    (preimageSndIso_hom_comp_fiberProduct_map_app T' V) (Scheme.Hom.resLE_comp_ι _ _)⟩

end Left

end Functoriality

end TauCeti.AlgebraicGeometry
