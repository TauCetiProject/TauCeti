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
* `TauCeti.AlgebraicGeometry.commSq_preimageSndIso`: it is natural in `X` and `V`.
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
  -- The values of `Over.fiberProduct B` are fibre products only by definition, so the statement is
  -- proved for arbitrary schemes.
  have key {Y Z W : Scheme.{u}} (e : Y ≅ Z) (g : Z ⟶ W) :
      IsSchemeTheoreticallyDominant g ↔ IsSchemeTheoreticallyDominant (e.hom ≫ g) :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ .of_comp e.hom g⟩
  rw [← preimageSndIso_hom_comp_fiberProduct_map_app T V]
  exact key (preimageSndIso T V) _

section Functoriality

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
  -- Both composites agree after the open immersion of the preimage of `V`. This is stated for
  -- arbitrary objects, and the instance of `Mono` is supplied by hand, because the values of
  -- `Over.fiberProduct B` are the fibre products `pullback T.hom X.hom` only by definition.
  have key {C : Type _} [Category C] {a b c d e f : C} {r : a ⟶ d} {π' : a ≅ b} {q : b ⟶ c}
      {π : d ≅ c} {i : c ⟶ e} {ι : d ⟶ e} {i' : b ⟶ f} {ι' : a ⟶ f} {G : f ⟶ e}
      (hι : Mono ι) (h₁ : q ≫ i = i' ≫ G) (h₂ : π.hom ≫ i = ι) (h₃ : π'.hom ≫ i' = ι')
      (h₄ : r ≫ ι = ι' ≫ G) : r ≫ π.hom = π'.hom ≫ q := by
    rw [← Iso.eq_comp_inv, ← cancel_mono ι, h₄, ← h₂, ← h₃]
    simp [h₁]
  exact ⟨key (inferInstanceAs (Mono (Scheme.Opens.ι (X := pullback T.hom X.hom) _))) hsq
    (preimageSndIso_hom_comp_fiberProduct_map_app T V)
    (preimageSndIso_hom_comp_fiberProduct_map_app T W) (Scheme.Hom.resLE_comp_ι _ _)⟩

end Functoriality

end TauCeti.AlgebraicGeometry
