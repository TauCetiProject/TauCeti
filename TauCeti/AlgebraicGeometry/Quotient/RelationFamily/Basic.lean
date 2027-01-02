/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.EquivalenceRelation
public import TauCeti.AlgebraicGeometry.IdealSheaf.Functor
import TauCeti.AlgebraicGeometry.BaseChangeSection
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.EquivalenceRelation

/-!
# Closed equivalence classes in families

For schemes `Z` and `P` over `S`, an ideal on `Z ×ₛ P` gives a natural family of ideals on
`T ×ₛ P` for each `S`-morphism `T ⟶ Z`. When `P = Z` and the ideal cuts out an equivalence
relation, two such families agree exactly when the two morphisms are related over `T`.

This is the family of equivalence classes used in Kleiman's Hilbert-scheme construction.
Here the family takes values in ideal sheaves and does not require a representing Hilbert scheme.

## References

* S. L. Kleiman, [The Picard scheme](https://arxiv.org/abs/math/0504020),
  Lemma 4.9 and its proof, pp. 30–31 of the preprint.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {S Z R : Scheme.{u}} {f : Z ⟶ S}

/-- Classify `x : T ⟶ Z` by pulling back the given ideal along `(x, 𝟙)` on `T ×ₛ P`. -/
def relationFamily {P : Scheme.{u}} {g : P ⟶ S} (I : (pullback f g).IdealSheafData) :
    yoneda.obj (Over.mk f) ⟶ baseChangeIdealSheafFunctor g :=
  yonedaEquiv.symm I

/-- The family at a test morphism is the pullback of the ideal along `(x, 𝟙)`. -/
-- Rewrite classifier applications before simp normalizes the underlying TypeCat morphism.
@[simp↓]
theorem relationFamily_app {P : Scheme.{u}} {g : P ⟶ S} {T : Over S}
    (I : (pullback f g).IdealSheafData)
    (x : T ⟶ Over.mk f) :
    (relationFamily I).app (op T) x = I.comap ((Over.pullback g).map x).left :=
  (yonedaEquiv_symm_app_apply (X := Over.mk f)
    (F := baseChangeIdealSheafFunctor g) I (op T) x).trans
    (baseChangeIdealSheafFunctor_map_apply g x.op I)

variable {i : R ⟶ pullback f f}
  (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))

include hrel in
private theorem family_comap_le {T : Over S} {x y : T ⟶ Over.mk f}
    (r : T.left ⟶ R) (hr₁ : r ≫ i ≫ pullback.fst f f = x.left)
    (hr₂ : r ≫ i ≫ pullback.snd f f = y.left) [IsClosedImmersion i] :
    i.ker.comap ((Over.pullback f).map x).left ≤
      i.ker.comap ((Over.pullback f).map y).left := by
  let J := i.ker.comap ((Over.pullback f).map y).left
  have hJ : i.ker ≤ (J.subschemeι ≫ ((Over.pullback f).map y).left).ker :=
    i.ker.le_map_comap _
  let s := IsClosedImmersion.lift i (J.subschemeι ≫ ((Over.pullback f).map y).left) hJ
  have hs : s ≫ i = J.subschemeι ≫ ((Over.pullback f).map y).left :=
    IsClosedImmersion.lift_fac _ _ _
  obtain ⟨a, ha₁, ha₂⟩ := CategoryTheory.Rel.ofPairHom_iff.mp <|
    (hrel.equivalence_ofPairHom _).trans
    (x := J.subschemeι ≫ pullback.fst T.hom f ≫ x.left)
    (y := J.subschemeι ≫ pullback.fst T.hom f ≫ y.left)
    (z := J.subschemeι ≫ pullback.snd T.hom f)
    (CategoryTheory.Rel.ofPairHom_iff.mpr ⟨J.subschemeι ≫ pullback.fst T.hom f ≫ r,
      by simp only [Category.assoc, hr₁], by simp only [Category.assoc, hr₂]⟩)
    (CategoryTheory.Rel.ofPairHom_iff.mpr ⟨s, by simp [reassoc_of% hs, Over.pullback_map_left],
      by simp [reassoc_of% hs, Over.pullback_map_left]⟩)
  have ha : a ≫ i = J.subschemeι ≫ ((Over.pullback f).map x).left := by
    apply pullback.hom_ext
    · simpa [Over.pullback_map_left] using ha₁
    · simpa [Over.pullback_map_left] using ha₂
  exact (Scheme.IdealSheafData.comap_le_ker_of_le_ker ha.symm le_rfl).trans
    J.ker_subschemeι.le

include hrel in
/-- The two pulled-back closed subschemes agree exactly when `(x, y)` factors through the
equivalence relation. The test scheme can be nonreduced. -/
theorem relationFamily_app_eq_iff {T : Over S} (x y : T ⟶ Over.mk f) [IsClosedImmersion i] :
    (relationFamily i.ker).app (op T) x = (relationFamily i.ker).app (op T) y ↔
      ∃ r : T.left ⟶ R, r ≫ i ≫ pullback.fst f f = x.left ∧
        r ≫ i ≫ pullback.snd f f = y.left := by
  -- Compare the two pulled-back ideals by evaluating them on the graph of the second point.
  simp only [relationFamily_app]
  constructor
  · intro h
    let g : T.left ⟶ pullback f f :=
      pullback.lift x.left y.left (by
        simpa only [Over.mk_hom] using (Over.w x).trans (Over.w y).symm)
    have hx : graphSection y ≫ ((Over.pullback f).map x).left = g :=
      graphSection_comp_baseChangeMap_eq_of_fst_snd y x g (by simp [g]) (by simp [g])
    have hy : graphSection y ≫ ((Over.pullback f).map y).left = (y.left ≫ hrel.refl) ≫ i :=
      graphSection_comp_baseChangeMap_eq_of_fst_snd y y _ (by simp) (by simp)
    have hcomap : i.ker.comap g = i.ker.comap ((y.left ≫ hrel.refl) ≫ i) := by
      rw [← hx, ← hy, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h]
    have hker : i.ker ≤ g.ker := by
      rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot, hcomap,
        Scheme.IdealSheafData.comap_comp, Scheme.Hom.comap_ker_self]
      simp
    refine ⟨IsClosedImmersion.lift i g hker, ?_, ?_⟩ <;>
      simp [← Category.assoc (IsClosedImmersion.lift i g hker) i, g]
  · rintro ⟨r, h₁, h₂⟩
    apply le_antisymm (family_comap_le hrel r h₁ h₂)
    obtain ⟨s, hs₁, hs₂⟩ := CategoryTheory.Rel.ofPairHom_iff.mp <|
      (hrel.equivalence_ofPairHom T.left).symm (CategoryTheory.Rel.ofPairHom_iff.mpr ⟨r, h₁, h₂⟩)
    exact family_comap_le hrel s hs₁ hs₂

namespace RelationFamily

/-- The relation scheme considered as a scheme over `S` via the first projection. -/
abbrev source (i : R ⟶ pullback f f) : Over S := Over.mk (i ≫ pullback.fst f f ≫ f)

/-- The first projection of the relation as a morphism over `S`. -/
def fst (i : R ⟶ pullback f f) : source i ⟶ Over.mk f :=
  Over.homMk (i ≫ pullback.fst f f) (by simp [source])

/-- The second projection of the relation as a morphism over `S`. -/
def snd (i : R ⟶ pullback f f) : source i ⟶ Over.mk f :=
  Over.homMk (i ≫ pullback.snd f f) (by simp [source, ← pullback.condition])

/-- The underlying scheme morphism of the first projection. -/
@[simp]
theorem fst_left (i : R ⟶ pullback f f) : (fst i).left = i ≫ pullback.fst f f :=
  Over.homMk_left _ _

/-- The underlying scheme morphism of the second projection. -/
@[simp]
theorem snd_left (i : R ⟶ pullback f f) : (snd i).left = i ≫ pullback.snd f f :=
  Over.homMk_left _ _

/-- The two projections of a closed equivalence relation form the kernel pair of the family
classifier in presheaves on schemes over the base. -/
theorem isKernelPair_relationFamily
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))
    [IsClosedImmersion i] :
    IsKernelPair (relationFamily i.ker) (yoneda.map (fst i)) (yoneda.map (snd i)) := by
  apply IsPullback.of_forall_isPullback_app
  intro T
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [yoneda_map_app]
    have hfst : x.left ≫ i ≫ pullback.fst f f = (x ≫ fst i).left := by
      simp only [Over.comp_left, fst_left]
    have hsnd : x.left ≫ i ≫ pullback.snd f f = (x ≫ snd i).left := by
      simp only [Over.comp_left, snd_left]
    exact (relationFamily_app_eq_iff hrel _ _).mpr ⟨x.left, hfst, hsnd⟩
  · rintro x y ⟨h₁, h₂⟩
    apply Over.OverMorphism.ext
    apply hrel.hom_ext
    · simpa only [Over.yoneda_map_app_left, fst_left] using congrArg Over.Hom.left h₁
    · simpa only [Over.yoneda_map_app_left, snd_left] using congrArg Over.Hom.left h₂
  · intro x y h
    obtain ⟨r, h₁, h₂⟩ := (relationFamily_app_eq_iff hrel x y).mp h
    have hr : r ≫ (source i).hom = T.unop.hom := by
      simp only [source, Over.mk_hom]
      rw [← Category.assoc i, ← Category.assoc r, h₁]
      exact Over.w x
    refine ⟨Over.homMk r hr, ?_, ?_⟩
    · apply Over.OverMorphism.ext
      simpa only [Over.yoneda_map_app_left, Over.homMk_left, fst_left] using h₁
    · apply Over.OverMorphism.ext
      simpa only [Over.yoneda_map_app_left, Over.homMk_left, snd_left] using h₂

end RelationFamily

end

end TauCeti.AlgebraicGeometry
