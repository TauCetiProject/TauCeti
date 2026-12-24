/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.FundamentalGroup
public import TauCeti.CategoryTheory.Exact.QConstruction.Product

/-!
# K-groups of products of exact categories

For exact categories `E` and `E'`, the two projections of the product exact category `E.prod E'`
identify `K_n(E.prod E')` with `K_n(E) × K_n(E')`: the Q-construction of the product is the product
of the Q-constructions, and the classifying space of a product of categories is weakly equivalent to
the product of the classifying spaces.

The functors `X ↦ (X, 0)` and `Y ↦ (0, Y)` induce the inclusions of the two factors. So the map of
K-groups induced by a conflation-exact functor `T` of two variables is determined by the maps
induced by `T (-, 0)` and `T (0, -)`.

## Main definitions

* `TauCeti.ExactStructure.KGroup.prodEquiv`: the isomorphism
  `K_n(E.prod E') ≃* K_n(E) × K_n(E')` given by the two projections.

## Main results

* `TauCeti.ExactStructure.KGroup.prodEquiv_map_sectL` and
  `TauCeti.ExactStructure.KGroup.prodEquiv_map_sectR`: the two inclusions, and
  `TauCeti.ExactStructure.KGroup.prodEquiv_symm_apply`: the inverse isomorphism in terms of them.
* `TauCeti.ExactStructure.KGroup.map_eq_map_sectL_mul_map_sectR`: the map induced by an exact
  functor of two variables.
* `TauCeti.ExactStructure.KGroup.prodEquiv_map_prod`: the isomorphism is natural in both exact
  categories.
* `TauCeti.ExactStructure.KGroup.prodEquiv_loopClass`: on `K₀` it sends the loop class of a pair to
  the pair of loop classes.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2, pp. 99--104.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Elementary properties 6.4, pp. IV.55--IV.56.
-/

public section

open CategoryTheory Limits ZeroObject

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  (E : ExactStructure C) (E' : ExactStructure D) (n : ℕ)

/-- **The K-groups of a product of exact categories.** The two projections identify `K_n(E.prod E')`
with `K_n(E) × K_n(E')`. -/
noncomputable def KGroup.prodEquiv : (E.prod E').KGroup n ≃* E.KGroup n × E'.KGroup n :=
  have : ((QConstruction.map (isConflationExact_fst_prod E E')).prod'
      (QConstruction.map (isConflationExact_snd_prod E E'))).IsEquivalence := by
    rw [← QConstruction.prodFunctor_def]
    infer_instance
  .ofBijective ((KGroup.map (isConflationExact_fst_prod E E') n).prod
      (KGroup.map (isConflationExact_snd_prod E E') n)) <| by
    rw [KGroup.map_def, KGroup.map_def]
    exact Functor.classifyingSpaceHomotopyGroupHom_prod_bijective _ _ _ _

/-- The two components of `KGroup.prodEquiv` are the maps induced by the two projections. -/
theorem KGroup.prodEquiv_apply (x : (E.prod E').KGroup n) :
    KGroup.prodEquiv E E' n x = (KGroup.map (isConflationExact_fst_prod E E') n x,
      KGroup.map (isConflationExact_snd_prod E E') n x) :=
  (rfl)

/-- The first projection recovers the first component of `(KGroup.prodEquiv E E' n).symm`. -/
@[simp]
theorem KGroup.map_fst_prodEquiv_symm (y : E.KGroup n × E'.KGroup n) :
    KGroup.map (isConflationExact_fst_prod E E') n ((KGroup.prodEquiv E E' n).symm y) = y.1 :=
  congrArg Prod.fst ((KGroup.prodEquiv_apply E E' n _).symm.trans
    ((KGroup.prodEquiv E E' n).apply_symm_apply y))

/-- The second projection recovers the second component of `(KGroup.prodEquiv E E' n).symm`. -/
@[simp]
theorem KGroup.map_snd_prodEquiv_symm (y : E.KGroup n × E'.KGroup n) :
    KGroup.map (isConflationExact_snd_prod E E') n ((KGroup.prodEquiv E E' n).symm y) = y.2 :=
  congrArg Prod.snd ((KGroup.prodEquiv_apply E E' n _).symm.trans
    ((KGroup.prodEquiv E E' n).apply_symm_apply y))

/-- The functor `X ↦ (X, 0)` induces the inclusion `a ↦ (a, 1)` of the first factor. -/
@[simp]
theorem KGroup.prodEquiv_map_sectL (a : E.KGroup n) :
    KGroup.prodEquiv E E' n (KGroup.map (isConflationExact_sectL_prod E E') n a) = (a, 1) := by
  have hL := isConflationExact_sectL_prod E E'
  -- `X ↦ (X, 0)` followed by the first projection is the identity, by definition.
  have h₁ := (KGroup.map_comp hL (isConflationExact_fst_prod E E') n).symm.trans
    ((KGroup.map_eq_of_iso _ .id (Iso.refl (𝟭 C)) n).trans (KGroup.map_id E n))
  have h₂ := (KGroup.map_comp hL (isConflationExact_snd_prod E E') n).symm.trans
    (KGroup.map_eq_one_of_isZero _ (fun _ ↦ isZero_zero D) n)
  exact (KGroup.prodEquiv_apply E E' n _).trans
    (Prod.ext (DFunLike.congr_fun h₁ a) (DFunLike.congr_fun h₂ a))

/-- The functor `Y ↦ (0, Y)` induces the inclusion `b ↦ (1, b)` of the second factor. -/
@[simp]
theorem KGroup.prodEquiv_map_sectR (b : E'.KGroup n) :
    KGroup.prodEquiv E E' n (KGroup.map (isConflationExact_sectR_prod E E') n b) = (1, b) := by
  have hR := isConflationExact_sectR_prod E E'
  have h₁ := (KGroup.map_comp hR (isConflationExact_fst_prod E E') n).symm.trans
    (KGroup.map_eq_one_of_isZero _ (fun _ ↦ isZero_zero C) n)
  -- `Y ↦ (0, Y)` followed by the second projection is the identity, by definition.
  have h₂ := (KGroup.map_comp hR (isConflationExact_snd_prod E E') n).symm.trans
    ((KGroup.map_eq_of_iso _ .id (Iso.refl (𝟭 D)) n).trans (KGroup.map_id E' n))
  exact (KGroup.prodEquiv_apply E E' n _).trans
    (Prod.ext (DFunLike.congr_fun h₁ b) (DFunLike.congr_fun h₂ b))

/-- The inverse of `KGroup.prodEquiv` sends `(a, b)` to the product of the images of `a` and of `b`
under the functors `X ↦ (X, 0)` and `Y ↦ (0, Y)`. -/
theorem KGroup.prodEquiv_symm_apply (y : E.KGroup n × E'.KGroup n) :
    (KGroup.prodEquiv E E' n).symm y = KGroup.map (isConflationExact_sectL_prod E E') n y.1 *
      KGroup.map (isConflationExact_sectR_prod E E') n y.2 := by
  rw [MulEquiv.symm_apply_eq, map_mul, KGroup.prodEquiv_map_sectL, KGroup.prodEquiv_map_sectR,
    Prod.mk_mul_mk, mul_one, one_mul]

variable {E E'}

/-- **An exact functor of two variables on K-groups.** The map induced by a conflation-exact functor
`T` out of a product category is the product of the maps induced by its restrictions `T (-, 0)` and
`T (0, -)`, applied to the two components. -/
theorem KGroup.map_eq_map_sectL_mul_map_sectR {K : Type u} [Category.{v} K] [Preadditive K]
    [HasZeroObject K] [HasBinaryBiproducts K] {E'' : ExactStructure K} {T : C × D ⥤ K} [T.Additive]
    (hT : (E.prod E').IsConflationExact E'' T) (n : ℕ) (x : (E.prod E').KGroup n) :
    KGroup.map hT n x =
      KGroup.map ((isConflationExact_sectL_prod E E').comp hT) n
          (KGroup.map (isConflationExact_fst_prod E E') n x) *
        KGroup.map ((isConflationExact_sectR_prod E E').comp hT) n
          (KGroup.map (isConflationExact_snd_prod E E') n x) := by
  rw [KGroup.map_comp (isConflationExact_sectL_prod E E') hT,
    KGroup.map_comp (isConflationExact_sectR_prod E E') hT, MonoidHom.comp_apply,
    MonoidHom.comp_apply, ← map_mul]
  conv_lhs => rw [← (KGroup.prodEquiv E E' n).symm_apply_apply x, KGroup.prodEquiv_symm_apply,
    KGroup.prodEquiv_apply]

/-- **Naturality.** The identification of the K-groups of a product commutes with the maps induced
by a product of two conflation-exact functors. -/
@[simp]
theorem KGroup.prodEquiv_map_prod {C₁ : Type u} [Category.{v} C₁] [Preadditive C₁]
    [HasZeroObject C₁] [HasBinaryBiproducts C₁] {D₁ : Type u} [Category.{v} D₁] [Preadditive D₁]
    [HasZeroObject D₁] [HasBinaryBiproducts D₁] {E₁ : ExactStructure C₁} {E₁' : ExactStructure D₁}
    {F : C ⥤ C₁} {G : D ⥤ D₁} [F.Additive] [G.Additive] (hF : E.IsConflationExact E₁ F)
    (hG : E'.IsConflationExact E₁' G) (n : ℕ) (x : (E.prod E').KGroup n) :
    KGroup.prodEquiv E₁ E₁' n (KGroup.map (hF.prod hG) n x) =
      Prod.map (KGroup.map hF n) (KGroup.map hG n) (KGroup.prodEquiv E E' n x) := by
  rw [KGroup.prodEquiv_apply, KGroup.prodEquiv_apply, Prod.map_apply]
  -- The composites `F.prod G ⋙ fst` and `fst ⋙ F` are equal by definition, and so are the second
  -- components.
  simp only [← MonoidHom.comp_apply, ← KGroup.map_comp]

/-- The identification of `K₀` of a product sends the loop class of a pair to the pair of loop
classes. -/
@[simp]
theorem KGroup.prodEquiv_loopClass (X : C × D) :
    KGroup.prodEquiv E E' 0 ((E.prod E').loopClass X) = (E.loopClass X.1, E'.loopClass X.2) := by
  simp [KGroup.prodEquiv_apply]

end TauCeti.ExactStructure
