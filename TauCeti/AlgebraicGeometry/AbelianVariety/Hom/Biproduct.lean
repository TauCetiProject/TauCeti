/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product

/-!
# Products of abelian varieties are biproducts with coefficients

With coefficients in a commutative ring `R`, the homomorphisms of abelian varieties form the
`R`-linear category `AbelianVariety.WithCoefficients R K`. In it, a finite product of abelian
varieties is a biproduct. The projections and the inclusions of the factors, which are the
identity on one factor and zero on the others, satisfy the biproduct relations; in particular the
composites of the projections with the inclusions add up to the identity of the product, because
they multiply to it for the pointwise group law
(`TauCeti.AlgebraicGeometry.AbelianVariety.finset_prod_π_comp_piι`). Hence the coefficient
category has finite biproducts (`AbelianVariety.WithCoefficients.hasFiniteBiproducts`) and
binary biproducts (`AbelianVariety.WithCoefficients.hasBinaryBiproducts`).
Mathlib's matrix calculus for biproducts (`CategoryTheory.Limits.biproduct.matrixEquiv`,
`CategoryTheory.Biprod.ofComponents`) describes the homomorphisms between the chosen biproducts,
such as `⟨A⟩ ⊞ ⟨B⟩`, whose cone points are not literally the products of abelian varieties. It
applies to `⟨A.prod B⟩` after transport along the isomorphism
`CategoryTheory.Limits.biprod.uniqueUpToIso` given by
`AbelianVariety.WithCoefficients.isBilimitProdBinaryBicone`: an endomorphism of `A × B` with
coefficients in `R` is then the block matrix of its four components, coefficient homomorphisms
`A ⟶ A`, `B ⟶ A`, `A ⟶ B` and `B ⟶ B`.

The consequences for endomorphism algebras of products whose factors admit no nonzero
homomorphisms between them are in `TauCeti.AlgebraicGeometry.AbelianVariety.End.Product`.

## References

* J. S. Milne, [*Abelian Varieties*, course notes, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52),
  for the endomorphism algebra of a product of abelian varieties.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u v

variable {K : Type u} [Field K] (R : Type v) [CommRing R]

noncomputable section

namespace WithCoefficients

/-! ### Finite products -/

section Pi

variable {J : Type*} [Finite J] [DecidableEq J] (f : J → AbelianVariety K)

/-- The bicone on a finite family of abelian varieties, in the coefficient category, whose cone
point is their product, with the images of the projections and of the inclusions of the
factors. -/
abbrev piBicone : Bicone fun j ↦ (⟨f j⟩ : WithCoefficients R K) where
  pt := ⟨∏ᶜ f⟩
  π j := (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (Pi.π f j))
  ι j := (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (piι f j))
  ι_π j j' := by
    rw [homLinearEquiv_symm_comp, CoefficientHom.comp_ofHom]
    split_ifs with h
    · subst h
      rw [piι_π_self, CoefficientHom.ofHom_id, homLinearEquiv_symm_id, eqToHom_refl]
    · rw [piι_π_of_ne f h, CoefficientHom.ofHom_one, map_zero]

/-- The cone point of `AbelianVariety.WithCoefficients.piBicone` is the product. -/
@[simp] lemma piBicone_pt : (piBicone R f).pt = ⟨∏ᶜ f⟩ := (rfl)

/-- The projections of `AbelianVariety.WithCoefficients.piBicone` are the images of the
projections of the product. -/
@[simp] lemma piBicone_π (j : J) :
    (piBicone R f).π j = (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (Pi.π f j)) := (rfl)

/-- The inclusions of `AbelianVariety.WithCoefficients.piBicone` are the images of the inclusions
`AbelianVariety.piι` of the factors. -/
@[simp] lemma piBicone_ι (j : J) :
    (piBicone R f).ι j = (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (piι f j)) := (rfl)

/-- With coefficients, a finite product of abelian varieties is a biproduct of its factors:
the composites of the projections with the inclusions sum to the identity of the product. -/
def isBilimitPiBicone : (piBicone R f).IsBilimit :=
  let := Fintype.ofFinite J
  -- `piBicone` unfolds by definitional equality: its projections and inclusions are the images
  -- of the native ones, whose composites and identity are computed by
  -- `homLinearEquiv_symm_comp`, `CoefficientHom.comp_ofHom` and `homLinearEquiv_symm_id`.
  isBilimitOfTotal _ <|
    (Finset.sum_congr rfl fun _ _ ↦ by
      rw [homLinearEquiv_symm_comp, CoefficientHom.comp_ofHom]).trans <|
      (map_sum (homLinearEquiv _ _).symm _ _).symm.trans <| by
        rw [← CoefficientHom.ofHom_finset_prod, finset_prod_π_comp_piι, CoefficientHom.ofHom_id,
          homLinearEquiv_symm_id]

end Pi

/-- The category of abelian varieties with coefficient homomorphisms has finite biproducts,
given by products of abelian varieties. -/
instance hasFiniteBiproducts : HasFiniteBiproducts (WithCoefficients R K) where
  out _ := ⟨fun X ↦ HasBiproduct.mk ⟨_, isBilimitPiBicone R fun j ↦ (X j).toAbelianVariety⟩⟩

/-! ### Binary products -/

section Prod

open AbelianVariety.prod (fst snd lift lift_fst lift_snd fst_comp_lift_mul_snd_comp_lift)

variable (A B : AbelianVariety K)

/-- The binary bicone on two abelian varieties, in the coefficient category, whose cone point is
their product, with the images of the projections and of the inclusions `x ↦ (x, 0)` and
`y ↦ (0, y)`. -/
abbrev prodBinaryBicone : BinaryBicone (⟨A⟩ : WithCoefficients R K) ⟨B⟩ where
  pt := ⟨A.prod B⟩
  fst := (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (fst A B))
  snd := (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (snd A B))
  inl := (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (lift (𝟙 A) 1))
  inr := (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (lift 1 (𝟙 B)))
  inl_fst := by
    rw [homLinearEquiv_symm_comp, CoefficientHom.comp_ofHom, lift_fst, CoefficientHom.ofHom_id,
      homLinearEquiv_symm_id]
  inl_snd := by
    rw [homLinearEquiv_symm_comp, CoefficientHom.comp_ofHom, lift_snd, CoefficientHom.ofHom_one,
      map_zero]
  inr_fst := by
    rw [homLinearEquiv_symm_comp, CoefficientHom.comp_ofHom, lift_fst, CoefficientHom.ofHom_one,
      map_zero]
  inr_snd := by
    rw [homLinearEquiv_symm_comp, CoefficientHom.comp_ofHom, lift_snd, CoefficientHom.ofHom_id,
      homLinearEquiv_symm_id]

/-- The cone point of `AbelianVariety.WithCoefficients.prodBinaryBicone` is the product. -/
@[simp] lemma prodBinaryBicone_pt : (prodBinaryBicone R A B).pt = ⟨A.prod B⟩ := (rfl)

/-- The first projection of `AbelianVariety.WithCoefficients.prodBinaryBicone` is the image of
the first projection of the product. -/
@[simp] lemma prodBinaryBicone_fst :
    (prodBinaryBicone R A B).fst = (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (fst A B)) :=
  (rfl)

/-- The second projection of `AbelianVariety.WithCoefficients.prodBinaryBicone` is the image of
the second projection of the product. -/
@[simp] lemma prodBinaryBicone_snd :
    (prodBinaryBicone R A B).snd = (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (snd A B)) :=
  (rfl)

/-- The first inclusion of `AbelianVariety.WithCoefficients.prodBinaryBicone` is the image of
`x ↦ (x, 0)`. -/
@[simp] lemma prodBinaryBicone_inl :
    (prodBinaryBicone R A B).inl =
      (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (lift (𝟙 A) 1)) :=
  (rfl)

/-- The second inclusion of `AbelianVariety.WithCoefficients.prodBinaryBicone` is the image of
`y ↦ (0, y)`. -/
@[simp] lemma prodBinaryBicone_inr :
    (prodBinaryBicone R A B).inr =
      (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (lift 1 (𝟙 B))) :=
  (rfl)

/-- With coefficients, the product of two abelian varieties is a biproduct: the composites
`fst ≫ inl` and `snd ≫ inr` sum to the identity of the product. -/
def isBilimitProdBinaryBicone : (prodBinaryBicone R A B).IsBilimit :=
  -- As for `isBilimitPiBicone`, `prodBinaryBicone` unfolds by definitional equality.
  isBinaryBilimitOfTotal _ <|
    (congrArg₂ (· + ·) (by rw [homLinearEquiv_symm_comp, CoefficientHom.comp_ofHom])
      (by rw [homLinearEquiv_symm_comp, CoefficientHom.comp_ofHom])).trans <|
      (map_add (homLinearEquiv _ _).symm _ _).symm.trans <| by
        rw [← CoefficientHom.ofHom_mul, fst_comp_lift_mul_snd_comp_lift, CoefficientHom.ofHom_id,
          homLinearEquiv_symm_id]

end Prod

/-- The category of abelian varieties with coefficient homomorphisms has binary biproducts,
given by products of two abelian varieties. -/
instance hasBinaryBiproducts : HasBinaryBiproducts (WithCoefficients R K) where
  has_binary_biproduct X Y :=
    HasBinaryBiproduct.mk ⟨_, isBilimitProdBinaryBicone R X.toAbelianVariety Y.toAbelianVariety⟩

end WithCoefficients

end

end TauCeti.AlgebraicGeometry.AbelianVariety
