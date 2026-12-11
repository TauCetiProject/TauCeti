/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
public import TauCeti.CategoryTheory.Preadditive.Biproducts

/-!
# Products of abelian varieties are biproducts with coefficients

With coefficients in a commutative ring `R`, the homomorphisms of abelian varieties form the
`R`-linear category `AbelianVariety.WithCoefficients R K`. In it, a finite product of abelian
varieties is a biproduct. The projections and the inclusions of the factors, which are the
identity on one factor and zero on the others, satisfy the biproduct relations; in particular the
composites of the projections with the inclusions add up to the identity of the product, because
they multiply to it for the pointwise group law
(`TauCeti.AlgebraicGeometry.AbelianVariety.finset_prod_π_comp_piι`). Hence the coefficient
category has finite biproducts (`AbelianVariety.WithCoefficients.hasFiniteBiproducts`), and
Mathlib's matrix calculus for biproducts (`CategoryTheory.Limits.biproduct.matrixEquiv`,
`CategoryTheory.Limits.biprod.ofComponents`) describes the homomorphisms between products. In
particular, an endomorphism of `A × B` with coefficients in `R` is the block matrix of its four
components, coefficient homomorphisms `A ⟶ A`, `B ⟶ A`, `A ⟶ B` and `B ⟶ B`.

When there are no nonzero homomorphisms between distinct factors, the coefficient endomorphism
algebra of the product is the product of those of the factors
(`AbelianVariety.tensorEndPiAlgEquiv`, and `AbelianVariety.tensorEndProdAlgEquiv` for two
factors). For `R = ℚ` this is a statement about the rational endomorphism algebras `End0`.
This applies to simple abelian varieties of the same dimension with no isogeny between them
(`AbelianVariety.IsSimple.tensorEndProdAlgEquiv`): for instance, the rational endomorphism
algebra of the product of two elliptic curves with no isogeny between them is the product of
their rational endomorphism algebras.

## References

* J. S. Milne, [*Abelian Varieties*, course notes, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52),
  for the endomorphism algebra of a product of abelian varieties.
-/

public section

open CategoryTheory Limits TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u v

variable {K : Type u} [Field K] (R : Type v) [CommRing R]

noncomputable section

namespace WithCoefficients

/-- A native homomorphism, viewed as a morphism of the coefficient category. -/
private abbrev homOf {A B : AbelianVariety K} (f : A ⟶ B) :
    (⟨A⟩ : WithCoefficients R K) ⟶ ⟨B⟩ :=
  (homLinearEquiv _ _).symm (CoefficientHom.ofHom R f)

private lemma homOf_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    homOf R f ≫ homOf R g = homOf R (f ≫ g) :=
  (homLinearEquiv _ _).injective (by
    rw [homLinearEquiv_comp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, CoefficientHom.comp_ofHom])

private lemma homOf_id (A : AbelianVariety K) : homOf R (𝟙 A) = 𝟙 _ :=
  (homLinearEquiv _ _).injective (by
    rw [homLinearEquiv_id, LinearEquiv.apply_symm_apply, CoefficientHom.ofHom_id])

private lemma homOf_one (A B : AbelianVariety K) : homOf R (1 : A ⟶ B) = 0 := by
  simp

/-! ### Finite products -/

section Pi

variable {J : Type*} [Fintype J] [DecidableEq J] (f : J → AbelianVariety K)

/-- The bicone on a finite family of abelian varieties, in the coefficient category, whose cone
point is their product, with the images of the projections and of the inclusions of the
factors. -/
abbrev piBicone : Bicone fun j ↦ (⟨f j⟩ : WithCoefficients R K) where
  pt := ⟨∏ᶜ f⟩
  π j := (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (Pi.π f j))
  ι j := (homLinearEquiv _ _).symm (CoefficientHom.ofHom R (piι f j))
  ι_π j j' := by
    rw [homOf_comp]
    split_ifs with h
    · subst h
      rw [piι_π_self, homOf_id, eqToHom_refl]
    · rw [piι_π_of_ne f h, homOf_one]

/-- With coefficients, a finite product of abelian varieties is a biproduct of its factors. -/
def isBilimitPiBicone : (piBicone R f).IsBilimit :=
  isBilimitOfTotal _ <| (Finset.sum_congr rfl fun j _ ↦ homOf_comp R _ _).trans <|
    (map_sum (homLinearEquiv _ _).symm _ _).symm.trans <| by
      rw [← CoefficientHom.ofHom_finset_prod, finset_prod_π_comp_piι]
      exact homOf_id R _

end Pi

/-- The category of abelian varieties with coefficient homomorphisms has finite biproducts,
given by products of abelian varieties. -/
instance hasFiniteBiproducts : HasFiniteBiproducts (WithCoefficients R K) where
  out _ := ⟨fun X ↦ HasBiproduct.mk ⟨_, isBilimitPiBicone R fun j ↦ (X j).toAbelianVariety⟩⟩

/-! ### Binary products -/

section Prod

open AbelianVariety.prod (fst snd lift lift_fst lift_snd)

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
  inl_fst := by rw [homOf_comp, lift_fst, homOf_id]
  inl_snd := by rw [homOf_comp, lift_snd, homOf_one]
  inr_fst := by rw [homOf_comp, lift_fst, homOf_one]
  inr_snd := by rw [homOf_comp, lift_snd, homOf_id]

/-- The identity of a product of two abelian varieties is the pointwise product of the
composites of the projections with the inclusions `x ↦ (x, 0)` and `y ↦ (0, y)`. -/
private lemma fst_comp_lift_mul_snd_comp_lift :
    fst A B ≫ lift (𝟙 A) 1 * snd A B ≫ lift 1 (𝟙 B) = 𝟙 (A.prod B) := by
  refine prod.hom_ext ?_ ?_
  · rw [Hom.mul_comp, Category.assoc, Category.assoc, lift_fst, lift_fst, Category.comp_id,
      Hom.comp_one, mul_one, Category.id_comp]
  · rw [Hom.mul_comp, Category.assoc, Category.assoc, lift_snd, lift_snd, Category.comp_id,
      Hom.comp_one, one_mul, Category.id_comp]

/-- With coefficients, the product of two abelian varieties is a biproduct. -/
def isBilimitProdBinaryBicone : (prodBinaryBicone R A B).IsBilimit :=
  isBinaryBilimitOfTotal _ <| (congrArg₂ (· + ·) (homOf_comp R _ _) (homOf_comp R _ _)).trans <|
    (map_add (homLinearEquiv _ _).symm _ _).symm.trans <| by
      rw [← CoefficientHom.ofHom_mul, fst_comp_lift_mul_snd_comp_lift]
      exact homOf_id R _

end Prod

end WithCoefficients

/-! ### Endomorphisms of products with orthogonal factors -/

/-- If every homomorphism `A ⟶ B` is zero, so is every homomorphism with coefficients. -/
private lemma eq_zero_of_forall_eq_one {A B : AbelianVariety K} (h : ∀ g : A ⟶ B, g = 1)
    (φ : (⟨A⟩ : WithCoefficients R K) ⟶ ⟨B⟩) : φ = 0 :=
  have : Subsingleton (Additive (A ⟶ B)) :=
    ⟨fun a b ↦ Additive.toMul.injective ((h a.toMul).trans (h b.toMul).symm)⟩
  (WithCoefficients.homLinearEquiv _ _).injective (Subsingleton.elim _ _)

section Pi

variable {J : Type*} [Fintype J] [DecidableEq J] (f : J → AbelianVariety K)

/-- If there are no nonzero homomorphisms between distinct factors of a finite product of abelian
varieties, then its endomorphism algebra with coefficients in `R` is the product of those of the
factors. With `R = ℚ` this identifies the rational endomorphism algebras,
`End0 (∏ᶜ f) ≃ₐ[ℚ] ∀ j, End0 (f j)`. -/
def tensorEndPiAlgEquiv (h : ∀ i j, i ≠ j → ∀ g : f i ⟶ f j, g = 1) :
    R ⊗[ℤ] End (∏ᶜ f) ≃ₐ[R] (∀ j, R ⊗[ℤ] End (f j)) :=
  (WithCoefficients.endAlgEquiv (⟨∏ᶜ f⟩ : WithCoefficients R K)).symm.trans <|
    ((WithCoefficients.isBilimitPiBicone R f).endAlgEquivPi R fun i j hij ↦
      eq_zero_of_forall_eq_one R (h i j hij)).trans <|
    AlgEquiv.piCongrRight (R := R) (A₂ := fun j ↦ R ⊗[ℤ] End (f j))
      fun j ↦ WithCoefficients.endAlgEquiv ⟨f j⟩

/-- On a pure tensor `r ⊗ α`, the component at `j` of `AbelianVariety.tensorEndPiAlgEquiv` is `r`
tensored with the diagonal component of `α` at the `j`-th factor. -/
@[simp]
lemma tensorEndPiAlgEquiv_tmul (h : ∀ i j, i ≠ j → ∀ g : f i ⟶ f j, g = 1) (r : R)
    (α : End (∏ᶜ f)) (j : J) :
    tensorEndPiAlgEquiv R f h (r ⊗ₜ α) j =
      r ⊗ₜ End.ofHom (piι f j ≫ α.toHom ≫ Pi.π f j) := by
  have hj : tensorEndPiAlgEquiv R f h (r ⊗ₜ α) j = WithCoefficients.endAlgEquiv ⟨f j⟩
      ((WithCoefficients.isBilimitPiBicone R f).endAlgEquivPi R
        (fun i j hij ↦ eq_zero_of_forall_eq_one R (h i j hij))
        ((WithCoefficients.endAlgEquiv (⟨∏ᶜ f⟩ : WithCoefficients R K)).symm (r ⊗ₜ α)) j) :=
    rfl
  rw [hj, Bicone.IsBilimit.endAlgEquivPi_apply, WithCoefficients.endAlgEquiv_apply,
    Bicone.IsBilimit.endRingEquivPi_apply_asHom, WithCoefficients.homLinearEquiv_comp,
    WithCoefficients.homLinearEquiv_comp, WithCoefficients.endAlgEquiv_symm_tmul_asHom]
  simp [CoefficientHom.ofHom_def]

end Pi

section Prod

open AbelianVariety.prod (fst snd lift)

variable {A B : AbelianVariety K}

/-- If every homomorphism between two abelian varieties, in either direction, is zero, then the
endomorphism algebra of their product with coefficients in `R` is the product of those of the two
factors. With `R = ℚ` this identifies the rational endomorphism algebras,
`End0 (A.prod B) ≃ₐ[ℚ] End0 A × End0 B`. -/
def tensorEndProdAlgEquiv (hAB : ∀ g : A ⟶ B, g = 1) (hBA : ∀ g : B ⟶ A, g = 1) :
    R ⊗[ℤ] End (A.prod B) ≃ₐ[R] (R ⊗[ℤ] End A) × (R ⊗[ℤ] End B) :=
  (WithCoefficients.endAlgEquiv (⟨A.prod B⟩ : WithCoefficients R K)).symm.trans <|
    ((WithCoefficients.isBilimitProdBinaryBicone R A B).endAlgEquivProd R
      (eq_zero_of_forall_eq_one R hAB) (eq_zero_of_forall_eq_one R hBA)).trans <|
    AlgEquiv.prodCongr (R := R) (A := R ⊗[ℤ] End A) (B := R ⊗[ℤ] End B)
      (WithCoefficients.endAlgEquiv ⟨A⟩) (WithCoefficients.endAlgEquiv ⟨B⟩)

/-- On a pure tensor `r ⊗ α`, `AbelianVariety.tensorEndProdAlgEquiv` takes the diagonal components
of `α`, tensored with `r`. -/
@[simp]
lemma tensorEndProdAlgEquiv_tmul (hAB : ∀ g : A ⟶ B, g = 1) (hBA : ∀ g : B ⟶ A, g = 1)
    (r : R) (α : End (A.prod B)) :
    tensorEndProdAlgEquiv R hAB hBA (r ⊗ₜ α) =
      (r ⊗ₜ End.ofHom (lift (𝟙 A) 1 ≫ α.toHom ≫ fst A B),
        r ⊗ₜ End.ofHom (lift 1 (𝟙 B) ≫ α.toHom ≫ snd A B)) := by
  have e : tensorEndProdAlgEquiv R hAB hBA (r ⊗ₜ α) =
      Prod.map (WithCoefficients.endAlgEquiv ⟨A⟩) (WithCoefficients.endAlgEquiv ⟨B⟩)
        ((WithCoefficients.isBilimitProdBinaryBicone R A B).endAlgEquivProd R
          (eq_zero_of_forall_eq_one R hAB) (eq_zero_of_forall_eq_one R hBA)
          ((WithCoefficients.endAlgEquiv (⟨A.prod B⟩ : WithCoefficients R K)).symm (r ⊗ₜ α))) :=
    rfl
  rw [e, BinaryBicone.IsBilimit.endAlgEquivProd_apply]
  ext
  · rw [Prod.map_fst, WithCoefficients.endAlgEquiv_apply,
      BinaryBicone.IsBilimit.endRingEquivProd_apply_fst_asHom, WithCoefficients.homLinearEquiv_comp,
      WithCoefficients.homLinearEquiv_comp, WithCoefficients.endAlgEquiv_symm_tmul_asHom]
    simp [CoefficientHom.ofHom_def]
  · rw [Prod.map_snd, WithCoefficients.endAlgEquiv_apply,
      BinaryBicone.IsBilimit.endRingEquivProd_apply_snd_asHom, WithCoefficients.homLinearEquiv_comp,
      WithCoefficients.homLinearEquiv_comp, WithCoefficients.endAlgEquiv_symm_tmul_asHom]
    simp [CoefficientHom.ofHom_def]

/-- For simple abelian varieties `A` and `B` of the same dimension with no isogeny between them in
either direction, the endomorphism algebra of `A × B` with coefficients in `R` is the product of
those of `A` and `B`. Indeed a nonzero homomorphism between them would be an isogeny. -/
def IsSimple.tensorEndProdAlgEquiv (hA : IsSimple A) (hB : IsSimple B) (hdim : A.dim = B.dim)
    (hAB : ∀ g : A ⟶ B, ¬ IsIsogeny g) (hBA : ∀ g : B ⟶ A, ¬ IsIsogeny g) :
    R ⊗[ℤ] End (A.prod B) ≃ₐ[R] (R ⊗[ℤ] End A) × (R ⊗[ℤ] End B) :=
  AbelianVariety.tensorEndProdAlgEquiv R
    (fun g ↦ not_not.mp fun hg ↦ hAB g ((hB.isIsogeny_iff_ne_one hdim.le).mpr hg))
    (fun g ↦ not_not.mp fun hg ↦ hBA g ((hA.isIsogeny_iff_ne_one hdim.ge).mpr hg))

end Prod

end

end TauCeti.AlgebraicGeometry.AbelianVariety
