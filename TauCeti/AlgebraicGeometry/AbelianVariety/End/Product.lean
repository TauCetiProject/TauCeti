/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Biproduct
public import TauCeti.CategoryTheory.Preadditive.Biproducts

/-!
# Endomorphism algebras of products with orthogonal factors

With coefficients in a commutative ring `R`, a finite product of abelian varieties is a biproduct
of its factors (`AbelianVariety.WithCoefficients.isBilimitPiBicone`, in
`TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Biproduct`). When there are no nonzero
homomorphisms between distinct factors, the factors are `CategoryTheory.HomOrthogonal` in the
coefficient category, so the coefficient endomorphism algebra of the product is the product of
those of the factors (`AbelianVariety.tensorEndPiAlgEquiv`, and
`AbelianVariety.tensorEndProdAlgEquiv` for two factors). For `R = ℚ` this is a statement about
the rational endomorphism algebras `End0`.

This applies to simple abelian varieties of the same dimension with no isogeny between them,
since a homomorphism between them that is not an isogeny is zero
(`AbelianVariety.IsSimple.eq_one_of_not_isIsogeny`): for instance, the rational endomorphism
algebra of the product of two elliptic curves with no isogeny between them is the product of
their rational endomorphism algebras. The analogous description for powers of a single abelian
variety, by matrices, is in `TauCeti.AlgebraicGeometry.AbelianVariety.End.Matrix`.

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

section Pi

variable {J : Type*} [Fintype J] [DecidableEq J] (f : J → AbelianVariety K)

/-- If there are no nonzero homomorphisms between distinct factors of a finite product of abelian
varieties, then its endomorphism algebra with coefficients in `R` is the product of those of the
factors. With `R = ℚ` this identifies the rational endomorphism algebras,
`End0 (∏ᶜ f) ≃ₐ[ℚ] ∀ j, End0 (f j)`. -/
def tensorEndPiAlgEquiv (h : ∀ i j, i ≠ j → ∀ g : f i ⟶ f j, g = 1) :
    R ⊗[ℤ] End (∏ᶜ f) ≃ₐ[R] (∀ j, R ⊗[ℤ] End (f j)) :=
  (WithCoefficients.endAlgEquiv (⟨∏ᶜ f⟩ : WithCoefficients R K)).symm.trans <|
    -- The ascription keeps the orthogonality proof at type `HomOrthogonal`, as
    -- `Bicone.IsBilimit.endAlgEquivPi_apply` expects when rewriting in `tensorEndPiAlgEquiv_tmul`.
    ((WithCoefficients.isBilimitPiBicone R f).endAlgEquivPi R
      (show HomOrthogonal _ from fun i j hij ↦
        WithCoefficients.subsingleton_hom_of_forall_eq_one (h i j hij))).trans <|
    AlgEquiv.piCongrRight (R := R) (A₂ := fun j ↦ R ⊗[ℤ] End (f j))
      fun j ↦ WithCoefficients.endAlgEquiv ⟨f j⟩

/-- On a pure tensor `r ⊗ α`, the component at `j` of `AbelianVariety.tensorEndPiAlgEquiv` is `r`
tensored with the diagonal component of `α` at the `j`-th factor. -/
@[simp]
lemma tensorEndPiAlgEquiv_tmul (h : ∀ i j, i ≠ j → ∀ g : f i ⟶ f j, g = 1) (r : R)
    (α : End (∏ᶜ f)) (j : J) :
    tensorEndPiAlgEquiv R f h (r ⊗ₜ α) j =
      r ⊗ₜ End.ofHom (piι f j ≫ α.toHom ≫ Pi.π f j) := by
  rw [tensorEndPiAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.piCongrRight_apply, Bicone.IsBilimit.endAlgEquivPi_apply,
    WithCoefficients.endAlgEquiv_apply, Bicone.IsBilimit.endRingEquivPi_apply_asHom,
    WithCoefficients.homLinearEquiv_comp, WithCoefficients.homLinearEquiv_comp,
    WithCoefficients.endAlgEquiv_symm_tmul_asHom]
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
      (WithCoefficients.subsingleton_hom_of_forall_eq_one hAB)
      (WithCoefficients.subsingleton_hom_of_forall_eq_one hBA)).trans <|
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
  rw [tensorEndProdAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.prodCongr_apply,
    BinaryBicone.IsBilimit.endAlgEquivProd_apply]
  ext <;> rw [Equiv.prodCongr_apply] <;>
    simp only [Prod.map_fst, Prod.map_snd, AlgEquiv.coe_toEquiv]
  · rw [WithCoefficients.endAlgEquiv_apply, BinaryBicone.IsBilimit.endRingEquivProd_apply_fst_asHom,
      WithCoefficients.homLinearEquiv_comp, WithCoefficients.homLinearEquiv_comp,
      WithCoefficients.endAlgEquiv_symm_tmul_asHom]
    simp [CoefficientHom.ofHom_def]
  · rw [WithCoefficients.endAlgEquiv_apply, BinaryBicone.IsBilimit.endRingEquivProd_apply_snd_asHom,
      WithCoefficients.homLinearEquiv_comp, WithCoefficients.homLinearEquiv_comp,
      WithCoefficients.endAlgEquiv_symm_tmul_asHom]
    simp [CoefficientHom.ofHom_def]

end Prod

end

end TauCeti.AlgebraicGeometry.AbelianVariety
