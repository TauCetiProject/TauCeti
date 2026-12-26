/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Biproduct
public import TauCeti.CategoryTheory.Preadditive.BiproductEnd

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
(`AbelianVariety.IsSimple.isIsogeny_iff_ne_one`): for instance, the rational endomorphism
algebra of the product of two elliptic curves with no isogeny between them is the product of
their rational endomorphism algebras. The analogous description for powers of a single abelian
variety, by matrices, is in `TauCeti.AlgebraicGeometry.AbelianVariety.End.Matrix`.

Integrally and without any orthogonality, an endomorphism of `A × B` is a matrix `[[a, u], [v, d]]`
with `a ∈ End A`, `d ∈ End B`, `u : B ⟶ A` and `v : A ⟶ B`
(`AbelianVariety.prod.endLinearEquiv`), and composition is block matrix multiplication
(`AbelianVariety.prod.endLinearEquiv_mul`), whose off-diagonal products are composites
`Hom(B, A) × Hom(A, B) → End A` (`AbelianVariety.compEnd`).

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

variable {J : Type*} [Finite J] [DecidableEq J] (f : J → AbelianVariety K)

/-- If there are no nonzero homomorphisms between distinct factors of a finite product of abelian
varieties, then its endomorphism algebra with coefficients in `R` is the product of those of the
factors. With `R = ℚ` this identifies the rational endomorphism algebras,
`End0 (∏ᶜ f) ≃ₐ[ℚ] ∀ j, End0 (f j)`. -/
def tensorEndPiAlgEquiv (h : ∀ i j, i ≠ j → ∀ g : f i ⟶ f j, g = 1) :
    R ⊗[ℤ] End (∏ᶜ f) ≃ₐ[R] (∀ j, R ⊗[ℤ] End (f j)) :=
  let := Fintype.ofFinite J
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
  let := Fintype.ofFinite J
  rw [tensorEndPiAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.piCongrRight_apply, Bicone.IsBilimit.endAlgEquivPi_apply,
    WithCoefficients.endAlgEquiv_apply, Bicone.IsBilimit.endRingEquivPi_apply_asHom,
    WithCoefficients.endEquiv_homLinearEquiv_ofHom_comp_endAlgEquiv_symm_tmul_comp_ofHom]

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
      WithCoefficients.endEquiv_homLinearEquiv_ofHom_comp_endAlgEquiv_symm_tmul_comp_ofHom]
  · rw [WithCoefficients.endAlgEquiv_apply, BinaryBicone.IsBilimit.endRingEquivProd_apply_snd_asHom,
      WithCoefficients.endEquiv_homLinearEquiv_ofHom_comp_endAlgEquiv_symm_tmul_comp_ofHom]

end Prod

section Block

/-! ### The block decomposition of `End (A × B)` -/

variable {A B : AbelianVariety K}

variable (A B) in
/-- Composition `Hom(B, A) × Hom(A, B) → End A`, sending `(u, v)` to `u ∘ v`, the homomorphism
`v` followed by `u`, as a `ℤ`-bilinear map. The homomorphism groups are written additively through
`Additive`. -/
def compEnd : Additive (B ⟶ A) →ₗ[ℤ] Additive (A ⟶ B) →ₗ[ℤ] End A :=
  LinearMap.mk₂ ℤ (fun u v ↦ End.ofHom (v.toMul ≫ u.toMul))
    (fun u u' v ↦ End.ext (by simp))
    (fun n u v ↦ End.ext (by rw [End.toHom_zsmul]; simp))
    (fun u v v' ↦ End.ext (by simp))
    (fun n u v ↦ End.ext (by rw [End.toHom_zsmul]; simp))

@[simp]
lemma toHom_compEnd (u : Additive (B ⟶ A)) (v : Additive (A ⟶ B)) :
    (compEnd A B u v).toHom = v.toMul ≫ u.toMul :=
  End.toHom_ofHom _

namespace prod

variable (A B) in
/-- **The block decomposition of the endomorphism ring of a product.** An endomorphism `x` of
`A × B` is determined by its four components: the endomorphisms `A → A` and `B → B`, and the
homomorphisms `B → A` and `A → B`, obtained by restricting `x` to a factor and projecting to a
factor. This identifies `End (A × B)` additively with `(End A × End B) × (Hom(B, A) × Hom(A, B))`;
multiplication becomes block matrix multiplication (`prod.endLinearEquiv_mul`). -/
def endLinearEquiv :
    End (prod A B) ≃ₗ[ℤ] (End A × End B) × (Additive (B ⟶ A) × Additive (A ⟶ B)) :=
  AddEquiv.toIntLinearEquiv
    { toFun x := ((End.ofHom (lift (𝟙 A) 1 ≫ x.toHom ≫ fst A B),
          End.ofHom (lift 1 (𝟙 B) ≫ x.toHom ≫ snd A B)),
        (Additive.ofMul (lift 1 (𝟙 B) ≫ x.toHom ≫ fst A B),
          Additive.ofMul (lift (𝟙 A) 1 ≫ x.toHom ≫ snd A B)))
      invFun w := End.ofHom
        ((fst A B ≫ w.1.1.toHom ≫ lift (𝟙 A) 1 * fst A B ≫ w.2.2.toMul ≫ lift 1 (𝟙 B)) *
          (snd A B ≫ w.2.1.toMul ≫ lift (𝟙 A) 1 * snd A B ≫ w.1.2.toHom ≫ lift 1 (𝟙 B)))
      left_inv x := End.ext <| by
        -- Split `x` through the factors on the source side, then each restriction of `x` to a
        -- factor through the factors on the target side.
        rw [End.toHom_ofHom]
        conv_rhs => rw [← Category.id_comp x.toHom, comp_eq_mul]
        rw [Category.id_comp, Category.id_comp, eq_mul (lift (𝟙 A) 1 ≫ x.toHom),
          eq_mul (lift 1 (𝟙 B) ≫ x.toHom)]
        simp only [Hom.comp_mul, Category.assoc, toMul_ofMul, End.toHom_ofHom]
      right_inv w := by
        ext <;> simp [Hom.comp_mul, Hom.mul_comp]
      map_add' x y := by
        ext <;> simp [Hom.comp_mul, Hom.mul_comp] }

@[simp]
lemma toHom_endLinearEquiv_fst_fst (x : End (prod A B)) :
    (endLinearEquiv A B x).1.1.toHom = lift (𝟙 A) 1 ≫ x.toHom ≫ fst A B :=
  End.toHom_ofHom _

@[simp]
lemma toHom_endLinearEquiv_fst_snd (x : End (prod A B)) :
    (endLinearEquiv A B x).1.2.toHom = lift 1 (𝟙 B) ≫ x.toHom ≫ snd A B :=
  End.toHom_ofHom _

@[simp]
lemma toMul_endLinearEquiv_snd_fst (x : End (prod A B)) :
    (endLinearEquiv A B x).2.1.toMul = lift 1 (𝟙 B) ≫ x.toHom ≫ fst A B :=
  (rfl)

@[simp]
lemma toMul_endLinearEquiv_snd_snd (x : End (prod A B)) :
    (endLinearEquiv A B x).2.2.toMul = lift (𝟙 A) 1 ≫ x.toHom ≫ snd A B :=
  (rfl)

@[simp]
lemma toHom_endLinearEquiv_symm_apply
    (w : (End A × End B) × (Additive (B ⟶ A) × Additive (A ⟶ B))) :
    ((endLinearEquiv A B).symm w).toHom =
      (fst A B ≫ w.1.1.toHom ≫ lift (𝟙 A) 1 * fst A B ≫ w.2.2.toMul ≫ lift 1 (𝟙 B)) *
        (snd A B ≫ w.2.1.toMul ≫ lift (𝟙 A) 1 * snd A B ≫ w.1.2.toHom ≫ lift 1 (𝟙 B)) :=
  End.toHom_ofHom _

/-- `comp_eq_mul` for a composite `p ≫ y ≫ x ≫ q` split between `y` and `x`. -/
private lemma comp_comp_eq_mul {C D : AbelianVariety K} (p : C ⟶ prod A B)
    (y x : prod A B ⟶ prod A B) (q : prod A B ⟶ D) :
    p ≫ y ≫ x ≫ q = (p ≫ y ≫ fst A B) ≫ lift (𝟙 A) 1 ≫ x ≫ q *
      (p ≫ y ≫ snd A B) ≫ lift 1 (𝟙 B) ≫ x ≫ q := by
  simpa only [Category.assoc] using comp_eq_mul (p ≫ y) (x ≫ q)

/-- **Multiplication in `End (A × B)` is block matrix multiplication.** Writing an endomorphism as
the matrix `[[a, u], [v, d]]` of its components `a : A → A`, `u : B → A`, `v : A → B` and
`d : B → B`, the components of a product `x * y` (first `y`, then `x`) are those of the matrix
product, each entry a sum of composites. -/
theorem endLinearEquiv_mul (x y : End (prod A B)) :
    endLinearEquiv A B (x * y) =
      (((endLinearEquiv A B x).1.1 * (endLinearEquiv A B y).1.1 +
          compEnd A B (endLinearEquiv A B x).2.1 (endLinearEquiv A B y).2.2,
        compEnd B A (endLinearEquiv A B x).2.2 (endLinearEquiv A B y).2.1 +
          (endLinearEquiv A B x).1.2 * (endLinearEquiv A B y).1.2),
       (Additive.ofMul ((endLinearEquiv A B y).2.1.toMul ≫ (endLinearEquiv A B x).1.1.toHom) +
          Additive.ofMul ((endLinearEquiv A B y).1.2.toHom ≫ (endLinearEquiv A B x).2.1.toMul),
        Additive.ofMul ((endLinearEquiv A B y).1.1.toHom ≫ (endLinearEquiv A B x).2.2.toMul) +
          Additive.ofMul ((endLinearEquiv A B y).2.2.toMul ≫ (endLinearEquiv A B x).1.2.toHom)))
    := by
  ext
  · rw [toHom_endLinearEquiv_fst_fst, End.toHom_mul, Category.assoc, comp_comp_eq_mul]
    simp
  · rw [toHom_endLinearEquiv_fst_snd, End.toHom_mul, Category.assoc, comp_comp_eq_mul]
    simp
  · rw [toMul_endLinearEquiv_snd_fst, End.toHom_mul, Category.assoc, comp_comp_eq_mul]
    simp
  · rw [toMul_endLinearEquiv_snd_snd, End.toHom_mul, Category.assoc, comp_comp_eq_mul]
    simp

end prod

end Block

end

end TauCeti.AlgebraicGeometry.AbelianVariety
