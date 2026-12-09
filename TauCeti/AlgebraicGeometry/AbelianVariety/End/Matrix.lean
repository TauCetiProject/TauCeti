/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
public import TauCeti.Algebra.Matrix.BaseChange

/-!
# Endomorphisms of a power of an abelian variety are matrices

For a finite family `f` of abelian varieties, the inclusion `AbelianVariety.piι f j` of the
`j`-th factor into the product `∏ᶜ f` is the identity on that factor and zero on the others. The
composites of the projections with the inclusions multiply to the identity of the product
(`AbelianVariety.prod_π_comp_piι`), for the pointwise group law on homomorphisms. So a
homomorphism out of the product is determined by its restrictions to the factors
(`AbelianVariety.piι_hom_ext`).

For a finite type `ι`, an endomorphism of the power `∏ᶜ fun _ : ι ↦ A` is therefore given by
its matrix of components `A → A`. The entry `(i, j)` is the component from the `j`-th factor to
the `i`-th one. This identifies the endomorphism ring of the power with the ring of `ι × ι`
matrices over `End A` (`AbelianVariety.endPiRingEquivMatrix`). Composition becomes matrix
multiplication because multiplication in `End A` is composition in the order of
`Function.comp`. Tensoring with `ℚ` gives the same description of the rational endomorphism
algebra, `End0 (∏ᶜ fun _ : ι ↦ A) ≃ₐ[ℚ] Matrix ι ι (End0 A)`
(`AbelianVariety.end0PiAlgEquivMatrix`), using `TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv`.

These identifications reduce the endomorphism algebra of an isotypic abelian variety `Aⁿ` to the
endomorphism algebra of `A`: once `End0 A` is a division algebra, `End0 (Aⁿ)` is a matrix
algebra over it.

## References

* J. S. Milne, [*Abelian Varieties*, course notes, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52).
-/

public section

open CategoryTheory Limits TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u v

variable {K : Type u} [Field K]

noncomputable section

/-! ### Inclusions of the factors of a finite product -/

section Inclusion

variable {ι : Type v} [Finite ι] [DecidableEq ι] (f : ι → AbelianVariety K)

/-- The inclusion of the `j`-th factor into the product `∏ᶜ f`: the identity on the `j`-th factor
and zero on the others. -/
def piι (j : ι) : f j ⟶ ∏ᶜ f :=
  Pi.lift (Pi.mulSingle (M := fun k ↦ f j ⟶ f k) j (𝟙 (f j)))

/-- The component of the inclusion of the `j`-th factor at the `k`-th factor. -/
@[reassoc (attr := simp)]
lemma piι_π (j k : ι) :
    piι f j ≫ Pi.π f k = Pi.mulSingle (M := fun k ↦ f j ⟶ f k) j (𝟙 (f j)) k :=
  Pi.lift_comp_π _ _

/-- The inclusion of a factor followed by the projection to the same factor is the identity. -/
@[reassoc]
lemma piι_π_self (j : ι) : piι f j ≫ Pi.π f j = 𝟙 (f j) := by
  simp

/-- The inclusion of a factor followed by the projection to another factor is zero. -/
@[reassoc]
lemma piι_π_of_ne {j k : ι} (h : j ≠ k) : piι f j ≫ Pi.π f k = 1 := by
  simp [Pi.mulSingle_eq_of_ne' h]

end Inclusion

section Total

variable {ι : Type v} [Fintype ι] [DecidableEq ι] (f : ι → AbelianVariety K)

/-- The composites of the projections with the inclusions of the factors multiply to the
identity of a finite product. -/
theorem prod_π_comp_piι : ∏ j, Pi.π f j ≫ piι f j = 𝟙 (∏ᶜ f) := by
  refine Pi.hom_ext _ _ fun k ↦ ?_
  rw [finset_prod_comp, Finset.prod_eq_single k (fun j _ hjk ↦ ?_) (by simp)]
  · simp
  · simp [piι_π_of_ne f hjk]

/-- A homomorphism into a finite product is the product of its components followed by the
inclusions of the factors. -/
lemma prod_comp_π_comp_piι {X : AbelianVariety K} (g : X ⟶ ∏ᶜ f) :
    ∏ j, g ≫ Pi.π f j ≫ piι f j = g := by
  rw [← comp_finset_prod, prod_π_comp_piι, Category.comp_id]

/-- A homomorphism out of a finite product is the product of its restrictions to the factors,
precomposed with the projections. -/
lemma prod_π_comp_piι_comp {Y : AbelianVariety K} (g : ∏ᶜ f ⟶ Y) :
    ∏ j, Pi.π f j ≫ piι f j ≫ g = g := by
  simp_rw [← Category.assoc]
  rw [← finset_prod_comp, prod_π_comp_piι, Category.id_comp]

end Total

section Ext

variable {ι : Type v} [Finite ι] [DecidableEq ι] (f : ι → AbelianVariety K)

/-- A homomorphism out of a finite product of abelian varieties is determined by its
restrictions to the factors. -/
lemma piι_hom_ext {Y : AbelianVariety K} {g h : ∏ᶜ f ⟶ Y}
    (H : ∀ j, piι f j ≫ g = piι f j ≫ h) : g = h := by
  have := Fintype.ofFinite ι
  rw [← prod_π_comp_piι_comp f g, ← prod_π_comp_piι_comp f h]
  simp_rw [H]

end Ext

/-! ### The endomorphism ring of a power -/

section Matrix

variable (A : AbelianVariety K) (ι : Type v) [Fintype ι] [DecidableEq ι]

/-- The endomorphism ring of the power `∏ᶜ fun _ : ι ↦ A` of an abelian variety is the ring of
`ι × ι` matrices over `End A`. The `(i, j)` entry of an endomorphism is its component from the
`j`-th factor to the `i`-th factor. -/
def endPiRingEquivMatrix : End (∏ᶜ fun _ : ι ↦ A) ≃+* Matrix ι ι (End A) where
  toFun α := .of fun i j ↦ End.ofHom (piι (fun _ : ι ↦ A) j ≫ α.toHom ≫ Pi.π _ i)
  invFun M := End.ofHom (∏ i, ∏ j, Pi.π _ j ≫ (M i j).toHom ≫ piι (fun _ : ι ↦ A) i)
  left_inv α := by
    refine End.toHom_injective ?_
    simp only [Matrix.of_apply, End.toHom_ofHom, Category.assoc]
    simp_rw [prod_π_comp_piι_comp (fun _ : ι ↦ A), prod_comp_π_comp_piι]
  right_inv M := by
    ext i j : 1
    refine End.toHom_injective ?_
    simp only [Matrix.of_apply, End.toHom_ofHom, finset_prod_comp, comp_finset_prod, Category.assoc]
    rw [Finset.prod_eq_single i (fun i' _ hi ↦ Finset.prod_eq_one fun j' _ ↦ ?_) (by simp),
      Finset.prod_eq_single j (fun j' _ hj ↦ ?_) (by simp)]
    · simp
    · simp [piι_π_of_ne_assoc _ hj.symm]
    · simp [piι_π_of_ne _ hi]
  map_mul' α β := by
    ext i j : 1
    refine End.toHom_injective ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, End.toHom_ofHom, End.toHom_mul, End.toHom_sum,
      Category.assoc]
    rw [← comp_finset_prod, ← comp_finset_prod, prod_π_comp_piι_comp]
  map_add' α β := Matrix.ext fun i j ↦ End.toHom_injective <| by
    simp only [Matrix.of_apply, Matrix.add_apply, End.toHom_ofHom, End.toHom_add, Hom.comp_mul,
      Hom.mul_comp]

/-- The `(i, j)` entry of the matrix of an endomorphism of a power is its component from the
`j`-th factor to the `i`-th factor. -/
@[simp]
lemma toHom_endPiRingEquivMatrix_apply (α : End (∏ᶜ fun _ : ι ↦ A)) (i j : ι) :
    (endPiRingEquivMatrix A ι α i j).toHom = piι (fun _ : ι ↦ A) j ≫ α.toHom ≫ Pi.π _ i :=
  End.toHom_ofHom _

/-- The endomorphism of a power with a given matrix: the product over all entries `(i, j)` of the
projection to the `j`-th factor, the entry, and the inclusion of the `i`-th factor. -/
@[simp]
lemma toHom_endPiRingEquivMatrix_symm_apply (M : Matrix ι ι (End A)) :
    ((endPiRingEquivMatrix A ι).symm M).toHom =
      ∏ i, ∏ j, Pi.π _ j ≫ (M i j).toHom ≫ piι (fun _ : ι ↦ A) i :=
  End.toHom_ofHom _

/-- The product of endomorphisms of the factors has the diagonal matrix of those
endomorphisms. -/
@[simp]
lemma endPiRingEquivMatrix_ofHom_piMap (a : ι → End A) :
    endPiRingEquivMatrix A ι (End.ofHom (Limits.Pi.map fun i ↦ (a i).toHom)) =
      Matrix.diagonal a := by
  ext i j : 1
  refine End.toHom_injective ?_
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [Matrix.diagonal_apply_ne _ h, piι_π_of_ne_assoc _ h.symm]

/-- The rational endomorphism algebra of the power `∏ᶜ fun _ : ι ↦ A` of an abelian variety is the
algebra of `ι × ι` matrices over the rational endomorphism algebra of `A`. It is obtained from
`AbelianVariety.endPiRingEquivMatrix` by tensoring with `ℚ`. -/
def end0PiAlgEquivMatrix : End0 (∏ᶜ fun _ : ι ↦ A) ≃ₐ[ℚ] Matrix ι ι (End0 A) :=
  (Algebra.TensorProduct.congr AlgEquiv.refl (endPiRingEquivMatrix A ι).toIntAlgEquiv).trans
    (TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv ℤ ℚ ι (End A))

/-- On a pure tensor `q ⊗ α`, each entry of the rational matrix of an endomorphism of a power is
`q` tensored with the corresponding entry of the matrix of `α`. -/
@[simp]
lemma end0PiAlgEquivMatrix_tmul_apply (q : ℚ) (α : End (∏ᶜ fun _ : ι ↦ A)) (i j : ι) :
    end0PiAlgEquivMatrix A ι (q ⊗ₜ α) i j = q ⊗ₜ endPiRingEquivMatrix A ι α i j := by
  simp [end0PiAlgEquivMatrix]

end Matrix

end

end TauCeti.AlgebraicGeometry.AbelianVariety
