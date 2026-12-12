/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Algebra.Pi

/-!
# Endomorphisms of a biproduct of mutually orthogonal summands

In a preadditive category, an endomorphism of a biproduct is the matrix of its components between
the summands. When there are no nonzero morphisms between distinct summands, every such matrix is
diagonal and matrix multiplication is componentwise. The endomorphism ring of the biproduct is then
the product of the endomorphism rings of the summands
(`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi`, for a family of summands satisfying
`CategoryTheory.HomOrthogonal`, and `CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd`
for two summands with only zero morphisms between them in either direction). In an
`R`-linear category this is an isomorphism of `R`-algebras
(`CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivPi` and
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endAlgEquivProd`).

This is the step in the description of the endomorphism algebra of a semisimple object that
separates its isotypic components: the summands collecting the copies of pairwise
non-isomorphic simple objects have no nonzero morphisms between them. The statements are for an
arbitrary bilimit bicone rather than the chosen biproduct, so that they apply to an explicitly
constructed biproduct.

Mathlib's `CategoryTheory.HomOrthogonal.matrixDecomposition` treats the more general morphisms
between biproducts of copies of the summands, as block-diagonal matrices. It is stated for the
chosen biproducts of a category with finite biproducts and indexing types in `Type`, and its
blocks are indexed by the fibres of the multiplicity maps. In the case of a single copy of each
summand its blocks are `1 × 1` matrices, and the results here are the corresponding ring and
algebra isomorphisms for an arbitrary bilimit bicone, without these assumptions.
-/

public section

namespace CategoryTheory.Limits

open Preadditive

variable {C : Type*} [Category C] [Preadditive C]

/-! ### Finite families of summands -/

section Bicone

variable {J : Type*} [Fintype J] {f : J → C} {b : Bicone f}

/-- An endomorphism of the cone point of a bilimit bicone whose summands admit no nonzero
morphisms between distinct summands is the sum of its diagonal components. -/
private lemma Bicone.IsBilimit.eq_sum_diagonal (hb : b.IsBilimit)
    (o : HomOrthogonal f) (φ : b.pt ⟶ b.pt) :
    φ = ∑ j, b.π j ≫ (b.ι j ≫ φ ≫ b.π j) ≫ b.ι j := by
  conv_lhs => rw [← Category.id_comp φ, ← Category.comp_id φ, ← IsBilimit.total hb]
  simp only [sum_comp, comp_sum, Category.assoc]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)
  simp [reassoc_of% o.eq_zero hji (b.ι j ≫ φ ≫ b.π i)]

/-- The endomorphism ring of the cone point of a bilimit bicone is the product of the
endomorphism rings of the summands, provided the summands are `CategoryTheory.HomOrthogonal`:
there are no nonzero morphisms between distinct summands. An endomorphism `φ` corresponds to its
diagonal components `b.ι j ≫ φ ≫ b.π j`. -/
noncomputable def Bicone.IsBilimit.endRingEquivPi (hb : b.IsBilimit)
    (o : HomOrthogonal f) : End b.pt ≃+* ∀ j, End (f j) where
  toFun φ j := .of (b.ι j ≫ φ.asHom ≫ b.π j)
  invFun ψ := .of (∑ j, b.π j ≫ (ψ j).asHom ≫ b.ι j)
  left_inv φ := by
    ext
    exact (hb.eq_sum_diagonal o φ.asHom).symm
  right_inv ψ := by
    classical
    funext j
    ext
    simp only [sum_comp, comp_sum, Category.assoc]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)]
    · simp
    · rw [← Category.assoc, bicone_ι_π_ne b hij.symm, zero_comp]
  map_mul' φ ψ := by
    classical
    funext j
    ext
    simp only [End.mul_asHom, Pi.mul_apply, Category.assoc]
    conv_lhs => rw [← Category.id_comp (φ.asHom ≫ b.π j), ← IsBilimit.total hb]
    simp only [sum_comp, comp_sum, Category.assoc]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)]
    simp [reassoc_of% o.eq_zero hij.symm (b.ι j ≫ ψ.asHom ≫ b.π i)]
  map_add' φ ψ := by
    funext j
    ext
    simp

/-- The component at `j` of the image of an endomorphism under
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi` is its diagonal component at `j`. -/
@[simp]
lemma Bicone.IsBilimit.endRingEquivPi_apply_asHom (hb : b.IsBilimit)
    (o : HomOrthogonal f) (φ : End b.pt) (j : J) :
    (hb.endRingEquivPi o φ j).asHom = b.ι j ≫ φ.asHom ≫ b.π j :=
  (rfl)

/-- The endomorphism of the cone point with given diagonal components `ψ j` is the sum of the
composites of the projections, the components and the inclusions. -/
@[simp]
lemma Bicone.IsBilimit.endRingEquivPi_symm_apply_asHom (hb : b.IsBilimit)
    (o : HomOrthogonal f) (ψ : ∀ j, End (f j)) :
    ((hb.endRingEquivPi o).symm ψ).asHom = ∑ j, b.π j ≫ (ψ j).asHom ≫ b.ι j :=
  (rfl)

/-- In an `R`-linear category, the endomorphism algebra of the cone point of a bilimit bicone is
the product of the endomorphism algebras of the summands, provided there are no nonzero morphisms
between distinct summands. -/
noncomputable def Bicone.IsBilimit.endAlgEquivPi (R : Type*) [CommSemiring R] [Linear R C]
    (hb : b.IsBilimit) (o : HomOrthogonal f) :
    End b.pt ≃ₐ[R] (∀ j, End (f j)) :=
  AlgEquiv.ofCommutes (hb.endRingEquivPi o) fun r ↦ by
    funext j
    ext
    simp [Algebra.algebraMap_eq_smul_one]

/-- The algebra isomorphism `CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivPi` has the
underlying function of the ring isomorphism
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi`. -/
@[simp]
lemma Bicone.IsBilimit.endAlgEquivPi_apply (R : Type*) [CommSemiring R] [Linear R C]
    (hb : b.IsBilimit) (o : HomOrthogonal f) (φ : End b.pt) :
    hb.endAlgEquivPi R o φ = hb.endRingEquivPi o φ :=
  (rfl)

/-- The inverse of the algebra isomorphism `CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivPi`
is the inverse of the ring isomorphism `CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi`. -/
@[simp]
lemma Bicone.IsBilimit.endAlgEquivPi_symm_apply (R : Type*) [CommSemiring R] [Linear R C]
    (hb : b.IsBilimit) (o : HomOrthogonal f) (ψ : ∀ j, End (f j)) :
    (hb.endAlgEquivPi R o).symm ψ = (hb.endRingEquivPi o).symm ψ :=
  (rfl)

end Bicone

/-! ### Two summands -/

section BinaryBicone

variable {X Y : C} {b : BinaryBicone X Y}

/-- The endomorphism ring of the cone point of a bilimit binary bicone is the product of the
endomorphism rings of the two summands, provided every morphism between the two summands, in
either direction, is zero: the hom-sets `X ⟶ Y` and `Y ⟶ X` are subsingletons, which is
`CategoryTheory.HomOrthogonal` for the pair of summands. An endomorphism `φ` corresponds to its
diagonal components `b.inl ≫ φ ≫ b.fst` and `b.inr ≫ φ ≫ b.snd`. -/
noncomputable def BinaryBicone.IsBilimit.endRingEquivProd (hb : b.IsBilimit)
    (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) :
    End b.pt ≃+* End X × End Y where
  toFun φ := (.of (b.inl ≫ φ.asHom ≫ b.fst), .of (b.inr ≫ φ.asHom ≫ b.snd))
  invFun ψ := .of (b.fst ≫ ψ.1.asHom ≫ b.inl + b.snd ≫ ψ.2.asHom ≫ b.inr)
  left_inv φ := by
    ext
    dsimp only
    conv_rhs => rw [← Category.id_comp φ.asHom, ← Category.comp_id φ.asHom,
      ← IsBilimit.binary_total hb]
    simp [reassoc_of% Subsingleton.elim (b.inl ≫ φ.asHom ≫ b.snd) 0,
      reassoc_of% Subsingleton.elim (b.inr ≫ φ.asHom ≫ b.fst) 0]
  right_inv ψ := by
    ext <;> simp
  map_mul' φ ψ := by
    ext
    · simp only [End.mul_asHom, Prod.fst_mul, Category.assoc]
      conv_lhs => rw [← Category.id_comp (φ.asHom ≫ b.fst), ← IsBilimit.binary_total hb]
      simp [reassoc_of% Subsingleton.elim (b.inl ≫ ψ.asHom ≫ b.snd) 0]
    · simp only [End.mul_asHom, Prod.snd_mul, Category.assoc]
      conv_lhs => rw [← Category.id_comp (φ.asHom ≫ b.snd), ← IsBilimit.binary_total hb]
      simp [reassoc_of% Subsingleton.elim (b.inr ≫ ψ.asHom ≫ b.fst) 0]
  map_add' φ ψ := by
    ext <;> simp

/-- The first component of the image of an endomorphism under
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd` is its diagonal component at the
first summand. -/
@[simp]
lemma BinaryBicone.IsBilimit.endRingEquivProd_apply_fst_asHom (hb : b.IsBilimit)
    (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) (φ : End b.pt) :
    (hb.endRingEquivProd hXY hYX φ).1.asHom = b.inl ≫ φ.asHom ≫ b.fst :=
  (rfl)

/-- The second component of the image of an endomorphism under
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd` is its diagonal component at the
second summand. -/
@[simp]
lemma BinaryBicone.IsBilimit.endRingEquivProd_apply_snd_asHom (hb : b.IsBilimit)
    (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) (φ : End b.pt) :
    (hb.endRingEquivProd hXY hYX φ).2.asHom = b.inr ≫ φ.asHom ≫ b.snd :=
  (rfl)

/-- The endomorphism of the cone point with given diagonal components is the sum of the composites
of the projections, the components and the inclusions. -/
@[simp]
lemma BinaryBicone.IsBilimit.endRingEquivProd_symm_apply_asHom (hb : b.IsBilimit)
    (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) (ψ : End X × End Y) :
    ((hb.endRingEquivProd hXY hYX).symm ψ).asHom =
      b.fst ≫ ψ.1.asHom ≫ b.inl + b.snd ≫ ψ.2.asHom ≫ b.inr :=
  (rfl)

/-- In an `R`-linear category, the endomorphism algebra of the cone point of a bilimit binary
bicone is the product of the endomorphism algebras of the two summands, provided the hom-sets
between the two summands, in either direction, are subsingletons. -/
noncomputable def BinaryBicone.IsBilimit.endAlgEquivProd (R : Type*) [CommSemiring R]
    [Linear R C] (hb : b.IsBilimit) (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) :
    End b.pt ≃ₐ[R] End X × End Y :=
  AlgEquiv.ofCommutes (hb.endRingEquivProd hXY hYX) fun r ↦ by
    ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The algebra isomorphism `CategoryTheory.Limits.BinaryBicone.IsBilimit.endAlgEquivProd` has
the underlying function of the ring isomorphism
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd`. -/
@[simp]
lemma BinaryBicone.IsBilimit.endAlgEquivProd_apply (R : Type*) [CommSemiring R] [Linear R C]
    (hb : b.IsBilimit) (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X)) (φ : End b.pt) :
    hb.endAlgEquivProd R hXY hYX φ = hb.endRingEquivProd hXY hYX φ :=
  (rfl)

/-- The inverse of the algebra isomorphism
`CategoryTheory.Limits.BinaryBicone.IsBilimit.endAlgEquivProd` is the inverse of the ring
isomorphism `CategoryTheory.Limits.BinaryBicone.IsBilimit.endRingEquivProd`. -/
@[simp]
lemma BinaryBicone.IsBilimit.endAlgEquivProd_symm_apply (R : Type*) [CommSemiring R]
    [Linear R C] (hb : b.IsBilimit) (hXY : Subsingleton (X ⟶ Y)) (hYX : Subsingleton (Y ⟶ X))
    (ψ : End X × End Y) :
    (hb.endAlgEquivProd R hXY hYX).symm ψ = (hb.endRingEquivProd hXY hYX).symm ψ :=
  (rfl)

end BinaryBicone

end CategoryTheory.Limits
