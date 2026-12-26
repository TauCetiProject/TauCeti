/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.Data.Matrix.Basic
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Endomorphisms of biproducts with repeated orthogonal summands

Let `t k` be a finite family of objects with no nonzero morphisms between distinct members
(`CategoryTheory.HomOrthogonal`), and let `b` be a bilimit bicone with `n k` summands equal to
`t k`, for each `k`. The endomorphism ring of the cone point is the product over `k` of the
matrix rings `Matrix (n k) (n k) (End (t k))`
(`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix`). In an `R`-linear category this is
an isomorphism of `R`-algebras (`CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivPiMatrix`).

Every endomorphism is the sum of its components between equal summands
(`CategoryTheory.Limits.Bicone.IsBilimit.eq_sum_components`).

Multiplication in `End` is in operator order, so the entry at `(i, j)` is the component from the
summand `j` to the summand `i`.

For one copy of each summand, `CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi` gives the
product of the rings `End (t k)` without `1 × 1` matrices. Mathlib's
`CategoryTheory.HomOrthogonal.matrixDecomposition` treats morphisms between two biproducts. It is
stated for the chosen biproducts of a category with finite biproducts and for indexing types in
`Type`, and its blocks are indexed by the fibres of the multiplicity maps. The results here are the
ring and algebra isomorphisms for an arbitrary bilimit bicone, with blocks indexed by `n k`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Preadditive

namespace CategoryTheory.Limits.Bicone.IsBilimit

variable {C : Type*} [Category C] [Preadditive C]
variable {κ : Type*} [Fintype κ] {n : κ → Type*} [∀ k, Fintype (n k)] {t : κ → C}
  {b : Bicone fun p : Σ k, n k ↦ t p.1}

/-- An endomorphism of the cone point of a bilimit bicone with `n k` summands equal to `t k`, and no
nonzero morphisms between distinct `t k`, is the sum of its components between summands equal to
the same `t k`. For one copy of each summand this is
`CategoryTheory.Limits.Bicone.IsBilimit.eq_sum_diagonal`. -/
lemma eq_sum_components (hb : b.IsBilimit) (o : HomOrthogonal t) (φ : b.pt ⟶ b.pt) :
    φ = ∑ k, ∑ i, ∑ j, b.π ⟨k, j⟩ ≫ (b.ι ⟨k, j⟩ ≫ φ ≫ b.π ⟨k, i⟩) ≫ b.ι ⟨k, i⟩ := by
  conv_lhs => rw [← Category.id_comp φ, ← Category.comp_id φ, ← IsBilimit.total hb]
  simp only [sum_comp, comp_sum, Category.assoc, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_eq_single k (fun k' _ hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_) (by simp)
  simp [reassoc_of% o.eq_zero hk (b.ι ⟨k', j⟩ ≫ φ ≫ b.π ⟨k, i⟩)]

/-- **Matrix form of the endomorphism ring of a biproduct.** Let the summands of a bilimit bicone
be `n k` copies of `t k` for each `k`, with no nonzero morphisms between `t k` and `t l` for
`k ≠ l`. The endomorphism ring of the cone point is the product of the matrix rings
`Matrix (n k) (n k) (End (t k))`. The entry at `(i, j)` of the matrix at `k` is the component
`b.ι ⟨k, j⟩ ≫ φ ≫ b.π ⟨k, i⟩`. -/
def endRingEquivPiMatrix (hb : b.IsBilimit) (o : HomOrthogonal t) :
    End b.pt ≃+* ∀ k, Matrix (n k) (n k) (End (t k)) where
  toFun φ k := .of fun i j ↦ .of (b.ι ⟨k, j⟩ ≫ φ.asHom ≫ b.π ⟨k, i⟩)
  invFun M := .of (∑ k, ∑ i, ∑ j, b.π ⟨k, j⟩ ≫ (M k i j).asHom ≫ b.ι ⟨k, i⟩)
  left_inv φ := End.ext (hb.eq_sum_components o φ.asHom).symm
  right_inv M := by
    classical
    ext k i j
    simp only [Matrix.of_apply, sum_comp, comp_sum, Category.assoc]
    rw [Finset.sum_eq_single k (fun k' _ hk ↦ ?_) (by simp),
      Finset.sum_eq_single i (fun i' _ hi ↦ ?_) (by simp),
      Finset.sum_eq_single j (fun j' _ hj ↦ ?_) (by simp)]
    · simp
    · rw [bicone_ι_π_ne_assoc b (by simpa using hj.symm), zero_comp]
    · refine Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [bicone_ι_π_ne b (by simpa using hi), comp_zero, comp_zero, comp_zero]
    · refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [bicone_ι_π_ne_assoc b (fun h ↦ hk (congrArg Sigma.fst h).symm), zero_comp]
  map_mul' φ ψ := by
    ext k i j
    simp only [End.mul_asHom, Pi.mul_apply, Matrix.mul_apply, Matrix.of_apply, End.sum_asHom,
      Category.assoc]
    conv_lhs => rw [← Category.id_comp (φ.asHom ≫ b.π _), ← IsBilimit.total hb]
    simp only [sum_comp, comp_sum, Category.assoc, Fintype.sum_sigma]
    refine Finset.sum_eq_single k (fun k' _ hk ↦ Finset.sum_eq_zero fun l _ ↦ ?_) (by simp)
    simp [reassoc_of% o.eq_zero hk.symm (b.ι ⟨k, j⟩ ≫ ψ.asHom ≫ b.π ⟨k', l⟩)]
  map_add' φ ψ := by
    ext k i j
    simp

/-- The entry at `(i, j)` of the matrix at `k` of an endomorphism under
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix` is its component from the copy `j` to
the copy `i` of `t k`. -/
@[simp]
lemma endRingEquivPiMatrix_apply_asHom (hb : b.IsBilimit) (o : HomOrthogonal t) (φ : End b.pt)
    (k : κ) (i j : n k) :
    (hb.endRingEquivPiMatrix o φ k i j).asHom = b.ι ⟨k, j⟩ ≫ φ.asHom ≫ b.π ⟨k, i⟩ :=
  (rfl)

/-- The endomorphism of the cone point with given matrices `M k` is the sum of the composites of
the projections, the matrix entries and the inclusions. -/
@[simp]
lemma endRingEquivPiMatrix_symm_apply_asHom (hb : b.IsBilimit) (o : HomOrthogonal t)
    (M : ∀ k, Matrix (n k) (n k) (End (t k))) :
    ((hb.endRingEquivPiMatrix o).symm M).asHom =
      ∑ k, ∑ i, ∑ j, b.π ⟨k, j⟩ ≫ (M k i j).asHom ≫ b.ι ⟨k, i⟩ :=
  (rfl)

/-- In an `R`-linear category,
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix` commutes with scalars. -/
lemma endRingEquivPiMatrix_smul {R : Type*} [Semiring R] [Linear R C] (hb : b.IsBilimit)
    (o : HomOrthogonal t) (r : R) (φ : End b.pt) :
    hb.endRingEquivPiMatrix o (r • φ) = r • hb.endRingEquivPiMatrix o φ := by
  ext k i j
  simp only [Pi.smul_apply, Matrix.smul_apply, End.smul_asHom, endRingEquivPiMatrix_apply_asHom,
    Linear.smul_comp, Linear.comp_smul]

/-- In an `R`-linear category, the ring isomorphism
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix` between the endomorphisms of a
biproduct of `n k` copies of each `t k` and the product of the matrix rings
`Matrix (n k) (n k) (End (t k))` is an isomorphism of `R`-algebras. -/
def endAlgEquivPiMatrix (R : Type*) [CommSemiring R] [Linear R C]
    [∀ k, DecidableEq (n k)] (hb : b.IsBilimit) (o : HomOrthogonal t) :
    End b.pt ≃ₐ[R] ∀ k, Matrix (n k) (n k) (End (t k)) :=
  AlgEquiv.ofCommutes (hb.endRingEquivPiMatrix o) fun r ↦ by
    ext k i j
    by_cases h : i = j
    · subst h
      simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, h, bicone_ι_π_ne b (j := ⟨k, j⟩) (j' := ⟨k, i⟩)
        (by simpa using Ne.symm h)]

/-- The algebra isomorphism `CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivPiMatrix` has the
underlying function of the ring isomorphism
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix`. -/
@[simp]
lemma endAlgEquivPiMatrix_apply (R : Type*) [CommSemiring R] [Linear R C]
    [∀ k, DecidableEq (n k)] (hb : b.IsBilimit) (o : HomOrthogonal t) (φ : End b.pt) :
    hb.endAlgEquivPiMatrix R o φ = hb.endRingEquivPiMatrix o φ :=
  (rfl)

/-- The inverse of the algebra isomorphism
`CategoryTheory.Limits.Bicone.IsBilimit.endAlgEquivPiMatrix` is the inverse of the ring isomorphism
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix`. -/
@[simp]
lemma endAlgEquivPiMatrix_symm_apply (R : Type*) [CommSemiring R] [Linear R C]
    [∀ k, DecidableEq (n k)] (hb : b.IsBilimit) (o : HomOrthogonal t)
    (M : ∀ k, Matrix (n k) (n k) (End (t k))) :
    (hb.endAlgEquivPiMatrix R o).symm M = (hb.endRingEquivPiMatrix o).symm M :=
  (rfl)

end CategoryTheory.Limits.Bicone.IsBilimit
