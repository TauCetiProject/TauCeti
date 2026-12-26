/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Equivariant
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix

/-!
# The block matrix of the equivariant similitude group scheme

The group scheme of equivariant similitudes is a closed subgroup scheme of `GLₙ × 𝔾_m`. The
representation `V ⊕ χ` of `GLₙ × 𝔾_m`, the sum of the standard representation and the identity
character, embeds it in `GL_{n+1}`: a similitude `g` with multiplier `r` goes to the block diagonal
matrix `diag(g, r)`. This file records the matrix of coordinates of this embedding, over the
coordinate Hopf algebra. It is multiplicative, and its entries generate the coordinate Hopf algebra
together with their antipodes. The multiplier has to be included: it is not determined by `g` when
`n = 0`.

## Main declarations

* `TauCeti.EquivariantSimilitude.blockMatrix`: the matrix `diag(X, r)` over the coordinate Hopf
  algebra, with its value on points `TauCeti.EquivariantSimilitude.blockMatrix_map`.
* `TauCeti.EquivariantSimilitude.comul_blockMatrix`,
  `TauCeti.EquivariantSimilitude.counit_blockMatrix`: it is multiplicative.
* `TauCeti.EquivariantSimilitude.adjoin_blockMatrix`: its entries and their antipodes generate the
  coordinate Hopf algebra.
* `TauCeti.EquivariantSimilitude.finiteType_coordinateHopfAlgebra`: the coordinate Hopf algebra is
  of finite type.
-/

public section

open CategoryTheory Matrix TensorProduct TauCeti.ConstantFormSimilitude
open scoped LaurentPolynomial

namespace TauCeti.EquivariantSimilitude

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

section Ambient

/-- The block matrix `diag(X, r)` over the coordinate ring of `GLₙ × 𝔾_m`. -/
private noncomputable def ambientBlock :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) (ambientHopfAlgebra R n) :=
  fromBlocks (matrixCoord R n) 0 0 (Matrix.of fun _ _ ↦ multiplierCoord R n)

private theorem ambientBlock_map {T : Type*} [Semiring T] [Algebra R T]
    (φ : ambientHopfAlgebra R n →ₐ[R] T) :
    (ambientBlock R n).map φ =
      fromBlocks ((matrixCoord R n).map φ) 0 0 (Matrix.of fun _ _ ↦ φ (multiplierCoord R n)) := by
  rw [ambientBlock, fromBlocks_map, Matrix.map_zero _ (map_zero φ), Matrix.map_zero _ (map_zero φ)]
  rfl

private theorem map_comul_ambientBlock :
    (ambientBlock R n).map (Bialgebra.comulAlgHom R (ambientHopfAlgebra R n)) =
      (ambientBlock R n).map (leftCopy R n) * (ambientBlock R n).map (rightCopy R n) := by
  rw [ambientBlock_map, ambientBlock_map, ambientBlock_map, fromBlocks_multiply,
    map_comul_matrixCoord, comul_multiplierCoord]
  congr 1 <;> ext <;> simp [Matrix.mul_apply]

private theorem map_counit_ambientBlock :
    (ambientBlock R n).map (Bialgebra.counitAlgHom R (ambientHopfAlgebra R n)) = 1 := by
  rw [ambientBlock_map, map_counit_matrixCoord, counit_multiplierCoord, ← fromBlocks_one]
  congr 1

variable {R n} in
/-- A subalgebra containing the entries of the generic matrix and their antipodes contains the
coordinate ring of the factor `GLₙ`. -/
private theorem range_inl_le {B : Subalgebra R (ambientHopfAlgebra R n)}
    (hent : ∀ i j, ambientBlock R n i j ∈ B)
    (hant : ∀ i j, HopfAlgebra.antipode R (ambientBlock R n i j) ∈ B) :
    ((inl R n).hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] ambientHopfAlgebra R n).range ≤
      B := by
  rw [← Algebra.adjoin_image_eq_range _
    (GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X R n), Algebra.adjoin_le_iff]
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩, rfl⟩
  · have h := hent (.inl i) (.inl j)
    rwa [ambientBlock, fromBlocks_apply₁₁, matrixCoord_def, Matrix.map_apply,
      GeneralLinear.genericMatrix_apply] at h
  · have h := hant (.inl i) (.inl j)
    rwa [ambientBlock, fromBlocks_apply₁₁, matrixCoord_def, Matrix.map_apply,
      GeneralLinear.genericMatrix_apply, ← BialgHomClass.map_antipode] at h

variable {R n} in
/-- A subalgebra containing the multiplier and its antipode contains the coordinate ring of the
factor `𝔾_m`. -/
private theorem range_inr_le {B : Subalgebra R (ambientHopfAlgebra R n)}
    (hent : ∀ i j, ambientBlock R n i j ∈ B)
    (hant : ∀ i j, HopfAlgebra.antipode R (ambientBlock R n i j) ∈ B) :
    ((inr R n).hom : R[T;T⁻¹] →ₐ[R] ambientHopfAlgebra R n).range ≤ B := by
  have hT : (inr R n).hom (LaurentPolynomial.T 1) ∈ B := by
    have h := hent (.inr ()) (.inr ())
    rwa [ambientBlock, fromBlocks_apply₂₂, Matrix.of_apply, multiplierCoord_def] at h
  have hT' : (inr R n).hom (LaurentPolynomial.T (-1)) ∈ B := by
    have h := hant (.inr ()) (.inr ())
    rwa [ambientBlock, fromBlocks_apply₂₂, Matrix.of_apply, multiplierCoord_def,
      ← BialgHomClass.map_antipode, LaurentPolynomial.antipode_T] at h
  rintro _ ⟨y, rfl⟩
  change (inr R n).hom y ∈ B
  induction y using LaurentPolynomial.induction_on with
  | h_C a =>
    rw [show LaurentPolynomial.C a = algebraMap R R[T;T⁻¹] a from
      (LaurentPolynomial.algebraMap_apply a).symm, AlgHomClass.commutes]
    exact B.algebraMap_mem a
  | h_add hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | h_C_mul_T n a h =>
    rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul]
    exact mul_mem h hT
  | h_C_mul_T_Z n a h =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, map_mul]
    exact mul_mem h hT'

/-- The entries of `diag(X, r)` and their antipodes generate the coordinate ring of
`GLₙ × 𝔾_m`. -/
private theorem adjoin_ambientBlock :
    Algebra.adjoin R
      (Set.range (fun q : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) ↦ ambientBlock R n q.1 q.2) ∪
        Set.range (fun q : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) ↦
          HopfAlgebra.antipode R (ambientBlock R n q.1 q.2))) = ⊤ := by
  have hent (i j) := Algebra.subset_adjoin (R := R) (Set.mem_union_left
    (Set.range fun q : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) ↦
      HopfAlgebra.antipode R (ambientBlock R n q.1 q.2))
    (Set.mem_range_self (f := fun q : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) ↦ ambientBlock R n q.1 q.2)
      (i, j)))
  have hant (i j) := Algebra.subset_adjoin (R := R) (Set.mem_union_right
    (Set.range fun q : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) ↦ ambientBlock R n q.1 q.2)
    (Set.mem_range_self (f := fun q : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) ↦
      HopfAlgebra.antipode R (ambientBlock R n q.1 q.2)) (i, j)))
  rw [eq_top_iff, ← range_inl_sup_range_inr]
  exact sup_le (range_inl_le hent hant) (range_inr_le hent hant)

end Ambient

variable (C : Matrix (Fin n) (Fin n) R) (S : Set (Matrix (Fin n) (Fin n) R))

/-- **The block matrix `diag(X, r)`** over the coordinate Hopf algebra of the equivariant similitude
group scheme: the generic similitude `X` and its multiplier `r`. It is the matrix of the
representation `V ⊕ χ`, the sum of the standard representation and the multiplier character. -/
noncomputable def blockMatrix :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) (coordinateHopfAlgebra R n C S) :=
  fromBlocks ((matrixCoord R n).map (coordinateMap R n C S).hom) 0 0
    (Matrix.of fun _ _ ↦ (coordinateMap R n C S).hom (multiplierCoord R n))

/-- Unfolding lemma for `TauCeti.EquivariantSimilitude.blockMatrix`. -/
theorem blockMatrix_def : blockMatrix R n C S =
    fromBlocks ((matrixCoord R n).map (coordinateMap R n C S).hom) 0 0
      (Matrix.of fun _ _ ↦ (coordinateMap R n C S).hom (multiplierCoord R n)) :=
  (rfl)

private theorem blockMatrix_eq_map : blockMatrix R n C S =
    (ambientBlock R n).map (coordinateMap R n C S).hom := by
  rw [blockMatrix_def]
  exact (ambientBlock_map R n
    ((coordinateMap R n C S).hom : ambientHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n C S)).symm

/-- The value of the block matrix at a point is the block diagonal matrix of the similitude and the
multiplier of the point. -/
theorem blockMatrix_map {A : Type*} [CommRing A] [Algebra R A]
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S) (CommAlgCat.of R A)) :
    (blockMatrix R n C S).map f.ofConv =
      fromBlocks ((pointsMulEquiv R n C S (A := A) f : GL (Fin n) A × Aˣ).1 : Matrix _ _ A) 0 0
        (Matrix.of fun _ _ ↦ ((pointsMulEquiv R n C S (A := A) f : GL (Fin n) A × Aˣ).2 : A)) := by
  rw [blockMatrix_def, fromBlocks_map, Matrix.map_zero _ (map_zero f.ofConv),
    Matrix.map_zero _ (map_zero f.ofConv), pointsMulEquiv_fst, pointsMulEquiv_snd,
    multiplierCoordinateMap_def, multiplierCoord_def]
  rfl

/-- The block matrix is compatible with comultiplication: `Δ(Y i j) = ∑ₖ Y i k ⊗ Y k j`. -/
theorem comul_blockMatrix (i j : Fin n ⊕ Unit) :
    Coalgebra.comul (R := R) (blockMatrix R n C S i j) =
      ∑ k, blockMatrix R n C S i k ⊗ₜ[R] blockMatrix R n C S k j := by
  rw [blockMatrix_eq_map]
  exact (Comodule.map_comul_iff R _).mp
    (Comodule.map_comul_map R _ (coordinateMap R n C S).hom (map_comul_ambientBlock R n)) i j

/-- The counit takes the block matrix to the identity matrix. -/
theorem counit_blockMatrix (i j : Fin n ⊕ Unit) :
    Coalgebra.counit (R := R) (blockMatrix R n C S i j) = if i = j then 1 else 0 := by
  rw [blockMatrix_eq_map]
  exact (Comodule.map_counit_iff R _).mp
    (Comodule.map_counit_map R _ (coordinateMap R n C S).hom (map_counit_ambientBlock R n)) i j

private theorem coordinateMap_surjective : Function.Surjective (coordinateMap R n C S).hom := by
  rw [coordinateMap_def]
  exact CommHopfAlgCat.mkQuotient_surjective _ _

/-- **The block matrix generates the coordinate Hopf algebra**: the entries of `diag(X, r)` and
their antipodes generate it as an algebra. -/
theorem adjoin_blockMatrix :
    Algebra.adjoin R
      (Set.range (fun q : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) ↦ blockMatrix R n C S q.1 q.2) ∪
        Set.range (fun q : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) ↦
          HopfAlgebra.antipode R (blockMatrix R n C S q.1 q.2))) = ⊤ := by
  have h := Algebra.adjoin_image_eq_range ((coordinateMap R n C S).hom :
    ambientHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n C S) (adjoin_ambientBlock R n)
  rw [(AlgHom.range_eq_top _).mpr (coordinateMap_surjective R n C S), Set.image_union,
    ← Set.range_comp, ← Set.range_comp] at h
  rw [← h, blockMatrix_eq_map]
  congr 3
  funext q
  exact (BialgHomClass.map_antipode (coordinateMap R n C S).hom _).symm

/-- The coordinate Hopf algebra of the equivariant similitude group scheme is of finite type. -/
instance finiteType_coordinateHopfAlgebra :
    Algebra.FiniteType R (coordinateHopfAlgebra R n C S) :=
  ⟨⟨((Set.finite_range _).union (Set.finite_range _)).toFinset, by
    rw [Set.Finite.coe_toFinset]
    exact adjoin_blockMatrix R n C S⟩⟩

end TauCeti.EquivariantSimilitude
