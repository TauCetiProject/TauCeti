/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Finite hermitian representation and embedding counts

The representation count counts matrices `X` satisfying `Xᴴ * G * X = B`. The embedding count
additionally requires injectivity of `X.mulVecLin`. These differ for degenerate source forms:
the zero map can preserve a zero form but is not an embedding of a nonzero module.

The counts use `Nat.card`. The solution sets are finite for finite index types over a finite
coefficient semiring.
These counts are unchanged by invertible source and target coordinate changes. For a nonsingular
source every representation is injective, so the two counts agree. Empty sources have count one.
Over a semiring with the strong rank condition, embeddings into a smaller dimensional target
have count zero.

The definitions apply to arbitrary Gram matrices over a commutative star semiring, without a
hermitian hypothesis. For hermitian matrices they count the form-preserving maps used in local
representation densities, as in Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of
local densities*, §3.1 and the proof of Theorem 3.5.1 (arXiv:1908.01701v3).
-/

public section

namespace Matrix

variable {R m n : Type*} [CommSemiring R] [StarRing R] [Fintype m]

/-- The number of matrices representing the Gram matrix `B` in `G`, counting all
form-preserving maps, including noninjective ones. -/
noncomputable def hermitianRepresentationCount (G : Matrix m m R) (B : Matrix n n R) : ℕ :=
  Nat.card {X : Matrix m n R // Xᴴ * G * X = B}

/-- The number of injective form-preserving maps from the coordinate module with Gram matrix
`B` to the coordinate module with Gram matrix `G`. -/
noncomputable def hermitianEmbeddingCount [Fintype n]
    (G : Matrix m m R) (B : Matrix n n R) : ℕ :=
  Nat.card {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin}

/-- The representation count is the cardinality of the Gram equation's solution set. -/
theorem hermitianRepresentationCount_def (G : Matrix m m R) (B : Matrix n n R) :
    hermitianRepresentationCount G B = Nat.card {X : Matrix m n R // Xᴴ * G * X = B} :=
  (rfl)

variable [Fintype n]

/-- The embedding count counts solutions with an injective associated linear map. -/
theorem hermitianEmbeddingCount_def (G : Matrix m m R) (B : Matrix n n R) :
    hermitianEmbeddingCount G B =
      Nat.card {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} :=
  (rfl)

/-- Every embedding is a representation, but the converse can fail for a degenerate source. -/
theorem hermitianEmbeddingCount_le_representationCount [Finite R]
    (G : Matrix m m R) (B : Matrix n n R) :
    hermitianEmbeddingCount G B ≤ hermitianRepresentationCount G B :=
  Nat.card_le_card_of_injective _
    (Subtype.map_injective (f := id) (fun _ h ↦ h.1) Function.injective_id)

omit [Fintype n] in
/-- An empty source has exactly one representation in every target. -/
@[simp]
theorem hermitianRepresentationCount_of_isEmpty [IsEmpty n]
    (G : Matrix m m R) (B : Matrix n n R) : hermitianRepresentationCount G B = 1 := by
  have : Nonempty {X : Matrix m n R // Xᴴ * G * X = B} :=
    ⟨⟨0, Subsingleton.elim _ _⟩⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, this⟩

/-- An empty source has exactly one embedding in every target. -/
@[simp]
theorem hermitianEmbeddingCount_of_isEmpty [IsEmpty n]
    (G : Matrix m m R) (B : Matrix n n R) : hermitianEmbeddingCount G B = 1 := by
  have : Nonempty {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} :=
    ⟨⟨0, Subsingleton.elim _ _, Function.injective_of_subsingleton _⟩⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, this⟩

/-- If the source Gram matrix has trivial kernel, every representation is an embedding.
This applies in particular to nonsingular source forms over a field. -/
theorem hermitianEmbeddingCount_eq_representationCount
    (G : Matrix m m R) (B : Matrix n n R) (hB : Function.Injective B.mulVecLin) :
    hermitianEmbeddingCount G B = hermitianRepresentationCount G B := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun X ↦ ?_
  refine and_iff_left_of_imp fun hX ↦ ?_
  have h := hB
  rw [← hX, mulVecLin_mul, mulVecLin_mul] at h
  exact Function.Injective.of_comp (f := Xᴴ.mulVecLin ∘ G.mulVecLin) h

section Coordinates

/-- Changing source coordinates by `Q` sends a representation `X` to `X * Q`. -/
def hermitianRepresentationEquivSource [DecidableEq n] (G : Matrix m m R) (B : Matrix n n R)
    (Q : (Matrix n n R)ˣ) :
    {X : Matrix m n R // Xᴴ * G * X = B} ≃
      {X : Matrix m n R // Xᴴ * G * X = Q.valᴴ * B * Q.val} where
  toFun X := ⟨X.val * Q.val, by
    calc
      (X.val * Q.val)ᴴ * G * (X.val * Q.val) =
          Q.valᴴ * (X.valᴴ * G * X.val) * Q.val := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [X.property]⟩
  invFun X := ⟨X.val * (Q⁻¹).val, by
    calc
      (X.val * (Q⁻¹).val)ᴴ * G * (X.val * (Q⁻¹).val) =
          (Q⁻¹).valᴴ * (X.valᴴ * G * X.val) * (Q⁻¹).val := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Q.val * (Q⁻¹).val)ᴴ * B * (Q.val * (Q⁻¹).val) := by
        rw [X.property]
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = B := by simp⟩
  left_inv X := Subtype.ext (by simp [Matrix.mul_assoc])
  right_inv X := Subtype.ext (by simp [Matrix.mul_assoc])

/-- Changing target coordinates by `P` sends a representation `X` in `G` to `P⁻¹ * X`
in `Pᴴ * G * P`. -/
def hermitianRepresentationEquivTarget [DecidableEq m] (G : Matrix m m R) (B : Matrix n n R)
    (P : (Matrix m m R)ˣ) :
    {X : Matrix m n R // Xᴴ * G * X = B} ≃
      {X : Matrix m n R // Xᴴ * (P.valᴴ * G * P.val) * X = B} where
  toFun X := ⟨(P⁻¹).val * X.val, by
    rw [← conjTranspose_mul_mul_mul_of_star_mul_mul_eq (A := G) (x := P.val)
      (B := P.valᴴ * G * P.val) rfl]
    simpa [← Matrix.mul_assoc] using X.property⟩
  invFun X := ⟨P.val * X.val,
    (conjTranspose_mul_mul_mul_of_star_mul_mul_eq (A := G) rfl X.val X.val).trans X.property⟩
  left_inv X := Subtype.ext (by simp [← Matrix.mul_assoc])
  right_inv X := Subtype.ext (by simp [← Matrix.mul_assoc])

/-- Source coordinate change acts by right multiplication. -/
@[simp]
theorem hermitianRepresentationEquivSource_apply [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = B}) :
    (hermitianRepresentationEquivSource G B Q X).val = X.val * Q.val :=
  (rfl)

/-- The inverse source coordinate change acts by right multiplication by `Q⁻¹`. -/
@[simp]
theorem hermitianRepresentationEquivSource_symm_apply [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = Q.valᴴ * B * Q.val}) :
    ((hermitianRepresentationEquivSource G B Q).symm X).val = X.val * (Q⁻¹).val :=
  (rfl)

omit [Fintype n] in
/-- Target coordinate change acts by left multiplication by `P⁻¹`. -/
@[simp]
theorem hermitianRepresentationEquivTarget_apply [DecidableEq m]
    (G : Matrix m m R) (B : Matrix n n R) (P : (Matrix m m R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = B}) :
    (hermitianRepresentationEquivTarget G B P X).val = (P⁻¹).val * X.val :=
  (rfl)

omit [Fintype n] in
/-- The inverse target coordinate change acts by left multiplication by `P`. -/
@[simp]
theorem hermitianRepresentationEquivTarget_symm_apply [DecidableEq m]
    (G : Matrix m m R) (B : Matrix n n R) (P : (Matrix m m R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * (P.valᴴ * G * P.val) * X = B}) :
    ((hermitianRepresentationEquivTarget G B P).symm X).val = P.val * X.val :=
  (rfl)

private def hermitianEmbeddingEquivOfRepresentationEquiv
    {G G' : Matrix m m R} {B B' : Matrix n n R}
    (e : {X : Matrix m n R // Xᴴ * G * X = B} ≃ {X : Matrix m n R // Xᴴ * G' * X = B'})
    (h : ∀ X, Function.Injective X.val.mulVecLin ↔ Function.Injective (e X).val.mulVecLin) :
    {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} ≃
      {X : Matrix m n R // Xᴴ * G' * X = B' ∧ Function.Injective X.mulVecLin} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((e.subtypeEquiv h).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _))

/-- Source coordinate changes restrict to bijections on injective representations. -/
def hermitianEmbeddingEquivSource [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ) :
    {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} ≃
      {X : Matrix m n R //
        Xᴴ * G * X = Q.valᴴ * B * Q.val ∧ Function.Injective X.mulVecLin} := by
  refine hermitianEmbeddingEquivOfRepresentationEquiv (hermitianRepresentationEquivSource G B Q)
    fun X ↦ ?_
  rw [hermitianRepresentationEquivSource_apply, mulVecLin_mul]
  exact (Function.Injective.of_comp_iff' _
    ((Module.End.isUnit_iff _).1 (isUnit_mulVecLin_iff.2 Q.isUnit))).symm

/-- Target coordinate changes restrict to bijections on injective representations. -/
def hermitianEmbeddingEquivTarget [DecidableEq m]
    (G : Matrix m m R) (B : Matrix n n R) (P : (Matrix m m R)ˣ) :
    {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} ≃
      {X : Matrix m n R //
        Xᴴ * (P.valᴴ * G * P.val) * X = B ∧ Function.Injective X.mulVecLin} := by
  refine hermitianEmbeddingEquivOfRepresentationEquiv (hermitianRepresentationEquivTarget G B P)
    fun X ↦ ?_
  rw [hermitianRepresentationEquivTarget_apply, mulVecLin_mul]
  exact (Function.Injective.of_comp_iff
    (mulVec_injective_of_isUnit (P⁻¹).isUnit) _).symm

/-- Source coordinate change on embeddings acts by right multiplication. -/
@[simp]
theorem hermitianEmbeddingEquivSource_apply [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin}) :
    (hermitianEmbeddingEquivSource G B Q X).val = X.val * Q.val := by
  simp [hermitianEmbeddingEquivSource, hermitianEmbeddingEquivOfRepresentationEquiv]

/-- The inverse source coordinate change on embeddings multiplies on the right by `Q⁻¹`. -/
@[simp]
theorem hermitianEmbeddingEquivSource_symm_apply [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ)
    (X : {X : Matrix m n R //
      Xᴴ * G * X = Q.valᴴ * B * Q.val ∧ Function.Injective X.mulVecLin}) :
    ((hermitianEmbeddingEquivSource G B Q).symm X).val = X.val * (Q⁻¹).val := by
  simp [hermitianEmbeddingEquivSource, hermitianEmbeddingEquivOfRepresentationEquiv]

/-- Target coordinate change on embeddings multiplies on the left by `P⁻¹`. -/
@[simp]
theorem hermitianEmbeddingEquivTarget_apply [DecidableEq m]
    (G : Matrix m m R) (B : Matrix n n R) (P : (Matrix m m R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin}) :
    (hermitianEmbeddingEquivTarget G B P X).val = (P⁻¹).val * X.val := by
  simp [hermitianEmbeddingEquivTarget, hermitianEmbeddingEquivOfRepresentationEquiv]

/-- The inverse target coordinate change on embeddings multiplies on the left by `P`. -/
@[simp]
theorem hermitianEmbeddingEquivTarget_symm_apply [DecidableEq m]
    (G : Matrix m m R) (B : Matrix n n R) (P : (Matrix m m R)ˣ)
    (X : {X : Matrix m n R //
      Xᴴ * (P.valᴴ * G * P.val) * X = B ∧ Function.Injective X.mulVecLin}) :
    ((hermitianEmbeddingEquivTarget G B P).symm X).val = P.val * X.val := by
  simp [hermitianEmbeddingEquivTarget, hermitianEmbeddingEquivOfRepresentationEquiv]

/-- The representation count is independent of source coordinates. -/
@[simp]
theorem hermitianRepresentationCount_conjTranspose_mul_mul_right [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ) :
    hermitianRepresentationCount G (Q.valᴴ * B * Q.val) = hermitianRepresentationCount G B :=
  (Nat.card_congr (hermitianRepresentationEquivSource G B Q)).symm

omit [Fintype n] in
/-- The representation count is independent of target coordinates. -/
@[simp]
theorem hermitianRepresentationCount_conjTranspose_mul_mul_left [DecidableEq m]
    (G : Matrix m m R) (B : Matrix n n R) (P : (Matrix m m R)ˣ) :
    hermitianRepresentationCount (P.valᴴ * G * P.val) B = hermitianRepresentationCount G B :=
  (Nat.card_congr (hermitianRepresentationEquivTarget G B P)).symm

/-- The embedding count is independent of source coordinates. -/
@[simp]
theorem hermitianEmbeddingCount_conjTranspose_mul_mul_right [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ) :
    hermitianEmbeddingCount G (Q.valᴴ * B * Q.val) = hermitianEmbeddingCount G B :=
  (Nat.card_congr (hermitianEmbeddingEquivSource G B Q)).symm

/-- The embedding count is independent of target coordinates. -/
@[simp]
theorem hermitianEmbeddingCount_conjTranspose_mul_mul_left [DecidableEq m]
    (G : Matrix m m R) (B : Matrix n n R) (P : (Matrix m m R)ˣ) :
    hermitianEmbeddingCount (P.valᴴ * G * P.val) B = hermitianEmbeddingCount G B :=
  (Nat.card_congr (hermitianEmbeddingEquivTarget G B P)).symm

end Coordinates

/-- A source of larger dimension than the target has no embeddings, even when its form
is degenerate. This holds over every coefficient semiring with the strong rank condition. -/
theorem hermitianEmbeddingCount_eq_zero_of_card_lt [StrongRankCondition R]
    (G : Matrix m m R) (B : Matrix n n R)
    (h : Fintype.card m < Fintype.card n) : hermitianEmbeddingCount G B = 0 := by
  have : IsEmpty {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} := by
    refine ⟨fun X ↦ ?_⟩
    have := LinearMap.finrank_le_finrank_of_injective X.property.2
    simp only [Module.finrank_fintype_fun_eq_card] at this
    exact (not_le_of_gt h) this
  exact Nat.card_of_isEmpty

end Matrix
