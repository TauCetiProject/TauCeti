/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Star.Pi
import TauCeti.LinearAlgebra.BilinearMap.Gram.Congruence
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.ConjTranspose.Submatrix
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Finite hermitian representation and embedding counts

The representation count counts matrices `X` satisfying `Xᴴ * G * X = B`. The embedding count
additionally requires injectivity of `X.mulVecLin`. These differ for degenerate source forms:
the zero map can preserve a zero form but is not an embedding of a nonzero module.

The counts use `Nat.card`, which returns zero for an infinite solution set. The solution sets are
finite for finite index types over a finite coefficient semiring.
These counts are unchanged by invertible source and target coordinate changes, by relabelling the
indices of either Gram matrix (`Matrix.hermitianRepresentationEquivSubmatrix`,
`Matrix.hermitianEmbeddingEquivSubmatrix`), or by transposing both Gram matrices. When
`B.mulVecLin` is injective, every representation is injective, so the two counts agree. Empty
sources have count one.
Over a semiring with the strong rank condition, embeddings into a smaller dimensional target
have count zero. A source of rank one is a single vector: for a singleton index type,
`Matrix.hermitianRepresentationEquivOfUnique` identifies the representations with the vectors `v`
such that `star v ⬝ᵥ G *ᵥ v` is the entry of `B`, and over a domain
`Matrix.hermitianEmbeddingEquivOfUnique` identifies the embeddings with the nonzero such vectors.

For a hermitian target, a representation of an orthogonal sum `A ⊕ D` is a representation of `A`
together with a representation of `D` orthogonal to it
(`Matrix.IsHermitian.hermitianRepresentationEquivFromBlocks`), and it is an embedding exactly when
the two are jointly injective (`Matrix.IsHermitian.hermitianEmbeddingEquivFromBlocks`).

The definitions apply to arbitrary Gram matrices over a commutative star semiring, without a
hermitian hypothesis. For hermitian matrices they count the form-preserving maps used in local
representation densities, as in Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of
local densities*, §3.1 and the proof of Theorem 3.5.1 (arXiv:1908.01701v3).
-/

public section

namespace Matrix

variable {R m n : Type*} [CommSemiring R] [StarRing R] [Fintype m]

/-- The number of matrices representing the Gram matrix `B` in `G`, counting all
form-preserving maps, including noninjective ones. The count is zero if there are infinitely many
solutions. -/
noncomputable def hermitianRepresentationCount (G : Matrix m m R) (B : Matrix n n R) : ℕ :=
  Nat.card {X : Matrix m n R // Xᴴ * G * X = B}

/-- The number of injective form-preserving maps from the coordinate module with Gram matrix
`B` to the coordinate module with Gram matrix `G`. The count is zero if there are infinitely many
such maps. -/
noncomputable def hermitianEmbeddingCount [Fintype n]
    (G : Matrix m m R) (B : Matrix n n R) : ℕ :=
  Nat.card {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin}

/-- The representation count is `Nat.card` of the Gram equation's solution subtype. -/
theorem hermitianRepresentationCount_def (G : Matrix m m R) (B : Matrix n n R) :
    hermitianRepresentationCount G B = Nat.card {X : Matrix m n R // Xᴴ * G * X = B} :=
  (rfl)

variable [Fintype n]

/-- The embedding count is `Nat.card` of the solution subtype with injective linear maps. -/
theorem hermitianEmbeddingCount_def (G : Matrix m m R) (B : Matrix n n R) :
    hermitianEmbeddingCount G B =
      Nat.card {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} :=
  (rfl)

omit [Fintype n] in
/-- Over finite coefficients, the representation count is positive exactly when a
representation exists. -/
theorem hermitianRepresentationCount_pos_iff [Finite R] [Finite n]
    (G : Matrix m m R) (B : Matrix n n R) :
    0 < hermitianRepresentationCount G B ↔ ∃ X : Matrix m n R, Xᴴ * G * X = B := by
  rw [hermitianRepresentationCount_def, Finite.card_pos_iff, nonempty_subtype]

/-- Over finite coefficients, the embedding count is positive exactly when an embedding exists. -/
theorem hermitianEmbeddingCount_pos_iff [Finite R] (G : Matrix m m R) (B : Matrix n n R) :
    0 < hermitianEmbeddingCount G B ↔
      ∃ X : Matrix m n R, Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin := by
  rw [hermitianEmbeddingCount_def, Finite.card_pos_iff, nonempty_subtype]

/-- Every embedding is a representation, but the converse can fail for a degenerate source. -/
theorem hermitianEmbeddingCount_le_hermitianRepresentationCount [Finite R]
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

/-- A solution of the Gram equation is injective when the source Gram matrix acts injectively. -/
theorem mulVecLin_injective_of_conjTranspose_mul_mul_eq (X : Matrix m n R)
    {G : Matrix m m R} {B : Matrix n n R} (hX : Xᴴ * G * X = B)
    (hB : Function.Injective B.mulVecLin) : Function.Injective X.mulVecLin := by
  simp only [← hX, mulVecLin_mul, LinearMap.coe_comp] at hB
  exact hB.of_comp

/-- The embedding and representation counts agree if `B.mulVecLin` is injective.
Over a ring this is equivalent to trivial kernel. -/
theorem hermitianEmbeddingCount_eq_hermitianRepresentationCount
    (G : Matrix m m R) (B : Matrix n n R) (hB : Function.Injective B.mulVecLin) :
    hermitianEmbeddingCount G B = hermitianRepresentationCount G B := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun X ↦
    and_iff_left_of_imp fun hX ↦ X.mulVecLin_injective_of_conjTranspose_mul_mul_eq hX hB

section Coordinates

/-- Changing source coordinates by `Q` sends a representation `X` to `X * Q`. -/
def hermitianRepresentationEquivSource [DecidableEq n] (G : Matrix m m R) (B : Matrix n n R)
    (Q : (Matrix n n R)ˣ) :
    {X : Matrix m n R // Xᴴ * G * X = B} ≃
      {X : Matrix m n R // Xᴴ * G * X = Q.valᴴ * B * Q.val} := by
  have gram_mul (X : Matrix m n R) (S : Matrix n n R) :
      (X * S)ᴴ * G * (X * S) = Sᴴ * (Xᴴ * G * X) * S := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  exact
    { toFun := fun X ↦ ⟨X.val * Q.val, by rw [gram_mul, X.property]⟩
      invFun := fun X ↦ ⟨X.val * (Q⁻¹).val, by
        rw [gram_mul, X.property]
        calc
          _ = (Q.val * (Q⁻¹).val)ᴴ * B * (Q.val * (Q⁻¹).val) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = B := by simp⟩
      left_inv := fun X ↦ Subtype.ext (by simp [Matrix.mul_assoc])
      right_inv := fun X ↦ Subtype.ext (by simp [Matrix.mul_assoc]) }

/-- Changing target coordinates by `P` sends a representation `X` in `G` to `P⁻¹ * X`
in `Pᴴ * G * P`. -/
def hermitianRepresentationEquivTarget [DecidableEq m] (G : Matrix m m R) (B : Matrix n n R)
    (P : (Matrix m m R)ˣ) :
    {X : Matrix m n R // Xᴴ * G * X = B} ≃
      {X : Matrix m n R // Xᴴ * (P.valᴴ * G * P.val) * X = B} := by
  have hP : star P.val * G * P.val = P.valᴴ * G * P.val := by rw [star_eq_conjTranspose]
  exact
    { toFun := fun X ↦ ⟨(P⁻¹).val * X.val, by
        rw [← conjTranspose_mul_mul_mul_of_star_mul_mul_eq hP]
        simpa [← Matrix.mul_assoc] using X.property⟩
      invFun := fun X ↦ ⟨P.val * X.val,
        (conjTranspose_mul_mul_mul_of_star_mul_mul_eq hP X.val X.val).trans X.property⟩
      left_inv := fun X ↦ Subtype.ext (by simp [← Matrix.mul_assoc])
      right_inv := fun X ↦ Subtype.ext (by simp [← Matrix.mul_assoc]) }

/-- Source coordinate change acts by right multiplication. -/
@[simp]
theorem hermitianRepresentationEquivSource_apply_val [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = B}) :
    (hermitianRepresentationEquivSource G B Q X).val = X.val * Q.val :=
  (rfl)

/-- The inverse source coordinate change acts by right multiplication by `Q⁻¹`. -/
@[simp]
theorem hermitianRepresentationEquivSource_symm_apply_val [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = Q.valᴴ * B * Q.val}) :
    ((hermitianRepresentationEquivSource G B Q).symm X).val = X.val * (Q⁻¹).val :=
  (rfl)

omit [Fintype n] in
/-- Target coordinate change acts by left multiplication by `P⁻¹`. -/
@[simp]
theorem hermitianRepresentationEquivTarget_apply_val [DecidableEq m]
    (G : Matrix m m R) (B : Matrix n n R) (P : (Matrix m m R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = B}) :
    (hermitianRepresentationEquivTarget G B P X).val = (P⁻¹).val * X.val :=
  (rfl)

omit [Fintype n] in
/-- The inverse target coordinate change acts by left multiplication by `P`. -/
@[simp]
theorem hermitianRepresentationEquivTarget_symm_apply_val [DecidableEq m]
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
  rw [hermitianRepresentationEquivSource_apply_val, mulVecLin_mul, LinearMap.coe_comp]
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
  rw [hermitianRepresentationEquivTarget_apply_val, mulVecLin_mul, LinearMap.coe_comp,
    coe_mulVecLin]
  exact (Function.Injective.of_comp_iff (mulVec_injective_of_isUnit (P⁻¹).isUnit) _).symm

/-- Source coordinate change on embeddings acts by right multiplication. -/
@[simp]
theorem hermitianEmbeddingEquivSource_apply_val [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin}) :
    (hermitianEmbeddingEquivSource G B Q X).val = X.val * Q.val := by
  simp [hermitianEmbeddingEquivSource, hermitianEmbeddingEquivOfRepresentationEquiv]

/-- The inverse source coordinate change on embeddings multiplies on the right by `Q⁻¹`. -/
@[simp]
theorem hermitianEmbeddingEquivSource_symm_apply_val [DecidableEq n]
    (G : Matrix m m R) (B : Matrix n n R) (Q : (Matrix n n R)ˣ)
    (X : {X : Matrix m n R //
      Xᴴ * G * X = Q.valᴴ * B * Q.val ∧ Function.Injective X.mulVecLin}) :
    ((hermitianEmbeddingEquivSource G B Q).symm X).val = X.val * (Q⁻¹).val := by
  simp [hermitianEmbeddingEquivSource, hermitianEmbeddingEquivOfRepresentationEquiv]

/-- Target coordinate change on embeddings multiplies on the left by `P⁻¹`. -/
@[simp]
theorem hermitianEmbeddingEquivTarget_apply_val [DecidableEq m]
    (G : Matrix m m R) (B : Matrix n n R) (P : (Matrix m m R)ˣ)
    (X : {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin}) :
    (hermitianEmbeddingEquivTarget G B P X).val = (P⁻¹).val * X.val := by
  simp [hermitianEmbeddingEquivTarget, hermitianEmbeddingEquivOfRepresentationEquiv]

/-- The inverse target coordinate change on embeddings multiplies on the left by `P`. -/
@[simp]
theorem hermitianEmbeddingEquivTarget_symm_apply_val [DecidableEq m]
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

section Relabelling

variable {S m' n' : Type*} [Fintype m']

omit [Fintype n] in
/-- Relabelling the basis of the target along `e` and that of the source along `f` sends a
representation `X` to `X.submatrix e f`. -/
def hermitianRepresentationEquivSubmatrix [AddCommMonoid S] [Mul S] [Star S] (G : Matrix m m S)
    (B : Matrix n n S) (e : m' ≃ m) (f : n' ≃ n) :
    {X : Matrix m n S // Xᴴ * G * X = B} ≃
      {X : Matrix m' n' S // Xᴴ * G.submatrix e e * X = B.submatrix f f} :=
  (reindex e.symm f.symm).subtypeEquiv fun X ↦ by
    simpa only [reindex_apply, Equiv.symm_symm] using
      (conjTranspose_submatrix_mul_mul_submatrix_eq_iff X G B e f).symm

omit [Fintype n] in
/-- Relabelling a representation relabels its rows and columns. -/
@[simp]
theorem hermitianRepresentationEquivSubmatrix_apply_val [AddCommMonoid S] [Mul S] [Star S]
    (G : Matrix m m S) (B : Matrix n n S) (e : m' ≃ m) (f : n' ≃ n)
    (X : {X : Matrix m n S // Xᴴ * G * X = B}) :
    (hermitianRepresentationEquivSubmatrix G B e f X).val = X.val.submatrix e f :=
  (rfl)

omit [Fintype n] in
/-- The inverse relabelling of a representation is along the inverse bijections. -/
@[simp]
theorem hermitianRepresentationEquivSubmatrix_symm_apply_val [AddCommMonoid S] [Mul S] [Star S]
    (G : Matrix m m S) (B : Matrix n n S) (e : m' ≃ m) (f : n' ≃ n)
    (X : {X : Matrix m' n' S // Xᴴ * G.submatrix e e * X = B.submatrix f f}) :
    ((hermitianRepresentationEquivSubmatrix G B e f).symm X).val =
      X.val.submatrix e.symm f.symm :=
  (rfl)

/-- Relabelling the bases of the target and of the source restricts to a bijection on injective
representations. -/
def hermitianEmbeddingEquivSubmatrix [Fintype n'] [CommSemiring S] [Star S] (G : Matrix m m S)
    (B : Matrix n n S) (e : m' ≃ m) (f : n' ≃ n) :
    {X : Matrix m n S // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} ≃
      {X : Matrix m' n' S //
        Xᴴ * G.submatrix e e * X = B.submatrix f f ∧ Function.Injective X.mulVecLin} :=
  (reindex e.symm f.symm).subtypeEquiv fun X ↦ by
    simp only [reindex_apply, Equiv.symm_symm, conjTranspose_submatrix_mul_mul_submatrix_eq_iff,
      coe_mulVecLin, mulVec_injective_submatrix_equiv_iff]

/-- Relabelling an embedding relabels its rows and columns. -/
@[simp]
theorem hermitianEmbeddingEquivSubmatrix_apply_val [Fintype n'] [CommSemiring S] [Star S]
    (G : Matrix m m S) (B : Matrix n n S) (e : m' ≃ m) (f : n' ≃ n)
    (X : {X : Matrix m n S // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin}) :
    (hermitianEmbeddingEquivSubmatrix G B e f X).val = X.val.submatrix e f :=
  (rfl)

/-- The inverse relabelling of an embedding is along the inverse bijections. -/
@[simp]
theorem hermitianEmbeddingEquivSubmatrix_symm_apply_val [Fintype n'] [CommSemiring S] [Star S]
    (G : Matrix m m S) (B : Matrix n n S) (e : m' ≃ m) (f : n' ≃ n)
    (X : {X : Matrix m' n' S //
      Xᴴ * G.submatrix e e * X = B.submatrix f f ∧ Function.Injective X.mulVecLin}) :
    ((hermitianEmbeddingEquivSubmatrix G B e f).symm X).val = X.val.submatrix e.symm f.symm :=
  (rfl)

omit [Fintype n] [Fintype m'] in
/-- The representation count is unchanged by relabelling the basis of the source. -/
@[simp]
theorem hermitianRepresentationCount_submatrix_equiv_right
    (G : Matrix m m R) (B : Matrix n n R) (f : n' ≃ n) :
    hermitianRepresentationCount G (B.submatrix f f) = hermitianRepresentationCount G B := by
  simpa only [hermitianRepresentationCount_def, Equiv.coe_refl, submatrix_id_id] using
    (Nat.card_congr (hermitianRepresentationEquivSubmatrix G B (Equiv.refl m) f)).symm

omit [Fintype n] in
/-- The representation count is unchanged by relabelling the basis of the target. -/
@[simp]
theorem hermitianRepresentationCount_submatrix_equiv_left
    (G : Matrix m m R) (B : Matrix n n R) (e : m' ≃ m) :
    hermitianRepresentationCount (G.submatrix e e) B = hermitianRepresentationCount G B := by
  simpa only [hermitianRepresentationCount_def, Equiv.coe_refl, submatrix_id_id] using
    (Nat.card_congr (hermitianRepresentationEquivSubmatrix G B e (Equiv.refl n))).symm

omit [Fintype m'] in
/-- The embedding count is unchanged by relabelling the basis of the source. -/
@[simp]
theorem hermitianEmbeddingCount_submatrix_equiv_right [Fintype n']
    (G : Matrix m m R) (B : Matrix n n R) (f : n' ≃ n) :
    hermitianEmbeddingCount G (B.submatrix f f) = hermitianEmbeddingCount G B := by
  simpa only [hermitianEmbeddingCount_def, Equiv.coe_refl, submatrix_id_id] using
    (Nat.card_congr (hermitianEmbeddingEquivSubmatrix G B (Equiv.refl m) f)).symm

/-- The embedding count is unchanged by relabelling the basis of the target. -/
@[simp]
theorem hermitianEmbeddingCount_submatrix_equiv_left
    (G : Matrix m m R) (B : Matrix n n R) (e : m' ≃ m) :
    hermitianEmbeddingCount (G.submatrix e e) B = hermitianEmbeddingCount G B := by
  simpa only [hermitianEmbeddingCount_def, Equiv.coe_refl, submatrix_id_id] using
    (Nat.card_congr (hermitianEmbeddingEquivSubmatrix G B e (Equiv.refl n))).symm

end Relabelling

end Coordinates

section FromBlocks

variable {k : Type*}

section Semiring

variable {S : Type*} [Semiring S] [StarRing S] {G : Matrix m m S}

omit [Fintype n] in
/-- **Representations of an orthogonal sum.** For a hermitian form `G`, a representation of the
orthogonal sum `A ⊕ D` is a representation `P` of `A` together with a representation `Y` of `D`
that is orthogonal to `P`. -/
def IsHermitian.hermitianRepresentationEquivFromBlocks (hG : G.IsHermitian) (A : Matrix k k S)
    (D : Matrix n n S) :
    {X : Matrix m (k ⊕ n) S // Xᴴ * G * X = Matrix.fromBlocks A 0 0 D} ≃
      Σ P : {P : Matrix m k S // Pᴴ * G * P = A},
        {Y : Matrix m n S // Yᴴ * G * Y = D ∧ (P.valᴴ * G) * Y = 0} where
  toFun X :=
    have h := hG.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff.1
      ((fromCols_toCols X.val).symm ▸ X.property)
    ⟨⟨X.val.toCols₁, h.1⟩, ⟨X.val.toCols₂, h.2⟩⟩
  invFun s := ⟨fromCols s.fst.val s.snd.val,
    hG.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff.2
      ⟨s.fst.property, s.snd.property⟩⟩
  left_inv X := Subtype.ext (fromCols_toCols X.val)
  right_inv _ := Sigma.subtype_ext (Subtype.ext (toCols₁_fromCols _ _)) (toCols₂_fromCols _ _)

omit [Fintype n] in
/-- The component of a representation of `A ⊕ D` on `A` consists of its first columns. -/
@[simp]
theorem IsHermitian.hermitianRepresentationEquivFromBlocks_apply_fst_val (hG : G.IsHermitian)
    (A : Matrix k k S) (D : Matrix n n S)
    (X : {X : Matrix m (k ⊕ n) S // Xᴴ * G * X = Matrix.fromBlocks A 0 0 D}) :
    (hG.hermitianRepresentationEquivFromBlocks A D X).fst.val = X.val.toCols₁ :=
  (rfl)

omit [Fintype n] in
/-- The component of a representation of `A ⊕ D` on `D` consists of its last columns. -/
@[simp]
theorem IsHermitian.hermitianRepresentationEquivFromBlocks_apply_snd_val (hG : G.IsHermitian)
    (A : Matrix k k S) (D : Matrix n n S)
    (X : {X : Matrix m (k ⊕ n) S // Xᴴ * G * X = Matrix.fromBlocks A 0 0 D}) :
    (hG.hermitianRepresentationEquivFromBlocks A D X).snd.val = X.val.toCols₂ :=
  (rfl)

omit [Fintype n] in
/-- The representation of `A ⊕ D` with components `P` and `Y` is the matrix `(P | Y)`. -/
@[simp]
theorem IsHermitian.hermitianRepresentationEquivFromBlocks_symm_apply_val (hG : G.IsHermitian)
    (A : Matrix k k S) (D : Matrix n n S)
    (s : Σ P : {P : Matrix m k S // Pᴴ * G * P = A},
      {Y : Matrix m n S // Yᴴ * G * Y = D ∧ (P.valᴴ * G) * Y = 0}) :
    ((hG.hermitianRepresentationEquivFromBlocks A D).symm s).val =
      fromCols s.fst.val s.snd.val :=
  (rfl)

end Semiring

variable [Fintype k] {G : Matrix m m R}

/-- **Embeddings of an orthogonal sum.** For a hermitian form `G`, an injective representation of
the orthogonal sum `A ⊕ D` is an injective representation `P` of `A` together with a representation
`Y` of `D` that is orthogonal to `P` and for which `(P | Y)` is injective. -/
def IsHermitian.hermitianEmbeddingEquivFromBlocks (hG : G.IsHermitian) (A : Matrix k k R)
    (D : Matrix n n R) :
    {X : Matrix m (k ⊕ n) R //
        Xᴴ * G * X = Matrix.fromBlocks A 0 0 D ∧ Function.Injective X.mulVecLin} ≃
      Σ P : {P : Matrix m k R // Pᴴ * G * P = A ∧ Function.Injective P.mulVecLin},
        {Y : Matrix m n R // Yᴴ * G * Y = D ∧ (P.valᴴ * G) * Y = 0 ∧
          Function.Injective (fromCols P.val Y).mulVecLin} where
  toFun X :=
    let s := hG.hermitianRepresentationEquivFromBlocks A D ⟨X.val, X.property.1⟩
    have hX : Function.Injective (fromCols s.fst.val s.snd.val).mulVecLin := by
      rw [hG.hermitianRepresentationEquivFromBlocks_apply_snd_val,
        hG.hermitianRepresentationEquivFromBlocks_apply_fst_val, fromCols_toCols]
      exact X.property.2
    have hcol : (fromCols s.fst.val s.snd.val).col ∘ Sum.inl = s.fst.val.col :=
      funext₂ fun j i ↦ by
        rw [Function.comp_apply, col_apply, col_apply, fromCols_apply_inl]
    ⟨⟨s.fst.val, s.fst.property, by
        rw [coe_mulVecLin, mulVec_injective_iff] at hX ⊢
        rw [← hcol]
        exact hX.comp Sum.inl Sum.inl_injective⟩,
      ⟨s.snd.val, s.snd.property.1, s.snd.property.2, hX⟩⟩
  invFun s :=
    let X := (hG.hermitianRepresentationEquivFromBlocks A D).symm
      ⟨⟨s.fst.val, s.fst.property.1⟩, ⟨s.snd.val, s.snd.property.1, s.snd.property.2.1⟩⟩
    ⟨X.val, X.property, by
      rw [hG.hermitianRepresentationEquivFromBlocks_symm_apply_val]
      exact s.snd.property.2.2⟩
  left_inv X := Subtype.ext <| by
    simp only [hermitianRepresentationEquivFromBlocks_symm_apply_val,
      hermitianRepresentationEquivFromBlocks_apply_fst_val,
      hermitianRepresentationEquivFromBlocks_apply_snd_val, fromCols_toCols]
  right_inv s := Sigma.subtype_ext
    (Subtype.ext <| by
      simp only [hermitianRepresentationEquivFromBlocks_apply_fst_val,
        hermitianRepresentationEquivFromBlocks_symm_apply_val, toCols₁_fromCols])
    (by
      simp only [hermitianRepresentationEquivFromBlocks_apply_snd_val,
        hermitianRepresentationEquivFromBlocks_symm_apply_val, toCols₂_fromCols])

/-- The component of an embedding of `A ⊕ D` on `A` consists of its first columns. -/
@[simp]
theorem IsHermitian.hermitianEmbeddingEquivFromBlocks_apply_fst_val (hG : G.IsHermitian)
    (A : Matrix k k R) (D : Matrix n n R)
    (X : {X : Matrix m (k ⊕ n) R //
      Xᴴ * G * X = Matrix.fromBlocks A 0 0 D ∧ Function.Injective X.mulVecLin}) :
    (hG.hermitianEmbeddingEquivFromBlocks A D X).fst.val = X.val.toCols₁ :=
  (rfl)

/-- The component of an embedding of `A ⊕ D` on `D` consists of its last columns. -/
@[simp]
theorem IsHermitian.hermitianEmbeddingEquivFromBlocks_apply_snd_val (hG : G.IsHermitian)
    (A : Matrix k k R) (D : Matrix n n R)
    (X : {X : Matrix m (k ⊕ n) R //
      Xᴴ * G * X = Matrix.fromBlocks A 0 0 D ∧ Function.Injective X.mulVecLin}) :
    (hG.hermitianEmbeddingEquivFromBlocks A D X).snd.val = X.val.toCols₂ :=
  (rfl)

/-- The embedding of `A ⊕ D` with components `P` and `Y` is the matrix `(P | Y)`. -/
@[simp]
theorem IsHermitian.hermitianEmbeddingEquivFromBlocks_symm_apply_val (hG : G.IsHermitian)
    (A : Matrix k k R) (D : Matrix n n R)
    (s : Σ P : {P : Matrix m k R // Pᴴ * G * P = A ∧ Function.Injective P.mulVecLin},
      {Y : Matrix m n R // Yᴴ * G * Y = D ∧ (P.valᴴ * G) * Y = 0 ∧
        Function.Injective (fromCols P.val Y).mulVecLin}) :
    ((hG.hermitianEmbeddingEquivFromBlocks A D).symm s).val = fromCols s.fst.val s.snd.val :=
  (rfl)

end FromBlocks

omit [Fintype n] in
/-- Interchanging the two arguments in both forms preserves the representation count. -/
@[simp]
theorem hermitianRepresentationCount_transpose (G : Matrix m m R) (B : Matrix n n R) :
    hermitianRepresentationCount Gᵀ Bᵀ = hermitianRepresentationCount G B := by
  rw [hermitianRepresentationCount_def, hermitianRepresentationCount_def]
  symm
  exact Nat.card_congr ((map_involutive star_involutive).toPerm _ |>.subtypeEquiv fun X ↦
    (X.conjTranspose_map_star_mul_transpose_mul_map_star_eq_iff G B).symm)

/-- Interchanging the two arguments in both forms preserves the embedding count, including
when a form-preserving map need not be injective. -/
@[simp]
theorem hermitianEmbeddingCount_transpose (G : Matrix m m R) (B : Matrix n n R) :
    hermitianEmbeddingCount Gᵀ Bᵀ = hermitianEmbeddingCount G B := by
  rw [hermitianEmbeddingCount_def, hermitianEmbeddingCount_def]
  symm
  apply Nat.card_congr
  refine ((map_involutive star_involutive).toPerm _).subtypeEquiv fun X ↦
    and_congr (X.conjTranspose_map_star_mul_transpose_mul_map_star_eq_iff G B).symm ?_
  have h : (X.map star).mulVecLin ∘ star = star ∘ X.mulVecLin := by
    funext x
    simp only [Function.comp_apply, mulVecLin_apply, ← conjTranspose_transpose,
      mulVec_transpose, star_mulVec]
  rw [Function.Involutive.coe_toPerm]
  rw [← Function.Injective.of_comp_iff' (X.map star).mulVecLin star_involutive.bijective,
    h, star_injective.of_comp_iff]

/-- A source of larger dimension than the target has no embeddings, even when its form
is degenerate. This holds over every coefficient semiring with the strong rank condition. -/
theorem hermitianEmbeddingCount_eq_zero_of_card_lt [StrongRankCondition R]
    (G : Matrix m m R) (B : Matrix n n R)
    (h : Fintype.card m < Fintype.card n) : hermitianEmbeddingCount G B = 0 := by
  have : IsEmpty {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} := by
    refine ⟨fun X ↦ ?_⟩
    exact (not_le_of_gt h) (card_le_of_injective R X.val.mulVecLin X.property.2)
  exact Nat.card_of_isEmpty

section Unique

variable [Unique n]

omit [Fintype n] in
/-- For a singleton source index type, a representation `X` is determined by its column. -/
def hermitianRepresentationEquivOfUnique (G : Matrix m m R) (B : Matrix n n R) :
    {X : Matrix m n R // Xᴴ * G * X = B} ≃
      {v : m → R // star v ⬝ᵥ G *ᵥ v = B default default} where
  toFun X := ⟨X.val.col default, (conjTranspose_mul_mul_eq_iff_of_unique X.val G B).1 X.property⟩
  invFun v := ⟨replicateCol n v.val, (conjTranspose_mul_mul_eq_iff_of_unique _ G B).2 <| by
    rw [col_replicateCol, v.property]⟩
  left_inv X := Subtype.ext (replicateCol_col_default X.val)
  right_inv v := Subtype.ext (col_replicateCol v.val default)

omit [Fintype n] in
/-- The column equivalence of a rank-one source takes a representation to its column. -/
@[simp]
theorem hermitianRepresentationEquivOfUnique_apply_val (G : Matrix m m R) (B : Matrix n n R)
    (X : {X : Matrix m n R // Xᴴ * G * X = B}) :
    (hermitianRepresentationEquivOfUnique G B X).val = X.val.col default :=
  (rfl)

omit [Fintype n] in
/-- The inverse column equivalence of a rank-one source takes a vector to the one-column matrix
with that column. -/
@[simp]
theorem hermitianRepresentationEquivOfUnique_symm_apply_val (G : Matrix m m R) (B : Matrix n n R)
    (v : {v : m → R // star v ⬝ᵥ G *ᵥ v = B default default}) :
    ((hermitianRepresentationEquivOfUnique G B).symm v).val = replicateCol n v.val :=
  (rfl)

omit [Fintype n] in
/-- **Representations of a rank-one source.** For a singleton source index type, the
representation count is the number of vectors `v` with `star v ⬝ᵥ G *ᵥ v` equal to the single
entry of `B`. -/
theorem hermitianRepresentationCount_eq_natCard_star_dotProduct_mulVec
    (G : Matrix m m R) (B : Matrix n n R) :
    hermitianRepresentationCount G B =
      Nat.card {v : m → R // star v ⬝ᵥ G *ᵥ v = B default default} :=
  Nat.card_congr (hermitianRepresentationEquivOfUnique G B)

/-- Over a domain, for a singleton source index type, an embedding `X` is determined by its
column, which is a nonzero vector: a one-column matrix is injective exactly when its column is
nonzero. -/
def hermitianEmbeddingEquivOfUnique [IsDomain R] (G : Matrix m m R) (B : Matrix n n R) :
    {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin} ≃
      {v : m → R // star v ⬝ᵥ G *ᵥ v = B default default ∧ v ≠ 0} where
  toFun X := ⟨X.val.col default,
    (conjTranspose_mul_mul_eq_iff_of_unique X.val G B).1 X.property.1, by
      rw [← mulVec_replicateCol_injective_iff (ι := n), replicateCol_col_default, ← coe_mulVecLin]
      exact X.property.2⟩
  invFun v := ⟨replicateCol n v.val, (conjTranspose_mul_mul_eq_iff_of_unique _ G B).2 <| by
    rw [col_replicateCol, v.property.1], by
      rw [coe_mulVecLin]
      exact mulVec_replicateCol_injective_iff.2 v.property.2⟩
  left_inv X := Subtype.ext (replicateCol_col_default X.val)
  right_inv v := Subtype.ext (col_replicateCol v.val default)

/-- The column equivalence of a rank-one source takes an embedding to its column. -/
@[simp]
theorem hermitianEmbeddingEquivOfUnique_apply_val [IsDomain R]
    (G : Matrix m m R) (B : Matrix n n R)
    (X : {X : Matrix m n R // Xᴴ * G * X = B ∧ Function.Injective X.mulVecLin}) :
    (hermitianEmbeddingEquivOfUnique G B X).val = X.val.col default :=
  (rfl)

/-- The inverse column equivalence of a rank-one source takes a nonzero vector to the one-column
matrix with that column. -/
@[simp]
theorem hermitianEmbeddingEquivOfUnique_symm_apply_val [IsDomain R]
    (G : Matrix m m R) (B : Matrix n n R)
    (v : {v : m → R // star v ⬝ᵥ G *ᵥ v = B default default ∧ v ≠ 0}) :
    ((hermitianEmbeddingEquivOfUnique G B).symm v).val = replicateCol n v.val :=
  (rfl)

/-- **Embeddings of a rank-one source.** Over a domain, for a singleton source index type, the
embedding count is the number of nonzero vectors `v` with `star v ⬝ᵥ G *ᵥ v` equal to the single
entry of `B`: a one-column matrix is injective exactly when its column is nonzero. -/
theorem hermitianEmbeddingCount_eq_natCard_star_dotProduct_mulVec [IsDomain R]
    (G : Matrix m m R) (B : Matrix n n R) :
    hermitianEmbeddingCount G B =
      Nat.card {v : m → R // star v ⬝ᵥ G *ᵥ v = B default default ∧ v ≠ 0} :=
  Nat.card_congr (hermitianEmbeddingEquivOfUnique G B)

end Unique

end Matrix

namespace LinearMap

open Matrix Module

variable {R m n : Type*} [Fintype m] [CommSemiring R] [StarRing R]
  {V W : Type*} [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [Fintype n] [DecidableEq n] [DecidableEq m]

/-- The representation count on conjugate-first Gram matrices counts all linear maps
preserving the forms. -/
theorem hermitianRepresentationCount_toMatrix₂ (G : W →ₗ⋆[R] W →ₗ[R] R)
    (B : V →ₗ⋆[R] V →ₗ[R] R) (b : Basis n R V) (c : Basis m R W) :
    hermitianRepresentationCount (toMatrix₂ c c G) (toMatrix₂ b b B) =
      Nat.card {f : V →ₗ[R] W // ∀ x y, G (f x) (f y) = B x y} := by
  rw [hermitianRepresentationCount_def]
  symm
  exact Nat.card_congr ((toMatrix b c).toEquiv.subtypeEquiv fun f ↦
    (G.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix_eq_iff B b c f).symm)

/-- The embedding count on conjugate-first Gram matrices counts exactly the injective linear
maps preserving the forms. -/
theorem hermitianEmbeddingCount_toMatrix₂ (G : W →ₗ⋆[R] W →ₗ[R] R)
    (B : V →ₗ⋆[R] V →ₗ[R] R) (b : Basis n R V) (c : Basis m R W) :
    hermitianEmbeddingCount (toMatrix₂ c c G) (toMatrix₂ b b B) =
      Nat.card {f : V →ₗ[R] W // (∀ x y, G (f x) (f y) = B x y) ∧ Function.Injective f} := by
  rw [hermitianEmbeddingCount_def]
  symm
  exact Nat.card_congr ((toMatrix b c).toEquiv.subtypeEquiv fun f ↦
    and_congr (G.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix_eq_iff B b c f).symm
      (f.toMatrix_mulVecLin_injective_iff b c).symm)

end LinearMap
