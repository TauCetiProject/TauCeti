/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.SimpleRing.Matrix
public import TauCeti.LinearAlgebra.Matrix.MurrayVonNeumann
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Topology.Instances.Matrix
import TauCeti.Algebra.Exact.Pi
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.PartialIsometry
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Algebraic, structural, and norm API for `CStarMatrix`

We record associativity and conjugate-transpose identities for rectangular C⋆-matrices, together
with their conversion to ordinary matrices, and basic algebraic, structural, and norm API for
`CStarMatrix` that Mathlib lacks: entries of finite sums and of `1 × 1` matrices, entrywise images
under sums and scalar multiples of linear maps, the transpose as a linear map, the star algebra
isomorphism `M_m(M_n(A)) ≃ M_{m × n}(A)`, the diagonal embeddings `b ↦ diag(b, …, b)` and
`d ↦ diag(d₁, …, dₙ)`, corner embeddings into block-diagonal matrices, norms of diagonal and
block-diagonal matrices, and topological identifications with `GL n A` and unitary matrices.

For matrix-unit identities and the scalar matrix units `eᵢⱼ`, see
`TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic`. For the quadratic-form positivity
criterion and positivity-preserving matrix operations, see
`TauCeti.Analysis.CStarAlgebra.Matrix.Order`. For scalar compression of C⋆-matrices, see
`TauCeti.Analysis.CStarAlgebra.Matrix.Compression`.

## Main declarations

* `CStarMatrix.instNonUnitalContinuousFunctionalCalculusReal`: the real continuous functional
  calculus of `CStarMatrix n n A`, which instance search does not find on its own.
* `CStarMatrix.instIsSimpleRing`: square matrices over a simple ring form a simple ring.
* `CStarMatrix.instSeparableSpace`: finite matrices over a separable C⋆-algebra form a separable
  space.
* `CStarMatrix.instModuleFinite`: `CStarMatrix m n A` is a finite module over finite index
  types when `A` is finite, so `CStarMatrix m n ℂ` is finite-dimensional.
* `CStarMatrix.ofMatrix_symm_mul`, `CStarMatrix.ofMatrix_symm_conjTranspose`,
  `CStarMatrix.ofMatrix_symm_star`: reading a C⋆-matrix as an ordinary matrix preserves
  rectangular multiplication and conjugate transpose, and sends `star` to conjugate transpose; the
  companions `CStarMatrix.ofMatrix_symm_zero`, `ofMatrix_symm_one`, `ofMatrix_symm_add`,
  `ofMatrix_symm_neg`, `ofMatrix_symm_sub`, `ofMatrix_symm_smul`, `ofMatrix_symm_sum`,
  `CStarMatrix.ofMatrixL_symm_apply`, `CStarMatrix.trace_ofMatrix_symm_unitary_conj`, and
  `CStarMatrix.continuous_trace_ofMatrix_symm` do the same for the other algebraic operations,
  `CStarMatrix.ofMatrixL.symm`, and unitary invariance and continuity of the matrix trace.
* `CStarMatrix.of_mul_of`, `CStarMatrix.conjTranspose_of`: products and conjugate transposes of
  matrices of the form `ofMatrix M` are computed on the ordinary matrices.
* `CStarMatrix.ofMatrixStarAlgEquiv_apply`, `CStarMatrix.ofMatrixStarAlgEquiv_symm_apply`: the
  star algebra equivalence `ofMatrixStarAlgEquiv` is `ofMatrix`, and its inverse is
  `ofMatrix.symm`.
* `CStarMatrix.ofMatrix_map`: `ofMatrix` commutes with applying a function entrywise.
* `Matrix.GeneralLinearGroup.toCStarMatrixUnits`: invertible matrices over a unital C⋆-algebra
  `A` as the invertible elements of `CStarMatrix n n A`, an isomorphism of topological groups.
* `Matrix.toCStarMatrixUnitary`: unitary matrices over a unital C⋆-algebra `A` as the unitaries
  of `CStarMatrix n n A`, a homeomorphism.
* `CStarMatrix.isStarProjection_ofMatrix_symm_iff`, `CStarMatrix.isStarProjection_ofMatrix_iff`:
  a C⋆-matrix is a star projection exactly when the underlying matrix is; companions
  `CStarMatrix.isSelfAdjoint_ofMatrix_iff` and `CStarMatrix.ofMatrix_mem_unitary_iff` do the same
  for self-adjoint and unitary matrices.
* `CStarMatrix.mul_eq_self_of_conjTranspose_mul_eq`: over a star-ordered ring with proper star,
  a rectangular matrix is supported on its initial projection.
* `CStarMatrix.sum_apply`, `CStarMatrix.toOneByOne_apply`, `CStarMatrix.reindexₐ_apply_apply`:
  entries of finite sums, of `1 × 1` C⋆-matrices and of reindexed matrices, with
  `CStarMatrix.norm_toOneByOne`: `‖[a]‖ = ‖a‖`, and
  `CStarMatrix.norm_map_toOneByOne_linearMap`: `‖[φ a]‖ = ‖φ a‖` for a linear map `φ`.
* `CStarMatrix.transposeₗ`: the transpose of C⋆-matrices, as a linear map.
* `CStarMatrix.compStarAlgEquiv`: `Matrix.comp` as a star algebra isomorphism
  `M_m(M_n(A)) ≃ M_{m × n}(A)`.
* `CStarMatrix.piStarAlgEquiv`: a matrix over a product is the family of its components,
  `M_m(Π B_i) ≃ Π M_m(B_i)`, as a star algebra isomorphism.
* `CStarMatrix.diagonalNonUnitalStarAlgHom`: the diagonal embedding `b ↦ diag(b, …, b)` of `B`
  in `M_n(B)`, with `CStarMatrix.norm_diagonalNonUnitalStarAlgHom_le`.
* `CStarMatrix.diagonalStarAlgHom`: the diagonal embedding `d ↦ diag(d₁, …, dₙ)` of `n → A` in
  `M_n(A)`, as a star algebra homomorphism.
* `CStarMatrix.blockDiagonalSingle`: the corner embedding of `M_{n i}(B)` as the `i`-th diagonal
  block of `M_{Σ i, n i}(B)`, with `CStarMatrix.sum_blockDiagonalSingle`: a block-diagonal matrix
  is the sum of its corner embeddings.
* `CStarMatrix.blockDiagonalNonUnitalStarAlgHom`: the block-diagonal embedding
  `Π i, M_{n i}(B) → M_{Σ i, n i}(B)`, `x ↦ diag(x_i)`, an injective star homomorphism.
* `CStarMatrix.map_zero_linearMap`, `CStarMatrix.map_add_linearMap`,
  `CStarMatrix.map_smul_linearMap`: applying `0`, `f + g` or `c • f` to every entry.
* `CStarMatrix.exact_map`, `CStarMatrix.exact_mapₙₐ`: applying an exact pair of maps, or of star
  homomorphisms, to every entry gives an exact pair.
* `CStarMatrix.norm_ofMatrix_diagonal`: a diagonal matrix `diag(d₁, …, dₙ)` over a C⋆-algebra has
  norm `maxᵢ ‖dᵢ‖`, the sup norm of `d`; `CStarMatrix.norm_ofMatrix_diagonal_fin_two` is the
  `2 × 2` case `‖diag(a, b)‖ = max ‖a‖ ‖b‖`, and `CStarMatrix.norm_ofMatrix_blockDiagonal'` the
  block-diagonal case `‖diag(x_i)‖ = maxᵢ ‖x_i‖`.
-/

public section

/-- A unital star homomorphism sends each entry of a unitary matrix to a contraction. -/
theorem StarAlgHom.norm_apply_matrix_entry_le_one_of_mem_unitary
    {A B n : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [CStarAlgebra B]
    [Fintype n] [DecidableEq n] (π : A →⋆ₐ[ℂ] B) {U : Matrix n n A}
    (hU : U ∈ unitary (Matrix n n A)) (i j : n) : ‖π (U i j)‖ ≤ 1 := by
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  let V := CStarMatrix.ofMatrixStarAlgEquiv (U.map π.toRingHom)
  have hV : V ∈ unitary (CStarMatrix n n B) :=
    Unitary.map_mem CStarMatrix.ofMatrixStarAlgEquiv
      (Matrix.map_mem_unitary π.toRingHom (map_star π) hU)
  have hentry : ‖V i j‖ ≤ 1 :=
    CStarMatrix.norm_entry_le_norm.trans (CStarRing.norm_le_one_of_mem_unitary hV)
  simpa [V, ← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv] using hentry

open Matrix

namespace CStarMatrix

section Comp

variable (R m n A : Type*) [Fintype m] [Fintype n] [AddCommMonoid A] [Mul A] [Star A] [SMul R A]

/-- An `m × m` matrix of `n × n` matrices is an `(m × n) × (m × n)` matrix: `Matrix.comp` as a
star algebra isomorphism of C⋆-matrices. Multiplication of C⋆-matrices is multiplication of the
underlying matrices, so it is preserved by `Matrix.compRingEquiv`. -/
def compStarAlgEquiv :
    CStarMatrix m m (CStarMatrix n n A) ≃⋆ₐ[R] CStarMatrix (m × n) (m × n) A where
  toFun M := ofMatrix (Matrix.comp m m n n A M)
  invFun M := (Matrix.comp m m n n A).symm (ofMatrix.symm M)
  left_inv := (Matrix.comp m m n n A).left_inv
  right_inv := (Matrix.comp m m n n A).right_inv
  map_add' _ _ := rfl
  map_mul' := (Matrix.compRingEquiv m n A).map_mul
  map_smul' _ _ := rfl
  map_star' M := by
    ext ⟨i, k⟩ ⟨j, l⟩
    -- `Matrix.comp` takes a `Matrix` of `Matrix`es, so `Matrix.comp_apply` does not rewrite it at
    -- the C⋆-matrix `star M`; `change` reads both entries through the definition of `comp`.
    change (star M) i j k l = star (M j i l k)
    simp only [CStarMatrix.star_apply]

variable {R m n A}

@[simp]
theorem compStarAlgEquiv_apply (M : CStarMatrix m m (CStarMatrix n n A)) (i j : m × n) :
    compStarAlgEquiv R m n A M i j = M i.1 j.1 i.2 j.2 :=
  (rfl)

@[simp]
theorem compStarAlgEquiv_symm_apply (M : CStarMatrix (m × n) (m × n) A) (i j : m) (k l : n) :
    (compStarAlgEquiv R m n A).symm M i j k l = M (i, k) (j, l) :=
  (rfl)

/-- Applying a map entrywise commutes with `compStarAlgEquiv`. -/
theorem compStarAlgEquiv_map {B : Type*} [AddCommMonoid B] [Mul B] [Star B] [SMul R B]
    (M : CStarMatrix m m (CStarMatrix n n A)) (f : A → B) :
    compStarAlgEquiv R m n B (M.map (·.map f)) = (compStarAlgEquiv R m n A M).map f :=
  (rfl)

end Comp

section Pi

variable (R m : Type*) {ι : Type*} (B : ι → Type*) [Fintype m] [∀ i, AddCommMonoid (B i)]
  [∀ i, Mul (B i)] [∀ i, Star (B i)] [∀ i, SMul R (B i)]

/-- A matrix over a product is the family of its components: `M_m(Π B_i) ≃ Π M_m(B_i)`, as a
star algebra isomorphism of C⋆-matrices (`Matrix.piRingEquiv` with the star structure). -/
def piStarAlgEquiv : CStarMatrix m m (∀ i, B i) ≃⋆ₐ[R] ∀ i, CStarMatrix m m (B i) where
  toFun M i := M.map (· i)
  invFun f := ofMatrix (Matrix.of fun j l i ↦ f i j l)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' := (Matrix.piRingEquiv (n := m) (β := B)).map_mul
  map_smul' _ _ := rfl
  map_star' M := by
    ext i j l
    simp [CStarMatrix.star_apply]

variable {R m B}

@[simp]
theorem piStarAlgEquiv_apply (M : CStarMatrix m m (∀ i, B i)) (i : ι) (j l : m) :
    piStarAlgEquiv R m B M i j l = M j l i :=
  (rfl)

@[simp]
theorem piStarAlgEquiv_symm_apply (f : ∀ i, CStarMatrix m m (B i)) (j l : m) (i : ι) :
    (piStarAlgEquiv R m B).symm f j l i = f i j l :=
  (rfl)

end Pi

section Diagonal

variable (R n B : Type*) [Fintype n] [DecidableEq n] [Monoid R] [NonUnitalNonAssocSemiring B]
  [StarAddMonoid B] [DistribMulAction R B]

/-- The diagonal embedding `b ↦ diag(b, …, b)` of `B` in `CStarMatrix n n B`. The operations of
C⋆-matrices are those of the underlying matrices, so each field is the corresponding identity
for `Matrix.diagonal`. -/
def diagonalNonUnitalStarAlgHom : B →⋆ₙₐ[R] CStarMatrix n n B where
  toFun b := ofMatrix (Matrix.diagonal fun _ => b)
  map_smul' c b := congrArg ofMatrix (Matrix.diagonal_smul c fun _ : n => b)
  map_zero' := congrArg ofMatrix Matrix.diagonal_zero
  map_add' a b := congrArg ofMatrix (Matrix.diagonal_add (fun _ : n => a) fun _ => b).symm
  map_mul' a b := congrArg ofMatrix (Matrix.diagonal_mul_diagonal (fun _ : n => a) fun _ => b).symm
  map_star' b := congrArg ofMatrix (Matrix.diagonal_conjTranspose fun _ : n => b).symm

variable {R n B}

@[simp]
theorem diagonalNonUnitalStarAlgHom_apply (b : B) (i j : n) :
    diagonalNonUnitalStarAlgHom R n B b i j = if i = j then b else 0 :=
  Matrix.diagonal_apply ..

end Diagonal

section DiagonalStarAlgHom

variable (R n A : Type*) [Fintype n] [DecidableEq n] [CommSemiring R] [Semiring A] [StarRing A]
  [Algebra R A]

/-- The diagonal embedding `d ↦ diag(d₁, …, dₙ)` of `n → A` in `CStarMatrix n n A`, as a star
algebra homomorphism: `Matrix.diagonalAlgHom` commutes with `star` by
`Matrix.diagonal_conjTranspose`. -/
def diagonalStarAlgHom : (n → A) →⋆ₐ[R] CStarMatrix n n A where
  toAlgHom := Matrix.diagonalAlgHom R
  map_star' d := congrArg ofMatrix (Matrix.diagonal_conjTranspose d).symm

variable {R n A}

@[simp]
theorem diagonalStarAlgHom_apply (d : n → A) (i j : n) :
    diagonalStarAlgHom R n A d i j = if i = j then d i else 0 :=
  Matrix.diagonal_apply ..

end DiagonalStarAlgHom

section Algebraic

variable {n R A : Type*}

/-- Scalars commute past matrix multiplication on the left, as for `Matrix`. -/
instance instIsScalarTowerSelf [Fintype n] [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [IsScalarTower R A A] :
    IsScalarTower R (CStarMatrix n n A) (CStarMatrix n n A) :=
  ⟨fun r M N => smul_mul r M N⟩

/-- Scalars commute past matrix multiplication on the right, as for `Matrix`. -/
instance instSMulCommClassSelf [Fintype n] [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [SMulCommClass R A A] :
    SMulCommClass R (CStarMatrix n n A) (CStarMatrix n n A) :=
  ⟨fun r M N => (mul_smul M r N).symm⟩

/-- Matrices over finite index types with entries in a finite module form a finite module. In
particular `CStarMatrix m n ℂ` is finite-dimensional. -/
instance instModuleFinite {m : Type*} [Finite m] [Finite n] [Semiring R] [AddCommMonoid A]
    [Module R A] [Module.Finite R A] : Module.Finite R (CStarMatrix m n A) :=
  inferInstanceAs (Module.Finite R (m → n → A))

/-- The star algebra equivalence `ofMatrixStarAlgEquiv` is `ofMatrix`. This is not a simp lemma,
since `ofMatrix` is only an equivalence of types: rewriting to it would keep `simp` from using
`map_add`, `map_smul` and `map_mul` for the algebra equivalence. -/
lemma ofMatrixStarAlgEquiv_apply [Fintype n] [SMul ℂ A] [NonUnitalNonAssocSemiring A]
    [StarRing A] (M : Matrix n n A) : ofMatrixStarAlgEquiv M = ofMatrix M :=
  (rfl)

/-- The inverse of the star algebra equivalence `ofMatrixStarAlgEquiv` is `ofMatrix.symm`. -/
@[simp]
lemma ofMatrixStarAlgEquiv_symm_apply [Fintype n] [SMul ℂ A] [NonUnitalNonAssocSemiring A]
    [StarRing A] (M : CStarMatrix n n A) : ofMatrixStarAlgEquiv.symm M = ofMatrix.symm M :=
  (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix respects multiplication. -/
@[simp]
lemma ofMatrix_symm_mul {m k : Type*} [Fintype n] [Mul A] [AddCommMonoid A]
    (M : CStarMatrix m n A) (N : CStarMatrix n k A) :
    ofMatrix.symm (M * N) = ofMatrix.symm M * ofMatrix.symm N := (rfl)

/-- Reading a rectangular C⋆-matrix as an ordinary matrix preserves conjugate transpose. -/
@[simp]
lemma ofMatrix_symm_conjTranspose {m : Type*} [Star A] (M : CStarMatrix m n A) :
    ofMatrix.symm M.conjTranspose = (ofMatrix.symm M)ᴴ := (rfl)

/-- `CStarMatrix.ofMatrix` respects multiplication of rectangular matrices. As in Mathlib's
`CStarMatrix.of_add_of`, the simp-normal form has `ofMatrix` on the outside. -/
@[simp]
lemma of_mul_of {m k : Type*} [Fintype n] [Mul A] [AddCommMonoid A]
    (M : Matrix m n A) (N : Matrix n k A) :
    ofMatrix M * ofMatrix N = ofMatrix (M * N) := (rfl)

/-- `CStarMatrix.ofMatrix` preserves the conjugate transpose of rectangular matrices. The
simp-normal form has `ofMatrix` on the outside. -/
@[simp]
lemma conjTranspose_of {m : Type*} [Star A] (M : Matrix m n A) :
    (ofMatrix M).conjTranspose = ofMatrix Mᴴ := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix sends `star` to the conjugate transpose. -/
@[simp]
lemma ofMatrix_symm_star [Star A] (M : CStarMatrix n n A) :
    ofMatrix.symm (star M) = (ofMatrix.symm M)ᴴ := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix sends `0` to `0`. -/
@[simp]
lemma ofMatrix_symm_zero {m : Type*} [Zero A] : ofMatrix.symm (0 : CStarMatrix m n A) = 0 := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix sends `1` to `1`. -/
@[simp]
lemma ofMatrix_symm_one [DecidableEq n] [Zero A] [One A] :
    ofMatrix.symm (1 : CStarMatrix n n A) = 1 := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix respects addition. -/
@[simp]
lemma ofMatrix_symm_add [Add A] (M N : CStarMatrix n n A) :
    ofMatrix.symm (M + N) = ofMatrix.symm M + ofMatrix.symm N := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix respects negation. -/
@[simp]
lemma ofMatrix_symm_neg [Neg A] (M : CStarMatrix n n A) :
    ofMatrix.symm (-M) = -ofMatrix.symm M := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix respects subtraction. -/
@[simp]
lemma ofMatrix_symm_sub [Sub A] (M N : CStarMatrix n n A) :
    ofMatrix.symm (M - N) = ofMatrix.symm M - ofMatrix.symm N := (rfl)

/-- Reading a C⋆-matrix as an ordinary matrix respects scalar multiplication. -/
@[simp]
lemma ofMatrix_symm_smul {m : Type*} [SMul R A] (r : R) (M : CStarMatrix m n A) :
    ofMatrix.symm (r • M) = r • ofMatrix.symm M := (rfl)

/-- Reading the entrywise nonunital star-algebra homomorphism as an ordinary matrix applies
its underlying star-ring homomorphism to each entry. -/
@[simp↓]
lemma ofMatrix_symm_mapₙₐ {B : Type*} [Fintype n] [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [Star A]
    [NonUnitalNonAssocSemiring B] [Module R B] [Star B]
    (f : A →⋆ₙₐ[R] B) (M : CStarMatrix n n A) :
    ofMatrix.symm (mapₙₐ f M) = (ofMatrix.symm M).map (NonUnitalStarRingHom.ofClass f) :=
  (rfl)

/-- Applying maps entrywise preserves exactness: if `f` and `g` are exact, so are the entrywise
maps `M ↦ M.map f` and `M ↦ M.map g`. -/
theorem exact_map {m B C : Type*} [Zero C] {f : A → B} {g : B → C} (h : Function.Exact f g) :
    Function.Exact (fun M : CStarMatrix m n A ↦ M.map f)
      (fun M : CStarMatrix m n B ↦ M.map g) :=
  -- A `CStarMatrix` is a function of two indices, on which `CStarMatrix.map` is `Pi.map` twice.
  Function.Exact.piMap fun _ ↦ Function.Exact.piMap fun _ ↦ h

/-- Applying star homomorphisms entrywise preserves exactness: if `φ` and `ψ` are exact, so are
`CStarMatrix.mapₙₐ φ` and `CStarMatrix.mapₙₐ ψ`. -/
theorem exact_mapₙₐ {B C : Type*} [Fintype n] [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [Star A]
    [NonUnitalNonAssocSemiring B] [Module R B] [Star B]
    [NonUnitalNonAssocSemiring C] [Module R C] [Star C]
    {φ : A →⋆ₙₐ[R] B} {ψ : B →⋆ₙₐ[R] C} (h : Function.Exact φ ψ) :
    Function.Exact (mapₙₐ (n := n) φ) (mapₙₐ (n := n) ψ) := by
  convert exact_map (m := n) (n := n) h using 1 <;>
    exact funext fun M ↦ CStarMatrix.ext fun i j ↦ by simp [map_apply]

/-- `ofMatrix` commutes with applying a function entrywise. -/
@[simp]
lemma ofMatrix_map {m B : Type*} (M : Matrix m n A) (f : A → B) :
    ofMatrix (M.map f) = (ofMatrix M).map f := (rfl)

/-- `CStarMatrix.ofMatrixₗ` is `CStarMatrix.ofMatrix`. -/
@[simp]
lemma ofMatrixₗ_apply {m : Type*} [AddCommMonoid A] [Semiring R] [Module R A]
    (M : Matrix m n A) : ofMatrixₗ (R := R) M = ofMatrix M := (rfl)

/-- The inverse of `CStarMatrix.ofMatrixₗ` is the inverse of `CStarMatrix.ofMatrix`. -/
@[simp]
lemma ofMatrixₗ_symm_apply {m : Type*} [AddCommMonoid A] [Semiring R] [Module R A]
    (M : CStarMatrix m n A) : (ofMatrixₗ (R := R)).symm M = ofMatrix.symm M := (rfl)

/-- Reading a finite sum of C⋆-matrices as an ordinary matrix distributes over the sum. -/
@[simp]
lemma ofMatrix_symm_sum {m α : Type*} [AddCommMonoid A] (s : Finset α)
    (f : α → CStarMatrix m n A) :
    ofMatrix.symm (∑ x ∈ s, f x) = ∑ x ∈ s, ofMatrix.symm (f x) := by
  simpa only [ofMatrixₗ_symm_apply] using map_sum (ofMatrixₗ (R := ℕ)).symm f s

/-- Rectangular matrix multiplication is associative. -/
lemma mul_assoc_rectangular {m k l : Type*} [Fintype n] [Fintype k] [NonUnitalSemiring A]
    (M : CStarMatrix m n A) (N : CStarMatrix n k A) (P : CStarMatrix k l A) :
    (M * N) * P = M * (N * P) := by
  apply ofMatrix.symm.injective
  simp only [ofMatrix_symm_mul, Matrix.mul_assoc]

/-- Conjugate transpose reverses rectangular multiplication. -/
@[simp]
lemma conjTranspose_mul {m k : Type*} [Fintype n] [NonUnitalNonAssocSemiring A] [StarRing A]
    (M : CStarMatrix m n A) (N : CStarMatrix n k A) :
    (M * N).conjTranspose = N.conjTranspose * M.conjTranspose := by
  apply ofMatrix.symm.injective
  simp only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose, Matrix.conjTranspose_mul]

/-- Conjugate transpose of rectangular matrices is involutive. -/
@[simp]
lemma conjTranspose_conjTranspose {m : Type*} [InvolutiveStar A] (M : CStarMatrix m n A) :
    M.conjTranspose.conjTranspose = M := by
  apply ofMatrix.symm.injective
  simp only [ofMatrix_symm_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- A C⋆-matrix is a star projection exactly when the underlying matrix is. -/
@[simp]
lemma isStarProjection_ofMatrix_symm_iff [Fintype n] [NonUnitalSemiring A] [StarRing A]
    {M : CStarMatrix n n A} : IsStarProjection (ofMatrix.symm M) ↔ IsStarProjection M := by
  have h₁ : ofMatrix.symm M * ofMatrix.symm M = ofMatrix.symm M ↔ M * M = M := by
    rw [← ofMatrix_symm_mul, ofMatrix.symm.injective.eq_iff]
  have h₂ : star (ofMatrix.symm M) = ofMatrix.symm M ↔ star M = M := by
    rw [Matrix.star_eq_conjTranspose, ← ofMatrix_symm_star, ofMatrix.symm.injective.eq_iff]
  simp only [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, h₁, h₂]

/-- A matrix is a star projection exactly when it is one as a C⋆-matrix. -/
@[simp]
lemma isStarProjection_ofMatrix_iff [Fintype n] [NonUnitalSemiring A] [StarRing A]
    {M : Matrix n n A} : IsStarProjection (ofMatrix M) ↔ IsStarProjection M := by
  rw [← isStarProjection_ofMatrix_symm_iff, Equiv.symm_apply_apply]

/-- An element `v` of `CStarMatrix n n A` with `v⋆v = p` and `vv⋆ = q` makes the underlying
matrices of the projections `p` and `q` Murray–von Neumann equivalent. -/
theorem isMurrayVonNeumannEquivalent_of_star_mul_self_eq [Fintype n] [NonUnitalSemiring A]
    [StarRing A] {p q v : CStarMatrix n n A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h₁ : star v * v = p) (h₂ : v * star v = q) :
    Matrix.IsMurrayVonNeumannEquivalent (ofMatrix.symm p) (ofMatrix.symm q) :=
  ⟨isStarProjection_ofMatrix_symm_iff.2 hp, isStarProjection_ofMatrix_symm_iff.2 hq,
    ofMatrix.symm v, by rw [← ofMatrix_symm_star, ← ofMatrix_symm_mul, h₁],
    by rw [← ofMatrix_symm_star, ← ofMatrix_symm_mul, h₂]⟩

/-- A matrix is self-adjoint exactly when it is self-adjoint as a C⋆-matrix. -/
@[simp]
lemma isSelfAdjoint_ofMatrix_iff [Star A] {M : Matrix n n A} :
    IsSelfAdjoint (ofMatrix M) ↔ IsSelfAdjoint M :=
  Iff.rfl

/-- A C⋆-matrix is self-adjoint exactly when the underlying matrix is. -/
@[simp]
lemma isSelfAdjoint_ofMatrix_symm_iff [Star A] {M : CStarMatrix n n A} :
    IsSelfAdjoint (ofMatrix.symm M) ↔ IsSelfAdjoint M :=
  Iff.rfl

/-- A matrix is unitary exactly when it is unitary as a C⋆-matrix. -/
@[simp]
lemma ofMatrix_mem_unitary_iff [Fintype n] [DecidableEq n] [Semiring A] [StarRing A]
    {M : Matrix n n A} : ofMatrix M ∈ unitary (CStarMatrix n n A) ↔ M ∈ unitary (Matrix n n A) :=
  Iff.rfl

/-- A C⋆-matrix is unitary exactly when the underlying matrix is. -/
@[simp]
lemma ofMatrix_symm_mem_unitary_iff [Fintype n] [DecidableEq n] [Semiring A] [StarRing A]
    {M : CStarMatrix n n A} :
    ofMatrix.symm M ∈ unitary (Matrix n n A) ↔ M ∈ unitary (CStarMatrix n n A) :=
  Iff.rfl

/-- Over a star-ordered ring with proper star, a rectangular matrix whose initial Gram matrix is
an idempotent `p` is supported on `p`. -/
lemma mul_eq_self_of_conjTranspose_mul_eq {m : Type*} [Fintype m] [Fintype n] [NonUnitalRing A]
    [StarRing A] [PartialOrder A] [StarOrderedRing A] [IsProperStar A] {p : CStarMatrix m m A}
    (v : CStarMatrix n m A) (hp : IsIdempotentElem p) (hv : v.conjTranspose * v = p) :
    v * p = v := by
  have hp' : IsIdempotentElem (v.conjTranspose * v) := by
    rw [hv]
    exact hp
  have hpM := congrArg ofMatrix.symm hp'.eq
  simp only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose] at hpM
  have h := Matrix.mul_conjTranspose_mul_self_of_isIdempotentElem (ofMatrix.symm v) hpM
  rw [← hv]
  apply ofMatrix.symm.injective
  simpa only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose, Matrix.mul_assoc] using h

/-- Entries of a finite sum of C⋆-matrices are the sums of the entries. -/
theorem sum_apply {m : Type*} [AddCommMonoid A] {ι : Type*} (s : Finset ι)
    (f : ι → CStarMatrix m n A) (i : m) (j : n) : (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j :=
  Matrix.sum_apply i j s f

/-- The entry of the `1 × 1` C⋆-matrix associated to `a`. -/
@[simp]
theorem toOneByOne_apply [Unique n] [Semiring R] [AddCommMonoid A] [Mul A] [Star A] [Module R A]
    (a : A) (i j : n) : toOneByOne n R A a i j = a :=
  rfl

/-- The entries of a reindexed C⋆-matrix. Mathlib's `CStarMatrix.reindexₐ_apply` has right-hand
side `Matrix.reindex e e M i j` with `M` a `CStarMatrix`, which is not type-correct at instance
transparency, so neither `simp` nor `rw` can continue from it to `Matrix.reindex_apply`; this
states the entry directly, and `simp` tries it first. -/
@[simp high]
theorem reindexₐ_apply_apply {m : Type*} [Fintype m] [Fintype n] [Semiring R] [AddCommMonoid A]
    [Mul A] [Star A] [Module R A] (e : m ≃ n) (M : CStarMatrix m m A) (i j : n) :
    reindexₐ R A e M i j = M (e.symm i) (e.symm j) :=
  (rfl)

variable (R) in
/-- The transpose of C⋆-matrices, as a linear map. -/
def transposeₗ {m : Type*} [Semiring R] [AddCommMonoid A] [Module R A] :
    CStarMatrix m n A →ₗ[R] CStarMatrix n m A where
  toFun M := M.transpose
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem transposeₗ_apply {m : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (M : CStarMatrix m n A) : transposeₗ R M = M.transpose :=
  (rfl)

/-- Applying a map entrywise commutes with `reindexₐ`. -/
theorem reindexₐ_map {m B : Type*} [Fintype m] [Fintype n] [Semiring R] [AddCommMonoid A] [Mul A]
    [Star A] [Module R A] [AddCommMonoid B] [Mul B] [Star B] [Module R B] (e : m ≃ n)
    (M : CStarMatrix m m A) (f : A → B) :
    reindexₐ R B e (M.map f) = (reindexₐ R A e M).map f :=
  (rfl)

/-- Applying the zero linear map to every entry gives the zero matrix. -/
@[simp]
theorem map_zero_linearMap {m B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (M : CStarMatrix m n A) : M.map ⇑(0 : A →ₗ[R] B) = 0 := by
  ext
  simp [zero_apply]

/-- Applying a sum of linear maps to every entry gives the sum of the entrywise images. -/
theorem map_add_linearMap {m B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (M : CStarMatrix m n A) (f g : A →ₗ[R] B) :
    M.map ⇑(f + g) = M.map f + M.map g := by
  ext
  simp [add_apply]

/-- Applying a scalar multiple of a linear map to every entry gives the scalar multiple of the
entrywise image. -/
theorem map_smul_linearMap {m B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (M : CStarMatrix m n A) (c : R) (f : A →ₗ[R] B) :
    M.map ⇑(c • f) = c • M.map f := by
  ext
  simp [smul_apply]

end Algebraic

section BlockDiagonal

variable {ι : Type*} [DecidableEq ι] {n : ι → Type*} [∀ i, Fintype (n i)]

section NonUnital

variable {R B : Type*} [Monoid R] [NonUnitalNonAssocSemiring B] [StarAddMonoid B]
  [DistribMulAction R B]

variable (R B) in
/-- The corner embedding `x ↦ diag(0, …, x, …, 0)` of `CStarMatrix (n i) (n i) B` as the `i`-th
diagonal block of `CStarMatrix (Σ i, n i) (Σ i, n i) B`, as a non-unital star algebra
homomorphism. -/
def blockDiagonalSingle [Fintype ι] (i : ι) :
    CStarMatrix (n i) (n i) B →⋆ₙₐ[R] CStarMatrix (Σ i, n i) (Σ i, n i) B where
  toFun x := ofMatrix (Matrix.blockDiagonal' (Pi.single i (ofMatrix.symm x)))
  map_smul' c x := ofMatrix.symm.injective <| by
    simp [Pi.single_smul, Matrix.blockDiagonal'_smul]
  map_zero' := ofMatrix.symm.injective <| by simp
  map_add' x y := ofMatrix.symm.injective <| by simp [Pi.single_add, Matrix.blockDiagonal'_add]
  map_mul' x y := ofMatrix.symm.injective <| by
    simp only [Equiv.symm_apply_apply, ofMatrix_symm_mul, ← Matrix.blockDiagonal'_mul]
    exact congrArg _ (Pi.single_mul i _ _)
  map_star' x := ofMatrix.symm.injective <| by
    simp only [Equiv.symm_apply_apply, ofMatrix_symm_star, Matrix.blockDiagonal'_conjTranspose]
    congr 1
    ext j : 1
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- The corner embedding places `x` as the block `i` of a block-diagonal matrix. -/
theorem blockDiagonalSingle_apply [Fintype ι] (i : ι) (x : CStarMatrix (n i) (n i) B) :
    blockDiagonalSingle R B i x =
      ofMatrix (Matrix.blockDiagonal' (Pi.single i (ofMatrix.symm x))) :=
  (rfl)

/-- The block `i` of the corner embedding at `i` is `x`. -/
@[simp]
theorem blockDiagonalSingle_apply_same [Fintype ι] (i : ι) (x : CStarMatrix (n i) (n i) B)
    (j k : n i) : blockDiagonalSingle R B i x ⟨i, j⟩ ⟨i, k⟩ = x j k := by
  simp [blockDiagonalSingle_apply, ofMatrix_apply, Matrix.blockDiagonal'_apply_eq]

/-- The corner embedding at `i` vanishes on the diagonal blocks `j ≠ i`. -/
@[simp]
theorem blockDiagonalSingle_apply_diag_of_ne [Fintype ι] {i j : ι} (h : j ≠ i)
    (x : CStarMatrix (n i) (n i) B) (p q : n j) :
    blockDiagonalSingle R B i x ⟨j, p⟩ ⟨j, q⟩ = 0 := by
  simp [blockDiagonalSingle_apply, ofMatrix_apply, Matrix.blockDiagonal'_apply_eq, h]

/-- The corner embedding vanishes off the diagonal blocks. -/
theorem blockDiagonalSingle_apply_ne [Fintype ι] (i : ι) (x : CStarMatrix (n i) (n i) B)
    {j j' : ι} (p : n j) (q : n j') (h : j ≠ j') :
    blockDiagonalSingle R B i x ⟨j, p⟩ ⟨j', q⟩ = 0 := by
  rw [blockDiagonalSingle_apply, ofMatrix_apply, Matrix.blockDiagonal'_apply_ne _ p q h]

/-- Corner embeddings at distinct blocks are orthogonal. -/
theorem blockDiagonalSingle_mul_of_ne [Fintype ι] {i j : ι} (h : i ≠ j)
    (x : CStarMatrix (n i) (n i) B) (y : CStarMatrix (n j) (n j) B) :
    blockDiagonalSingle R B i x * blockDiagonalSingle R B j y = 0 := by
  apply ofMatrix.symm.injective
  rw [blockDiagonalSingle_apply, blockDiagonalSingle_apply, ofMatrix_symm_mul, ofMatrix_symm_zero,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_zero]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp [h]
  · simp [hk]

/-- A block-diagonal matrix is the sum of its corner embeddings. -/
theorem sum_blockDiagonalSingle [Fintype ι] (x : ∀ i, CStarMatrix (n i) (n i) B) :
    ∑ i, blockDiagonalSingle R B i (x i) =
      ofMatrix (Matrix.blockDiagonal' fun i => ofMatrix.symm (x i)) := by
  rw [← Finset.univ_sum_single fun i => ofMatrix.symm (x i)]
  -- `ofMatrix` is the identity equivalence, so this is additivity of `Matrix.blockDiagonal'`.
  exact (map_sum (Matrix.blockDiagonal'AddMonoidHom n n B) _ _).symm

variable (R B) in
/-- The **block-diagonal embedding** `x ↦ diag(x_i)` of `Π i, CStarMatrix (n i) (n i) B` into
`CStarMatrix (Σ i, n i) (Σ i, n i) B`, as a non-unital star algebra homomorphism: the
C⋆-matrix form of `Matrix.blockDiagonal'RingHom`. -/
def blockDiagonalNonUnitalStarAlgHom [Fintype ι] :
    (Π i, CStarMatrix (n i) (n i) B) →⋆ₙₐ[R] CStarMatrix (Σ i, n i) (Σ i, n i) B where
  toFun x := ofMatrix (Matrix.blockDiagonal' fun i => ofMatrix.symm (x i))
  -- each law is the corresponding law of `Matrix.blockDiagonal'`, applied blockwise
  map_smul' c x := ofMatrix.symm.injective <| by
    simp only [Pi.smul_apply, ofMatrix_symm_smul, Equiv.symm_apply_apply, MonoidHom.id_apply,
      ← Pi.smul_def, Matrix.blockDiagonal'_smul]
  map_zero' := ofMatrix.symm.injective <| by
    simp only [Pi.zero_apply, ofMatrix_symm_zero, Equiv.symm_apply_apply, ← Pi.zero_def,
      Matrix.blockDiagonal'_zero]
  map_add' x y := ofMatrix.symm.injective <| by
    simp only [Pi.add_apply, ofMatrix_symm_add, Equiv.symm_apply_apply, ← Pi.add_def,
      Matrix.blockDiagonal'_add]
  map_mul' x y := ofMatrix.symm.injective <| by
    simp only [Pi.mul_apply, ofMatrix_symm_mul, Equiv.symm_apply_apply, ← Pi.mul_def]
    -- `exact`, not `simp`: the blockwise products come from the rectangular `Matrix` product
    exact Matrix.blockDiagonal'_mul _ _
  map_star' x := ofMatrix.symm.injective <| by
    simp only [Pi.star_apply, ofMatrix_symm_star, Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_conjTranspose]

/-- The block-diagonal embedding sends `x` to the block-diagonal matrix with blocks `x i`. -/
@[simp]
theorem blockDiagonalNonUnitalStarAlgHom_apply [Fintype ι] (x : Π i, CStarMatrix (n i) (n i) B) :
    blockDiagonalNonUnitalStarAlgHom R B x =
      ofMatrix (Matrix.blockDiagonal' fun i => ofMatrix.symm (x i)) :=
  (rfl)

/-- The block-diagonal embedding is injective. -/
theorem blockDiagonalNonUnitalStarAlgHom_injective [Fintype ι] :
    Function.Injective (blockDiagonalNonUnitalStarAlgHom R B (n := n)) := fun _ _ h =>
  funext fun i => ofMatrix.symm.injective <|
    congrFun (Matrix.blockDiagonal'_injective (ofMatrix.injective h)) i

end NonUnital

/-- The identity matrix is the sum of the corner embeddings of the identity matrices. -/
theorem sum_blockDiagonalSingle_one [Fintype ι] [∀ i, DecidableEq (n i)] (R : Type*)
    {B : Type*} [Monoid R] [NonAssocSemiring B] [StarAddMonoid B] [DistribMulAction R B] :
    ∑ i, blockDiagonalSingle R B i (1 : CStarMatrix (n i) (n i) B) = 1 := by
  apply ofMatrix.symm.injective
  simp only [sum_blockDiagonalSingle, Equiv.symm_apply_apply, ofMatrix_symm_one]
  rw [← Pi.one_def, Matrix.blockDiagonal'_one]

end BlockDiagonal

/-- Square matrices over a simple ring form a simple ring: their two-sided ideals are the matrices
over the two-sided ideals of the coefficient ring. -/
instance instIsSimpleRing {n A : Type*} [Fintype n] [Nonempty n] [Ring A] [IsSimpleRing A] :
    IsSimpleRing (CStarMatrix n n A) :=
  inferInstanceAs (IsSimpleRing (Matrix n n A))

/-- A matrix space over a separable C⋆-algebra with finite index types is separable. -/
instance instSeparableSpace {m n A : Type*} [Finite m] [Finite n] [NonUnitalCStarAlgebra A]
    [TopologicalSpace.SeparableSpace A] :
    TopologicalSpace.SeparableSpace (CStarMatrix m n A) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace (m → n → A))

variable {n A : Type*} [Fintype n] [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! The real continuous functional calculus of the C⋆-algebra `CStarMatrix n n A` is not found by
instance search, because the real scalar action on `CStarMatrix n n A` is the entrywise one rather
than the restriction of the complex action through which the general C⋆-algebra instances are
stated. The two actions agree definitionally, so we register the instances directly. -/

instance instNonUnitalContinuousFunctionalCalculusReal :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix n n A) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

instance instNonnegSpectrumClassReal : NonnegSpectrumClass ℝ (CStarMatrix n n A) :=
  inferInstance

/-- The diagonal matrix `diag(a, …, a)` has norm at most `‖a‖`. -/
theorem norm_diagonalNonUnitalStarAlgHom_le [DecidableEq n] (a : A) :
    ‖diagonalNonUnitalStarAlgHom ℂ n A a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le _ a

/-- The `1 × 1` C⋆-matrix associated to `a` has norm `‖a‖`. -/
@[simp]
theorem norm_toOneByOne {ι : Type*} [Unique ι] (a : A) : ‖toOneByOne ι ℂ A a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (toOneByOne ι ℂ A) a

omit [PartialOrder A] [StarOrderedRing A] in
/-- The entrywise image of the `1 × 1` C⋆-matrix `[a]` under a linear map `φ` has norm
`‖φ a‖`. -/
@[simp]
theorem norm_map_toOneByOne_linearMap {ι B : Type*} [Unique ι] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (a : A) (φ : A →ₗ[ℂ] B) :
    ‖(toOneByOne ι ℂ A a).map φ‖ = ‖φ a‖ := by
  have hmap : (toOneByOne ι ℂ A a).map φ = toOneByOne ι ℂ B (φ a) := by
    ext
    simp
  rw [hmap, norm_toOneByOne]

section DiagonalNorm

open WithCStarModule CStarModule

variable {n A : Type*} [Fintype n] [DecidableEq n] [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A]

/-- A diagonal matrix over a C⋆-algebra has norm the largest norm of its diagonal entries: the
diagonal matrices form a copy of `Aⁿ` with the sup norm. -/
theorem norm_ofMatrix_diagonal (d : n → A) : ‖ofMatrix (diagonal d)‖ = ‖d‖ := by
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · rw [norm_def]
    refine (toCLM (ofMatrix (diagonal d))).opNorm_le_bound (norm_nonneg d) fun v => ?_
    have hv : toCLM (ofMatrix (diagonal d)) v = (equiv A (n → A)).symm fun j => v j * d j := by
      simp [toCLM_apply_eq_sum, diagonal_apply]
    rw [hv, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_eq A (x := v),
      norm_sq_eq A (x := (equiv A (n → A)).symm _), pi_inner, pi_inner]
    simp only [equiv_symm_pi_apply, inner_def]
    -- Each term `vⱼ dⱼ (vⱼ dⱼ)⋆` is the conjugate of `dⱼ dⱼ⋆ ≤ ‖d‖²` by `vⱼ`.
    calc ‖∑ j, v j * d j * star (v j * d j)‖ ≤ ‖∑ j, ‖d‖ ^ 2 • (v j * star (v j))‖ := by
          refine CStarAlgebra.norm_le_norm_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_)
            (Finset.sum_nonneg fun j _ => mul_star_self_nonneg _)
          calc v j * d j * star (v j * d j) = v j * (d j * star (d j)) * star (v j) := by
                simp [star_mul, mul_assoc]
            _ ≤ ‖d j * star (d j)‖ • (v j * star (v j)) :=
                CStarAlgebra.star_right_conjugate_le_norm_smul _ _
            _ ≤ ‖d‖ ^ 2 • (v j * star (v j)) := by
                refine smul_le_smul_of_nonneg_right ?_ (mul_star_self_nonneg _)
                rw [CStarRing.norm_self_mul_star, ← sq]
                exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm d j) 2
      _ = ‖d‖ ^ 2 * ‖∑ j, v j * star (v j)‖ := by
          rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (by positivity)]
  · simpa using norm_entry_le_norm (M := ofMatrix (diagonal d)) (i := i) (j := i)

/-- A `2 × 2` diagonal matrix `diag(a, b)` over a C⋆-algebra has norm `max ‖a‖ ‖b‖`. -/
theorem norm_ofMatrix_diagonal_fin_two (a b : A) :
    ‖ofMatrix (diagonal ![a, b])‖ = max ‖a‖ ‖b‖ := by
  rw [norm_ofMatrix_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    (max_le (norm_le_pi_norm ![a, b] 0) (norm_le_pi_norm ![a, b] 1))
  fin_cases i <;> simp

/-- A block-diagonal matrix over a C⋆-algebra has norm the largest norm of its diagonal blocks:
`‖diag(x_i)‖ = maxᵢ ‖x_i‖`, the sup norm of `x`, since the block-diagonal embedding is an injective
star homomorphism of C⋆-algebras. -/
theorem norm_ofMatrix_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ i, Fintype (n i)] (x : Π i, CStarMatrix (n i) (n i) A) :
    ‖ofMatrix (Matrix.blockDiagonal' fun i => ofMatrix.symm (x i))‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map _ (blockDiagonalNonUnitalStarAlgHom_injective (R := ℂ) (B := A)) x

end DiagonalNorm

/-- The inverse of `CStarMatrix.ofMatrixL` agrees with `CStarMatrix.ofMatrix.symm`. -/
@[simp]
lemma ofMatrixL_symm_apply {m n A : Type*} [NonUnitalCStarAlgebra A] (M : CStarMatrix m n A) :
    ofMatrixL.symm M = ofMatrix.symm M :=
  ofMatrixL.symm_apply_eq.mpr <| by rw [← ofMatrix_eq_ofMatrixL, Equiv.apply_symm_apply]

/-- The matrix trace on `CStarMatrix n n A` is invariant under unitary conjugation. -/
theorem trace_ofMatrix_symm_unitary_conj {n A : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring A] [StarRing A] {u : CStarMatrix n n A}
    (hu : u ∈ unitary (CStarMatrix n n A)) (x : CStarMatrix n n A) :
    Matrix.trace (ofMatrix.symm (u * x * star u)) = Matrix.trace (ofMatrix.symm x) := by
  rw [ofMatrix_symm_mul, ofMatrix_symm_mul, ofMatrix_symm_star, Matrix.trace_mul_cycle,
    ← ofMatrix_symm_star, ← ofMatrix_symm_mul, Unitary.star_mul_self_of_mem hu,
    ofMatrix_symm_one, Matrix.one_mul]

/-- The matrix trace `x ↦ Matrix.trace (ofMatrix.symm x)` on `CStarMatrix n n A` is continuous. -/
@[continuity, fun_prop]
theorem continuous_trace_ofMatrix_symm {n A : Type*} [Fintype n] [NonUnitalCStarAlgebra A] :
    Continuous fun x : CStarMatrix n n A ↦ Matrix.trace (ofMatrix.symm x) := by
  simpa only [← ofMatrixL_symm_apply] using ofMatrixL.symm.continuous.matrix_trace

end CStarMatrix

namespace Matrix.GeneralLinearGroup

variable {n A : Type*} [Fintype n] [DecidableEq n] [CStarAlgebra A]

/-- Invertible matrices over a unital C⋆-algebra `A` are the invertible elements of the
C⋆-algebra `CStarMatrix n n A`, as an isomorphism of topological groups. -/
noncomputable def toCStarMatrixUnits : GL n A ≃ₜ* (CStarMatrix n n A)ˣ :=
  Units.mapContinuousMulEquiv
    { CStarMatrix.ofMatrixRingEquiv.toMulEquiv with
      continuous_toFun := CStarMatrix.ofMatrixL.continuous
      continuous_invFun := CStarMatrix.ofMatrixL.symm.continuous }

@[simp]
theorem coe_toCStarMatrixUnits (u : GL n A) :
    (toCStarMatrixUnits u : CStarMatrix n n A) = CStarMatrix.ofMatrix (u : Matrix n n A) :=
  (rfl)

@[simp]
theorem coe_toCStarMatrixUnits_symm (u : (CStarMatrix n n A)ˣ) :
    (toCStarMatrixUnits.symm u : Matrix n n A) =
      CStarMatrix.ofMatrix.symm (u : CStarMatrix n n A) :=
  (rfl)

end Matrix.GeneralLinearGroup

namespace Matrix

variable {n A : Type*} [Fintype n] [DecidableEq n] [CStarAlgebra A]

/-- Unitary matrices over a unital C⋆-algebra `A` are the unitaries of the C⋆-algebra
`CStarMatrix n n A`, as a homeomorphism. -/
noncomputable def toCStarMatrixUnitary : unitary (Matrix n n A) ≃ₜ unitary (CStarMatrix n n A) where
  toFun w := ⟨CStarMatrix.ofMatrix w, CStarMatrix.ofMatrix_mem_unitary_iff.2 w.prop⟩
  invFun w := ⟨CStarMatrix.ofMatrix.symm w, CStarMatrix.ofMatrix_symm_mem_unitary_iff.2 w.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (CStarMatrix.ofMatrixL.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (CStarMatrix.ofMatrixL.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- The C⋆-matrix underlying the image of a unitary matrix is the matrix itself. -/
@[simp]
theorem coe_toCStarMatrixUnitary (w : unitary (Matrix n n A)) :
    (toCStarMatrixUnitary w : CStarMatrix n n A) = CStarMatrix.ofMatrix (w : Matrix n n A) :=
  (rfl)

/-- The matrix underlying the preimage of a unitary C⋆-matrix is the C⋆-matrix itself. -/
@[simp]
theorem coe_toCStarMatrixUnitary_symm (w : unitary (CStarMatrix n n A)) :
    (toCStarMatrixUnitary.symm w : Matrix n n A) =
      CStarMatrix.ofMatrix.symm (w : CStarMatrix n n A) :=
  (rfl)

end Matrix
