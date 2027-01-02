/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Logic.Equiv.Prod
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The realification of a matrix over an RCLike field

An `m × n` matrix `A` over an `RCLike` field induces an `ℝ`-linear map, and splitting its entries
into real and imaginary parts gives the real `(m ⊕ m) × (n ⊕ n)` matrix

`Matrix.realify A = !![Re A, -Im A; Im A, Re A]`,

the *realification* of `A`. It is additive and multiplicative and turns the conjugate transpose
into the transpose, so it carries Hermitian matrices to symmetric ones and `*`-congruence to
congruence. This is what lets real quadratic-form theory be applied to Hermitian forms.

Realification is injective, so on square matrices it is an embedding of `ℝ`-algebras. Its values
commute with the standard alternating matrix `Matrix.J`, the realification of multiplication by
`i` when `𝕜 = ℂ`. A matrix is therefore unitary exactly when its realification is orthogonal, and
exactly when its realification is symplectic.

The determinant formula reuses `LinearMap.det_restrictScalars_eq_normSq` for `𝕜 = ℂ`, expressing
the realification in the real basis induced by `Complex.basisOneI`. A general `RCLike` field is
either `ℝ`, where the realification is block diagonal, or isomorphic to `ℂ` via
`RCLike.complexRingEquiv`.

## Main definitions

* `Matrix.realify`: the real matrix of the `ℝ`-linear map a matrix over `𝕜` induces.
* `Matrix.realifyLinearMap`: realification, as an `ℝ`-linear map.
* `Matrix.realifyAlgHom`: realification of square matrices, as an `ℝ`-algebra homomorphism.
* `Matrix.realifyStarAlgHom`: the same map as a homomorphism of `ℝ`-algebras with involution.
* `Matrix.interleavedRealifyAlgHom`: realification with adjacent real and imaginary coordinates.
* `Matrix.interleavedRealifyAlgHom_injective` and `Matrix.interleavedRealifyAlgHom_apply`:
  injectivity and the entry formula for interleaved realification.
* `Matrix.GeneralLinearGroup.realify`: the injective group homomorphism `GL n 𝕜 →* GL (n ⊕ n) ℝ`
  that realification induces on invertible matrices.
* `TauCeti.realifyReflection`: the reflection of `ℝ^ι ⊕ ℝ^ι` negating the second summand, which
  realises entrywise conjugation as a congruence of realifications.

## Main results

* `Matrix.realify_mul`, `Matrix.realify_one`, `Matrix.realify_add`, `Matrix.realify_smul`:
  realification is real-linear and multiplicative.
* `Matrix.realify_conjTranspose`: the conjugate transpose becomes the transpose.
* `Matrix.IsHermitian.isSymm_realify`: a Hermitian matrix realifies to a symmetric one.
* `Matrix.realify_map_ofReal`: a real matrix realifies to two diagonal copies of itself.
* `Matrix.realify_submatrix`: realification commutes with taking submatrices.
* `Matrix.det_realify`: the real determinant is the squared modulus of the determinant over `𝕜`.
* `Matrix.isUnit_det_realify_iff`, `Matrix.isUnit_realify_iff`: realification preserves and
  reflects invertibility.
* `Matrix.realify_star`, `Matrix.isSelfAdjoint_realify_iff`: on square matrices realification
  commutes with the involutions, so it preserves and reflects self-adjointness.
* `Matrix.GeneralLinearGroup.realify_star`: the same commutation on invertible matrices.
* `Matrix.realify_map_starRingEnd`: entrywise conjugation becomes congruence by the reflection
  `TauCeti.realifyReflection` that negates the imaginary coordinates.
* `Matrix.realify_injective` and `Matrix.realifyAlgHom`: realification is injective, and on square
  matrices it is a homomorphism of `ℝ`-algebras.
* `Matrix.commute_J_realify`: realifications commute with `Matrix.J`.
* `Matrix.realify_smul_one`: the scalar matrix `z • 1` realifies to `re z • 1 + im z • J`.
* `Matrix.realify_mem_orthogonalGroup_iff` and `Matrix.realify_mem_symplecticGroup_iff`: a matrix
  is unitary exactly when its realification is orthogonal, and exactly when it is symplectic.
* `Matrix.GeneralLinearGroup.range_realify_le_GLPos`: the realified `GL(n, 𝕜)` lies in
  `GL⁺(2n, ℝ)`.

## References

* For the interleaved realification used in split solvability: A. W. Knapp,
  *Lie Groups Beyond an Introduction*, first edition (1996), Chapter I, §5,
  Corollary 1.30, p.22.

-/

public section

open scoped Matrix

variable {l m n ι : Type*}

namespace TauCeti

/-- The reflection of `ℝ^ι ⊕ ℝ^ι` negating the second summand, which realises conjugation as a
congruence of realifications. -/
def realifyReflection (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Unfolding `TauCeti.realifyReflection` into its blocks. -/
theorem realifyReflection_def [DecidableEq ι] :
    realifyReflection ι = Matrix.fromBlocks 1 0 0 (-1) :=
  (rfl)

@[simp]
theorem realifyReflection_transpose [DecidableEq ι] :
    (realifyReflection ι)ᵀ = realifyReflection ι := by
  simp [realifyReflection, Matrix.fromBlocks_transpose]

@[simp]
theorem realifyReflection_mul_self [Fintype ι] [DecidableEq ι] :
    realifyReflection ι * realifyReflection ι = 1 := by
  simp [realifyReflection, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]

theorem isUnit_det_realifyReflection [Fintype ι] [DecidableEq ι] :
    IsUnit (realifyReflection ι).det :=
  Matrix.isUnit_det_of_left_inverse realifyReflection_mul_self

/-- The reflection negating the second summand of `ℝ^ι ⊕ ℝ^ι` has determinant `(-1) ^ |ι|`. -/
@[simp]
theorem det_realifyReflection [Fintype ι] [DecidableEq ι] :
    (realifyReflection ι).det = (-1) ^ Fintype.card ι := by
  simp [realifyReflection_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg]

end TauCeti

namespace Matrix

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The realification of a matrix over an `RCLike` field, obtained by splitting its entries into
real and imaginary parts. -/
def realify (A : Matrix m n 𝕜) : Matrix (m ⊕ m) (n ⊕ n) ℝ :=
  fromBlocks (A.map RCLike.re) (-(A.map RCLike.im)) (A.map RCLike.im) (A.map RCLike.re)

@[simp]
theorem realify_apply_inl_inl (A : Matrix m n 𝕜) (i : m) (j : n) :
    A.realify (Sum.inl i) (Sum.inl j) = RCLike.re (A i j) := by simp [realify]

@[simp]
theorem realify_apply_inl_inr (A : Matrix m n 𝕜) (i : m) (j : n) :
    A.realify (Sum.inl i) (Sum.inr j) = -RCLike.im (A i j) := by simp [realify]

@[simp]
theorem realify_apply_inr_inl (A : Matrix m n 𝕜) (i : m) (j : n) :
    A.realify (Sum.inr i) (Sum.inl j) = RCLike.im (A i j) := by simp [realify]

@[simp]
theorem realify_apply_inr_inr (A : Matrix m n 𝕜) (i : m) (j : n) :
    A.realify (Sum.inr i) (Sum.inr j) = RCLike.re (A i j) := by simp [realify]

@[simp]
theorem toBlocks₁₁_realify (A : Matrix m n 𝕜) : A.realify.toBlocks₁₁ = A.map RCLike.re :=
  toBlocks_fromBlocks₁₁ ..

@[simp]
theorem toBlocks₁₂_realify (A : Matrix m n 𝕜) : A.realify.toBlocks₁₂ = -A.map RCLike.im :=
  toBlocks_fromBlocks₁₂ ..

@[simp]
theorem toBlocks₂₁_realify (A : Matrix m n 𝕜) : A.realify.toBlocks₂₁ = A.map RCLike.im :=
  toBlocks_fromBlocks₂₁ ..

@[simp]
theorem toBlocks₂₂_realify (A : Matrix m n 𝕜) : A.realify.toBlocks₂₂ = A.map RCLike.re :=
  toBlocks_fromBlocks₂₂ ..

/-- Realification commutes with taking submatrices. -/
@[simp]
theorem realify_submatrix {l' : Type*} (A : Matrix m n 𝕜) (f : l → m) (g : l' → n) :
    (A.submatrix f g).realify = A.realify.submatrix (Sum.map f f) (Sum.map g g) := by
  ext (i | i) (j | j) <;> simp

@[simp]
theorem realify_zero : (0 : Matrix m n 𝕜).realify = 0 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp

/-- Realification preserves addition. -/
@[simp]
theorem realify_add (A B : Matrix m n 𝕜) :
    (A + B).realify = A.realify + B.realify := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp [add_comm]

@[simp]
theorem realify_neg (A : Matrix m n 𝕜) :
    (-A).realify = -A.realify := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp

/-- Realification commutes with real scalar multiplication. -/
@[simp]
theorem realify_smul (r : ℝ) (A : Matrix m n 𝕜) :
    (r • A).realify = r • A.realify := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [RCLike.smul_re, RCLike.smul_im]

/-- A matrix with real entries realifies to two diagonal copies of itself. -/
@[simp]
theorem realify_map_ofReal (M : Matrix m n ℝ) :
    (M.map (algebraMap ℝ 𝕜)).realify = fromBlocks M 0 0 M := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp

/-- Realification preserves the identity matrix. -/
@[simp]
theorem realify_one [DecidableEq ι] :
    (1 : Matrix ι ι 𝕜).realify = 1 := by
  rw [← Matrix.map_one (algebraMap ℝ 𝕜) (by simp) (by simp), realify_map_ofReal, fromBlocks_one]

/-- Realification preserves matrix multiplication. -/
@[simp]
theorem realify_mul [Fintype n] (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    (A * B).realify = A.realify * B.realify := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, RCLike.mul_re, RCLike.mul_im,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] <;> ring

/-- Realification turns the conjugate transpose into the transpose. -/
@[simp]
theorem realify_conjTranspose (A : Matrix m n 𝕜) :
    (Aᴴ).realify = (A.realify)ᵀ := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp [conjTranspose_apply]

/-- Realification carries Hermitian matrices to symmetric ones. -/
theorem IsHermitian.isSymm_realify {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.realify.IsSymm := by
  rw [Matrix.IsSymm, ← realify_conjTranspose, hA.eq]

/-- The case `𝕜 = ℂ` of `Matrix.det_realify`: the realification is the matrix of the underlying
real-linear map in the real basis induced by `Complex.basisOneI`. -/
private theorem det_realify_complex [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    A.realify.det = Complex.normSq A.det := by
  let e : ι ⊕ ι ≃ ι × Fin 2 :=
    (Equiv.boolProdEquivSum ι).symm.trans ((finTwoEquiv.symm.prodCongr (.refl ι)).trans
      (.prodComm _ _))
  let b := (Complex.basisOneI.smulTower' (Pi.basisFun ℂ ι)).reindex e.symm
  have h : LinearMap.toMatrix b b (A.mulVecLin.restrictScalars ℝ) = A.realify := by
    ext i j
    cases i <;> cases j <;>
      simp [b, e, finTwoEquiv, LinearMap.toMatrix_apply, Module.Basis.smulTower'_repr,
        Module.Basis.smulTower'_apply, Complex.mul_re, Complex.mul_im]
  rw [← h, LinearMap.det_toMatrix, LinearMap.det_restrictScalars_eq_normSq,
    Matrix.det_mulVecLin]

/-- The determinant of a matrix's realification is the squared modulus of its determinant,
including singular matrices and empty index types. -/
@[simp]
theorem det_realify [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    A.realify.det = RCLike.normSq A.det := by
  obtain h | h := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · -- `𝕜` is `ℝ`: the entries are real, so the realification is block diagonal.
    have hA : A = (A.map RCLike.re).map (algebraMap ℝ 𝕜) := by
      ext i j
      simp [RCLike.ext_iff, RCLike.im_eq_zero h]
    rw [hA, realify_map_ofReal, det_fromBlocks_zero₂₁, ← RingHom.mapMatrix_apply (algebraMap ℝ 𝕜),
      ← RingHom.map_det]
    simp [RCLike.normSq_apply]
  · -- `𝕜` is `ℂ`: transport along the ring isomorphism, which preserves both parts.
    let e := RCLike.complexRingEquiv h
    have hA : A.realify = (A.map e).realify := by
      ext p q
      rcases p with i | i <;> rcases q with j | j <;> simp [e]
    rw [hA, det_realify_complex, ← RingEquiv.mapMatrix_apply, ← RingEquiv.map_det]
    simp [e, Complex.normSq_apply, RCLike.normSq_apply]

/-- Realification preserves and reflects invertibility. -/
theorem isUnit_det_realify_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} :
    IsUnit A.realify.det ↔ IsUnit A.det := by
  simp [isUnit_iff_ne_zero]

/-- A square matrix is invertible exactly when its realification is. -/
@[simp]
theorem isUnit_realify_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} :
    IsUnit A.realify ↔ IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, isUnit_det_realify_iff]

/-- Entrywise conjugation becomes congruence by the reflection negating the imaginary
coordinates. -/
theorem realify_map_starRingEnd [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) :
    (A.map (starRingEnd 𝕜)).realify =
      realifyReflection ι * A.realify * (realifyReflection ι)ᵀ := by
  rw [realifyReflection_transpose]
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [realifyReflection, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- The quadratic form of a realified matrix is the real part of its original quadratic
form, evaluated at the split real and imaginary coordinates. -/
theorem dotProduct_realify_mulVec [Fintype n]
    (A : Matrix n n 𝕜) (z : n → 𝕜) :
    Sum.elim (fun i ↦ RCLike.re (z i)) (fun i ↦ RCLike.im (z i)) ⬝ᵥ
        A.realify *ᵥ Sum.elim (fun i ↦ RCLike.re (z i)) (fun i ↦ RCLike.im (z i)) =
      RCLike.re (star z ⬝ᵥ A *ᵥ z) := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, RCLike.mul_re, RCLike.mul_im,
    Sum.elim_inl, Sum.elim_inr, realify_apply_inl_inl, realify_apply_inl_inr,
    realify_apply_inr_inl, realify_apply_inr_inr, Pi.star_apply, map_sum,
    RCLike.star_def, RCLike.conj_re, RCLike.conj_im, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Realification is injective: the real and imaginary parts of the entries are read off the first
block column. -/
theorem realify_injective :
    Function.Injective (realify : Matrix m n 𝕜 → Matrix (m ⊕ m) (n ⊕ n) ℝ) := by
  intro A B h
  ext i j
  apply RCLike.ext
  · simpa using congr_fun₂ h (Sum.inl i) (Sum.inl j)
  · simpa using congr_fun₂ h (Sum.inr i) (Sum.inl j)

@[simp]
theorem realify_inj {A B : Matrix m n 𝕜} :
    A.realify = B.realify ↔ A = B :=
  realify_injective.eq_iff

/-- Realification of square matrices commutes with the involutions: the conjugate transpose
becomes the transpose, which is the involution of real matrices. -/
@[simp]
theorem realify_star (A : Matrix ι ι 𝕜) : (star A).realify = star A.realify := by
  rw [star_eq_conjTranspose, realify_conjTranspose, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- A square matrix is self-adjoint exactly when its realification is. -/
@[simp]
theorem isSelfAdjoint_realify_iff {A : Matrix ι ι 𝕜} :
    IsSelfAdjoint A.realify ↔ IsSelfAdjoint A := by
  rw [IsSelfAdjoint, IsSelfAdjoint, ← realify_star, realify_inj]

variable (m n 𝕜) in
/-- Realification of matrices, as an `ℝ`-linear map. -/
def realifyLinearMap : Matrix m n 𝕜 →ₗ[ℝ] Matrix (m ⊕ m) (n ⊕ n) ℝ where
  toFun := realify
  map_add' := realify_add
  map_smul' := realify_smul

@[simp]
theorem realifyLinearMap_apply (A : Matrix m n 𝕜) :
    realifyLinearMap m n 𝕜 A = A.realify :=
  (rfl)

variable (ι 𝕜) in
/-- Realification of square matrices, as a homomorphism of `ℝ`-algebras. -/
def realifyAlgHom [Fintype ι] [DecidableEq ι] :
    Matrix ι ι 𝕜 →ₐ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  AlgHom.ofLinearMap (realifyLinearMap ι ι 𝕜) realify_one realify_mul

@[simp]
theorem realifyAlgHom_apply [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) : realifyAlgHom ι 𝕜 A = A.realify :=
  (rfl)

variable (ι 𝕜) in
/-- Realification of square matrices, as a homomorphism of `ℝ`-algebras with involution: the
conjugate transpose becomes the transpose (`Matrix.realify_star`). -/
def realifyStarAlgHom [Fintype ι] [DecidableEq ι] :
    Matrix ι ι 𝕜 →⋆ₐ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ where
  toAlgHom := realifyAlgHom ι 𝕜
  map_star' := realify_star

@[simp]
theorem realifyStarAlgHom_apply [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) : realifyStarAlgHom ι 𝕜 A = A.realify :=
  (rfl)

noncomputable section Interleaved
variable [Fintype ι] [DecidableEq ι]

private def interleaveIndex : (ι ⊕ ι) ≃ (ι ×ₗ Bool) :=
  ((Equiv.boolProdEquivSum ι).symm.trans (Equiv.prodComm Bool ι)).trans toLex

/-- Realification with adjacent real (`false`) and imaginary (`true`) coordinates.
For linearly ordered `ι`, the lexicographic order on `ι ×ₗ Bool` preserves
upper triangularity of matrices with real diagonal entries. -/
def interleavedRealifyAlgHom : Matrix ι ι 𝕜 →ₐ[ℝ] Matrix (ι ×ₗ Bool) (ι ×ₗ Bool) ℝ :=
  (Matrix.reindexAlgEquiv ℝ ℝ interleaveIndex).toAlgHom.comp (Matrix.realifyAlgHom ι 𝕜)

/-- Interleaved realification is injective. -/
theorem interleavedRealifyAlgHom_injective :
    Function.Injective (interleavedRealifyAlgHom (ι := ι) (𝕜 := 𝕜)) := by
  intro A B h
  have he : Matrix.realifyAlgHom ι 𝕜 A = Matrix.realifyAlgHom ι 𝕜 B :=
    (Matrix.reindexAlgEquiv ℝ ℝ interleaveIndex).injective h
  exact Matrix.realify_injective ((Matrix.realifyAlgHom_apply A).symm.trans
    (he.trans (Matrix.realifyAlgHom_apply B)))

/-- The entries of interleaved realification. -/
@[simp]
theorem interleavedRealifyAlgHom_apply (X : Matrix ι ι 𝕜) (i j : ι) (a b : Bool) :
    interleavedRealifyAlgHom X (toLex (i, a)) (toLex (j, b)) =
      if a then (if b then RCLike.re (X i j) else RCLike.im (X i j))
      else (if b then -RCLike.im (X i j) else RCLike.re (X i j)) := by
  cases a <;> cases b <;>
    simp [interleavedRealifyAlgHom, Matrix.reindex, Matrix.submatrix, interleaveIndex]

end Interleaved

/-- Realifications commute with the standard alternating matrix `J`. -/
theorem commute_J_realify [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) : Commute (J ι ℝ) A.realify := by
  simp [Commute, SemiconjBy, J, realify, fromBlocks_multiply]

/-- The realification of a scalar matrix `z • 1` is `re z • 1 + im z • J`: for `𝕜 = ℂ` and
`z ≠ 0`, multiplication by `z` rotates each pair of real coordinates by `arg z` and scales it by
`‖z‖`; for `z = 0` it is the zero map. -/
theorem realify_smul_one [DecidableEq ι] (z : 𝕜) :
    (z • 1 : Matrix ι ι 𝕜).realify = RCLike.re z • 1 + RCLike.im z • J ι ℝ := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [J, h]

/-- A square matrix is unitary exactly when its realification is orthogonal. -/
@[simp]
theorem realify_mem_orthogonalGroup_iff [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} : A.realify ∈ orthogonalGroup (ι ⊕ ι) ℝ ↔ A ∈ unitaryGroup ι 𝕜 := by
  rw [mem_orthogonalGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose,
    ← realify_conjTranspose, ← realify_mul, ← realify_one (𝕜 := 𝕜), realify_inj]

/-- A square matrix is unitary exactly when its realification is symplectic. -/
@[simp]
theorem realify_mem_symplecticGroup_iff [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} : A.realify ∈ symplecticGroup ι ℝ ↔ A ∈ unitaryGroup ι 𝕜 := by
  rw [SymplecticGroup.mem_iff_mem_orthogonalGroup_of_commute (commute_J_realify A),
    realify_mem_orthogonalGroup_iff]

namespace GeneralLinearGroup

variable (ι 𝕜) [Fintype ι] [DecidableEq ι]

/-- Realification of invertible matrices: the group homomorphism `GL ι 𝕜 →* GL (ι ⊕ ι) ℝ` that
`Matrix.realifyAlgHom` induces on units. -/
def realify : GL ι 𝕜 →* GL (ι ⊕ ι) ℝ :=
  Units.map (realifyAlgHom ι 𝕜 : Matrix ι ι 𝕜 →* Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)

theorem realify_def :
    realify ι 𝕜 = Units.map (realifyAlgHom ι 𝕜 : Matrix ι ι 𝕜 →* Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :=
  (rfl)

variable {ι 𝕜}

@[simp]
theorem coe_realify (A : GL ι 𝕜) :
    (realify ι 𝕜 A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = (A : Matrix ι ι 𝕜).realify :=
  (rfl)

theorem realify_injective : Function.Injective (realify ι 𝕜) := fun _ _ h ↦
  Units.ext <| Matrix.realify_injective <| by simpa using congrArg Units.val h

@[simp]
theorem realify_inj {A B : GL ι 𝕜} : realify ι 𝕜 A = realify ι 𝕜 B ↔ A = B :=
  realify_injective.eq_iff

/-- Realification of invertible matrices commutes with the star operations of the general linear
groups: the conjugate transpose becomes the transpose. -/
@[simp]
theorem realify_star (A : GL ι 𝕜) : realify ι 𝕜 (star A) = star (realify ι 𝕜 A) :=
  Units.ext <| by
    rw [coe_realify, Units.coe_star, Matrix.realify_star, Units.coe_star, coe_realify]

/-- **The realified `GL(n, 𝕜)` lies in `GL⁺(2n, ℝ)`**: the realification of an invertible matrix
has positive determinant. For `𝕜 = ℂ` the realified group is the subgroup of invertible real
matrices commuting with `J`, which therefore lies in the identity component of `GL(2n, ℝ)`. -/
theorem range_realify_le_GLPos : (realify ι 𝕜).range ≤ GLPos (ι ⊕ ι) ℝ := by
  rintro _ ⟨A, rfl⟩
  rw [mem_glpos, val_det_apply, coe_realify, det_realify]
  exact RCLike.normSq_pos.2 A.det_ne_zero

end GeneralLinearGroup

end Matrix
