/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Unitization
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Algebra.Star.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Compression
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic

/-!
# Spectral order and positivity by quadratic forms on `CStarMatrix`

For a non-unital C⋆-algebra `A` and a finite type `n`, Mathlib makes `CStarMatrix n n A` a
C⋆-algebra and orders it by the spectral order. This file proves that a matrix `M` is positive in
this order exactly when its finite quadratic forms are positive in `A`:

`0 ≤ M ↔ ∀ x : n → A, 0 ≤ ∑ i, ∑ j, star (x i) * M i j * x j`.

No self-adjointness hypothesis is needed for the converse: positivity of all the quadratic forms
already forces `M` to be self-adjoint, by polarization over `ℂ`. The criterion is the standard way
to recognise positive matrices over a C⋆-algebra, for instance Gram matrices of vectors in a
Hilbert C⋆-module.

For scalar matrices `CStarMatrix n n ℂ`, the spectral order agrees with the positive-semidefinite
order on ordinary complex matrices: the algebraic star equivalence between the two carriers
preserves and reflects order, independently of their different norm instances.

A matrix of adjointable operators on a complete Hilbert C⋆-module `F` over `A` is positive if and
only if all vector quadratic forms `∑ i, ∑ j, ⟪y i, M i j (y j)⟫_A` are positive in `A`. In
particular, for a complex Hilbert space `H`, `M : CStarMatrix n n (H →L[ℂ] H)` is positive in
the spectral order if and only if all vector quadratic forms `∑ i, ∑ j, ⟪ξ i, M i j (ξ j)⟫_ℂ` are
nonnegative in `ℂ`. Consequently the C⋆-norm of such an operator matrix is its norm acting on
`Hⁿ`: `‖M‖ ≤ C` if and only if `∑ₖ ‖∑ₗ Mₖₗ ξₗ‖² ≤ C² ∑ₗ ‖ξₗ‖²` for all `ξ`
(`CStarMatrix.norm_le_iff_forall_sum_norm_sq_le`, `CStarMatrix.sum_norm_sq_le`).

A complex C⋆-matrix has finite real spectrum (`CStarMatrix.finite_real_spectrum`).

## Main declarations

* `CStarMatrix.sum_star_mul_mul_eq_dotProduct_mulVec`: rewriting a quadratic form as a
  dot product with `mulVec`.
* `CStarMatrix.sum_star_mul_diagonal_mul` and `CStarMatrix.sum_star_mul_mul_single_sub_single`:
  the quadratic form of a diagonal matrix, and the quadratic form at `u eₖ - v eₗ`.
* `CStarMatrix.isSelfAdjoint_of_forall_isSelfAdjoint_sum`: a matrix all of whose quadratic forms
  are self-adjoint is self-adjoint. This is purely algebraic, and holds over any complex
  star-algebra whose star is proper.
* `CStarMatrix.nonneg_iff_forall_sum_nonneg`: the quadratic-form criterion for positivity, with
  `CStarMatrix.ofMatrix_smul_nonneg` (`[pᵢⱼ b]` is positive for positive `[pᵢⱼ]` and `b`),
  `CStarMatrix.sum_smul_star_mul_nonneg` (`∑ pᵢⱼ vᵢ⋆ vⱼ` is positive for positive `[pᵢⱼ]`) and
  `CStarMatrix.star_left_conjugate_unitization_nonneg` (compressing a positive matrix over `A⁺¹`
  by `e ∈ A` gives a positive matrix over `A`).
* `CStarMatrix.diag_nonneg_of_nonneg`: the diagonal entries of a positive matrix are positive.
* `CStarMatrix.ofMatrix_diagonal_nonneg_iff`: a diagonal matrix `diag(d₁, …, dₙ)` is positive
  exactly when every `dᵢ` is positive. No unit is needed in `A`.
* `CStarMatrix.submatrix_nonneg` and `CStarMatrix.extend_nonneg`: reindexing a positive matrix
  along any map of indices, or extending it by zero along an injective one, gives a positive
  matrix.
* `CStarMatrix.map_fromBlocks_inl_nonneg` and `CStarMatrix.map_toBlocks₂₂_nonneg`: embedding a
  block matrix into the top-left corner and extracting the bottom-right block preserve positivity.
* `CStarMatrix.norm_sq_smul_sub_mulLeft_nonneg`: positivity of the matrix
  `(‖c‖ ^ 2 • (star (a i) * a j) - star (c * a i) * (c * a j))`.
* `CStarMatrix.nonneg_iff_posSemidef`: positivity in `CStarMatrix n n ℂ` is ordinary positive
  semidefiniteness.
* `CStarMatrix.sum_inner_map_nonneg`: the quadratic forms of the image of a positive matrix under a
  `⋆`-homomorphism into the adjointable operators of a Hilbert C⋆-module, complete or not, are
  positive, by the expansion `CStarMatrix.sum_inner_map_star_mul_self`.
* `CStarMatrix.nonneg_iff_forall_sum_inner_adjointableMap_nonneg`: positivity in
  `CStarMatrix n n (AdjointableMap A F F)` by vector quadratic forms.
* `CStarMatrix.nonneg_iff_forall_sum_inner_nonneg`: positivity in `CStarMatrix n n (H →L[ℂ] H)`
  by vector quadratic forms.
* `CStarMatrix.norm_le_iff_forall_sum_norm_sq_le`, `CStarMatrix.sum_norm_sq_le`: C⋆-norm of an
  operator matrix acting on `Hⁿ`.
* `CStarMatrix.finite_real_spectrum`: a complex C⋆-matrix has finite real spectrum.

## References

* E. C. Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Lemma 4.1.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Lemma 3.1.
-/

public section

open scoped MatrixOrder ComplexOrder InnerProductSpace

namespace CStarMatrix

section QuadraticForm

open Matrix

/-- The quadratic form `∑ i, ∑ j, star (x i) * M i j * x j` written as the matrix-vector
product `star x ⬝ᵥ (ofMatrix.symm M *ᵥ x)`. -/
theorem sum_star_mul_mul_eq_dotProduct_mulVec {n A : Type*} [Fintype n] [NonUnitalSemiring A]
    [Star A] (M : CStarMatrix n n A) (x : n → A) :
    ∑ i, ∑ j, star (x i) * M i j * x j = star x ⬝ᵥ (ofMatrix.symm M *ᵥ x) := by
  rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]
  simp [ofMatrix_symm_apply]

/-- The quadratic form of a diagonal matrix only sees the diagonal entries. -/
theorem sum_star_mul_diagonal_mul {n A : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring A] [Star A] (d x : n → A) :
    ∑ i, ∑ j, star (x i) * ofMatrix (diagonal d) i j * x j = ∑ i, star (x i) * d i * x i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ofMatrix_apply, diagonal_apply, mul_ite, ite_mul]

/-- The quadratic form of `M` at `u eₖ - v eₗ`. -/
theorem sum_star_mul_mul_single_sub_single {n A : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocRing A] [StarAddMonoid A] (M : CStarMatrix n n A) (k l : n) (u v : A) :
    ∑ i, ∑ j, star ((Pi.single k u - Pi.single l v : n → A) i) * M i j *
        (Pi.single k u - Pi.single l v : n → A) j =
      star u * M k k * u - star u * M k l * v - star v * M l k * u + star v * M l l * v := by
  simp only [Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
    star_ite, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  abel

/-- A matrix over a complex star-algebra with proper star all of whose quadratic forms are
self-adjoint is self-adjoint. -/
theorem isSelfAdjoint_of_forall_isSelfAdjoint_sum {n A : Type*} [Fintype n] [NonUnitalRing A]
    [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [IsProperStar A] {M : CStarMatrix n n A}
    (hM : ∀ x : n → A, IsSelfAdjoint (∑ i, ∑ j, star (x i) * M i j * x j)) :
    IsSelfAdjoint M := by
  classical
  replace hM (x : n → A) : IsSelfAdjoint (star x ⬝ᵥ (ofMatrix.symm M *ᵥ x)) := by
    rw [← sum_star_mul_mul_eq_dotProduct_mulVec]
    exact hM x
  -- Polarization: the sesquilinear form `P x y` satisfies `star (P x y) = P y x`.
  have hP (x y : n → A) :
      star (star x ⬝ᵥ (ofMatrix.symm M *ᵥ y)) = star y ⬝ᵥ (ofMatrix.symm M *ᵥ x) := by
    have h₁ := (hM (x + y)).star_eq
    have h₂ := (hM (x + Complex.I • y)).star_eq
    simp only [star_add, star_smul, star_neg, Complex.star_def, Complex.conj_I, mulVec_add,
      mulVec_smul, add_dotProduct, dotProduct_add, neg_dotProduct, smul_dotProduct,
      dotProduct_smul, neg_smul, (hM x).star_eq, (hM y).star_eq] at h₁ h₂
    linear_combination (norm := match_scalars) (1 / 2 : ℂ) • h₁ + (Complex.I / 2) • h₂ <;>
      simp [Complex.ext_iff] <;> norm_num
  refine ext fun i j => ?_
  apply sub_eq_zero.mp
  refine TauCeti.eq_zero_of_forall_star_mul_mul_eq_zero fun c d => ?_
  have := hP (Pi.single j c) (Pi.single i d)
  simp only [← Pi.single_star, single_dotProduct, mulVec_single, Pi.smul_apply, col_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, star_mul, star_star,
    ofMatrix_symm_apply] at this
  rw [star_apply, mul_sub, sub_mul, this, mul_assoc, sub_self]

variable {n A : Type*} [Fintype n] [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A matrix over a C⋆-algebra is positive exactly when all its finite quadratic forms are
positive. -/
theorem nonneg_iff_forall_sum_nonneg {M : CStarMatrix n n A} :
    0 ≤ M ↔ ∀ x : n → A, 0 ≤ ∑ i, ∑ j, star (x i) * M i j * x j := by
  -- For `R`, the quadratic form of `star R * R` at `x` is `star (R x) ⬝ᵥ R x`.
  have key (R : CStarMatrix n n A) (x : n → A) :
      star x ⬝ᵥ (ofMatrix.symm (star R * R) *ᵥ x) =
        star (ofMatrix.symm R *ᵥ x) ⬝ᵥ (ofMatrix.symm R *ᵥ x) := by
    rw [ofMatrix_symm_mul, ofMatrix_symm_star, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  simp_rw [sum_star_mul_mul_eq_dotProduct_mulVec]
  refine ⟨fun hM x => ?_, fun hQ => ?_⟩
  · obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    rw [key]
    exact dotProduct_star_self_nonneg _
  have hsa : IsSelfAdjoint M := isSelfAdjoint_of_forall_isSelfAdjoint_sum fun x => by
    rw [sum_star_mul_mul_eq_dotProduct_mulVec]
    exact .of_nonneg (hQ x)
  -- Reduce positivity to showing no compression `star N * M * N` equals a nonzero `-(star R * R)`.
  refine hsa.nonneg_of_star_mul_mul_eq_neg_imp_eq_zero fun R N hRN => ?_
  classical
  have hv (y : n → A) : ofMatrix.symm R *ᵥ y = 0 := by
    have hneg : ofMatrix.symm (-(star R * R)) = -ofMatrix.symm (star R * R) :=
      ofMatrix.symm_apply_eq.mpr (by rw [← neg_of, Equiv.apply_symm_apply])
    have hpair : star (ofMatrix.symm N *ᵥ y) ⬝ᵥ (ofMatrix.symm M *ᵥ (ofMatrix.symm N *ᵥ y)) =
        -(star (ofMatrix.symm R *ᵥ y) ⬝ᵥ (ofMatrix.symm R *ᵥ y)) := by
      calc star (ofMatrix.symm N *ᵥ y) ⬝ᵥ (ofMatrix.symm M *ᵥ (ofMatrix.symm N *ᵥ y))
          = star y ⬝ᵥ (ofMatrix.symm (star N * M * N) *ᵥ y) := by
            simp [star_mulVec, ← dotProduct_mulVec, mul_assoc]
        _ = -(star (ofMatrix.symm R *ᵥ y) ⬝ᵥ (ofMatrix.symm R *ᵥ y)) := by
            rw [hRN, hneg, neg_mulVec, dotProduct_neg, key]
    have h := Left.nonneg_neg_iff.mp (hpair ▸ hQ (ofMatrix.symm N *ᵥ y))
    exact dotProduct_star_self_eq_zero.mp (le_antisymm h (dotProduct_star_self_nonneg _))
  refine ext fun i j => ?_
  have h := congrFun (hv (Pi.single j (star (R i j)))) i
  simp only [mulVec_single, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, ofMatrix_symm_apply, Pi.zero_apply, mul_star_self_eq_zero] at h
  rw [h, zero_apply]

/-- The diagonal entries of a positive matrix over a C⋆-algebra are positive. -/
theorem diag_nonneg_of_nonneg {M : CStarMatrix n n A} (hM : 0 ≤ M) (i : n) : 0 ≤ M i i := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [CStarMatrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => by
    simp [CStarMatrix.star_apply]

/-- A diagonal matrix over a C⋆-algebra is positive exactly when its diagonal entries are. -/
@[simp]
theorem ofMatrix_diagonal_nonneg_iff [DecidableEq n] {d : n → A} :
    0 ≤ ofMatrix (diagonal d) ↔ ∀ i, 0 ≤ d i := by
  refine ⟨fun h i => by simpa [ofMatrix_apply] using diag_nonneg_of_nonneg h i, fun hd => ?_⟩
  refine nonneg_iff_forall_sum_nonneg.mpr fun x => ?_
  rw [sum_star_mul_diagonal_mul]
  exact Finset.sum_nonneg fun i _ => star_left_conjugate_nonneg (hd i) _

/-- Reindexing a positive matrix along any map of indices gives a positive matrix. -/
theorem submatrix_nonneg {m : Type*} [Fintype m] (f : m → n) {M : CStarMatrix n n A}
    (hM : 0 ≤ M) : 0 ≤ ofMatrix ((ofMatrix.symm M).submatrix f f) := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  refine nonneg_iff_forall_sum_nonneg.mpr fun x => ?_
  -- The quadratic form at `x` is `∑ k, star (y k) * y k` with `y k = ∑ i, R k (f i) * x i`.
  have h : ∑ i, ∑ j, star (x i) * ofMatrix ((ofMatrix.symm (star R * R)).submatrix f f) i j * x j =
      ∑ k, star (∑ i, R k (f i) * x i) * ∑ j, R k (f j) * x j := by
    simp only [ofMatrix_apply, ofMatrix_symm_apply, Matrix.submatrix_apply, mul_apply,
      star_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg _

/-- Extending a positive matrix by zero along an injective map of indices gives a positive
matrix. -/
theorem extend_nonneg {m : Type*} [Fintype m] {f : m → n} (hf : Function.Injective f)
    {M : CStarMatrix m m A} (hM : 0 ≤ M) :
    0 ≤ ofMatrix (Matrix.of fun k l =>
      Function.extend f (fun i => Function.extend f (ofMatrix.symm M i) 0 l) 0 k) := by
  refine nonneg_iff_forall_sum_nonneg.mpr fun y => ?_
  convert nonneg_iff_forall_sum_nonneg.mp hM (y ∘ f) using 1
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun k hk => ?_) fun i => ?_
  · refine Finset.sum_eq_zero fun l _ => ?_
    simp [Function.extend_apply' _ _ _ (by simpa using hk : ¬∃ a, f a = k)]
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) fun j => ?_
  · simp [hf.extend_apply, Function.extend_apply' _ _ _ (by simpa using hl : ¬∃ a, f a = l)]
  simp [hf.extend_apply]

/-- Embedding a positive block matrix `M : CStarMatrix k k (CStarMatrix n n A)` into the top-left
block of `CStarMatrix k k (CStarMatrix (n ⊕ m) (n ⊕ m) A)` preserves positivity. -/
theorem map_fromBlocks_inl_nonneg {k m : Type*} [Fintype k] [Fintype m]
    {M : CStarMatrix k k (CStarMatrix n n A)} (hM : 0 ≤ M) :
    0 ≤ M.map fun B =>
      ofMatrix (Matrix.fromBlocks (ofMatrix.symm B) 0 0 0 : Matrix (n ⊕ m) (n ⊕ m) A) := by
  let e₁ := compStarAlgEquiv ℂ k n A
  let e₂ := compStarAlgEquiv ℂ k (n ⊕ m) A
  have hM₁ : 0 ≤ e₁ M := by simpa using (map_le_map_iff e₁).mpr hM
  have hf : Function.Injective (Prod.map (id : k → k) (Sum.inl : n → n ⊕ m)) :=
    Function.injective_id.prodMap Sum.inl_injective
  rw [← map_le_map_iff e₂, map_zero]
  convert extend_nonneg hf hM₁ using 1
  ext ⟨i, p⟩ ⟨j, q⟩
  have h_ext (g : k × n → A) (e' : k × (n ⊕ m) → A) (i : k) (p : n) :
      Function.extend (Prod.map id Sum.inl) g e' (i, Sum.inl p) = g (i, p) :=
    hf.extend_apply g e' (i, p)
  rcases p with p | p <;> rcases q with q | q
  · simp [e₂, e₁, h_ext, ofMatrix_symm_apply]
  · simp [e₂, e₁, h_ext]
  · simp [e₂, e₁]
  · simp [e₂, e₁]

/-- Extracting the bottom-right block of each entry of a positive block matrix
`M : CStarMatrix k k (CStarMatrix (n ⊕ m) (n ⊕ m) A)` preserves positivity. -/
theorem map_toBlocks₂₂_nonneg {k m : Type*} [Fintype k] [Fintype m]
    {M : CStarMatrix k k (CStarMatrix (n ⊕ m) (n ⊕ m) A)} (hM : 0 ≤ M) :
    0 ≤ M.map fun B => ofMatrix (ofMatrix.symm B).toBlocks₂₂ := by
  let e₂ := compStarAlgEquiv ℂ k (n ⊕ m) A
  let e₃ := compStarAlgEquiv ℂ k m A
  have hM₂ : 0 ≤ e₂ M := by simpa using (map_le_map_iff e₂).mpr hM
  rw [← map_le_map_iff e₃, map_zero]
  convert submatrix_nonneg (Prod.map id Sum.inr) hM₂ using 1
  ext ⟨i, p⟩ ⟨j, q⟩
  simp [e₃, e₂, Matrix.toBlocks₂₂]

/-- For any `c : A` and finite family `a : n → A`, the matrix with `(i, j)`-entry
`‖c‖ ^ 2 • (star (a i) * a j) - star (c * a i) * (c * a j)` is positive in `CStarMatrix n n A`. -/
theorem norm_sq_smul_sub_mulLeft_nonneg (c : A) (a : n → A) :
    0 ≤ ofMatrix (Matrix.of fun i j =>
      (‖c‖ ^ 2 : ℝ) • (star (a i) * a j) - star (c * a i) * (c * a j)) := by
  rw [nonneg_iff_forall_sum_nonneg]
  intro y
  have hvec (b : n → A) : star y ⬝ᵥ (Matrix.vecMulVec (star b) b *ᵥ y) =
      star (b ⬝ᵥ y) * (b ⬝ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMulVec, smul_dotProduct, smul_eq_mul,
      Matrix.star_dotProduct_star]
  let M : Matrix n n A :=
    (‖c‖ ^ 2 : ℝ) • Matrix.vecMulVec (star a) a - Matrix.vecMulVec (star (c • a)) (c • a)
  have hM : ofMatrix (Matrix.of fun i j =>
      (‖c‖ ^ 2 : ℝ) • (star (a i) * a j) - star (c * a i) * (c * a j)) = ofMatrix M := by
    ext i j
    simp [M, Matrix.vecMulVec_apply]
  rw [hM, sum_star_mul_mul_eq_dotProduct_mulVec, ofMatrix.symm_apply_apply]
  simp only [M, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hvec, smul_dotProduct,
    smul_eq_mul, star_mul, mul_assoc]
  rw [sub_nonneg, sq, ← CStarRing.norm_star_mul_self (x := c)]
  simpa only [← mul_assoc] using CStarAlgebra.star_left_conjugate_le_norm_smul (a ⬝ᵥ y) (star c * c)

/-- The Kronecker product `[pᵢⱼ b]` of a positive scalar matrix `[pᵢⱼ]` and a positive element `b`
is a positive matrix. -/
theorem ofMatrix_smul_nonneg {P : CStarMatrix n n ℂ} (hP : 0 ≤ P) {b : A} (hb : 0 ≤ b) :
    0 ≤ ofMatrix (Matrix.of fun i j => P i j • b) := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  refine nonneg_iff_forall_sum_nonneg.mpr fun w => ?_
  have h : ∑ i, ∑ j, star (w i) * ofMatrix (Matrix.of fun i j => (star R * R) i j • b) i j * w j =
      ∑ k, star (∑ i, R k i • w i) * b * ∑ j, R k j • w j := by
    simp only [ofMatrix_apply, Matrix.of_apply, mul_apply, star_apply, Finset.sum_smul,
      Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, star_sum, star_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc]
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans <| Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [h]
  exact Finset.sum_nonneg fun k _ => star_left_conjugate_nonneg hb _

/-- For a positive scalar matrix `[pᵢⱼ]` and elements `vᵢ` of a C⋆-algebra, `∑ pᵢⱼ vᵢ⋆ vⱼ` is
positive. -/
theorem sum_smul_star_mul_nonneg {P : CStarMatrix n n ℂ} (hP : 0 ≤ P) (v : n → A) :
    0 ≤ ∑ i, ∑ j, P i j • (star (v i) * v j) := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  have h : ∑ i, ∑ j, (star R * R) i j • (star (v i) * v j) =
      ∑ k, star (∑ i, R k i • v i) * ∑ j, R k j • v j := by
    simp only [mul_apply, star_apply, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul, star_sum,
      star_smul, smul_mul_smul]
    let T (i j : n) (k : n) : A := (star (R k i) * R k j) • (star (v i) * v j)
    calc ∑ i, ∑ j, ∑ k, T i j k
        = ∑ i, ∑ k, ∑ j, T i j k := Fintype.sum_congr _ _ fun i => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, T i j k := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, T i j k := Fintype.sum_congr _ _ fun k => Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg _

/-- Compressing a positive matrix `[λᵢⱼ + aᵢⱼ]` over the unitization `A⁺¹` by `e ∈ A` gives the
positive matrix `[e⋆ aᵢⱼ e + λᵢⱼ e⋆ e]` over `A`: it is the conjugate `diag(e)⋆ M diag(e)`, whose
entries lie in `A`. -/
theorem star_left_conjugate_unitization_nonneg {M : CStarMatrix n n (Unitization ℂ A)}
    (hM : 0 ≤ M) (e : A) : 0 ≤ ofMatrix
      (Matrix.of fun i j => star e * (M i j).snd * e + (M i j).fst • (star e * e)) := by
  refine nonneg_iff_forall_sum_nonneg.mpr fun z => ?_
  have h := nonneg_iff_forall_sum_nonneg.mp hM fun i => ((e * z i : A) : Unitization ℂ A)
  rw [← Unitization.inr_nonneg_iff ℂ]
  convert h using 1
  simp only [← Unitization.inrNonUnitalStarAlgHom_apply ℂ, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ext <;> simp [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, add_comm]

end QuadraticForm

/-- Positivity in the matrix C⋆-algebra is ordinary positive semidefiniteness. -/
theorem nonneg_iff_posSemidef {n : Type*} [Fintype n]
    {M : CStarMatrix n n ℂ} : 0 ≤ M ↔ (ofMatrix.symm M).PosSemidef := by
  classical
  rw [← Matrix.nonneg_iff_posSemidef]
  simpa only [map_zero, ← ofMatrix_eq_ofMatrixStarAlgEquiv, Equiv.apply_symm_apply] using
    (map_le_map_iff (ofMatrixStarAlgEquiv (n := n) (A := ℂ))
      (a := 0) (b := ofMatrix.symm M))

section AdjointableMap

open TauCeti

variable {A B F n Φ : Type*} [Fintype n]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [FunLike Φ B (AdjointableMap A F F)]
  [NonUnitalAlgHomClass Φ ℂ B (AdjointableMap A F F)] [StarHomClass Φ B (AdjointableMap A F F)]

omit [StarOrderedRing A] in
/-- For a `⋆`-homomorphism `φ` into the adjointable operators, the quadratic form of the image of
`R⋆ R` is a sum of squares: `∑ᵢ ∑ⱼ ⟨yᵢ, φ((R⋆ R)ᵢⱼ) yⱼ⟩ = ∑ₖ ⟨zₖ, zₖ⟩` with `zₖ = ∑ⱼ φ(Rₖⱼ) yⱼ`. -/
theorem sum_inner_map_star_mul_self (φ : Φ) (R : CStarMatrix n n B) (y : n → F) :
    ∑ i, ∑ j, inner A (y i) (φ ((star R * R) i j) (y j)) =
      ∑ k, inner A (∑ i, φ (R k i) (y i)) (∑ j, φ (R k j) (y j)) := by
  simp_rw [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, _root_.sum_apply,
    CStarModule.inner_sum_left, CStarModule.inner_sum_right, map_mul, mul_apply_eq_comp,
    ← AdjointableMap.inner_map_apply_left]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- For a `⋆`-homomorphism `φ` into the adjointable operators, the quadratic form of the image of a
positive matrix is positive. -/
theorem sum_inner_map_nonneg [PartialOrder B] [StarOrderedRing B] (φ : Φ) {M : CStarMatrix n n B}
    (hM : 0 ≤ M) (y : n → F) : 0 ≤ ∑ i, ∑ j, inner A (y i) (φ (M i j) (y j)) := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [sum_inner_map_star_mul_self]
  exact Finset.sum_nonneg fun k _ => CStarModule.inner_self_nonneg

/-- A matrix of adjointable operators on a complete Hilbert C⋆-module `F` is positive in the
C⋆-algebra `CStarMatrix n n (AdjointableMap A F F)` if and only if all of its quadratic forms
`∑ i, ∑ j, ⟪y i, M i j (y j)⟫_A` are positive in `A`. -/
theorem nonneg_iff_forall_sum_inner_adjointableMap_nonneg [CompleteSpace F]
    {M : CStarMatrix n n (AdjointableMap A F F)} :
    0 ≤ M ↔ ∀ y : n → F, 0 ≤ ∑ i, ∑ j, inner A (y i) (M i j (y j)) := by
  refine ⟨sum_inner_map_nonneg (NonUnitalStarAlgHom.id ℂ (AdjointableMap A F F)),
    fun h ↦ nonneg_iff_forall_sum_nonneg.mpr fun T ↦
      AdjointableMap.nonneg_iff_forall_inner_nonneg.mpr fun y ↦ ?_⟩
  simpa only [_root_.sum_apply, CStarModule.inner_sum_right, mul_apply_eq_comp,
    AdjointableMap.star_eq_adjoint, AdjointableMap.adjoint_inner_right] using h fun i ↦ T i y

end AdjointableMap

open scoped WithCStarModule in
/-- The quadratic form of `M⋆ M` on a family of vectors `ξ` is the squared norm of `M ξ`:
`∑ᵢ ∑ⱼ ⟪ξᵢ, (M⋆ M)ᵢⱼ ξⱼ⟫ = ∑ₖ ‖∑ₗ Mₖₗ ξₗ‖²`. -/
theorem sum_inner_star_mul_self_apply {n H : Type*} [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : CStarMatrix n n (H →L[ℂ] H)) (ξ : n → H) :
    ∑ i, ∑ j, ⟪ξ i, (star M * M) i j (ξ j)⟫_ℂ = ∑ k, ((‖∑ l, M k l (ξ l)‖ : ℂ) ^ 2) := by
  -- `H` is a Hilbert C⋆-module over `ℂ`, and `H →L[ℂ] H` acts on it by adjointable operators.
  have h := sum_inner_map_star_mul_self (A := ℂ)
    (TauCeti.AdjointableMap.starAlgEquivContinuousLinearMapComplex (H := H)).symm M ξ
  simpa [inner_self_eq_norm_sq_to_K] using h

/-- The quadratic form of the scalar matrix `c • 1` is `c ∑ᵢ ‖ξᵢ‖²`. -/
theorem sum_inner_algebraMap_apply {n H : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (c : ℝ) (ξ : n → H) :
    ∑ i, ∑ j, ⟪ξ i, (algebraMap ℝ (CStarMatrix n n (H →L[ℂ] H)) c) i j (ξ j)⟫_ℂ =
      (c : ℂ) * ∑ i, ((‖ξ i‖ : ℂ) ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [CStarMatrix.algebraMap_apply, hj.symm])
    (by simp)]
  simp only [CStarMatrix.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
  simp [← Complex.coe_smul, inner_self_eq_norm_sq_to_K]

open scoped WithCStarModule in
/-- An operator matrix over a complex Hilbert space is positive in the spectral order if and only
if all of its vector quadratic forms are nonnegative in `ℂ`. -/
theorem nonneg_iff_forall_sum_inner_nonneg {n H : Type*} [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : CStarMatrix n n (H →L[ℂ] H)} :
    0 ≤ M ↔ ∀ ξ : n → H, 0 ≤ ∑ i, ∑ j, ⟪ξ i, M i j (ξ j)⟫_ℂ := by
  -- Transport `M` to a matrix of adjointable operators on the Hilbert C⋆-module `H` over `ℂ`.
  let e := TauCeti.AdjointableMap.starAlgEquivContinuousLinearMapComplex (H := H)
  refine ⟨fun hM ξ => by simpa [e] using sum_inner_map_nonneg (A := ℂ) e.symm hM ξ, fun hξ => ?_⟩
  have h : 0 ≤ M.map e.symm :=
    nonneg_iff_forall_sum_inner_adjointableMap_nonneg (A := ℂ).mpr fun ξ => by simpa [e] using hξ ξ
  have hM : mapₙₐ (NonUnitalStarAlgHom.ofClass e) (M.map e.symm) = M := ext fun i j => by simp
  exact hM ▸ map_nonneg (mapₙₐ (NonUnitalStarAlgHom.ofClass e)) h

/-- The C⋆-norm of an operator matrix `M` over a complex Hilbert space `H` is its norm acting on
families `ξ : n → H`: for `0 ≤ C`, `‖M‖ ≤ C` if and only if
`∑ₖ ‖∑ₗ Mₖₗ ξₗ‖² ≤ C² ∑ₗ ‖ξₗ‖²` for all `ξ`. -/
theorem norm_le_iff_forall_sum_norm_sq_le {n H : Type*} [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : CStarMatrix n n (H →L[ℂ] H)} {C : ℝ} (hC : 0 ≤ C) :
    ‖M‖ ≤ C ↔ ∀ ξ : n → H, ∑ k, ‖∑ l, M k l (ξ l)‖ ^ 2 ≤ C ^ 2 * ∑ l, ‖ξ l‖ ^ 2 := by
  classical
  have key (ξ : n → H) :
      0 ≤ ∑ i, ∑ j, ⟪ξ i, (algebraMap ℝ (CStarMatrix n n (H →L[ℂ] H)) (C ^ 2) - star M * M) i j
        (ξ j)⟫_ℂ ↔ ∑ k, ‖∑ l, M k l (ξ l)‖ ^ 2 ≤ C ^ 2 * ∑ l, ‖ξ l‖ ^ 2 := by
    simp only [CStarMatrix.sub_apply, _root_.sub_apply, inner_sub_right,
      Finset.sum_sub_distrib, sum_inner_algebraMap_apply, sum_inner_star_mul_self_apply]
    refine Iff.trans ?_ (Complex.zero_le_real.trans sub_nonneg)
    norm_cast
  rw [← sq_le_sq₀ (norm_nonneg _) hC, sq, ← CStarRing.norm_star_mul_self,
    CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg C) (star_mul_self_nonneg M),
    ← sub_nonneg, nonneg_iff_forall_sum_inner_nonneg]
  exact forall_congr' key

/-- An operator matrix `M` over a complex Hilbert space `H` acts on families `ξ : n → H` with norm
at most `‖M‖`: `∑ₖ ‖∑ₗ Mₖₗ ξₗ‖² ≤ ‖M‖² ∑ₗ ‖ξₗ‖²`. -/
theorem sum_norm_sq_le {n H : Type*} [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : CStarMatrix n n (H →L[ℂ] H)) (ξ : n → H) :
    ∑ k, ‖∑ l, M k l (ξ l)‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ l, ‖ξ l‖ ^ 2 :=
  (norm_le_iff_forall_sum_norm_sq_le (norm_nonneg M)).1 le_rfl ξ

/-- A complex C⋆-matrix has finite real spectrum. -/
theorem finite_real_spectrum {n : Type*} [Fintype n] [DecidableEq n] (x : CStarMatrix n n ℂ) :
    (spectrum ℝ x).Finite := by
  -- transport `Matrix.finite_real_spectrum` along `CStarMatrix.ofMatrixStarAlgEquiv`
  have h := AlgEquiv.spectrum_eq
    ((ofMatrixStarAlgEquiv (n := n) (A := ℂ)).toAlgEquiv.restrictScalars ℝ) (ofMatrix.symm x)
  simp only [AlgEquiv.coe_restrictScalars, StarAlgEquiv.coe_toAlgEquiv,
    ← ofMatrix_eq_ofMatrixStarAlgEquiv, Equiv.apply_symm_apply] at h
  exact h ▸ (ofMatrix.symm x).finite_real_spectrum

end CStarMatrix
