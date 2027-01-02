/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.Simple.Isometry
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.ConjTranspose.Submatrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Nonsingular simple split quadratic forms

Fix a ring with involution `R`, a sign `ε` and a decoration `X ⊆ K₁(R)`. A split `ε`-quadratic
form `ψ` on `R^r` is nonsingular and `X`-simple when its symmetrization `ψ + ε ψᴴ` is invertible
with class in `X`. This file defines these forms, their `X`-isometries, block sums, negatives `-F`
and the hyperbolic forms, and proves Wall's Lemmas 5.3 and 5.4: a form is hyperbolic exactly when
it has a based lagrangian, and the sum of a form and its negative is hyperbolic.

## Main definitions

* `TauCeti.SplitQuadraticForm`: a nonsingular `X`-simple split `ε`-quadratic form on `R^r`.
* `TauCeti.SplitQuadraticForm.IsIsometric`: `X`-isometry of forms of the same rank.
* `TauCeti.SplitQuadraticForm.sum`, `TauCeti.SplitQuadraticForm.hyperbolic`: block sums and
  hyperbolic forms. The negative `-F` of a form is given by the `InvolutiveNeg` instance.
* `TauCeti.SplitQuadraticForm.IsBasedLagrangian`: based lagrangians.

## Main results

* `TauCeti.SplitQuadraticForm.IsIsometric.refl`, `TauCeti.SplitQuadraticForm.IsIsometric.symm`,
  `TauCeti.SplitQuadraticForm.IsIsometric.trans`: `X`-isometry is an equivalence relation.
* `TauCeti.SplitQuadraticForm.IsIsometric.sum`, `TauCeti.SplitQuadraticForm.IsIsometric.neg`:
  block sums and negatives of isometric forms are isometric.
* `TauCeti.SplitQuadraticForm.isSimplyIsometric_sum_comm`,
  `TauCeti.SplitQuadraticForm.isSimplyIsometric_sum_assoc`,
  `TauCeti.SplitQuadraticForm.isSimplyIsometric_sum_rank_zero`: the block sum is commutative and
  associative up to simple isometry, with the form of rank zero as a unit.
* `TauCeti.SplitQuadraticForm.neg_sum`: negation distributes over block sums.
* `TauCeti.SplitQuadraticForm.splitQuadraticRefinement_sum`,
  `TauCeti.SplitQuadraticForm.splitQuadraticRefinement_neg`,
  `TauCeti.SplitQuadraticForm.splitQuadraticRefinement_reindex`,
  `TauCeti.SplitQuadraticForm.splitQuadraticRefinement_hyperbolic`: the quadratic refinement of
  block sums, negatives, relabellings and hyperbolic forms.
* `TauCeti.SplitQuadraticForm.coe_hyperbolic_symmetrization`: the symmetrization of the
  hyperbolic form is the block matrix `(0 1; ε 0)`.
* `TauCeti.SplitQuadraticForm.isBasedLagrangian_iff`: the based lagrangians of a form are the
  images of the first summand under the `X`-isometries from the hyperbolic form.
* `TauCeti.SplitQuadraticForm.isIsometric_hyperbolic_iff`: **Wall's Lemma 5.3**.
* `TauCeti.SplitQuadraticForm.isIsometric_sum_neg`: **Wall's Lemma 5.4**.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §5.
* A. Ranicki, *Algebraic and Geometric Surgery* (2002), Proposition 11.56.
* The treatment of lagrangians follows `Novikov/WallSurgery/LGroup` in
  <https://github.com/FireflySentinel/novikov-conjecture>, restated here for matrices over an
  arbitrary ring with involution and a decoration `X`: a based lagrangian is the first half of an
  `X`-simple basis, and isometries are `X`-simple changes of basis.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

/-- A nonsingular `X`-simple split `ε`-quadratic form on the based free module `R^r`: a matrix `ψ`
whose symmetrization `ψ + ε ψᴴ` is invertible with class in the decoration `X`. -/
structure SplitQuadraticForm (R : Type*) [Ring R] [StarRing R] (ε : ℤˣ) (X : Decoration R)
    (r : ℕ) where
  /-- The matrix of the split form. -/
  ψ : Matrix (Fin r) (Fin r) R
  /-- The symmetrization, as an invertible matrix. -/
  symmetrization : GL (Fin r) R
  /-- The symmetrization is `ψ + ε ψᴴ`. -/
  coe_symmetrization : (symmetrization : Matrix (Fin r) (Fin r) R) = ψ + (ε : ℤ) • ψᴴ
  /-- The symmetrization is `X`-simple. -/
  symmetrization_mem : symmetrization ∈ X.simpleGL (Fin r)

namespace SplitQuadraticForm

variable {R : Type*} [Ring R] [StarRing R] {ε : ℤˣ} {X : Decoration R} {r s k : ℕ}

/-- A split form is determined by its matrix. -/
@[ext]
theorem ext {F G : SplitQuadraticForm R ε X r} (h : F.ψ = G.ψ) : F = G := by
  obtain ⟨ψ, L, hL, _⟩ := F
  obtain ⟨φ, M, hM, _⟩ := G
  subst h
  obtain rfl : L = M := Units.ext (hL.trans hM.symm)
  rfl

/-- There is exactly one form of rank zero. -/
instance : Unique (SplitQuadraticForm R ε X 0) where
  default := ⟨0, 1, Matrix.ext fun i => i.elim0, one_mem _⟩
  uniq _ := ext (Matrix.ext fun i => i.elim0)

/-- The block sum of two forms. -/
def sum (F : SplitQuadraticForm R ε X r) (G : SplitQuadraticForm R ε X s) :
    SplitQuadraticForm R ε X (r + s) where
  ψ := (fromBlocks F.ψ 0 0 G.ψ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  symmetrization := blockSumGL R (F.symmetrization, G.symmetrization)
  coe_symmetrization := by
    have h : fromBlocks (F.ψ + (ε : ℤ) • F.ψᴴ) 0 0 (G.ψ + (ε : ℤ) • G.ψᴴ) =
        fromBlocks F.ψ 0 0 G.ψ + (ε : ℤ) • (fromBlocks F.ψ 0 0 G.ψ)ᴴ := by
      rw [fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
      simp
    rw [coe_blockSumGL, F.coe_symmetrization, G.coe_symmetrization, h, reindex_apply,
      submatrix_add_zsmul_conjTranspose]
  symmetrization_mem := by
    rw [X.mem_simpleGL_fin_iff, AlgebraicK1.mk_blockSumGL]
    exact mul_mem (X.mem_simpleGL_fin_iff.1 F.symmetrization_mem)
      (X.mem_simpleGL_fin_iff.1 G.symmetrization_mem)

/-- The matrix of a block sum. -/
@[simp]
theorem sum_ψ (F : SplitQuadraticForm R ε X r) (G : SplitQuadraticForm R ε X s) :
    (F.sum G).ψ =
      (fromBlocks F.ψ 0 0 G.ψ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  (rfl)

/-- The symmetrization of a block sum is the block sum of the symmetrizations. -/
@[simp]
theorem sum_symmetrization (F : SplitQuadraticForm R ε X r) (G : SplitQuadraticForm R ε X s) :
    (F.sum G).symmetrization = blockSumGL R (F.symmetrization, G.symmetrization) :=
  (rfl)

/-- The negative of a form; negation is an involution. -/
instance : InvolutiveNeg (SplitQuadraticForm R ε X r) where
  neg F :=
    { ψ := -F.ψ
      symmetrization := -F.symmetrization
      coe_symmetrization := by
        rw [Units.val_neg, F.coe_symmetrization, conjTranspose_neg, smul_neg, neg_add]
      symmetrization_mem := X.neg_mem_simpleGL F.symmetrization_mem }
  neg_neg F := ext (neg_neg F.ψ)

/-- The matrix of the negative of a form. -/
@[simp]
theorem neg_ψ (F : SplitQuadraticForm R ε X r) : (-F).ψ = -F.ψ :=
  (rfl)

/-- The symmetrization of the negative of a form is the negative of the symmetrization. -/
@[simp]
theorem neg_symmetrization (F : SplitQuadraticForm R ε X r) :
    (-F).symmetrization = -F.symmetrization :=
  (rfl)

/-- Negation distributes over block sums. -/
theorem neg_sum (F : SplitQuadraticForm R ε X r) (G : SplitQuadraticForm R ε X s) :
    -(F.sum G) = (-F).sum (-G) := by
  have h : fromBlocks (-F.ψ) 0 0 (-G.ψ) = -fromBlocks F.ψ 0 0 G.ψ := by
    simp only [fromBlocks_neg, neg_zero]
  ext i j
  rw [neg_ψ, sum_ψ, sum_ψ, neg_ψ, neg_ψ, h, Matrix.neg_apply, submatrix_apply, submatrix_apply,
    Matrix.neg_apply]

/-- Relabelling the basis of a form. -/
def reindex (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r) : SplitQuadraticForm R ε X s where
  ψ := F.ψ.submatrix e.symm e.symm
  symmetrization := e.reindexGL R F.symmetrization
  coe_symmetrization := by
    rw [Equiv.coe_reindexGL, F.coe_symmetrization,
      submatrix_add_zsmul_conjTranspose]
  symmetrization_mem := (X.reindexGL_mem_simpleGL_iff e).2 F.symmetrization_mem

/-- The matrix of a relabelled form. -/
@[simp]
theorem reindex_ψ (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r) :
    (F.reindex e).ψ = F.ψ.submatrix e.symm e.symm :=
  (rfl)

/-- The symmetrization of a relabelled form is the relabelled symmetrization. -/
@[simp]
theorem reindex_symmetrization (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r) :
    (F.reindex e).symmetrization = e.reindexGL R F.symmetrization :=
  (rfl)

/-- The matrix `(0 1; ε 0)` of the symmetrization of the hyperbolic form, as the product of the
block diagonal sign matrix `(1 0; 0 ε)` and the permutation matrix swapping the two summands. -/
private theorem coe_hyperbolicSymmetrization (R : Type*) [Ring R] (ε : ℤˣ) (r : ℕ) :
    (finSumFinEquiv.reindexGL R
      (fromBlocksGL (1, GeneralLinearGroup.scalar (Fin r)
          (Units.map (Int.castRingHom R : ℤ →* R) ε)) *
        permutationGL (Equiv.sumComm (Fin r) (Fin r))) : Matrix (Fin (r + r)) (Fin (r + r)) R) =
      (fromBlocks 0 1 ((ε : ℤ) • 1) 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [Equiv.coe_reindexGL, Units.val_mul, coe_fromBlocksGL, permutationGL_coe,
    ← Matrix.permMatrixHom_apply, Matrix.mul_permMatrixHom,
    Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_right]
  simp [GeneralLinearGroup.coe_scalar]

variable (R ε X) in
/-- The hyperbolic form `(0 1; 0 0)` of rank `2r`. -/
def hyperbolic (r : ℕ) : SplitQuadraticForm R ε X (r + r) where
  ψ := hyperbolicMatrix R r
  symmetrization :=
    finSumFinEquiv.reindexGL R
      (fromBlocksGL (1, GeneralLinearGroup.scalar (Fin r)
          (Units.map (Int.castRingHom R : ℤ →* R) ε)) *
        permutationGL (Equiv.sumComm (Fin r) (Fin r)))
  coe_symmetrization := by
    rw [coe_hyperbolicSymmetrization, hyperbolicMatrix_eq_submatrix,
      ← submatrix_add_zsmul_conjTranspose, fromBlocks_conjTranspose, fromBlocks_smul,
      fromBlocks_add]
    simp
  symmetrization_mem :=
    (X.reindexGL_mem_simpleGL_iff _).2 <|
      mul_mem (X.fromBlocksGL_mem_simpleGL (one_mem _) (X.scalar_intUnit_mem_simpleGL ε))
        (X.permutationGL_mem_simpleGL _)

/-- The matrix of the hyperbolic form. -/
@[simp]
theorem hyperbolic_ψ (r : ℕ) : (hyperbolic R ε X r).ψ = hyperbolicMatrix R r :=
  (rfl)

/-- The symmetrization of the hyperbolic form is the block matrix `(0 1; ε 0)`, relabelled along
`Fin r ⊕ Fin r ≃ Fin (r + r)`. -/
@[simp]
theorem coe_hyperbolic_symmetrization (r : ℕ) :
    ((hyperbolic R ε X r).symmetrization : Matrix (Fin (r + r)) (Fin (r + r)) R) =
      (fromBlocks 0 1 ((ε : ℤ) • 1) 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  coe_hyperbolicSymmetrization R ε r

/-- An **`X`-isometry** from `F` to `G` is an `X`-simple matrix `A` with `A ψ_G Aᴴ ∼ ψ_F`; the
forms are `X`-isometric when there is one. -/
def IsIsometric (F G : SplitQuadraticForm R ε X r) : Prop :=
  ∃ A ∈ X.simpleGL (Fin r),
    QuadraticRel ε ((A : Matrix (Fin r) (Fin r) R) * G.ψ * (A : Matrix _ _ R)ᴴ) F.ψ

/-- The defining property of `TauCeti.SplitQuadraticForm.IsIsometric`. -/
theorem isIsometric_def {F G : SplitQuadraticForm R ε X r} :
    F.IsIsometric G ↔ ∃ A ∈ X.simpleGL (Fin r),
      QuadraticRel ε ((A : Matrix (Fin r) (Fin r) R) * G.ψ * (A : Matrix _ _ R)ᴴ) F.ψ :=
  Iff.rfl

/-- Forms of the same rank are `X`-isometric exactly when their matrices are simply isometric:
relabelling the basis is an `X`-simple change of basis. -/
theorem isIsometric_iff_isSimplyIsometric {F G : SplitQuadraticForm R ε X r} :
    F.IsIsometric G ↔ IsSimplyIsometric X ε F.ψ G.ψ :=
  isIsometric_def.trans isSimplyIsometric_iff_exists_quadraticRel.symm

/-- `X`-isometry is reflexive. -/
@[refl]
protected theorem IsIsometric.refl (F : SplitQuadraticForm R ε X r) : F.IsIsometric F :=
  isIsometric_iff_isSimplyIsometric.2 (IsSimplyIsometric.refl _)

/-- `X`-isometry is symmetric. -/
@[symm]
protected theorem IsIsometric.symm {F G : SplitQuadraticForm R ε X r} (h : F.IsIsometric G) :
    G.IsIsometric F :=
  isIsometric_iff_isSimplyIsometric.2 (isIsometric_iff_isSimplyIsometric.1 h).symm

/-- `X`-isometry is transitive. -/
@[trans]
protected theorem IsIsometric.trans {F G K : SplitQuadraticForm R ε X r} (h : F.IsIsometric G)
    (h' : G.IsIsometric K) : F.IsIsometric K :=
  isIsometric_iff_isSimplyIsometric.2
    ((isIsometric_iff_isSimplyIsometric.1 h).trans (isIsometric_iff_isSimplyIsometric.1 h'))

/-- `X`-isometry is an equivalence relation. -/
theorem isIsometric_equivalence :
    Equivalence (IsIsometric (R := R) (ε := ε) (X := X) (r := r)) :=
  ⟨IsIsometric.refl, IsIsometric.symm, IsIsometric.trans⟩

/-- Negation preserves `X`-isometry. -/
theorem IsIsometric.neg {F G : SplitQuadraticForm R ε X r} (h : F.IsIsometric G) :
    (-F).IsIsometric (-G) :=
  isIsometric_iff_isSimplyIsometric.2 (isIsometric_iff_isSimplyIsometric.1 h).neg

/-- The matrix of a relabelled form is simply isometric to the matrix of the form. -/
theorem isSimplyIsometric_reindex (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r) :
    IsSimplyIsometric X ε (F.reindex e).ψ F.ψ := by
  rw [reindex_ψ]
  exact Matrix.isSimplyIsometric_submatrix_left _ _

/-- Relabelling the basis of a form of rank `r` gives an `X`-isometric form. -/
theorem isIsometric_reindex (σ : Equiv.Perm (Fin r)) (F : SplitQuadraticForm R ε X r) :
    (F.reindex σ).IsIsometric F :=
  isIsometric_iff_isSimplyIsometric.2 (isSimplyIsometric_reindex σ F)

/-- The matrix of a block sum is simply isometric to the block matrix of its summands. -/
theorem isSimplyIsometric_sum (F : SplitQuadraticForm R ε X r)
    (G : SplitQuadraticForm R ε X s) :
    IsSimplyIsometric X ε (F.sum G).ψ (fromBlocks F.ψ 0 0 G.ψ) := by
  rw [sum_ψ]
  exact Matrix.isSimplyIsometric_submatrix_left _ _

/-- Block sums preserve `X`-isometry. -/
theorem IsIsometric.sum {F F' : SplitQuadraticForm R ε X r} {G G' : SplitQuadraticForm R ε X s}
    (h : F.IsIsometric F') (h' : G.IsIsometric G') : (F.sum G).IsIsometric (F'.sum G') :=
  isIsometric_iff_isSimplyIsometric.2 <| (isSimplyIsometric_sum F G).trans <|
    ((isIsometric_iff_isSimplyIsometric.1 h).fromBlocks
      (isIsometric_iff_isSimplyIsometric.1 h')).trans (isSimplyIsometric_sum F' G').symm

/-- The block sum is commutative up to simple isometry. -/
theorem isSimplyIsometric_sum_comm (F : SplitQuadraticForm R ε X r)
    (G : SplitQuadraticForm R ε X s) :
    IsSimplyIsometric X ε (F.sum G).ψ (G.sum F).ψ :=
  (isSimplyIsometric_sum F G).trans <|
    (isSimplyIsometric_fromBlocks_comm _ _).trans (isSimplyIsometric_sum G F).symm

/-- The block sum is associative up to simple isometry. -/
theorem isSimplyIsometric_sum_assoc (F : SplitQuadraticForm R ε X r)
    (G : SplitQuadraticForm R ε X s) (H : SplitQuadraticForm R ε X k) :
    IsSimplyIsometric X ε ((F.sum G).sum H).ψ (F.sum (G.sum H)).ψ :=
  (isSimplyIsometric_sum _ _).trans <|
    ((isSimplyIsometric_sum F G).fromBlocks (.refl _)).trans <|
      (isSimplyIsometric_fromBlocks_assoc _ _ _).trans <|
        ((IsSimplyIsometric.refl _).fromBlocks (isSimplyIsometric_sum G H).symm).trans
          (isSimplyIsometric_sum _ _).symm

/-- A form of rank zero is a unit for the block sum up to simple isometry. -/
theorem isSimplyIsometric_sum_rank_zero (F : SplitQuadraticForm R ε X r)
    (Z : SplitQuadraticForm R ε X 0) : IsSimplyIsometric X ε (F.sum Z).ψ F.ψ :=
  (isSimplyIsometric_sum F Z).trans (isSimplyIsometric_fromBlocks_of_isEmpty _ _)

omit [Ring R] [StarRing R] in
/-- Splitting a row vector of length `r + s` into its two halves. -/
private theorem comp_finSumFinEquiv (x : Fin (r + s) → R) :
    x ∘ finSumFinEquiv = Sum.elim (fun i => x (Fin.castAdd s i)) fun j => x (Fin.natAdd r j) :=
  funext fun i => by cases i <;> simp

/-- The quadratic refinement of a block sum is the sum of the refinements of the summands on the
two halves of a row vector. -/
theorem splitQuadraticRefinement_sum (F : SplitQuadraticForm R ε X r)
    (G : SplitQuadraticForm R ε X s) (x : Fin (r + s) → R) :
    (F.sum G).ψ.splitQuadraticRefinement ε x =
      F.ψ.splitQuadraticRefinement ε (fun i => x (Fin.castAdd s i)) +
        G.ψ.splitQuadraticRefinement ε fun j => x (Fin.natAdd r j) := by
  rw [sum_ψ, splitQuadraticRefinement_submatrix_equiv, Equiv.symm_symm, comp_finSumFinEquiv,
    splitQuadraticRefinement_fromBlocks_zero]

/-- The quadratic refinement of `-F` is the negative of the quadratic refinement of `F`. -/
theorem splitQuadraticRefinement_neg (F : SplitQuadraticForm R ε X r) (x : Fin r → R) :
    (-F).ψ.splitQuadraticRefinement ε x = -F.ψ.splitQuadraticRefinement ε x := by
  rw [neg_ψ, Matrix.splitQuadraticRefinement_neg]

/-- The quadratic refinement of a relabelled form is the refinement of the form at the relabelled
row vector. -/
theorem splitQuadraticRefinement_reindex (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r)
    (x : Fin s → R) :
    (F.reindex e).ψ.splitQuadraticRefinement ε x = F.ψ.splitQuadraticRefinement ε (x ∘ e) := by
  rw [reindex_ψ, splitQuadraticRefinement_submatrix_equiv, Equiv.symm_symm]

/-- The quadratic refinement of the hyperbolic form at `(x, y)` is the class of `x ⬝ᵥ star y`. -/
theorem splitQuadraticRefinement_hyperbolic (r : ℕ) (x : Fin (r + r) → R) :
    (hyperbolic R ε X r).ψ.splitQuadraticRefinement ε x =
      QuotientAddGroup.mk
        ((fun i => x (Fin.castAdd r i)) ⬝ᵥ star fun j => x (Fin.natAdd r j)) := by
  rw [hyperbolic_ψ, hyperbolicMatrix_eq_submatrix, splitQuadraticRefinement_submatrix_equiv,
    Equiv.symm_symm, comp_finSumFinEquiv, splitQuadraticRefinement_fromBlocks_zero_one_zero_zero]

/-- The matrix of the hyperbolic form is simply isometric to the block matrix `(0 1; 0 0)`. -/
theorem isSimplyIsometric_hyperbolic_ψ (r : ℕ) :
    IsSimplyIsometric X ε (hyperbolic R ε X r).ψ
      (fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) := by
  rw [hyperbolic_ψ, hyperbolicMatrix_eq_submatrix]
  exact Matrix.isSimplyIsometric_submatrix_left _ _

/-- The block sum of the hyperbolic forms of ranks `2m` and `2n` is simply isometric to the
hyperbolic form of rank `2(m + n)`. -/
theorem isSimplyIsometric_hyperbolic_sum_hyperbolic (m n : ℕ) :
    IsSimplyIsometric X ε ((hyperbolic R ε X m).sum (hyperbolic R ε X n)).ψ
      (hyperbolic R ε X (m + n)).ψ :=
  (isSimplyIsometric_sum _ _).trans <|
    ((isSimplyIsometric_hyperbolic_ψ m).fromBlocks (isSimplyIsometric_hyperbolic_ψ n)).trans <|
      isSimplyIsometric_fromBlocks_hyperbolic.trans <|
        finSumFinEquiv.isSimplyIsometric_hyperbolic.trans
          (isSimplyIsometric_hyperbolic_ψ (m + n)).symm

/-- A **based lagrangian** of a form of rank `2k`: `k` rows `P` which are the first half of an
`X`-simple basis `U` of `R^(2k)`, on which the form vanishes and which the symmetrization pairs
`X`-simply with the second half of the basis. -/
def IsBasedLagrangian (F : SplitQuadraticForm R ε X (k + k))
    (P : Matrix (Fin k) (Fin (k + k)) R) : Prop :=
  QuadraticRel ε (P * F.ψ * Pᴴ) 0 ∧
    ∃ U ∈ X.simpleGL (Fin (k + k)),
      (U : Matrix (Fin (k + k)) (Fin (k + k)) R).submatrix (Fin.castAdd k) id = P ∧
        ∃ B ∈ X.simpleGL (Fin k),
          (B : Matrix (Fin k) (Fin k) R) =
            ((U : Matrix (Fin (k + k)) (Fin (k + k)) R) *
              (F.symmetrization : Matrix (Fin (k + k)) (Fin (k + k)) R) *
              (U : Matrix _ _ R)ᴴ).submatrix (Fin.castAdd k) (Fin.natAdd k)

/-- The defining property of `TauCeti.SplitQuadraticForm.IsBasedLagrangian`. -/
theorem isBasedLagrangian_def {F : SplitQuadraticForm R ε X (k + k)}
    {P : Matrix (Fin k) (Fin (k + k)) R} :
    F.IsBasedLagrangian P ↔ QuadraticRel ε (P * F.ψ * Pᴴ) 0 ∧
      ∃ U ∈ X.simpleGL (Fin (k + k)),
        (U : Matrix (Fin (k + k)) (Fin (k + k)) R).submatrix (Fin.castAdd k) id = P ∧
          ∃ B ∈ X.simpleGL (Fin k),
            (B : Matrix (Fin k) (Fin k) R) =
              ((U : Matrix (Fin (k + k)) (Fin (k + k)) R) *
                (F.symmetrization : Matrix (Fin (k + k)) (Fin (k + k)) R) *
                (U : Matrix _ _ R)ᴴ).submatrix (Fin.castAdd k) (Fin.natAdd k) :=
  Iff.rfl

/-- The pullback of the symmetrization along a matrix `A` is the symmetrization of the pullback
of the form: `A (ψ + ε ψᴴ) Aᴴ = A ψ Aᴴ + ε (A ψ Aᴴ)ᴴ`. -/
theorem mul_symmetrization_mul_conjTranspose {ι : Type*} (F : SplitQuadraticForm R ε X r)
    (A : Matrix ι (Fin r) R) :
    A * (F.symmetrization : Matrix (Fin r) (Fin r) R) * Aᴴ =
      A * F.ψ * Aᴴ + (ε : ℤ) • (A * F.ψ * Aᴴ)ᴴ := by
  rw [F.coe_symmetrization, mul_add_zsmul_conjTranspose_mul_conjTranspose]

/-- **Based lagrangians are images of the first summand**: `P` is a based lagrangian of a form `F`
of rank `2k` exactly when it consists of the first `k` rows of an `X`-simple matrix `U` with
`U ψ_F Uᴴ ∼ ψ_H`, that is, of an `X`-isometry `U` from the hyperbolic form `H` to `F`. -/
theorem isBasedLagrangian_iff {F : SplitQuadraticForm R ε X (k + k)}
    {P : Matrix (Fin k) (Fin (k + k)) R} :
    F.IsBasedLagrangian P ↔ ∃ U ∈ X.simpleGL (Fin (k + k)),
      (U : Matrix (Fin (k + k)) (Fin (k + k)) R).submatrix (Fin.castAdd k) id = P ∧
        QuadraticRel ε ((U : Matrix (Fin (k + k)) (Fin (k + k)) R) * F.ψ * (U : Matrix _ _ R)ᴴ)
          (hyperbolic R ε X k).ψ := by
  constructor
  · rintro ⟨hP, U, hU, rfl, B, hB, hBU⟩
    set ψ' := ((U : Matrix (Fin (k + k)) (Fin (k + k)) R) * F.ψ *
      (U : Matrix _ _ R)ᴴ).submatrix finSumFinEquiv finSumFinEquiv with hψ'
    have h₁₁ : QuadraticRel ε ψ'.toBlocks₁₁ 0 := by
      have h : ψ'.toBlocks₁₁ = ((U : Matrix (Fin (k + k)) (Fin (k + k)) R) * F.ψ *
          (U : Matrix _ _ R)ᴴ).submatrix (Fin.castAdd k) (Fin.castAdd k) := by
        refine Matrix.ext fun i j => ?_
        simp [hψ', toBlocks₁₁]
      rwa [h, ← submatrix_mul_mul_submatrix, ← conjTranspose_submatrix]
    have h₁₂ : (B : Matrix (Fin k) (Fin k) R) =
        ψ'.toBlocks₁₂ + (ε : ℤ) • ψ'.toBlocks₂₁ᴴ := by
      rw [hBU, F.mul_symmetrization_mul_conjTranspose]
      refine Matrix.ext fun i j => ?_
      simp only [hψ', toBlocks₁₂, toBlocks₂₁, submatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, conjTranspose_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right]
    obtain ⟨C, hC, hC₁₁, hC₁₂, hrel⟩ := exists_quadraticRel_hyperbolic h₁₁ hB h₁₂
    refine ⟨finSumFinEquiv.reindexGL R C * U,
      mul_mem ((X.reindexGL_mem_simpleGL_iff _).2 hC) hU, ?_, ?_⟩
    · have h₁ (i j : Fin k) : (C : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) (.inl i) (.inl j) =
          (1 : Matrix (Fin k) (Fin k) R) i j := by
        simpa [toBlocks₁₁] using congrFun₂ hC₁₁ i j
      have h₂ (i j : Fin k) :
          (C : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) (.inl i) (.inr j) = 0 := by
        simpa [toBlocks₁₂] using congrFun₂ hC₁₂ i j
      have h₃ (x : Fin k) : finSumFinEquiv.symm (x.addNat k) = (.inr x : Fin k ⊕ Fin k) := by
        rw [← Fin.natAdd_eq_addNat, finSumFinEquiv_symm_apply_natAdd]
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, Fin.sum_univ_add, h₁, h₂, h₃, Matrix.one_apply]
    · have h := hrel.submatrix finSumFinEquiv.symm
      rw [Equiv.submatrix_mul_mul_conjTranspose, Equiv.symm_symm, hψ', submatrix_submatrix,
        Equiv.self_comp_symm, submatrix_id_id, ← hyperbolicMatrix_eq_submatrix] at h
      rw [Units.val_mul, conjTranspose_mul, hyperbolic_ψ]
      simpa only [Matrix.mul_assoc] using h
  · rintro ⟨U, hU, rfl, h⟩
    rw [hyperbolic_ψ] at h
    refine ⟨?_, U, hU, rfl, 1, one_mem _, ?_⟩
    · have h₀ : (hyperbolicMatrix R k).submatrix (Fin.castAdd k) (Fin.castAdd k) = 0 := by
        refine Matrix.ext fun i j => ?_
        simp [hyperbolicMatrix_eq_submatrix]
      have h' := h.submatrix (Fin.castAdd k)
      rwa [h₀, ← submatrix_mul_mul_submatrix, ← conjTranspose_submatrix] at h'
    · rw [Units.val_one, F.mul_symmetrization_mul_conjTranspose, h.add_zsmul_conjTranspose_eq]
      refine Matrix.ext fun i j => ?_
      simp only [hyperbolicMatrix_eq_submatrix, submatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, conjTranspose_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        Matrix.zero_apply, star_zero, smul_zero, add_zero]

/-- A form which is `X`-isometric to the hyperbolic form has a based lagrangian: the preimage of
the first summand. -/
theorem IsIsometric.exists_isBasedLagrangian {F : SplitQuadraticForm R ε X (k + k)}
    (hF : F.IsIsometric (hyperbolic R ε X k)) : ∃ P, F.IsBasedLagrangian P := by
  obtain ⟨U, hU, h⟩ := hF.symm
  exact ⟨_, isBasedLagrangian_iff.2 ⟨U, hU, rfl, h⟩⟩

/-- A form with a based lagrangian is `X`-isometric to the hyperbolic form. -/
theorem IsBasedLagrangian.isIsometric_hyperbolic {F : SplitQuadraticForm R ε X (k + k)}
    {P : Matrix (Fin k) (Fin (k + k)) R} (hF : F.IsBasedLagrangian P) :
    F.IsIsometric (hyperbolic R ε X k) := by
  obtain ⟨U, hU, -, h⟩ := isBasedLagrangian_iff.1 hF
  exact IsIsometric.symm ⟨U, hU, h⟩

/-- **Wall's Lemma 5.3**: a form is `X`-isometric to the hyperbolic form exactly when it has a
based lagrangian. -/
theorem isIsometric_hyperbolic_iff (F : SplitQuadraticForm R ε X (k + k)) :
    F.IsIsometric (hyperbolic R ε X k) ↔ ∃ P, F.IsBasedLagrangian P :=
  ⟨IsIsometric.exists_isBasedLagrangian, fun ⟨_, hP⟩ => hP.isIsometric_hyperbolic⟩

/-- **Wall's Lemma 5.4**: the sum of a form and its negative is `X`-isometric to the hyperbolic
form. -/
theorem isIsometric_sum_neg (F : SplitQuadraticForm R ε X r) :
    (F.sum (-F)).IsIsometric (hyperbolic R ε X r) := by
  refine isIsometric_iff_isSimplyIsometric.2 ((isSimplyIsometric_sum F (-F)).trans ?_)
  rw [neg_ψ]
  exact (isSimplyIsometric_fromBlocks_neg F.symmetrization_mem F.coe_symmetrization).trans
    (isSimplyIsometric_hyperbolic_ψ r).symm

end SplitQuadraticForm

end TauCeti
