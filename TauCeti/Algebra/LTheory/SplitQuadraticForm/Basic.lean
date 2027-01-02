/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.Simple.Isometry
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Sum
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.ConjTranspose.Submatrix
import TauCeti.LinearAlgebra.Matrix.Block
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
* `TauCeti.SplitQuadraticForm.IsIsometry`: a given matrix is an `X`-isometry between two forms.
* `TauCeti.SplitQuadraticForm.IsIsometric`: `X`-isometry of forms of the same rank.
* `TauCeti.SplitQuadraticForm.sum`, `TauCeti.SplitQuadraticForm.hyperbolic`: block sums and
  hyperbolic forms. The negative `-F` of a form is given by the `InvolutiveNeg` instance.
* `TauCeti.SplitQuadraticForm.IsBasedLagrangian`: based lagrangians.

## Main results

* `TauCeti.SplitQuadraticForm.isIsometry_one`, `TauCeti.SplitQuadraticForm.IsIsometry.mul`,
  `TauCeti.SplitQuadraticForm.IsIsometry.inv`: identities, composites and inverses of
  `X`-isometries.
* `TauCeti.SplitQuadraticForm.IsIsometry.sum`, `TauCeti.SplitQuadraticForm.IsIsometry.neg`: the
  block sum of `X`-isometries is an `X`-isometry of the block sums, and an `X`-isometry of forms is
  one of their negatives.
* `TauCeti.SplitQuadraticForm.isIsometry_iff_symmetrization_splitQuadraticRefinement`: the
  `X`-isometries are the `X`-simple matrices preserving the symmetrization `λ` and the quadratic
  refinement `μ`.
* `TauCeti.SplitQuadraticForm.IsIsometry.isBasedLagrangian_mul`: an `X`-isometry carries based
  lagrangians to based lagrangians.
* `TauCeti.SplitQuadraticForm.IsBasedLagrangian.neg`,
  `TauCeti.SplitQuadraticForm.IsBasedLagrangian.reindex`,
  `TauCeti.SplitQuadraticForm.IsBasedLagrangian.sum`: based lagrangians of negatives, relabellings
  and block sums.
* `TauCeti.SplitQuadraticForm.IsIsometric.refl`, `TauCeti.SplitQuadraticForm.IsIsometric.symm`,
  `TauCeti.SplitQuadraticForm.IsIsometric.trans`: `X`-isometry is an equivalence relation.
* `TauCeti.SplitQuadraticForm.IsIsometric.sum`, `TauCeti.SplitQuadraticForm.IsIsometric.neg`:
  block sums and negatives of isometric forms are isometric.
* `TauCeti.SplitQuadraticForm.isSimplyIsometric_sum_comm`,
  `TauCeti.SplitQuadraticForm.isSimplyIsometric_sum_assoc`,
  `TauCeti.SplitQuadraticForm.isSimplyIsometric_sum_rank_zero`: the block sum is commutative and
  associative up to simple isometry, with the form of rank zero as a unit.
* `TauCeti.SplitQuadraticForm.isSimplyIsometric_sum_sum`,
  `TauCeti.SplitQuadraticForm.isSimplyIsometric_sum_sum_sum_comm`: block sums of simply isometric
  forms are simply isometric, and exchanging the middle summands of `(A ⊕ B) ⊕ (C ⊕ D)` gives a
  simply isometric form.
* `TauCeti.SplitQuadraticForm.reindex_hyperbolic_sum_hyperbolic`: relabelled by the exchange of
  the middle blocks, the block sum of hyperbolic forms is the hyperbolic form.
* `TauCeti.SplitQuadraticForm.isIsometry_neg_hyperbolic`,
  `TauCeti.SplitQuadraticForm.isSimplyIsometric_neg_hyperbolic`: the change of basis `(1 0; 0 -1)`
  is an `X`-isometry from the negative of the hyperbolic form to it.
* `TauCeti.SplitQuadraticForm.isIsometry_reindex`, `TauCeti.SplitQuadraticForm.IsIsometry.reindex`:
  relabelling a form along `σ` is the `X`-isometry of the permutation matrix of `σ`, and
  relabelling both forms relabels an `X`-isometry. `reindex_refl`, `reindex_reindex` and
  `neg_reindex` give the identity and composition laws and the compatibility with negation.
* `TauCeti.SplitQuadraticForm.neg_sum`: negation distributes over block sums.
* `TauCeti.SplitQuadraticForm.splitQuadraticRefinement_sum`,
  `TauCeti.SplitQuadraticForm.splitQuadraticRefinement_neg`,
  `TauCeti.SplitQuadraticForm.splitQuadraticRefinement_reindex`,
  `TauCeti.SplitQuadraticForm.splitQuadraticRefinement_hyperbolic`: the quadratic refinement of
  block sums, negatives, relabellings and hyperbolic forms.
* `TauCeti.SplitQuadraticForm.coe_hyperbolic_symmetrization`: the symmetrization of the
  hyperbolic form is the block matrix `(0 1; ε 0)`.
* `TauCeti.SplitQuadraticForm.isBasedLagrangian_iff`: the based lagrangians of a form are the
  first halves of the `X`-isometries from the hyperbolic form.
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
  symmetrization_mem := X.blockSumGL_mem_simpleGL F.symmetrization_mem G.symmetrization_mem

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

/-- Relabelling along `e` and then along `e'` is relabelling along the composite. -/
@[simp]
theorem reindex_reindex {t : ℕ} (e : Fin r ≃ Fin s) (e' : Fin s ≃ Fin t)
    (F : SplitQuadraticForm R ε X r) : (F.reindex e).reindex e' = F.reindex (e.trans e') := by
  ext i j
  simp

/-- Relabelling along the identity does not change a form. -/
@[simp]
theorem reindex_refl (F : SplitQuadraticForm R ε X r) : F.reindex (Equiv.refl _) = F := by
  ext i j
  simp

/-- Negation commutes with relabelling. -/
theorem neg_reindex (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r) :
    -(F.reindex e) = (-F).reindex e := by
  ext i j
  simp

/-- The matrix `(0 1; ε 0)` of the symmetrization of the hyperbolic form, as the product of the
block diagonal sign matrix `(1 0; 0 ε)` and the permutation matrix swapping the two summands. -/
private theorem coe_hyperbolicSymmetrization (R : Type*) [Ring R] (ε : ℤˣ) (r : ℕ) :
    (finSumFinEquiv.reindexGL R
      (fromBlocksGL (1, GeneralLinearGroup.scalar (Fin r)
          (Units.map (Int.castRingHom R : ℤ →* R) ε)) *
        permutationGL (Equiv.sumComm (Fin r) (Fin r))) : Matrix (Fin (r + r)) (Fin (r + r)) R) =
      (fromBlocks 0 1 ((ε : ℤ) • 1) 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [Equiv.coe_reindexGL, Units.val_mul, coe_fromBlocksGL, permutationGL_coe,
    ← Matrix.permMatrixHom_apply, fromBlocks_mul_permMatrixHom_sumComm]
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

/-- An **`X`-isometry** `A` from `F` to `G`: an `X`-simple matrix with `A ψ_G Aᴴ ∼ ψ_F`. -/
structure IsIsometry (F G : SplitQuadraticForm R ε X r) (A : GL (Fin r) R) : Prop where
  /-- An `X`-isometry is `X`-simple. -/
  mem_simpleGL : A ∈ X.simpleGL (Fin r)
  /-- An `X`-isometry carries the matrix of `G` to that of `F`, up to the relation on split
  forms. -/
  quadraticRel : QuadraticRel ε ((A : Matrix (Fin r) (Fin r) R) * G.ψ * (A : Matrix _ _ R)ᴴ) F.ψ

/-- The defining property of `TauCeti.SplitQuadraticForm.IsIsometry`. -/
theorem isIsometry_iff {F G : SplitQuadraticForm R ε X r} {A : GL (Fin r) R} :
    F.IsIsometry G A ↔ A ∈ X.simpleGL (Fin r) ∧
      QuadraticRel ε ((A : Matrix (Fin r) (Fin r) R) * G.ψ * (A : Matrix _ _ R)ᴴ) F.ψ :=
  ⟨fun h => ⟨h.mem_simpleGL, h.quadraticRel⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩

/-- The identity is an `X`-isometry from a form to itself. -/
theorem isIsometry_one (F : SplitQuadraticForm R ε X r) : F.IsIsometry F 1 :=
  ⟨one_mem _, by simpa using QuadraticRel.refl ε F.ψ⟩

/-- The composite of two `X`-isometries is an `X`-isometry. -/
theorem IsIsometry.mul {F G K : SplitQuadraticForm R ε X r} {A B : GL (Fin r) R}
    (h : F.IsIsometry G A) (h' : G.IsIsometry K B) : F.IsIsometry K (A * B) := by
  refine ⟨mul_mem h.mem_simpleGL h'.mem_simpleGL, ?_⟩
  have h'' := (h'.quadraticRel.mul_mul_conjTranspose (A : Matrix (Fin r) (Fin r) R)).trans
    h.quadraticRel
  rw [Units.val_mul, conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using h''

/-- The inverse of an `X`-isometry from `F` to `G` is an `X`-isometry from `G` to `F`. -/
theorem IsIsometry.inv {F G : SplitQuadraticForm R ε X r} {A : GL (Fin r) R}
    (h : F.IsIsometry G A) : G.IsIsometry F A⁻¹ :=
  ⟨inv_mem h.mem_simpleGL, (quadraticRel_mul_mul_conjTranspose_iff.1 h.quadraticRel).symm⟩

/-- An `X`-isometry from `F` to `G` is an `X`-isometry from `-F` to `-G`. -/
theorem IsIsometry.neg {F G : SplitQuadraticForm R ε X r} {A : GL (Fin r) R}
    (h : F.IsIsometry G A) : (-F).IsIsometry (-G) A := by
  refine ⟨h.mem_simpleGL, ?_⟩
  rw [neg_ψ, neg_ψ, Matrix.mul_neg, Matrix.neg_mul]
  exact h.quadraticRel.neg

/-- Congruence by the block sum `blockSumGL R (A, B)` of a block-diagonal matrix indexed by
`Fin (r + s)` is the block sum of the congruences by `A` and by `B`. -/
private theorem coe_blockSumGL_mul_mul_conjTranspose (A : GL (Fin r) R) (B : GL (Fin s) R)
    (M : Matrix (Fin r) (Fin r) R) (N : Matrix (Fin s) (Fin s) R) :
    (blockSumGL R (A, B) : Matrix (Fin (r + s)) (Fin (r + s)) R) *
        (fromBlocks M 0 0 N).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        (blockSumGL R (A, B) : Matrix (Fin (r + s)) (Fin (r + s)) R)ᴴ =
      (fromBlocks ((A : Matrix (Fin r) (Fin r) R) * M * (A : Matrix (Fin r) (Fin r) R)ᴴ) 0 0
        ((B : Matrix (Fin s) (Fin s) R) * N * (B : Matrix (Fin s) (Fin s) R)ᴴ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [coe_blockSumGL, reindex_apply, submatrix_mul_submatrix_mul_conjTranspose,
    fromBlocks_mul_fromBlocks_mul_conjTranspose_fromBlocks]

/-- The block sum of `X`-isometries `A : F → F'` and `B : G → G'` is an `X`-isometry from
`F ⊕ G` to `F' ⊕ G'`. -/
theorem IsIsometry.sum {F F' : SplitQuadraticForm R ε X r} {G G' : SplitQuadraticForm R ε X s}
    {A : GL (Fin r) R} {B : GL (Fin s) R} (h : F.IsIsometry F' A) (h' : G.IsIsometry G' B) :
    (F.sum G).IsIsometry (F'.sum G') (blockSumGL R (A, B)) := by
  refine ⟨X.blockSumGL_mem_simpleGL h.mem_simpleGL h'.mem_simpleGL, ?_⟩
  rw [sum_ψ, sum_ψ, coe_blockSumGL_mul_mul_conjTranspose]
  exact (h.quadraticRel.fromBlocks h'.quadraticRel).submatrix _

/-- Forms `F` and `G` of the same rank are **`X`-isometric** when there is an `X`-isometry from `F`
to `G`. -/
def IsIsometric (F G : SplitQuadraticForm R ε X r) : Prop :=
  ∃ A, F.IsIsometry G A

/-- The defining property of `TauCeti.SplitQuadraticForm.IsIsometric`. -/
theorem isIsometric_def {F G : SplitQuadraticForm R ε X r} :
    F.IsIsometric G ↔ ∃ A, F.IsIsometry G A :=
  Iff.rfl

/-- Forms of the same rank are `X`-isometric exactly when their matrices are simply isometric:
relabelling the basis is an `X`-simple change of basis. -/
theorem isIsometric_iff_isSimplyIsometric {F G : SplitQuadraticForm R ε X r} :
    F.IsIsometric G ↔ IsSimplyIsometric X ε F.ψ G.ψ :=
  isIsometric_def.trans
    ((exists_congr fun _ => isIsometry_iff).trans isSimplyIsometric_iff_exists_quadraticRel.symm)

/-- `X`-isometry is reflexive. -/
@[refl]
protected theorem IsIsometric.refl (F : SplitQuadraticForm R ε X r) : F.IsIsometric F :=
  ⟨1, isIsometry_one F⟩

/-- `X`-isometry is symmetric. -/
@[symm]
protected theorem IsIsometric.symm {F G : SplitQuadraticForm R ε X r} (h : F.IsIsometric G) :
    G.IsIsometric F :=
  let ⟨A, hA⟩ := h
  ⟨A⁻¹, hA.inv⟩

/-- `X`-isometry is transitive. -/
@[trans]
protected theorem IsIsometric.trans {F G K : SplitQuadraticForm R ε X r} (h : F.IsIsometric G)
    (h' : G.IsIsometric K) : F.IsIsometric K :=
  let ⟨A, hA⟩ := h
  let ⟨B, hB⟩ := h'
  ⟨A * B, hA.mul hB⟩

/-- `X`-isometry is an equivalence relation. -/
theorem isIsometric_equivalence :
    Equivalence (IsIsometric (R := R) (ε := ε) (X := X) (r := r)) :=
  ⟨IsIsometric.refl, IsIsometric.symm, IsIsometric.trans⟩

/-- Negation preserves `X`-isometry. -/
theorem IsIsometric.neg {F G : SplitQuadraticForm R ε X r} (h : F.IsIsometric G) :
    (-F).IsIsometric (-G) :=
  let ⟨A, hA⟩ := h
  ⟨A, hA.neg⟩

/-- The matrix of a relabelled form is simply isometric to the matrix of the form. -/
theorem isSimplyIsometric_reindex (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r) :
    IsSimplyIsometric X ε (F.reindex e).ψ F.ψ := by
  rw [reindex_ψ]
  exact Matrix.isSimplyIsometric_submatrix_left _ _

/-- Relabelling the basis of a form of rank `r` along `σ` is the `X`-isometry given by the
permutation matrix of `σ`. -/
theorem isIsometry_reindex (σ : Equiv.Perm (Fin r)) (F : SplitQuadraticForm R ε X r) :
    (F.reindex σ).IsIsometry F (permutationGL σ) := by
  refine ⟨X.permutationGL_mem_simpleGL σ, ?_⟩
  have h : ((permutationGL σ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) * F.ψ *
      ((permutationGL σ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R)ᴴ = (F.reindex σ).ψ := by
    rw [permutationGL_coe, conjTranspose_permMatrix, ← Matrix.permMatrixHom_apply,
      ← Matrix.permMatrixHom_apply, permMatrixHom_mul, mul_permMatrixHom, submatrix_submatrix,
      reindex_ψ, Equiv.Perm.inv_def, Function.comp_id, Function.id_comp]
  rw [h]

/-- Relabelling the basis of a form of rank `r` gives an `X`-isometric form. -/
theorem isIsometric_reindex (σ : Equiv.Perm (Fin r)) (F : SplitQuadraticForm R ε X r) :
    (F.reindex σ).IsIsometric F :=
  ⟨_, isIsometry_reindex σ F⟩

/-- Relabelling both forms along `e` carries an `X`-isometry `A` to its relabelling. -/
theorem IsIsometry.reindex {F G : SplitQuadraticForm R ε X r} {A : GL (Fin r) R}
    (h : F.IsIsometry G A) (e : Fin r ≃ Fin s) :
    (F.reindex e).IsIsometry (G.reindex e) (e.reindexGL R A) := by
  refine ⟨(X.reindexGL_mem_simpleGL_iff e).2 h.mem_simpleGL, ?_⟩
  rw [Equiv.coe_reindexGL, reindex_ψ, reindex_ψ, submatrix_mul_submatrix_mul_conjTranspose]
  exact h.quadraticRel.submatrix _

/-- Relabelling preserves `X`-isometry. -/
theorem IsIsometric.reindex {F G : SplitQuadraticForm R ε X r} (h : F.IsIsometric G)
    (e : Fin r ≃ Fin s) : (F.reindex e).IsIsometric (G.reindex e) :=
  let ⟨A, hA⟩ := h
  ⟨e.reindexGL R A, hA.reindex e⟩

/-- The matrix of a block sum is simply isometric to the block matrix of its summands. -/
theorem isSimplyIsometric_sum (F : SplitQuadraticForm R ε X r)
    (G : SplitQuadraticForm R ε X s) :
    IsSimplyIsometric X ε (F.sum G).ψ (fromBlocks F.ψ 0 0 G.ψ) := by
  rw [sum_ψ]
  exact Matrix.isSimplyIsometric_submatrix_left _ _

/-- Block sums preserve `X`-isometry. -/
theorem IsIsometric.sum {F F' : SplitQuadraticForm R ε X r} {G G' : SplitQuadraticForm R ε X s}
    (h : F.IsIsometric F') (h' : G.IsIsometric G') : (F.sum G).IsIsometric (F'.sum G') :=
  let ⟨A, hA⟩ := h
  let ⟨B, hB⟩ := h'
  ⟨blockSumGL R (A, B), hA.sum hB⟩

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

/-- Block sums of forms with simply isometric matrices have simply isometric matrices. -/
theorem isSimplyIsometric_sum_sum {r' s' : ℕ} {F : SplitQuadraticForm R ε X r}
    {F' : SplitQuadraticForm R ε X r'} {G : SplitQuadraticForm R ε X s}
    {G' : SplitQuadraticForm R ε X s'} (h : IsSimplyIsometric X ε F.ψ F'.ψ)
    (h' : IsSimplyIsometric X ε G.ψ G'.ψ) : IsSimplyIsometric X ε (F.sum G).ψ (F'.sum G').ψ :=
  (isSimplyIsometric_sum F G).trans ((h.fromBlocks h').trans (isSimplyIsometric_sum F' G').symm)

/-- Exchanging the middle summands of a block sum of four forms gives a simply isometric form:
`(A ⊕ B) ⊕ (C ⊕ D)` and `(A ⊕ C) ⊕ (B ⊕ D)` are simply isometric. -/
theorem isSimplyIsometric_sum_sum_sum_comm {r' s' : ℕ} (F : SplitQuadraticForm R ε X r)
    (F' : SplitQuadraticForm R ε X r') (G : SplitQuadraticForm R ε X s)
    (G' : SplitQuadraticForm R ε X s') :
    IsSimplyIsometric X ε ((F.sum F').sum (G.sum G')).ψ ((F.sum G).sum (F'.sum G')).ψ :=
  (isSimplyIsometric_sum_assoc F F' (G.sum G')).trans <|
    (isSimplyIsometric_sum_sum (.refl F.ψ) <|
      (isSimplyIsometric_sum_assoc F' G G').symm.trans <|
        (isSimplyIsometric_sum_sum (isSimplyIsometric_sum_comm F' G) (.refl G'.ψ)).trans
          (isSimplyIsometric_sum_assoc G F' G')).trans
      (isSimplyIsometric_sum_assoc F G (F'.sum G')).symm

/-- The quadratic refinement of a block sum is the sum of the refinements of the summands on the
two halves of a row vector. -/
@[simp↓]
theorem splitQuadraticRefinement_sum (F : SplitQuadraticForm R ε X r)
    (G : SplitQuadraticForm R ε X s) (x : Fin (r + s) → R) :
    (F.sum G).ψ.splitQuadraticRefinement ε x =
      F.ψ.splitQuadraticRefinement ε (fun i => x (Fin.castAdd s i)) +
        G.ψ.splitQuadraticRefinement ε fun j => x (Fin.natAdd r j) := by
  conv_lhs => rw [sum_ψ, splitQuadraticRefinement_submatrix_equiv, Equiv.symm_symm,
    ← Fin.append_castAdd_natAdd (f := x), Fin.append_comp_finSumFinEquiv,
    splitQuadraticRefinement_fromBlocks_zero]

/-- The quadratic refinement of `-F` is the negative of the quadratic refinement of `F`. -/
@[simp↓]
theorem splitQuadraticRefinement_neg (F : SplitQuadraticForm R ε X r) (x : Fin r → R) :
    (-F).ψ.splitQuadraticRefinement ε x = -F.ψ.splitQuadraticRefinement ε x := by
  rw [neg_ψ, Matrix.splitQuadraticRefinement_neg_left]

/-- The quadratic refinement of a relabelled form is the refinement of the form at the relabelled
row vector. -/
@[simp↓]
theorem splitQuadraticRefinement_reindex (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r)
    (x : Fin s → R) :
    (F.reindex e).ψ.splitQuadraticRefinement ε x = F.ψ.splitQuadraticRefinement ε (x ∘ e) := by
  rw [reindex_ψ, splitQuadraticRefinement_submatrix_equiv, Equiv.symm_symm]

/-- The quadratic refinement of the hyperbolic form at `(x, y)` is the class of `x ⬝ᵥ star y`. -/
@[simp↓]
theorem splitQuadraticRefinement_hyperbolic (r : ℕ) (x : Fin (r + r) → R) :
    (hyperbolic R ε X r).ψ.splitQuadraticRefinement ε x =
      QuotientAddGroup.mk
        ((fun i => x (Fin.castAdd r i)) ⬝ᵥ star fun j => x (Fin.natAdd r j)) := by
  conv_lhs => rw [hyperbolic_ψ, hyperbolicMatrix_eq_submatrix,
    splitQuadraticRefinement_submatrix_equiv, Equiv.symm_symm,
    ← Fin.append_castAdd_natAdd (f := x), Fin.append_comp_finSumFinEquiv,
    splitQuadraticRefinement_fromBlocks_zero_one_zero_zero]

/-- The matrix of the hyperbolic form is simply isometric to the block matrix `(0 1; 0 0)`. -/
theorem isSimplyIsometric_hyperbolic_ψ (r : ℕ) :
    IsSimplyIsometric X ε (hyperbolic R ε X r).ψ
      (fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) := by
  rw [hyperbolic_ψ, hyperbolicMatrix_eq_submatrix]
  exact Matrix.isSimplyIsometric_submatrix_left _ _

/-- **The block sum of hyperbolic forms is hyperbolic**: relabelled by the exchange of the middle
blocks, `H_m ⊕ H_n` is the hyperbolic form `H_(m + n)`. -/
theorem reindex_hyperbolic_sum_hyperbolic (m n : ℕ) :
    ((hyperbolic R ε X m).sum (hyperbolic R ε X n)).reindex (finSumFinSumFinComm m m n n) =
      hyperbolic R ε X (m + n) := by
  ext i j
  rw [reindex_ψ, finSumFinSumFinComm_symm]
  refine Fin.addCases (Fin.addCases ?_ ?_) (Fin.addCases ?_ ?_) i <;> intro i <;>
    refine Fin.addCases (Fin.addCases ?_ ?_) (Fin.addCases ?_ ?_) j <;> intro j <;>
    simp [-Fin.natAdd_eq_addNat, hyperbolicMatrix_eq_submatrix, Matrix.one_apply]

/-- The block sum of the hyperbolic forms of ranks `2m` and `2n` is simply isometric to the
hyperbolic form of rank `2(m + n)`. -/
theorem isSimplyIsometric_hyperbolic_sum_hyperbolic (m n : ℕ) :
    IsSimplyIsometric X ε ((hyperbolic R ε X m).sum (hyperbolic R ε X n)).ψ
      (hyperbolic R ε X (m + n)).ψ := by
  rw [← reindex_hyperbolic_sum_hyperbolic m n]
  exact (isSimplyIsometric_reindex _ _).symm

/-- The change of basis `(1 0; 0 -1)` is an `X`-isometry from `-H` to the hyperbolic form `H`. -/
theorem isIsometry_neg_hyperbolic (r : ℕ) :
    (-hyperbolic R ε X r).IsIsometry (hyperbolic R ε X r) (blockSumGL R (1, -1)) := by
  refine ⟨X.blockSumGL_mem_simpleGL (one_mem _) X.neg_one_mem_simpleGL, ?_⟩
  have h : fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0 (-1) *
      (fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) *
      (fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0 (-1))ᴴ = -fromBlocks 0 1 0 0 := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
    simp
  simp only [coe_blockSumGL, reindex_apply, hyperbolic_ψ, neg_ψ, hyperbolicMatrix_eq_submatrix,
    submatrix_mul_submatrix_mul_conjTranspose, Units.val_one, Units.val_neg, h]
  exact .refl ε _

/-- The negative of the hyperbolic form is simply isometric to the hyperbolic form. -/
theorem isSimplyIsometric_neg_hyperbolic (r : ℕ) :
    IsSimplyIsometric X ε (-hyperbolic R ε X r).ψ (hyperbolic R ε X r).ψ :=
  isIsometric_iff_isSimplyIsometric.1 ⟨_, isIsometry_neg_hyperbolic r⟩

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

/-- **`X`-isometries are the `X`-simple matrices preserving `λ` and `μ`**: `A` is an `X`-isometry
from `F` to `G` exactly when it is `X`-simple, carries the symmetrization of `G` to that of `F`,
`A λ_G Aᴴ = λ_F`, and pulls back the quadratic refinement, `μ_G(x A) = μ_F(x)`. -/
theorem isIsometry_iff_symmetrization_splitQuadraticRefinement
    {F G : SplitQuadraticForm R ε X r} {A : GL (Fin r) R} :
    F.IsIsometry G A ↔ A ∈ X.simpleGL (Fin r) ∧
      (A : Matrix (Fin r) (Fin r) R) * (G.symmetrization : Matrix (Fin r) (Fin r) R) *
          (A : Matrix (Fin r) (Fin r) R)ᴴ = F.symmetrization ∧
        ∀ x, G.ψ.splitQuadraticRefinement ε (x ᵥ* (A : Matrix (Fin r) (Fin r) R)) =
          F.ψ.splitQuadraticRefinement ε x := by
  rw [isIsometry_iff, quadraticRel_iff, ← G.mul_symmetrization_mul_conjTranspose,
    ← F.coe_symmetrization]
  simp only [splitQuadraticRefinement_mul_mul_conjTranspose]

/-- **Based lagrangians are images of the first summand**: `P` is a based lagrangian of a form `F`
of rank `2k` exactly when it consists of the first `k` rows of an `X`-isometry `U` from the
hyperbolic form `H` to `F`, an `X`-simple matrix with `U ψ_F Uᴴ ∼ ψ_H`. -/
theorem isBasedLagrangian_iff {F : SplitQuadraticForm R ε X (k + k)}
    {P : Matrix (Fin k) (Fin (k + k)) R} :
    F.IsBasedLagrangian P ↔ ∃ U, (hyperbolic R ε X k).IsIsometry F U ∧
      (U : Matrix (Fin (k + k)) (Fin (k + k)) R).submatrix (Fin.castAdd k) id = P := by
  constructor
  · rintro ⟨hP, U, hU, rfl, B, hB, hBU⟩
    set ψ' := ((U : Matrix (Fin (k + k)) (Fin (k + k)) R) * F.ψ *
      (U : Matrix _ _ R)ᴴ).submatrix finSumFinEquiv finSumFinEquiv with hψ'
    have h₁₁ : QuadraticRel ε ψ'.toBlocks₁₁ 0 := by
      rwa [hψ', toBlocks₁₁_eq_submatrix, submatrix_submatrix, finSumFinEquiv_comp_inl,
        ← submatrix_mul_mul_submatrix, ← conjTranspose_submatrix]
    have h₁₂ : (B : Matrix (Fin k) (Fin k) R) =
        ψ'.toBlocks₁₂ + (ε : ℤ) • ψ'.toBlocks₂₁ᴴ := by
      rw [hBU, F.mul_symmetrization_mul_conjTranspose, submatrix_add_zsmul_conjTranspose, hψ',
        toBlocks₁₂_eq_submatrix, toBlocks₂₁_eq_submatrix, submatrix_submatrix, submatrix_submatrix,
        finSumFinEquiv_comp_inl, finSumFinEquiv_comp_inr]
    obtain ⟨C, hC, hC₁₁, hC₁₂, hrel⟩ := exists_quadraticRel_hyperbolic h₁₁ hB h₁₂
    refine ⟨finSumFinEquiv.reindexGL R C * U,
      ⟨mul_mem ((X.reindexGL_mem_simpleGL_iff _).2 hC) hU, ?_⟩, ?_⟩
    · have h := hrel.submatrix finSumFinEquiv.symm
      rw [Equiv.submatrix_mul_mul_conjTranspose, Equiv.symm_symm, hψ', submatrix_submatrix,
        Equiv.self_comp_symm, submatrix_id_id, ← hyperbolicMatrix_eq_submatrix] at h
      rw [Units.val_mul, conjTranspose_mul, hyperbolic_ψ]
      simpa only [Matrix.mul_assoc] using h
    · have h₁ (i j : Fin k) : (C : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) (.inl i) (.inl j) =
          (1 : Matrix (Fin k) (Fin k) R) i j := by
        simpa only [toBlocks₁₁_eq_submatrix, submatrix_apply] using congrFun₂ hC₁₁ i j
      have h₂ (i j : Fin k) :
          (C : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) (.inl i) (.inr j) = 0 := by
        simpa only [toBlocks₁₂_eq_submatrix, submatrix_apply, Matrix.zero_apply] using
          congrFun₂ hC₁₂ i j
      have h₃ (x : Fin k) : finSumFinEquiv.symm (x.addNat k) = (.inr x : Fin k ⊕ Fin k) := by
        rw [← Fin.natAdd_eq_addNat, finSumFinEquiv_symm_apply_natAdd]
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, Fin.sum_univ_add, h₁, h₂, h₃, Matrix.one_apply]
  · rintro ⟨U, ⟨hU, h⟩, rfl⟩
    rw [hyperbolic_ψ] at h
    refine ⟨?_, U, hU, rfl, 1, one_mem _, ?_⟩
    · have h₀ : (hyperbolicMatrix R k).submatrix (Fin.castAdd k) (Fin.castAdd k) = 0 := by
        rw [hyperbolicMatrix_eq_submatrix, submatrix_submatrix, finSumFinEquiv_symm_comp_castAdd,
          ← toBlocks₁₁_eq_submatrix, toBlocks_fromBlocks₁₁]
      have h' := h.submatrix (Fin.castAdd k)
      rwa [h₀, ← submatrix_mul_mul_submatrix, ← conjTranspose_submatrix] at h'
    · rw [Units.val_one, F.mul_symmetrization_mul_conjTranspose, h.add_zsmul_conjTranspose_eq,
        submatrix_add_zsmul_conjTranspose, hyperbolicMatrix_eq_submatrix, submatrix_submatrix,
        submatrix_submatrix, finSumFinEquiv_symm_comp_castAdd, finSumFinEquiv_symm_comp_natAdd,
        ← toBlocks₁₂_eq_submatrix, ← toBlocks₂₁_eq_submatrix, toBlocks_fromBlocks₁₂,
        toBlocks_fromBlocks₂₁, conjTranspose_zero, smul_zero, add_zero]

/-- **Transport of based lagrangians**: an `X`-isometry `A` from `F` to `G` carries a based
lagrangian `P` of `F` to the based lagrangian `P A` of `G`. -/
theorem IsIsometry.isBasedLagrangian_mul {F G : SplitQuadraticForm R ε X (k + k)}
    {A : GL (Fin (k + k)) R} (hA : F.IsIsometry G A) {P : Matrix (Fin k) (Fin (k + k)) R}
    (hP : F.IsBasedLagrangian P) :
    G.IsBasedLagrangian (P * (A : Matrix (Fin (k + k)) (Fin (k + k)) R)) := by
  obtain ⟨U, hU, rfl⟩ := isBasedLagrangian_iff.1 hP
  refine isBasedLagrangian_iff.2 ⟨U * A, hU.mul hA, ?_⟩
  ext i j
  simp [Matrix.mul_apply]

/-- A based lagrangian of a form is one of its negative, with the same basis and the negative
pairing. -/
theorem IsBasedLagrangian.neg {F : SplitQuadraticForm R ε X (k + k)}
    {P : Matrix (Fin k) (Fin (k + k)) R} (hP : F.IsBasedLagrangian P) :
    (-F).IsBasedLagrangian P := by
  obtain ⟨h, U, hU, hUP, B, hB, hBU⟩ := hP
  refine ⟨?_, U, hU, hUP, -B, X.neg_mem_simpleGL hB, ?_⟩
  · rw [neg_ψ, Matrix.mul_neg, Matrix.neg_mul]
    simpa only [neg_zero] using h.neg
  · ext i j
    simp [hBU]

/-- The based lagrangians of `-F` are those of `F`. -/
@[simp]
theorem isBasedLagrangian_neg_iff {F : SplitQuadraticForm R ε X (k + k)}
    {P : Matrix (Fin k) (Fin (k + k)) R} : (-F).IsBasedLagrangian P ↔ F.IsBasedLagrangian P :=
  ⟨fun h => by simpa only [neg_neg] using h.neg, IsBasedLagrangian.neg⟩

/-- Relabelling the basis of a form along `e` relabels the columns of its based lagrangians. -/
theorem IsBasedLagrangian.reindex {F : SplitQuadraticForm R ε X (k + k)}
    {P : Matrix (Fin k) (Fin (k + k)) R} (hP : F.IsBasedLagrangian P)
    (e : Fin (k + k) ≃ Fin (k + k)) :
    (F.reindex e).IsBasedLagrangian (P.submatrix id e.symm) := by
  obtain ⟨h, U, hU, rfl, B, hB, hBU⟩ := hP
  have hV : ((U * permutationGL e.symm : GL (Fin (k + k)) R) :
      Matrix (Fin (k + k)) (Fin (k + k)) R) =
        (U : Matrix (Fin (k + k)) (Fin (k + k)) R).submatrix id e.symm := by
    rw [Units.val_mul, permutationGL_coe, ← Matrix.permMatrixHom_apply, mul_permMatrixHom]
  refine ⟨?_, U * permutationGL e.symm, mul_mem hU (X.permutationGL_mem_simpleGL _), ?_, B, hB,
    ?_⟩
  · rw [reindex_ψ, submatrix_mul_submatrix_mul_conjTranspose, submatrix_id_id]
    exact h
  · simp only [hV, submatrix_submatrix, Function.comp_id, Function.id_comp]
  · rw [hV, reindex_symmetrization, Equiv.coe_reindexGL, submatrix_mul_submatrix_mul_conjTranspose,
      submatrix_id_id]
    exact hBU

/-- `TauCeti.SplitQuadraticForm.IsBasedLagrangian.sum` for the relabelling which exchanges the
middle blocks, `TauCeti.finSumFinSumFinComm k l k l`, where the basis is the block sum of the two
bases with its rows reordered. -/
private theorem isBasedLagrangian_reindex_finSumFinSumFinComm {l : ℕ}
    {F : SplitQuadraticForm R ε X (k + k)} {G : SplitQuadraticForm R ε X (l + l)}
    {P : Matrix (Fin k) (Fin (k + k)) R} {Q : Matrix (Fin l) (Fin (l + l)) R}
    (hP : F.IsBasedLagrangian P) (hQ : G.IsBasedLagrangian Q) :
    ((F.sum G).reindex (finSumFinSumFinComm k l k l).symm).IsBasedLagrangian
      (((fromBlocks P 0 0 Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).submatrix id
        (finSumFinSumFinComm k l k l)) := by
  obtain ⟨hP₀, U, hU, hUP, B, hB, hBU⟩ := hP
  obtain ⟨hQ₀, V, hV, hVQ, C, hC, hCV⟩ := hQ
  have hW : ((blockSumGL R (U, V) : GL (Fin ((k + k) + (l + l))) R) :
      Matrix (Fin ((k + k) + (l + l))) (Fin ((k + k) + (l + l))) R) *
        ((F.sum G).symmetrization : Matrix (Fin ((k + k) + (l + l))) (Fin ((k + k) + (l + l))) R) *
        (blockSumGL R (U, V) : Matrix (Fin ((k + k) + (l + l))) (Fin ((k + k) + (l + l))) R)ᴴ =
      (fromBlocks ((U : Matrix (Fin (k + k)) (Fin (k + k)) R) *
          (F.symmetrization : Matrix (Fin (k + k)) (Fin (k + k)) R) *
          (U : Matrix (Fin (k + k)) (Fin (k + k)) R)ᴴ) 0 0
        ((V : Matrix (Fin (l + l)) (Fin (l + l)) R) *
          (G.symmetrization : Matrix (Fin (l + l)) (Fin (l + l)) R) *
          (V : Matrix (Fin (l + l)) (Fin (l + l)) R)ᴴ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [sum_symmetrization, coe_blockSumGL (F.symmetrization, G.symmetrization), reindex_apply,
      coe_blockSumGL_mul_mul_conjTranspose]
  refine ⟨?_, (finSumFinSumFinComm k l k l).symm.reindexGL R (blockSumGL R (U, V)),
    (X.reindexGL_mem_simpleGL_iff _).2 (X.blockSumGL_mem_simpleGL hU hV), ?_,
    blockSumGL R (B, C), X.blockSumGL_mem_simpleGL hB hC, ?_⟩
  · rw [reindex_ψ, Equiv.symm_symm, submatrix_mul_submatrix_mul_conjTranspose, submatrix_id_id,
      sum_ψ, submatrix_mul_submatrix_mul_conjTranspose,
      fromBlocks_mul_fromBlocks_mul_conjTranspose_fromBlocks]
    simpa only [fromBlocks_zero, submatrix_zero, Pi.zero_apply] using
      (hP₀.fromBlocks hQ₀).submatrix finSumFinEquiv.symm
  · rw [Equiv.coe_reindexGL, Equiv.symm_symm, coe_blockSumGL, reindex_apply, ← hUP, ← hVQ]
    ext i j
    simp only [submatrix_apply, id_eq]
    rw [finSumFinEquiv_symm_finSumFinSumFinComm_castAdd]
    cases finSumFinEquiv.symm i <;>
      cases finSumFinEquiv.symm (finSumFinSumFinComm k l k l j) <;> simp
  · rw [reindex_symmetrization, Equiv.coe_reindexGL, Equiv.coe_reindexGL, Equiv.symm_symm,
      submatrix_mul_submatrix_mul_conjTranspose, hW, submatrix_submatrix, submatrix_submatrix]
    ext i j
    rw [coe_blockSumGL, reindex_apply]
    simp only [submatrix_apply, Function.comp_apply]
    rw [finSumFinEquiv_symm_finSumFinSumFinComm_castAdd,
      finSumFinEquiv_symm_finSumFinSumFinComm_natAdd]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [hBU, hCV]

/-- **Block sums of based lagrangians**: if `P` and `Q` are based lagrangians of `F` and `G`, the
block matrix `P ⊕ Q`, with its columns relabelled along `e`, is a based lagrangian of the block sum
`F ⊕ G` relabelled along `e`. -/
theorem IsBasedLagrangian.sum {l : ℕ} {F : SplitQuadraticForm R ε X (k + k)}
    {G : SplitQuadraticForm R ε X (l + l)} {P : Matrix (Fin k) (Fin (k + k)) R}
    {Q : Matrix (Fin l) (Fin (l + l)) R} (hP : F.IsBasedLagrangian P)
    (hQ : G.IsBasedLagrangian Q) (e : Fin ((k + k) + (l + l)) ≃ Fin ((k + l) + (k + l))) :
    ((F.sum G).reindex e).IsBasedLagrangian
      (((fromBlocks P 0 0 Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).submatrix id
        e.symm) := by
  have h := (isBasedLagrangian_reindex_finSumFinSumFinComm hP hQ).reindex
    ((finSumFinSumFinComm k l k l).trans e)
  have he : (finSumFinSumFinComm k l k l).symm.trans ((finSumFinSumFinComm k l k l).trans e) =
      e := by
    rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
  rw [reindex_reindex, he] at h
  convert h using 1
  ext i j
  simp [-finSumFinSumFinComm_symm]

/-- A form which is `X`-isometric to the hyperbolic form has a based lagrangian: the preimage of
the first summand. -/
theorem IsIsometric.exists_isBasedLagrangian {F : SplitQuadraticForm R ε X (k + k)}
    (hF : F.IsIsometric (hyperbolic R ε X k)) : ∃ P, F.IsBasedLagrangian P := by
  obtain ⟨U, hU⟩ := hF.symm
  exact ⟨_, isBasedLagrangian_iff.2 ⟨U, hU, rfl⟩⟩

/-- A form with a based lagrangian is `X`-isometric to the hyperbolic form. -/
theorem IsBasedLagrangian.isIsometric_hyperbolic {F : SplitQuadraticForm R ε X (k + k)}
    {P : Matrix (Fin k) (Fin (k + k)) R} (hF : F.IsBasedLagrangian P) :
    F.IsIsometric (hyperbolic R ε X k) := by
  obtain ⟨U, hU, -⟩ := isBasedLagrangian_iff.1 hF
  exact IsIsometric.symm ⟨U, hU⟩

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
