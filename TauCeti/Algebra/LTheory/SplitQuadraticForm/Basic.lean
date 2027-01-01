/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.Simple.Isometry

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
  hyperbolic forms. The negative `-F` of a form is given by the `Neg` instance.
* `TauCeti.SplitQuadraticForm.IsBasedLagrangian`: based lagrangians.

## Main results

* `TauCeti.SplitQuadraticForm.IsIsometric.sum`, `TauCeti.SplitQuadraticForm.IsIsometric.neg`:
  block sums and negatives of isometric forms are isometric.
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

/-- Relabelling commutes with the symmetrization `ψ ↦ ψ + ε ψᴴ`. -/
private theorem submatrix_add_smul_conjTranspose {ι κ : Type*} (ψ : Matrix ι ι R) (e : κ → ι) :
    (ψ + (ε : ℤ) • ψᴴ).submatrix e e = ψ.submatrix e e + (ε : ℤ) • (ψ.submatrix e e)ᴴ := by
  refine Matrix.ext fun i j => ?_
  simp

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
      submatrix_add_smul_conjTranspose]
  symmetrization_mem := by
    have h : blockSumGL R (F.symmetrization, G.symmetrization) =
        finSumFinEquiv.reindexGL R (fromBlocksGL (F.symmetrization, G.symmetrization)) := by
      refine Units.ext ?_
      rw [coe_blockSumGL, Equiv.coe_reindexGL, coe_fromBlocksGL, reindex_apply]
    rw [h, X.reindexGL_mem_simpleGL_iff]
    exact X.fromBlocksGL_mem_simpleGL F.symmetrization_mem G.symmetrization_mem

/-- The matrix of a block sum. -/
@[simp]
theorem sum_ψ (F : SplitQuadraticForm R ε X r) (G : SplitQuadraticForm R ε X s) :
    (F.sum G).ψ =
      (fromBlocks F.ψ 0 0 G.ψ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  (rfl)

/-- The negative of a form. -/
instance : Neg (SplitQuadraticForm R ε X r) where
  neg F :=
    { ψ := -F.ψ
      symmetrization := -F.symmetrization
      coe_symmetrization := by
        rw [Units.val_neg, F.coe_symmetrization, conjTranspose_neg, smul_neg, neg_add]
      symmetrization_mem := X.neg_mem_simpleGL F.symmetrization_mem }

/-- The matrix of the negative of a form. -/
@[simp]
theorem neg_ψ (F : SplitQuadraticForm R ε X r) : (-F).ψ = -F.ψ :=
  (rfl)

/-- Relabelling the basis of a form. -/
def reindex (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r) : SplitQuadraticForm R ε X s where
  ψ := F.ψ.submatrix e.symm e.symm
  symmetrization := e.reindexGL R F.symmetrization
  coe_symmetrization := by
    rw [Equiv.coe_reindexGL, F.coe_symmetrization, submatrix_add_smul_conjTranspose]
  symmetrization_mem := (X.reindexGL_mem_simpleGL_iff e).2 F.symmetrization_mem

/-- The matrix of a relabelled form. -/
@[simp]
theorem reindex_ψ (e : Fin r ≃ Fin s) (F : SplitQuadraticForm R ε X r) :
    (F.reindex e).ψ = F.ψ.submatrix e.symm e.symm :=
  (rfl)

/-- The symmetrization `(0 1; ε 0)` of the hyperbolic form, as a product of a diagonal sign
matrix and the permutation matrix swapping the two summands. -/
private theorem coe_hyperbolic_symmetrization (R : Type*) [Ring R] [StarRing R] (ε : ℤˣ)
    (r : ℕ) :
    (finSumFinEquiv.reindexGL R
      (fromBlocksGL (1, GeneralLinearGroup.scalar (Fin r)
          (Units.map (Int.castRingHom R : ℤ →* R) ε)) *
        permutationGL (Equiv.sumComm (Fin r) (Fin r))) : Matrix (Fin (r + r)) (Fin (r + r)) R) =
      hyperbolicMatrix R r + (ε : ℤ) • (hyperbolicMatrix R r)ᴴ := by
  have h : (fromBlocks 0 1 ((ε : ℤ) • 1) 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) =
      fromBlocks 0 1 0 0 + (ε : ℤ) • (fromBlocks 0 1 0 0)ᴴ := by
    rw [fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
    simp
  have hε : (GeneralLinearGroup.scalar (Fin r) (Units.map (Int.castRingHom R : ℤ →* R) ε) :
      Matrix (Fin r) (Fin r) R) = (ε : ℤ) • 1 := by
    rw [GeneralLinearGroup.coe_scalar, Units.coe_map, MonoidHom.coe_ofClass, Int.coe_castRingHom,
      zsmul_one, map_intCast]
  have hprod : (fromBlocks 1 0 0 ((ε : ℤ) • 1) :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) *
        Equiv.Perm.permMatrix R (Equiv.sumComm (Fin r) (Fin r))⁻¹ =
          fromBlocks 0 1 ((ε : ℤ) • 1) 0 := by
    rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [Equiv.Perm.inv_def]
  rw [Equiv.coe_reindexGL, Units.val_mul, coe_fromBlocksGL, permutationGL_coe, hε,
    Units.val_one, hprod, h, hyperbolicMatrix_eq_submatrix, submatrix_add_smul_conjTranspose]

variable (R ε X) in
/-- The hyperbolic form `(0 1; 0 0)` of rank `2r`. -/
def hyperbolic (r : ℕ) : SplitQuadraticForm R ε X (r + r) where
  ψ := hyperbolicMatrix R r
  symmetrization :=
    finSumFinEquiv.reindexGL R
      (fromBlocksGL (1, GeneralLinearGroup.scalar (Fin r)
          (Units.map (Int.castRingHom R : ℤ →* R) ε)) *
        permutationGL (Equiv.sumComm (Fin r) (Fin r)))
  coe_symmetrization := coe_hyperbolic_symmetrization R ε r
  symmetrization_mem :=
    (X.reindexGL_mem_simpleGL_iff _).2 <|
      mul_mem (X.fromBlocksGL_mem_simpleGL (one_mem _) (X.scalar_intUnit_mem_simpleGL ε))
        (X.permutationGL_mem_simpleGL _)

/-- The matrix of the hyperbolic form. -/
@[simp]
theorem hyperbolic_ψ (r : ℕ) : (hyperbolic R ε X r).ψ = hyperbolicMatrix R r :=
  (rfl)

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
theorem isIsometric_iff_isSimpleIsometric {F G : SplitQuadraticForm R ε X r} :
    F.IsIsometric G ↔ IsSimpleIsometric X ε F.ψ G.ψ := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact isSimpleIsometric_def.2 ⟨Equiv.refl _, A, hA, by simpa using h⟩
  · intro h
    obtain ⟨σ, A, hA, h⟩ := isSimpleIsometric_def.1 h
    refine ⟨A * permutationGL σ⁻¹, mul_mem hA (X.permutationGL_mem_simpleGL _), ?_⟩
    have hP : (permutationGL (k := R) σ⁻¹ : Matrix (Fin r) (Fin r) R) * G.ψ *
        (permutationGL (k := R) σ⁻¹ : Matrix (Fin r) (Fin r) R)ᴴ = G.ψ.submatrix σ σ := by
      rw [permutationGL_coe, inv_inv, conjTranspose_permMatrix, Equiv.Perm.permMatrix,
        Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
        submatrix_submatrix]
      simp [Equiv.Perm.inv_def]
    have h' : ((A * permutationGL σ⁻¹ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) * G.ψ *
        ((A * permutationGL σ⁻¹ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R)ᴴ =
          (A : Matrix (Fin r) (Fin r) R) * G.ψ.submatrix σ σ * (A : Matrix _ _ R)ᴴ := by
      rw [← hP, Units.val_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rwa [h']

/-- `X`-isometry is an equivalence relation. -/
theorem isIsometric_equivalence :
    Equivalence (IsIsometric (R := R) (ε := ε) (X := X) (r := r)) where
  refl _ := isIsometric_iff_isSimpleIsometric.2 (IsSimpleIsometric.refl _)
  symm h := isIsometric_iff_isSimpleIsometric.2 (isIsometric_iff_isSimpleIsometric.1 h).symm
  trans h h' := isIsometric_iff_isSimpleIsometric.2
    ((isIsometric_iff_isSimpleIsometric.1 h).trans (isIsometric_iff_isSimpleIsometric.1 h'))

/-- Negation preserves `X`-isometry. -/
theorem IsIsometric.neg {F G : SplitQuadraticForm R ε X r} (h : F.IsIsometric G) :
    (-F).IsIsometric (-G) := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, hA, ?_⟩
  rw [neg_ψ, neg_ψ, Matrix.mul_neg, Matrix.neg_mul]
  exact h.neg

/-- Relabelling the basis of a form of rank `r` gives an `X`-isometric form. -/
theorem isIsometric_reindex (σ : Equiv.Perm (Fin r)) (F : SplitQuadraticForm R ε X r) :
    (F.reindex σ).IsIsometric F :=
  isIsometric_iff_isSimpleIsometric.2 (IsSimpleIsometric.submatrix_left _ _)

/-- The matrix of a block sum is simply isometric to the block matrix of its summands. -/
theorem isSimpleIsometric_sum (F : SplitQuadraticForm R ε X r)
    (G : SplitQuadraticForm R ε X s) :
    IsSimpleIsometric X ε (F.sum G).ψ (fromBlocks F.ψ 0 0 G.ψ) := by
  rw [sum_ψ]
  exact IsSimpleIsometric.submatrix_left _ _

/-- Block sums preserve `X`-isometry. -/
theorem IsIsometric.sum {F F' : SplitQuadraticForm R ε X r} {G G' : SplitQuadraticForm R ε X s}
    (h : F.IsIsometric F') (h' : G.IsIsometric G') : (F.sum G).IsIsometric (F'.sum G') :=
  isIsometric_iff_isSimpleIsometric.2 <| (isSimpleIsometric_sum F G).trans <|
    ((isIsometric_iff_isSimpleIsometric.1 h).fromBlocks
      (isIsometric_iff_isSimpleIsometric.1 h')).trans (isSimpleIsometric_sum F' G').symm

/-- The block sum is commutative up to simple isometry. -/
theorem isSimpleIsometric_sum_comm (F : SplitQuadraticForm R ε X r)
    (G : SplitQuadraticForm R ε X s) :
    IsSimpleIsometric X ε (F.sum G).ψ (G.sum F).ψ :=
  (isSimpleIsometric_sum F G).trans <|
    (isSimpleIsometric_fromBlocks_comm _ _).trans (isSimpleIsometric_sum G F).symm

/-- The matrix of the hyperbolic form is simply isometric to the block matrix `(0 1; 0 0)`. -/
theorem isSimpleIsometric_hyperbolic_ψ (r : ℕ) :
    IsSimpleIsometric X ε (hyperbolic R ε X r).ψ
      (fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) := by
  rw [hyperbolic_ψ, hyperbolicMatrix_eq_submatrix]
  exact IsSimpleIsometric.submatrix_left _ _

/-- The block sum of the hyperbolic forms of ranks `2m` and `2n` is simply isometric to the
hyperbolic form of rank `2(m + n)`. -/
theorem isSimpleIsometric_hyperbolic_sum_hyperbolic (m n : ℕ) :
    IsSimpleIsometric X ε ((hyperbolic R ε X m).sum (hyperbolic R ε X n)).ψ
      (hyperbolic R ε X (m + n)).ψ :=
  (isSimpleIsometric_sum _ _).trans <|
    ((isSimpleIsometric_hyperbolic_ψ m).fromBlocks (isSimpleIsometric_hyperbolic_ψ n)).trans <|
      isSimpleIsometric_fromBlocks_hyperbolic.trans <|
        (isSimpleIsometric_hyperbolic_of_equiv finSumFinEquiv).trans
          (isSimpleIsometric_hyperbolic_ψ (m + n)).symm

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

/-- The symmetrization in a new basis is the symmetrization of the form in that basis:
`A (ψ + ε ψᴴ) Aᴴ = A ψ Aᴴ + ε (A ψ Aᴴ)ᴴ`. -/
theorem mul_symmetrization_mul_conjTranspose (F : SplitQuadraticForm R ε X r)
    (A : Matrix (Fin s) (Fin r) R) :
    A * (F.symmetrization : Matrix (Fin r) (Fin r) R) * Aᴴ =
      A * F.ψ * Aᴴ + (ε : ℤ) • (A * F.ψ * Aᴴ)ᴴ := by
  rw [F.coe_symmetrization]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Restricting `U ψ Uᴴ` to the first `k` basis vectors restricts `U` to its first `k` rows. -/
private theorem submatrix_castAdd_mul_mul_conjTranspose
    (U ψ : Matrix (Fin (k + k)) (Fin (k + k)) R) :
    (U * ψ * Uᴴ).submatrix (Fin.castAdd k) (Fin.castAdd k) =
      U.submatrix (Fin.castAdd k) id * ψ * (U.submatrix (Fin.castAdd k) id)ᴴ := by
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, ← conjTranspose_submatrix]

/-- A form which is `X`-isometric to the hyperbolic form has a based lagrangian: the preimage of
the first summand. -/
theorem IsIsometric.exists_isBasedLagrangian {F : SplitQuadraticForm R ε X (k + k)}
    (hF : F.IsIsometric (hyperbolic R ε X k)) : ∃ P, F.IsBasedLagrangian P := by
  obtain ⟨U, hU, h⟩ := isIsometric_equivalence.symm hF
  rw [hyperbolic_ψ] at h
  refine ⟨(U : Matrix (Fin (k + k)) (Fin (k + k)) R).submatrix (Fin.castAdd k) id, ?_, U,
    hU, rfl, 1, one_mem _, ?_⟩
  · have h₀ : (hyperbolicMatrix R k).submatrix (Fin.castAdd k) (Fin.castAdd k) = 0 := by
      refine Matrix.ext fun i j => ?_
      simp [hyperbolicMatrix_eq_submatrix]
    simpa only [h₀, submatrix_castAdd_mul_mul_conjTranspose] using h.submatrix (Fin.castAdd k)
  · rw [Units.val_one, F.mul_symmetrization_mul_conjTranspose, h.add_smul_conjTranspose_eq]
    refine Matrix.ext fun i j => ?_
    simp only [hyperbolicMatrix_eq_submatrix, submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, conjTranspose_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, fromBlocks_apply₂₁, Matrix.zero_apply,
      star_zero, smul_zero, add_zero]

/-- A form with a based lagrangian is `X`-isometric to the hyperbolic form. -/
theorem IsBasedLagrangian.isIsometric_hyperbolic {F : SplitQuadraticForm R ε X (k + k)}
    {P : Matrix (Fin k) (Fin (k + k)) R} (hF : F.IsBasedLagrangian P) :
    F.IsIsometric (hyperbolic R ε X k) := by
  obtain ⟨hP, U, hU, rfl, B, hB, hBU⟩ := hF
  set ψ' := ((U : Matrix (Fin (k + k)) (Fin (k + k)) R) * F.ψ *
    (U : Matrix _ _ R)ᴴ).submatrix finSumFinEquiv finSumFinEquiv with hψ'
  have h₁₁ : QuadraticRel ε ψ'.toBlocks₁₁ 0 := by
    have h : ψ'.toBlocks₁₁ = ((U : Matrix (Fin (k + k)) (Fin (k + k)) R) * F.ψ *
        (U : Matrix _ _ R)ᴴ).submatrix (Fin.castAdd k) (Fin.castAdd k) := by
      refine Matrix.ext fun i j => ?_
      simp [hψ', toBlocks₁₁]
    rwa [h, submatrix_castAdd_mul_mul_conjTranspose]
  have h₁₂ : (B : Matrix (Fin k) (Fin k) R) =
      ψ'.toBlocks₁₂ + (ε : ℤ) • ψ'.toBlocks₂₁ᴴ := by
    rw [hBU, F.mul_symmetrization_mul_conjTranspose]
    refine Matrix.ext fun i j => ?_
    simp only [hψ', toBlocks₁₂, toBlocks₂₁, submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      conjTranspose_apply, Matrix.of_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have h := isSimpleIsometric_hyperbolic h₁₁ hB h₁₂
  have hF : IsSimpleIsometric X ε F.ψ ψ' :=
    (IsSimpleIsometric.mul_mul_conjTranspose F.ψ hU).symm.trans <| by
      have h := IsSimpleIsometric.submatrix_left (X := X) (ε := ε) ψ' finSumFinEquiv.symm
      rwa [hψ', submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h
  exact isIsometric_iff_isSimpleIsometric.2
    (hF.trans (h.trans (isSimpleIsometric_hyperbolic_ψ k).symm))

/-- **Wall's Lemma 5.3**: a form is `X`-isometric to the hyperbolic form exactly when it has a
based lagrangian. -/
theorem isIsometric_hyperbolic_iff (F : SplitQuadraticForm R ε X (k + k)) :
    F.IsIsometric (hyperbolic R ε X k) ↔ ∃ P, F.IsBasedLagrangian P :=
  ⟨IsIsometric.exists_isBasedLagrangian, fun ⟨_, hP⟩ => hP.isIsometric_hyperbolic⟩

/-- **Wall's Lemma 5.4**: the sum of a form and its negative is `X`-isometric to the hyperbolic
form. -/
theorem isIsometric_sum_neg (F : SplitQuadraticForm R ε X r) :
    (F.sum (-F)).IsIsometric (hyperbolic R ε X r) := by
  refine isIsometric_iff_isSimpleIsometric.2 ((isSimpleIsometric_sum F (-F)).trans ?_)
  rw [neg_ψ]
  exact (isSimpleIsometric_fromBlocks_neg F.symmetrization_mem F.coe_symmetrization).trans
    (isSimpleIsometric_hyperbolic_ψ r).symm

end SplitQuadraticForm

end TauCeti
