/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarStabilizer
public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Data.Matrix.Mul

/-!
# Divided splittings and the algebraic glued-lattice construction

A divided lattice over a residue ring is represented by its reduced inverse `M` admitting a matrix
`C` with `C * M = ϖ • 1`. For a glued lattice, each solution of its matrix equation has a unique
translate by the scalar stabilizer of `ϖ • 1` satisfying the two block normalisation equations.
This identifies the indicator of the glued equation with a sum of block-normalised indicators.

Over a pre-valuation ring, Hermite normal form provides the divisor of the stacked matrix and
the column operation. These two witnesses can be assembled componentwise over products of
pre-valuation rings. The construction uses a parameter `ϖ` with square zero and with the property
that products of two elements annihilated by `ϖ` vanish.

## Main results

* `TauCeti.ThetaLift.DividedSplitting.exists_isGlued`: over a pre-valuation ring with a
  square-zero parameter satisfying the annihilator-product condition, every matrix admits a
  glued divided lattice.
* `TauCeti.ThetaLift.DividedSplitting.exists_isGlued_of_ringEquiv_pi`: the same existence result
  over a ring presented as a product of pre-valuation rings.
* `TauCeti.ThetaLift.DividedSplitting.IsGlued.indicator_eq_sum`: the glued indicator is the sum of
  the block-normalised indicators over the scalar stabilizer.

## References

The statements and construction follow [ShortProof](https://github.com/lsernau/grh-lean),
`lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, file
`grh/src/New/OneLift/ComparisonOperator/GluedLattices.lean`. They are adapted here to the
algebraic residue-ring shadow of a divided lattice.
The normal forms use `Matrix.exists_eq_submatrix_mul_blockTriangular_of_preValuationRing`
and `Matrix.exists_mul_gl_apply_eq_zero_off_range_of_preValuationRing`.
-/

public noncomputable section

open Matrix Matrix.GeneralLinearGroup Finset
open scoped Matrix

namespace TauCeti.ThetaLift

/-- Split the ambient index set `n` into `N` and `m`. The glued columns are indexed by `r`,
and `a` indexes the divided directions in `N`. Block normalisation uses the fixed directions in
`N` and the rows selected by `z` in `m`. -/
structure DividedSplitting (r n N m a : Type*) where
  /-- The identification of the split index set with the ambient index set. -/
  epsilon : N ⊕ m ≃ n
  /-- The fixed directions in the first summand. -/
  fixed : r ↪ N
  /-- The divided directions in the first summand. -/
  divided : a ↪ N
  /-- The rows of the second summand selected by the glued columns. -/
  z : r ↪ m

/-- A matrix `M` over a commutative ring admitting a matrix `C` with `C * M = ϖ • 1`. -/
@[ext]
structure DividedLattice (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]
    (varpi : R) where
  /-- The matrix `M` in the divided-lattice identity. -/
  reducedInverse : Matrix n n R
  /-- The reduced inverse admits a left adjoint with product `ϖ • 1`. -/
  exists_adjoint : ∃ C : Matrix n n R, C * reducedInverse = varpi • 1

/-- Products of two `ϖ`-annihilators vanish, and `ϖ` itself has square zero. -/
structure IsSquareZeroAnnihilatorParameter {R : Type*} [CommRing R] (varpi : R) : Prop where
  /-- The square-zero identity. -/
  sq_zero : varpi * varpi = 0
  /-- The annihilator ideal has square zero (a weakening of `ann ϖ = (ϖ)`). -/
  mul_eq_zero {x y : R} : varpi * x = 0 → varpi * y = 0 → x * y = 0

/-- Divisibility of `ϖ`-annihilators gives the annihilator-product hypothesis. -/
theorem IsSquareZeroAnnihilatorParameter.of_annihilator_dvd {R : Type*} [CommRing R] {varpi : R}
    (h_sq : varpi * varpi = 0)
    (h_div : ∀ x : R, varpi * x = 0 → ∃ u : R, x = varpi * u) :
    IsSquareZeroAnnihilatorParameter varpi where
  sq_zero := h_sq
  mul_eq_zero {x y} hx hy := by
    obtain ⟨u, rfl⟩ := h_div x hx
    obtain ⟨v, rfl⟩ := h_div y hy
    calc
      (varpi * u) * (varpi * v) = (varpi * varpi) * (u * v) := by ac_rfl
      _ = 0 := by rw [h_sq, zero_mul]

namespace DividedSplitting

variable {R : Type*}
variable {r n N m a : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a] [DecidableEq a]
variable (V : DividedSplitting r n N m a)

/-- The ambient inclusion selected by the fixed directions. -/
def incl : r → n := V.epsilon ∘ Sum.inl ∘ V.fixed

omit [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N]
  [Fintype m] [DecidableEq m] [Fintype a] [DecidableEq a] in
/-- The inclusion sends a direction to its fixed row in the first summand. -/
@[simp]
theorem incl_apply (i : r) : V.incl i = V.epsilon (Sum.inl (V.fixed i)) := by
  simp only [incl, Function.comp_apply]

section Semiring

variable [Semiring R]

/-- The matrix `s` stacked above `ϖ • 1`. -/
def stack (varpi : R) (s : Matrix a N R) :
    Matrix (a ⊕ N) N R :=
  fromRows s (varpi • (1 : Matrix N N R))

omit [Fintype N] [Fintype a] [DecidableEq a] in
/-- The stacked matrix consists of `s` above the scaled identity. -/
theorem stack_def (varpi : R) (s : Matrix a N R) :
    stack varpi s = fromRows s (varpi • (1 : Matrix N N R)) := by
  unfold stack
  rfl

omit [Fintype N] [Fintype a] [DecidableEq a] in
/-- The first row block of the stacked matrix recovers `s`. -/
@[simp]
theorem stack_submatrix_inl (varpi : R) (s : Matrix a N R) :
    (stack varpi s).submatrix Sum.inl id = s := by
  ext i j
  simp [stack_def]

omit [Fintype N] [Fintype a] [DecidableEq a] in
/-- The second row block of the stacked matrix is the scaled identity. -/
@[simp]
theorem stack_submatrix_inr (varpi : R) (s : Matrix a N R) :
    (stack varpi s).submatrix Sum.inr id = varpi • 1 := by
  ext i j
  simp [stack_def]

/-- The second-summand rows of `x` equal the identity columns selected by `V.z`.
Multiplying the first-summand rows by `stack varpi s` agrees with multiplying the identity
columns selected by `V.fixed` by that stack. -/
def IsBlockNormalized (varpi : R) (s : Matrix a N R) (x : Matrix n r R) : Prop :=
  x.submatrix (V.epsilon ∘ Sum.inr) id = (1 : Matrix m m R).submatrix id V.z ∧
    stack varpi s * x.submatrix (V.epsilon ∘ Sum.inl) id =
      stack varpi s * (1 : Matrix N N R).submatrix id V.fixed

omit [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype m]
  [Fintype a] [DecidableEq a] in
/-- Block normalisation specifies the lower rows and the stacked equation on the upper rows. -/
theorem isBlockNormalized_iff (varpi : R) (s : Matrix a N R) (x : Matrix n r R) :
    V.IsBlockNormalized varpi s x ↔
      x.submatrix (V.epsilon ∘ Sum.inr) id = (1 : Matrix m m R).submatrix id V.z ∧
      stack varpi s * x.submatrix (V.epsilon ∘ Sum.inl) id =
        stack varpi s * (1 : Matrix N N R).submatrix id V.fixed := Iff.rfl

end Semiring

variable [CommRing R]

/-- The three conditions for a reduced inverse to be glued for `s`. -/
structure IsGlued (varpi : R) (s : Matrix a N R) (L : DividedLattice R n varpi) : Prop where
  /-- A solution of the glued equation has a unique block normaliser. -/
  existsUnique (x : Matrix n r R)
    (hx : L.reducedInverse * x = varpi • (1 : Matrix n n R).submatrix id V.incl) :
    ∃! Y : scalarStabilizer r varpi, V.IsBlockNormalized varpi s
      (x * ((Y : GL r R) : Matrix r r R))
  /-- Every block-normalised translate solves the glued equation. -/
  mul_eq_of_isBlockNormalized (x : Matrix n r R) (Y : scalarStabilizer r varpi)
    (hY : V.IsBlockNormalized varpi s (x * ((Y : GL r R) : Matrix r r R))) :
    L.reducedInverse * x = varpi • (1 : Matrix n n R).submatrix id V.incl
  /-- Outside the divided columns, the corrected first-summand columns are annihilated by `ϖ`. -/
  exists_varpi_mul_cols_eq_zero : ∃ K : GL N R, ∀ i : n, ∀ j : N, j ∉ Set.range V.divided →
    varpi * (L.reducedInverse.submatrix id (V.epsilon ∘ Sum.inl) *
      (K : Matrix N N R)) i j = 0

/-- The Hermite-divisor data required for the stacked matrix. -/
private structure StackNormalForm (varpi : R)
    (s : Matrix a N R) where
  /-- The complementary divisor. -/
  B : Matrix N N R
  /-- The Hermite divisor. -/
  D : Matrix N N R
  /-- The left factor in `stack varpi s = P * D`. -/
  P : Matrix (a ⊕ N) N R
  /-- The left factor in `Q * stack varpi s = D`. -/
  Q : Matrix N (a ⊕ N) R
  /-- The divisor identity. -/
  mul_D : B * D = varpi • 1
  /-- The first row-equivalence. -/
  stack_eq : stack varpi s = P * D
  /-- The second row-equivalence, oriented toward the normal form. -/
  D_eq : Q * stack varpi s = D

/-- An invertible column operation clearing `s` outside the divided directions. -/
private structure ColumnClearing (V : DividedSplitting r n N m a) (s : Matrix a N R) where
  /-- The clearing operation. -/
  K : GL N R
  /-- All non-divided columns vanish after clearing. -/
  cleared : ∀ i : a, ∀ j : N, j ∉ Set.range V.divided →
    (s * (K : Matrix N N R)) i j = 0

open Classical in
/-- The lower diagonal used by the glued reduced inverse. -/
private def lowerDiagonal (varpi : R) (z : r ↪ m) : Matrix m m R :=
  Matrix.diagonal fun i ↦ if i ∈ Set.range z then varpi else 1

open Classical in
/-- The upper diagonal used by the reduced adjoint, with `1` on `range z` and `ϖ` elsewhere. -/
private def upperDiagonal (varpi : R) (z : r ↪ m) : Matrix m m R :=
  Matrix.diagonal fun i ↦ if i ∈ Set.range z then 1 else varpi

/-- The explicit block matrix giving the glued reduced inverse in split coordinates. -/
private def glueMatrix (varpi : R) (z : r ↪ m) (fix : r ↪ N) (D : Matrix N N R) :
    Matrix (N ⊕ m) (N ⊕ m) R :=
  Matrix.fromBlocks D (-D.submatrix id fix * (1 : Matrix m m R).submatrix z id) 0
    (lowerDiagonal varpi z)

/-- The explicit reduced adjoint of `glueMatrix`. -/
private def glueAdjoint (varpi : R) (z : r ↪ m) (fix : r ↪ N) (B : Matrix N N R) :
    Matrix (N ⊕ m) (N ⊕ m) R :=
  Matrix.fromBlocks B ((1 : Matrix N N R).submatrix id fix * (1 : Matrix m m R).submatrix z id) 0
    (upperDiagonal varpi z)

omit [Fintype r] [Fintype n] [Fintype m] [DecidableEq r] [DecidableEq n]
  [DecidableEq m] [DecidableEq a] in
/-- Row-equivalence supplied by a stacked normal form. -/
private theorem StackNormalForm.mul_eq_mul_iff {varpi : R} {s : Matrix a N R}
    (F : StackNormalForm varpi s) (X Y : Matrix N r R) :
    stack varpi s * X = stack varpi s * Y ↔ F.D * X = F.D * Y := by
  constructor
  · intro h
    rw [← F.D_eq, Matrix.mul_assoc, h, Matrix.mul_assoc]
  · intro h
    rw [F.stack_eq, Matrix.mul_assoc, h, Matrix.mul_assoc]

omit [Fintype n] [Fintype a] [DecidableEq r] [DecidableEq n] [DecidableEq a] in
/-- The explicit reduced adjoint satisfies the divided-lattice identity. -/
private theorem glueAdjoint_mul_glueMatrix {varpi : R} {B D : Matrix N N R}
    (hBD : B * D = varpi • 1) :
    glueAdjoint varpi V.z V.fixed B * glueMatrix varpi V.z V.fixed D = varpi • 1 := by
  classical
  have h_diag :
      (1 : Matrix N N R).submatrix id V.fixed * (lowerDiagonal varpi V.z).submatrix V.z id =
        varpi • ((1 : Matrix N N R).submatrix id V.fixed *
          (1 : Matrix m m R).submatrix V.z id) := by
    rw [← Matrix.mul_smul]
    congr 1
    ext i j
    by_cases hij : j = V.z i
    · subst j
      simp [lowerDiagonal, Matrix.one_apply]
    · simp [lowerDiagonal, Ne.symm hij]
  have h1 :
      (1 : Matrix m m R).submatrix V.z id * lowerDiagonal varpi V.z =
      (lowerDiagonal varpi V.z).submatrix V.z id := by
    simpa using Matrix.one_submatrix_mul V.z (Equiv.refl m) (lowerDiagonal varpi V.z)
  have h2 : B * D.submatrix id V.fixed =
      varpi • (1 : Matrix N N R).submatrix id V.fixed := by
    have h_select : D * (1 : Matrix N N R).submatrix id V.fixed = D.submatrix id V.fixed :=
      Matrix.mul_submatrix_one (.refl N) V.fixed D
    rw [← h_select, ← Matrix.mul_assoc, hBD, Matrix.smul_mul, Matrix.one_mul]
  rw [glueAdjoint, glueMatrix, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul,
    fromBlocks_inj]
  refine ⟨by simp [hBD], ?_, by simp, ?_⟩
  · have h_left : B * (-D.submatrix id V.fixed * (1 : Matrix m m R).submatrix V.z id) =
        -(varpi • ((1 : Matrix N N R).submatrix id V.fixed *
          (1 : Matrix m m R).submatrix V.z id)) := by
      simp [← Matrix.mul_assoc, h2]
    have h_right : ((1 : Matrix N N R).submatrix id V.fixed *
        (1 : Matrix m m R).submatrix V.z id) * lowerDiagonal varpi V.z =
          varpi • ((1 : Matrix N N R).submatrix id V.fixed *
            (1 : Matrix m m R).submatrix V.z id) := by
      rw [Matrix.mul_assoc, h1, h_diag]
    rw [h_left, h_right]
    simp
  · ext i j
    by_cases _hi : i ∈ Set.range V.z <;> simp_all [lowerDiagonal, upperDiagonal,
      diagonal_apply, Matrix.one_apply]

/-- Package a reindexed glue matrix and its adjoint as a divided lattice. -/
private def dividedLatticeOfNormalForm {varpi : R} {s : Matrix a N R}
    (F : StackNormalForm varpi s)
    (epsilon' : N ⊕ m ≃ n) : DividedLattice R n varpi where
  reducedInverse := (glueMatrix varpi V.z V.fixed F.D).reindex epsilon' V.epsilon
  exists_adjoint := by
    refine ⟨(glueAdjoint varpi V.z V.fixed F.B).reindex V.epsilon epsilon', ?_⟩
    simp [Matrix.reindex, F.mul_D, glueAdjoint_mul_glueMatrix, submatrix_smul]

omit [Fintype n] [Fintype a] [DecidableEq r] [DecidableEq n] [DecidableEq a] in
/-- The split-coordinate glued equation, expanded into its two block equations. -/
private theorem glueMatrix_mul_eq_iff {varpi : R} (D : Matrix N N R) (x : Matrix n r R) :
    glueMatrix varpi V.z V.fixed D * x.submatrix V.epsilon id =
        varpi • (1 : Matrix (N ⊕ m) (N ⊕ m) R).submatrix id (Sum.inr ∘ V.z) ↔
      D * x.submatrix (V.epsilon ∘ Sum.inl) id =
          D.submatrix id V.fixed * (x.submatrix (V.epsilon ∘ Sum.inr) id).submatrix V.z id ∧
        lowerDiagonal varpi V.z * x.submatrix (V.epsilon ∘ Sum.inr) id =
          varpi • (1 : Matrix m m R).submatrix id V.z := by
  have h_rows : x.submatrix V.epsilon id =
      fromRows (x.submatrix (V.epsilon ∘ Sum.inl) id)
        (x.submatrix (V.epsilon ∘ Sum.inr) id) := by
    ext (i | i) j <;> simp
  have h_incl :
      varpi • (1 : Matrix (N ⊕ m) (N ⊕ m) R).submatrix id (Sum.inr ∘ V.z) =
        fromRows 0 (varpi • (1 : Matrix m m R).submatrix id V.z) := by
    ext (i | i) j <;> simp [Matrix.one_apply]
  have h_select :
      (1 : Matrix m m R).submatrix V.z id * x.submatrix (V.epsilon ∘ Sum.inr) id =
        (x.submatrix (V.epsilon ∘ Sum.inr) id).submatrix V.z id :=
    Matrix.one_submatrix_mul V.z (.refl m) _
  rw [glueMatrix, h_rows, fromBlocks_mul_fromRows, h_incl, fromRows_ext_iff]
  simp only [Matrix.zero_mul, zero_add, Matrix.neg_mul, Matrix.mul_assoc, h_select, add_neg_eq_zero]

/-- The lower block equation is equivalent to the full inclusion matrix once its
`z` rows are `1`. -/
private theorem lowerDiagonal_mul_eq_iff {varpi : R} {X : Matrix m r R} {z : r ↪ m}
    (h_top : X.submatrix z id = 1) :
    lowerDiagonal varpi z * X = varpi • (1 : Matrix m m R).submatrix id z ↔
      X = (1 : Matrix m m R).submatrix id z := by
  classical
  simp only [← Matrix.ext_iff, lowerDiagonal, diagonal_mul,
    Matrix.smul_apply, submatrix_apply, id_eq, _root_.smul_eq_mul,
    mul_ite, mul_one, mul_zero, Matrix.one_apply] at h_top ⊢
  grind

omit [Fintype n] [DecidableEq n] [DecidableEq a] in
/-- Block normalisation is the split-coordinate glued equation together with unit `V.z`-rows. -/
private theorem isBlockNormalized_iff_normalForm {varpi : R} {s : Matrix a N R}
    (F : StackNormalForm varpi s) (x : Matrix n r R) :
    V.IsBlockNormalized varpi s x ↔ x.submatrix (V.epsilon ∘ Sum.inr ∘ V.z) id = 1 ∧
      glueMatrix varpi V.z V.fixed F.D * x.submatrix V.epsilon id =
        varpi • (1 : Matrix (N ⊕ m) (N ⊕ m) R).submatrix id (Sum.inr ∘ V.z) := by
  have h_select :
      F.D * (1 : Matrix N N R).submatrix id V.fixed = F.D.submatrix id V.fixed :=
    Matrix.mul_submatrix_one (.refl N) V.fixed F.D
  rw [IsBlockNormalized, F.mul_eq_mul_iff, h_select, V.glueMatrix_mul_eq_iff]
  have h_split : x.submatrix (V.epsilon ∘ Sum.inr ∘ V.z) id =
      (x.submatrix (V.epsilon ∘ Sum.inr) id).submatrix V.z id := by
    simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.comp_assoc]
  rw [h_split]
  constructor
  · rintro ⟨h_m, h_N⟩
    have h_top : (x.submatrix (V.epsilon ∘ Sum.inr) id).submatrix V.z id = 1 := by
      rw [h_m]
      ext i j
      simp [Matrix.one_apply]
    refine ⟨h_top, by rwa [h_top, Matrix.mul_one], ?_⟩
    exact (lowerDiagonal_mul_eq_iff h_top).2 h_m
  · rintro ⟨h_top, h_N, h_lower⟩
    have h_m := (lowerDiagonal_mul_eq_iff h_top).1 h_lower
    exact ⟨h_m, by simpa [h_top] using h_N⟩

omit [DecidableEq r] [DecidableEq a] in
/-- Reindex the split-coordinate glued equation to the ambient coordinates. -/
private theorem dividedLatticeOfNormalForm_mul_eq_iff {varpi : R} {s : Matrix a N R}
    (F : StackNormalForm varpi s) (epsilon' : N ⊕ m ≃ n)
    (h_epsilon' : ∀ i : r, epsilon' (Sum.inr (V.z i)) = V.incl i) (x : Matrix n r R) :
    (V.dividedLatticeOfNormalForm F epsilon').reducedInverse * x =
        varpi • (1 : Matrix n n R).submatrix id V.incl ↔
      glueMatrix varpi V.z V.fixed F.D * x.submatrix V.epsilon id =
        varpi • (1 : Matrix (N ⊕ m) (N ⊕ m) R).submatrix id (Sum.inr ∘ V.z) := by
  rw [dividedLatticeOfNormalForm]
  rw [← (Matrix.reindex epsilon'.symm (.refl r)).injective.eq_iff]
  have h_reindex_mul :
      Matrix.reindex epsilon'.symm (.refl r)
        (((glueMatrix varpi V.z V.fixed F.D).reindex epsilon' V.epsilon) * x) =
        glueMatrix varpi V.z V.fixed F.D * x.submatrix V.epsilon id := by
    ext i j
    simp [Matrix.reindex, Matrix.mul_apply, ← V.epsilon.sum_comp]
  have h_reindex_incl : Matrix.reindex epsilon'.symm (.refl r)
      (varpi • (1 : Matrix n n R).submatrix id V.incl) =
        varpi • (1 : Matrix (N ⊕ m) (N ⊕ m) R).submatrix id (Sum.inr ∘ V.z) := by
    ext i j
    simp [Matrix.one_apply, ← h_epsilon', -incl_apply]
  rw [h_reindex_mul, h_reindex_incl]

omit [DecidableEq a] in
/-- Characterise block normalisation after translation by a scalar stabilizer element. -/
private theorem isBlockNormalized_mul_iff {varpi : R} {s : Matrix a N R}
    (F : StackNormalForm varpi s) (epsilon' : N ⊕ m ≃ n)
    (h_epsilon' : ∀ i : r, epsilon' (Sum.inr (V.z i)) = V.incl i)
    (x : Matrix n r R) (Y : scalarStabilizer r varpi) :
    V.IsBlockNormalized varpi s (x * ((Y : GL r R) : Matrix r r R)) ↔
      x.submatrix (V.epsilon ∘ Sum.inr ∘ V.z) id =
          (((Y⁻¹ : scalarStabilizer r varpi) : GL r R) : Matrix r r R) ∧
        (V.dividedLatticeOfNormalForm F epsilon').reducedInverse * x =
          varpi • (1 : Matrix n n R).submatrix id V.incl := by
  have h_top : x.submatrix (V.epsilon ∘ Sum.inr ∘ V.z) id =
        (((Y⁻¹ : scalarStabilizer r varpi) : GL r R) : Matrix r r R) ↔
      (x * ((Y : GL r R) : Matrix r r R)).submatrix
        (V.epsilon ∘ Sum.inr ∘ V.z) id = 1 := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
    exact ((Y : GL r R).mul_eq_one_iff_eq_inv).symm
  rw [h_top, V.isBlockNormalized_iff_normalForm F,
    ← V.dividedLatticeOfNormalForm_mul_eq_iff F epsilon' h_epsilon',
    ← Matrix.mul_assoc, mul_scalarStabilizer_eq_smul_iff]

omit [Fintype r] [Fintype n] [Fintype m] [Fintype a] [DecidableEq r] [DecidableEq n]
  [DecidableEq m] [DecidableEq a] in
/-- After the column operation, `ϖ` annihilates the specified columns of the stacked matrix. -/
private theorem ColumnClearing.stack_cleared {varpi : R} {s : Matrix a N R}
    (h_sq : varpi * varpi = 0) (C : ColumnClearing V s) :
    ∀ i : a ⊕ N, ∀ j : N, j ∉ Set.range V.divided →
      varpi * (stack varpi s * (C.K : Matrix N N R)) i j = 0 := by
  intro i j hj
  cases i with
  | inl i => simpa [stack] using congrArg (fun t : R ↦ varpi * t) (C.cleared i j hj)
  | inr i => simp [stack, ← mul_assoc, h_sq]

omit [Fintype r] [Fintype n] [Fintype m] [DecidableEq r] [DecidableEq n]
  [DecidableEq m] [DecidableEq a] in
/-- The Hermite divisor inherits column vanishing from the stacked matrix. -/
private theorem column_cleared_of_normalForm {varpi : R} {s : Matrix a N R}
    (h_sq : varpi * varpi = 0) (F : StackNormalForm varpi s)
    (C : ColumnClearing V s) (i j : N) (hj : j ∉ Set.range V.divided) :
    varpi * (F.D * (C.K : Matrix N N R)) i j = 0 := by
  have h_zero (k : a ⊕ N) : varpi * (stack varpi s * (C.K : Matrix N N R)) k j = 0 :=
    ColumnClearing.stack_cleared V h_sq C k j hj
  rw [← F.D_eq, Matrix.mul_assoc, Matrix.mul_apply]
  simp [mul_add, mul_sum, mul_left_comm varpi, h_zero]

omit [DecidableEq r] [DecidableEq a] in
/-- Reindexing the first column block gives the stacked divisor and a zero row block. -/
private theorem dividedLatticeOfNormalForm_submatrix_inl {varpi : R} {s : Matrix a N R}
    (F : StackNormalForm varpi s) (epsilon' : N ⊕ m ≃ n) :
    (V.dividedLatticeOfNormalForm F epsilon').reducedInverse.submatrix id
        (V.epsilon ∘ Sum.inl) = (fromRows F.D (0 : Matrix m N R)).submatrix epsilon'.symm id := by
  ext i j
  cases hi : epsilon'.symm i <;> simp [dividedLatticeOfNormalForm, Matrix.reindex, glueMatrix, hi]

omit [DecidableEq r] [DecidableEq a] in
/-- The constructed reduced inverse has the required vanishing outside the divided columns. -/
private theorem exists_glued_columns {varpi : R} {s : Matrix a N R}
    (h_sq : varpi * varpi = 0) (F : StackNormalForm varpi s)
    (C : ColumnClearing V s) (epsilon' : N ⊕ m ≃ n) :
    ∃ K : GL N R, ∀ i : n, ∀ j : N, j ∉ Set.range V.divided →
      varpi * ((V.dividedLatticeOfNormalForm F epsilon').reducedInverse.submatrix id
        (V.epsilon ∘ Sum.inl) * (K : Matrix N N R)) i j = 0 := by
  refine ⟨C.K, ?_⟩
  intro i j hj
  have h_mul := Matrix.submatrix_mul (fromRows F.D (0 : Matrix m N R))
    (C.K : Matrix N N R) epsilon'.symm id id Function.bijective_id
  simp only [Matrix.submatrix_id_id, Matrix.fromRows_mul] at h_mul
  rw [V.dividedLatticeOfNormalForm_submatrix_inl F epsilon', ← h_mul]
  cases hi : epsilon'.symm i with
  | inl k => simpa [hi] using V.column_cleared_of_normalForm h_sq F C k j hj
  | inr k => simp [hi]

/-- The lower block equation forces `ϖ` to annihilate the deviation from `1` in the selected
rows. -/
private theorem smul_one_sub_submatrix_eq_zero {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {u : p ↪ q}
    {varpi : R} {X : Matrix q p R}
    (hX : lowerDiagonal varpi u * X = varpi • (1 : Matrix q q R).submatrix id u) :
    varpi • (1 - X.submatrix u id) = 0 := by
  ext i j
  simpa [lowerDiagonal, Matrix.diagonal_mul, Matrix.one_apply, Matrix.smul_apply,
    mul_sub, sub_eq_zero] using congrFun₂ hX.symm (u i) j

omit [DecidableEq a] in
/-- The glued equation has a unique block normaliser for the explicit construction. -/
private theorem existsUnique_blockNormalized {varpi : R} {s : Matrix a N R}
    (h_ann : ∀ {x y : R}, varpi * x = 0 → varpi * y = 0 → x * y = 0)
    (F : StackNormalForm varpi s)
    (epsilon' : N ⊕ m ≃ n)
    (h_epsilon' : ∀ i : r, epsilon' (Sum.inr (V.z i)) = V.incl i)
    (x : Matrix n r R)
    (hx : (V.dividedLatticeOfNormalForm F epsilon').reducedInverse * x =
      varpi • (1 : Matrix n n R).submatrix id V.incl) :
    ∃! Y : scalarStabilizer r varpi, V.IsBlockNormalized varpi s
      (x * ((Y : GL r R) : Matrix r r R)) := by
  have h_lower := ((V.glueMatrix_mul_eq_iff F.D x).1
    ((V.dividedLatticeOfNormalForm_mul_eq_iff F epsilon' h_epsilon' x).1 hx)).2
  have h_one : varpi • (1 - x.submatrix (V.epsilon ∘ Sum.inr ∘ V.z) id) = 0 := by
    simpa only [Matrix.submatrix_submatrix, Function.comp_id, Function.comp_assoc] using
      smul_one_sub_submatrix_eq_zero h_lower
  obtain ⟨Y, hY⟩ : ∃ Y : scalarStabilizer r varpi,
      (((Y⁻¹ : scalarStabilizer r varpi) : GL r R) : Matrix r r R) =
        x.submatrix (V.epsilon ∘ Sum.inr ∘ V.z) id := by
    simpa only [sub_sub_cancel] using
      exists_scalarStabilizer_inv_eq_one_sub h_one
        (IsNilpotent.isUnit_one_sub
          ⟨2, by simpa only [pow_two] using Matrix.mul_eq_zero_of_smul_eq_zero h_ann h_one h_one⟩)
  have h_iff (Y : scalarStabilizer r varpi) :=
    V.isBlockNormalized_mul_iff F epsilon' h_epsilon' x Y
  refine ⟨Y, (h_iff Y).2 ⟨hY.symm, hx⟩, fun Y' hY' ↦
    inv_injective (Subtype.ext (Units.ext ?_))⟩
  rw [hY, ((h_iff Y').1 hY').1]

omit [DecidableEq a] in
/-- Assemble the explicit reduced inverse into a glued divided lattice. -/
private theorem isGlued_of_normalForm {varpi : R} {s : Matrix a N R}
    (hvarpi : IsSquareZeroAnnihilatorParameter varpi) (F : StackNormalForm varpi s)
    (C : ColumnClearing V s) (epsilon' : N ⊕ m ≃ n)
    (h_epsilon' : ∀ i : r, epsilon' (Sum.inr (V.z i)) = V.incl i) :
    V.IsGlued varpi s (V.dividedLatticeOfNormalForm F epsilon') where
  existsUnique := V.existsUnique_blockNormalized hvarpi.mul_eq_zero F epsilon' h_epsilon'
  mul_eq_of_isBlockNormalized x Y hY :=
    ((V.isBlockNormalized_mul_iff F epsilon' h_epsilon' x Y).1 hY).2
  exists_varpi_mul_cols_eq_zero := V.exists_glued_columns hvarpi.sq_zero F C epsilon'

omit [Fintype r] [Fintype n] [Fintype N] [Fintype m] [Fintype a] [DecidableEq r]
  [DecidableEq n] [DecidableEq N] [DecidableEq m] [DecidableEq a] in
/-- Extend the fixed and `V.z` inclusions to a permutation of the ambient coordinates. -/
private theorem exists_row_equivalence [Finite r] : ∃ epsilon' : N ⊕ m ≃ n,
    ∀ i : r, epsilon' (Sum.inr (V.z i)) = V.incl i := by
  classical
  let _ := Fintype.ofFinite r
  obtain ⟨sigma, h_sigma⟩ := Equiv.Perm.exists_extending_pair
    (V.epsilon ∘ Sum.inr ∘ V.z) V.incl
    (V.epsilon.injective.comp (Sum.inr_injective.comp V.z.injective))
    (V.epsilon.injective.comp (Sum.inl_injective.comp V.fixed.injective))
  exact ⟨V.epsilon.trans sigma, h_sigma⟩

omit [Fintype m] [DecidableEq a] in
/-- Existence of a glued reduced inverse from the two explicit normal-form principles. -/
private theorem exists_isGlued_of_normalForm {varpi : R}
    (hvarpi : IsSquareZeroAnnihilatorParameter varpi)
    (s : Matrix a N R) (F : StackNormalForm varpi s) (C : ColumnClearing V s) :
    ∃ L : DividedLattice R n varpi, V.IsGlued varpi s L := by
  have : Finite m := Finite.of_injective (V.epsilon ∘ Sum.inr)
    (V.epsilon.injective.comp Sum.inr_injective)
  let _ := Fintype.ofFinite m
  obtain ⟨epsilon', h_epsilon'⟩ := V.exists_row_equivalence
  exact ⟨V.dividedLatticeOfNormalForm F epsilon',
    V.isGlued_of_normalForm hvarpi F C epsilon' h_epsilon'⟩

omit [Fintype r] [Fintype n] [Fintype m] [DecidableEq r] [DecidableEq n]
  [DecidableEq m] [DecidableEq a] in
/-- The stacked matrix has a Hermite divisor over a pre-valuation ring. -/
private theorem exists_stackNormalForm_of_preValuationRing [PreValuationRing R] (varpi : R)
    (s : Matrix a N R) : Nonempty (StackNormalForm varpi s) := by
  classical
  obtain ⟨U, D, -, hUD, hD⟩ :=
    Matrix.exists_eq_submatrix_mul_blockTriangular_of_preValuationRing
      (stack varpi s) Function.Embedding.inr (fun _ ↦ ())
  refine ⟨
    { B := (U : Matrix (a ⊕ N) (a ⊕ N) R).submatrix Sum.inr Sum.inr
      D := D
      P := (U : Matrix (a ⊕ N) (a ⊕ N) R).submatrix id Sum.inr
      Q := ((U⁻¹ : GL (a ⊕ N) R) : Matrix (a ⊕ N) (a ⊕ N) R).submatrix
        Sum.inr id
      mul_D := ?_
      stack_eq := hUD
      D_eq := hD }⟩
  have h := congrArg (fun A : Matrix (a ⊕ N) N R ↦ A.submatrix Sum.inr id) hUD
  rw [Matrix.submatrix_mul _ _ Sum.inr id id Function.bijective_id,
    Matrix.submatrix_id_id, Matrix.submatrix_submatrix] at h
  rw [stack_submatrix_inr] at h
  exact h.symm

omit [Fintype r] [Fintype n] [Fintype m] [Fintype a] [DecidableEq r] [DecidableEq n]
  [DecidableEq m] [DecidableEq a] in
/-- Every matrix has a column-clearing operation over a pre-valuation ring. -/
private theorem exists_columnClearing_of_preValuationRing [PreValuationRing R]
    (s : Matrix a N R) : Nonempty (ColumnClearing V s) := by
  classical
  obtain ⟨K, hK⟩ := Matrix.exists_mul_gl_apply_eq_zero_off_range_of_preValuationRing
    s V.divided
  exact ⟨⟨K, hK⟩⟩

omit [Fintype m] [Fintype a] [DecidableEq a] in
/-- Over a pre-valuation ring, every `s` admits a glued divided lattice for a parameter
satisfying `IsSquareZeroAnnihilatorParameter`. -/
theorem exists_isGlued {varpi : R} [PreValuationRing R]
    (hvarpi : IsSquareZeroAnnihilatorParameter varpi) (s : Matrix a N R) :
    ∃ L : DividedLattice R n varpi, V.IsGlued varpi s L := by
  have : Finite a := Finite.of_injective V.divided V.divided.injective
  let _ := Fintype.ofFinite a
  obtain ⟨F⟩ := exists_stackNormalForm_of_preValuationRing varpi s
  obtain ⟨C⟩ := V.exists_columnClearing_of_preValuationRing s
  exact V.exists_isGlued_of_normalForm hvarpi s F C

section Product

variable {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)]
  (e : R ≃+* Π i, S i)

private def project (i : ι) : R →+* S i :=
  (Pi.evalRingHom S i).comp e.toRingHom

private def assemble {p q : Type*} (A : ∀ i, Matrix p q (S i)) : Matrix p q R :=
  (Matrix.piEquiv.symm A).map e.symm

@[simp]
private theorem map_assemble {p q : Type*} (A : ∀ i, Matrix p q (S i)) (i : ι) :
    (assemble e A).map (project e i) = A i := by
  ext j k
  simp [assemble, project]

private theorem eq_of_project {p q : Type*} {A B : Matrix p q R}
    (h : ∀ i, A.map (project e i) = B.map (project e i)) : A = B := by
  ext j k
  apply e.injective
  funext i
  exact congrFun₂ (h i) j k

omit [Fintype N] [Fintype a] [DecidableEq a] in
private theorem map_stack {varpi : R} (s : Matrix a N R) (i : ι) :
    (stack varpi s).map (project e i) = stack (project e i varpi) (s.map (project e i)) := by
  rw [stack_def, stack_def, Matrix.fromRows_map,
    Matrix.map_smul' _ _ _ (map_mul (project e i)),
    Matrix.map_one _ (map_zero _) (map_one _)]

omit [Fintype r] [Fintype n] [Fintype m] [DecidableEq r] [DecidableEq n]
  [DecidableEq m] [DecidableEq a] in
private theorem exists_stackNormalForm_of_ringEquiv_pi [∀ i, PreValuationRing (S i)]
    (e : R ≃+* Π i, S i) (varpi : R) (s : Matrix a N R) : Nonempty (StackNormalForm varpi s) := by
  classical
  let F (i : ι) := (exists_stackNormalForm_of_preValuationRing
    (project e i varpi) (s.map (project e i))).some
  refine ⟨⟨assemble e (fun i ↦ (F i).B), assemble e (fun i ↦ (F i).D),
    assemble e (fun i ↦ (F i).P), assemble e (fun i ↦ (F i).Q), ?_, ?_, ?_⟩⟩
  · apply eq_of_project e
    intro i
    rw [Matrix.map_mul, map_assemble, map_assemble,
      Matrix.map_smul' _ _ _ (map_mul (project e i)), Matrix.map_one _ (map_zero _) (map_one _)]
    exact (F i).mul_D
  · apply eq_of_project e
    intro i
    simpa only [map_stack, Matrix.map_mul, map_assemble] using (F i).stack_eq
  · apply eq_of_project e
    intro i
    simpa only [map_stack, Matrix.map_mul, map_assemble] using (F i).D_eq

omit [Fintype r] [Fintype n] [Fintype m] [Fintype a] [DecidableEq r] [DecidableEq n]
  [DecidableEq m] [DecidableEq a] in
private theorem exists_columnClearing_of_ringEquiv_pi [∀ i, PreValuationRing (S i)]
    (e : R ≃+* Π i, S i) (s : Matrix a N R) : Nonempty (ColumnClearing V s) := by
  classical
  let C (i : ι) :=
    (V.exists_columnClearing_of_preValuationRing (s.map (project e i))).some
  let K := (mapEquiv N e).symm ((GeneralLinearGroup.piEquiv S).symm fun i ↦ (C i).K)
  have hK (i : ι) : (K : Matrix N N R).map (project e i) = ((C i).K : Matrix N N (S i)) := by
    ext j k
    simp [K, project]
  refine ⟨⟨K, fun j k hk ↦ ?_⟩⟩
  apply e.injective
  rw [map_zero]
  funext i
  have h : (s * (K : Matrix N N R)).map (project e i) =
      s.map (project e i) * ((C i).K : Matrix N N (S i)) := by
    rw [Matrix.map_mul, hK]
  exact (congrFun₂ h j k).trans ((C i).cleared j k hk)

omit [Fintype m] [Fintype a] [DecidableEq a] in
/-- A matrix over a product of pre-valuation rings admits a glued divided lattice for a
square-zero parameter whose annihilator has square zero. -/
theorem exists_isGlued_of_ringEquiv_pi [∀ i, PreValuationRing (S i)] {varpi : R}
    (e : R ≃+* Π i, S i) (hvarpi : IsSquareZeroAnnihilatorParameter varpi) (s : Matrix a N R) :
    ∃ L : DividedLattice R n varpi, V.IsGlued varpi s L := by
  have : Finite a := Finite.of_injective V.divided V.divided.injective
  let _ := Fintype.ofFinite a
  obtain ⟨F⟩ := exists_stackNormalForm_of_ringEquiv_pi e varpi s
  obtain ⟨C⟩ := V.exists_columnClearing_of_ringEquiv_pi e s
  exact V.exists_isGlued_of_normalForm hvarpi s F C

end Product

omit [Fintype m] [Fintype a] [DecidableEq a] in
/-- A glued indicator is the finite sum of its block-normalised indicators. -/
theorem IsGlued.indicator_eq_sum {V : DividedSplitting r n N m a} {varpi : R}
    {s : Matrix a N R} {L : DividedLattice R n varpi} (hL : V.IsGlued varpi s L)
    [Fintype (scalarStabilizer r varpi)] {A : Type*} [AddCommMonoid A]
    (x : Matrix n r R) (c : A)
    [Decidable (L.reducedInverse * x = varpi • (1 : Matrix n n R).submatrix id V.incl)]
    [DecidablePred fun Y : scalarStabilizer r varpi ↦
      V.IsBlockNormalized varpi s (x * ((Y : GL r R) : Matrix r r R))] :
    (if L.reducedInverse * x = varpi • (1 : Matrix n n R).submatrix id V.incl then c else 0) =
      ∑ Y : scalarStabilizer r varpi,
        if V.IsBlockNormalized varpi s (x * ((Y : GL r R) : Matrix r r R)) then c else 0 := by
  classical
  split_ifs with hx
  · obtain ⟨Y, hY, h_unique⟩ := hL.existsUnique x hx
    rw [Finset.sum_eq_single Y fun Y' _ h_ne ↦
      ite_eq_right (mt (h_unique Y') h_ne), ite_eq_left hY]
    simp
  · rw [Finset.sum_eq_zero fun Y _ ↦
      ite_eq_right (mt (hL.mul_eq_of_isBlockNormalized x Y) hx)]

end DividedSplitting

end TauCeti.ThetaLift
