/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import TauCeti.Analysis.Matrix.Exponential.Nilpotent
public import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Normed.Module.InfiniteSum
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import Mathlib.RingTheory.LaurentSeries
/-!
# Transport between nilpotent cusp-monodromy blocks

At a fixed cusp, a logarithmic block with exponent `r` and nilpotent part `N` has gauge
`exp ((2πi τ/w) • (r • 1 + N))`. A rectangular monodromy intertwiner vanishes between distinct
scalar eigenvalues. On matching blocks it intertwines nilpotent logarithms and shifts the
Laurent coefficients by the integral difference of the exponents. No semisimplicity is needed.

The supplied Laurent series have finite principal parts. Their analytic sums and normal
majorants are hypotheses of the convergence theorems, rather than consequences of formal
Laurent series. The reference treats the logarithmic expansion of one form; the rectangular
intertwiner transport proved here is not taken from it. Nonzero shifts describe changing between
arbitrary logarithm choices. For the normalized exponents of §2.2 at one fixed cusp, matching
scalar monodromies force equal exponents and hence shift zero.

## References

* M. Knopp and G. Mason, *Logarithmic vector-valued modular forms*, arXiv:0910.3976v1,
  §2.2, Lemma 2.1, Theorem 2.2 and Lemma 2.3, printed pp. 4–6.
-/
public section
open scoped BigOperators Matrix
open Matrix
namespace TauCeti.NilpotentIntertwinerTransport
variable {ι κ μ : Type*}

/-- The matrix-exponential gauge of a logarithmic block at a real cusp width. -/
noncomputable def blockGauge [Fintype ι] [DecidableEq ι]
    (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (τ : ℂ) : Matrix ι ι ℂ :=
  NormedSpace.exp (((2 * Real.pi * Complex.I) * (τ / (w : ℂ))) • (r • 1 + N))

/-- Characterize the gauge by the matrix exponential. -/
theorem blockGauge_def [Fintype ι] [DecidableEq ι]
    (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (τ : ℂ) :
    blockGauge r N w τ =
      NormedSpace.exp (((2 * Real.pi * Complex.I) * (τ / (w : ℂ))) • (r • 1 + N)) := by rfl

/-- Scalar and nilpotent parts of the gauge separate. -/
theorem blockGauge_eq [Fintype ι] [DecidableEq ι]
    (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (τ : ℂ) :
    blockGauge r N w τ = Function.Periodic.qParam w (r * τ) •
      NormedSpace.exp (((2 * Real.pi * Complex.I) * (τ / (w : ℂ))) • N) := by
  rw [blockGauge_def, Matrix.exp_smul_smul_one_add, ← Complex.exp_eq_exp_ℂ,
    Function.Periodic.qParam]
  congr 2
  ring

open scoped Matrix.Norms.Operator in
/-- Every entry of the gauge is continuous in the cusp coordinate. -/
theorem continuous_blockGauge_apply [Fintype ι] [DecidableEq ι]
    (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (x y : ι) :
    Continuous (fun τ ↦ blockGauge r N w τ x y) := by
  simp_rw [blockGauge_def]
  have h : Continuous (fun τ : ℂ ↦
      NormedSpace.exp (((2 * Real.pi * Complex.I) * (τ / (w : ℂ))) • (r • 1 + N))) :=
    NormedSpace.exp_continuous.comp (by fun_prop)
  exact h.matrix_elem x y

/-- The gauge is the identity at `τ = 0`. -/
@[simp]
theorem blockGauge_zero [Fintype ι] [DecidableEq ι] (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) :
    blockGauge r N w 0 = 1 := by
  rw [blockGauge_def, zero_div, mul_zero, zero_smul, NormedSpace.exp_zero]

/-- Translating the cusp coordinate by a nonzero width multiplies the gauge by the monodromy
`exp (2πi • (r • 1 + N))`. -/
theorem blockGauge_add_width [Fintype ι] [DecidableEq ι] (r : ℂ) (N : Matrix ι ι ℂ) {w : ℝ}
    (hw : w ≠ 0) (τ : ℂ) :
    blockGauge r N w (τ + w) =
      NormedSpace.exp ((2 * Real.pi * Complex.I) • (r • 1 + N)) * blockGauge r N w τ := by
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have hsplit : ((2 * Real.pi * Complex.I) * ((τ + w) / (w : ℂ))) • (r • 1 + N) =
      (2 * Real.pi * Complex.I) • (r • 1 + N) +
        ((2 * Real.pi * Complex.I) * (τ / (w : ℂ))) • (r • (1 : Matrix ι ι ℂ) + N) := by
    rw [← add_smul]
    congr 1
    field_simp
    ring
  rw [blockGauge_def, blockGauge_def, hsplit, Matrix.exp_add_of_commute]
  exact ((Commute.refl (r • (1 : Matrix ι ι ℂ) + N)).smul_left _).smul_right _

/-- Select the integral difference when the scalar monodromies agree; use zero otherwise.
The fallback is zero even without an intertwiner hypothesis; on intertwined nonmatching blocks,
the block map vanishes. -/
noncomputable def exponentLift (r s : ℂ) : ℤ :=
  if h : Complex.exp ((2 * Real.pi * Complex.I) * r)
      = Complex.exp ((2 * Real.pi * Complex.I) * s) then
    Classical.choose (Complex.exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff.mp h)
  else 0

/-- Equal scalar monodromies identify the exponent difference with the selected integer lift. -/
theorem exponent_sub_eq_exponentLift {r s : ℂ}
    (h : Complex.exp ((2 * Real.pi * Complex.I) * r)
        = Complex.exp ((2 * Real.pi * Complex.I) * s)) :
    r - s = (exponentLift r s : ℂ) := by
  rw [exponentLift, dite_eq_left h]
  exact sub_eq_iff_eq_add'.mpr
    (Classical.choose_spec (Complex.exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff.mp h))


/-- An integral exponent difference uniquely determines the selected lift. -/
theorem exponentLift_eq_of_sub_eq {r s : ℂ} {m : ℤ} (h : r - s = (m : ℂ)) :
    exponentLift r s = m := by
  have hs : Complex.exp ((2 * Real.pi * Complex.I) * r) =
      Complex.exp ((2 * Real.pi * Complex.I) * s) :=
    Complex.exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff.mpr
      ⟨m, sub_eq_iff_eq_add'.mp h⟩
  exact_mod_cast (exponent_sub_eq_exponentLift hs).symm.trans h

/-- The lift of an exponent to itself is zero. -/
@[simp] theorem exponentLift_self (r : ℂ) : exponentLift r r = 0 :=
  exponentLift_eq_of_sub_eq (by simp)

/-- The fallback lift is zero at unequal scalar eigenvalues. -/
theorem exponentLift_eq_zero_of_scalar_ne {r s : ℂ}
    (h : Complex.exp ((2 * Real.pi * Complex.I) * r) ≠
      Complex.exp ((2 * Real.pi * Complex.I) * s)) : exponentLift r s = 0 := by
  rw [exponentLift, dite_eq_right h]

/-- Lifts add along a path of matching scalar monodromies. -/
theorem exponentLift_add {r s t : ℂ}
    (hrs : Complex.exp ((2 * Real.pi * Complex.I) * r) =
      Complex.exp ((2 * Real.pi * Complex.I) * s))
    (hst : Complex.exp ((2 * Real.pi * Complex.I) * s) =
      Complex.exp ((2 * Real.pi * Complex.I) * t)) :
    exponentLift r t = exponentLift r s + exponentLift s t := by
  apply exponentLift_eq_of_sub_eq
  rw [Int.cast_add, ← exponent_sub_eq_exponentLift hrs, ← exponent_sub_eq_exponentLift hst]
  ring

/-- A family of logarithmic blocks with nilpotent parts and complex exponents. -/
@[ext]
structure NilpotentBlockDecomposition (J : Type*) (ι : J → Type*)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] where
  /-- The complex exponent of each block. -/
  exponent : J → ℂ
  /-- The nilpotent part of each block. -/
  nilpotent : ∀ j, Matrix (ι j) (ι j) ℂ
  /-- Each nilpotent part is nilpotent. -/
  isNilpotent : ∀ j, IsNilpotent (nilpotent j)

/-- `P` intertwines the block monodromies: each block `P l j` intertwines the source monodromy
`exp (2πi • (source.exponent j • 1 + source.nilpotent j))` with the target monodromy
`exp (2πi • (target.exponent l • 1 + target.nilpotent l))`. -/
def BlockMonodromyIntertwines {J L : Type*}
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι) (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) : Prop :=
  ∀ l j, RectIntertwines (P l j)
    (NormedSpace.exp ((2 * Real.pi * Complex.I) • (source.exponent j • 1 + source.nilpotent j)))
    (NormedSpace.exp ((2 * Real.pi * Complex.I) • (target.exponent l • 1 + target.nilpotent l)))

/-- The public monodromy predicate is the pairwise native exponential equation. -/
theorem blockMonodromyIntertwines_iff {J L : Type*}
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι) (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) :
    BlockMonodromyIntertwines source target P ↔ ∀ l j, P l j *
      NormedSpace.exp ((2 * Real.pi * Complex.I) • (source.exponent j • 1 + source.nilpotent j)) =
      NormedSpace.exp ((2 * Real.pi * Complex.I) • (target.exponent l • 1 + target.nilpotent l)) *
        P l j := by
  simp only [BlockMonodromyIntertwines, Matrix.rectIntertwines_iff]

/-- Monodromy intertwining forces compatibility of all nilpotent logarithms. -/
theorem BlockMonodromyIntertwines.rectIntertwines_nilpotent {J L : Type*}
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι) (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (hP : BlockMonodromyIntertwines source target P)
    {l : L} {j : J}
 :
    RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l) := by
  exact RectIntertwines.of_normedSpace_exp_smul_add Complex.two_pi_I_ne_zero
    (source.isNilpotent j) (target.isNilpotent l)
    ((Matrix.rectIntertwines_iff _ _ _).mpr
      ((blockMonodromyIntertwines_iff source target P).mp hP l j))

/-- Blocks between distinct scalar monodromies vanish. -/
theorem BlockMonodromyIntertwines.block_eq_zero_of_scalar_ne {J L : Type*}
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι) (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (hP : BlockMonodromyIntertwines source target P)
    {l : L} {j : J}
    (hscalar : Complex.exp ((2 * Real.pi * Complex.I) * source.exponent j) ≠
      Complex.exp ((2 * Real.pi * Complex.I) * target.exponent l)) : P l j = 0 := by
  exact RectIntertwines.eq_zero_of_normedSpace_exp_smul_add_scalar_ne
    (source.isNilpotent j) (target.isNilpotent l) hscalar
    ((Matrix.rectIntertwines_iff _ _ _).mpr
      ((blockMonodromyIntertwines_iff source target P).mp hP l j))

/-- Each nonzero block has the selected integral exponent difference and nilpotent compatibility. -/
theorem BlockMonodromyIntertwines.block_eq_zero_or_sub_eq_exponentLift {J L : Type*}
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι) (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (hP : BlockMonodromyIntertwines source target P) :
    ∀ l j, P l j = 0 ∨ source.exponent j - target.exponent l =
      (exponentLift (source.exponent j) (target.exponent l) : ℂ) ∧
      RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l) := by
  intro l j
  by_cases hscalar : Complex.exp ((2 * Real.pi * Complex.I) * source.exponent j) =
      Complex.exp ((2 * Real.pi * Complex.I) * target.exponent l)
  · exact Or.inr ⟨exponent_sub_eq_exponentLift hscalar,
      hP.rectIntertwines_nilpotent source target P⟩
  · exact Or.inl (hP.block_eq_zero_of_scalar_ne source target P hscalar)

/-- If `P` intertwines the block monodromies, then each block carries the source gauge to the
target gauge times `qParam w τ` raised to the exponent lift; zero blocks satisfy this trivially. -/
theorem BlockMonodromyIntertwines.mul_blockGauge {J L : Type*}
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι) (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (hP : BlockMonodromyIntertwines source target P)
    (w : ℝ) (τ : ℂ) (l : L) (j : J) :
    P l j * blockGauge (source.exponent j) (source.nilpotent j) w τ =
      blockGauge (target.exponent l) (target.nilpotent l) w τ *
        ((Function.Periodic.qParam w τ ^ exponentLift (source.exponent j) (target.exponent l)) •
          P l j) := by
  rcases hP.block_eq_zero_or_sub_eq_exponentLift source target P l j with hz | ⟨hm, hn⟩
  · simp [hz]
  · have hq : Function.Periodic.qParam w (source.exponent j * τ) =
        Function.Periodic.qParam w (target.exponent l * τ) *
          Function.Periodic.qParam w τ ^
            exponentLift (source.exponent j) (target.exponent l) := by
      rw [← TauCeti.Periodic.qParam_intCast_add_mul, ← hm, sub_add_cancel]
    rw [blockGauge_eq, blockGauge_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, (Matrix.exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul
        ((Matrix.rectIntertwines_iff _ _ _).mp hn).symm _).symm,
      hq]

/-- Compose block matrices, summing only over the finite intermediate family. -/
def composeBlockMaps {J L U : Type*} [Fintype L]
    {ι : J → Type*} {κ : L → Type*} {μ : U → Type*} [∀ l, Fintype (κ l)]
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ) (P : ∀ l j, Matrix (κ l) (ι j) ℂ) :
    ∀ u j, Matrix (μ u) (ι j) ℂ := fun u j ↦ ∑ l, R u l * P l j

/-- The defining finite sum for block composition. -/
@[simp] theorem composeBlockMaps_apply {J L U : Type*} [Fintype L]
    {ι : J → Type*} {κ : L → Type*} {μ : U → Type*} [∀ l, Fintype (κ l)]
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ) (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (u : U) (j : J) :
    composeBlockMaps R P u j = ∑ l, R u l * P l j := by rfl

/-- If `P` and `R` intertwine the block monodromies, then so does `composeBlockMaps R P`. -/
theorem BlockMonodromyIntertwines.comp {J L U : Type*} [Fintype L]
    {ι : J → Type*} {κ : L → Type*} {μ : U → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
    (source : NilpotentBlockDecomposition J ι) (middle : NilpotentBlockDecomposition L κ)
    (target : NilpotentBlockDecomposition U μ) (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ)
    (hP : BlockMonodromyIntertwines source middle P)
    (hR : BlockMonodromyIntertwines middle target R) :
    BlockMonodromyIntertwines source target (composeBlockMaps R P) := by
  rw [blockMonodromyIntertwines_iff] at hP hR ⊢
  intro u j
  rw [composeBlockMaps_apply]
  apply (Matrix.rectIntertwines_iff _ _ _).mp
  apply RectIntertwines.finsetSum Finset.univ
  intro l _
  exact ((Matrix.rectIntertwines_iff _ _ _).mpr (hP l j)).mul
    ((Matrix.rectIntertwines_iff _ _ _).mpr (hR u l))

/-- If each block `P l j` is zero, or has matching scalar monodromies and intertwines the
nilpotent parts, then `P` intertwines the block monodromies. -/
theorem BlockMonodromyIntertwines.of_nilpotent {J L : Type*}
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι) (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : ∀ l j, P l j = 0 ∨ (Complex.exp ((2 * Real.pi * Complex.I) * source.exponent j) =
      Complex.exp ((2 * Real.pi * Complex.I) * target.exponent l) ∧
      RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l))) :
    BlockMonodromyIntertwines source target P := by
  rw [blockMonodromyIntertwines_iff]
  intro l j
  rcases hP l j with hz | ⟨hs, hn⟩
  · simp [hz]
  · rw [Matrix.exp_smul_smul_one_add, Matrix.exp_smul_smul_one_add, ← Complex.exp_eq_exp_ℂ,
      Matrix.mul_smul, Matrix.smul_mul, hs, (Matrix.exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul
        ((Matrix.rectIntertwines_iff _ _ _).mp hn).symm _).symm]

/-! ### Finite block transport -/

/-- The contribution of one rectangular block to a transported Laurent coefficient. -/
def blockCoefficientContribution [Fintype ι]
    (P : Matrix κ ι ℂ) (a : LaurentSeries (ι → ℂ)) (m n : ℤ) : κ → ℂ :=
  P *ᵥ a.coeff (n - m)

/-- Characterize a transported coefficient by the rectangular matrix action. -/
@[simp] theorem blockCoefficientContribution_def [Fintype ι]
    (P : Matrix κ ι ℂ) (a : LaurentSeries (ι → ℂ)) (m n : ℤ) :
    blockCoefficientContribution P a m n = P *ᵥ a.coeff (n - m) := by rfl

/-- Transport by `P` with shift `m`, then by `R` with shift `k`, is transport by `R * P` with
shift `m + k`. -/
theorem blockCoefficientContribution_mul [Fintype ι]
    [Fintype κ]
    (R : Matrix μ κ ℂ) (P : Matrix κ ι ℂ) (a : LaurentSeries (ι → ℂ))
    (m k n : ℤ) :
    blockCoefficientContribution (R * P) a (m + k) n =
      R *ᵥ blockCoefficientContribution P a m (n - k) := by
  rw [blockCoefficientContribution_def, blockCoefficientContribution_def]
  rw [show n - (m + k) = n - k - m by omega, Matrix.mulVec_mulVec]

/-- A rectangular block preserves coordinatewise convergence of shifted Laurent series. -/
theorem hasSum_blockCoefficientContribution [Fintype ι]
    (P : Matrix κ ι ℂ) (a : LaurentSeries (ι → ℂ)) (m : ℤ)
    (qpow : ℤ → ℂ) (f : ι → ℂ)
    (hsum : ∀ y, HasSum (fun n : ℤ ↦ a.coeff (n - m) y * qpow n) (f y)) (x : κ) :
    HasSum (fun n : ℤ ↦ blockCoefficientContribution P a m n x * qpow n)
      (∑ y, P x y * f y) := by
  simpa [blockCoefficientContribution_def, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    using
    hasSum_sum (s := Finset.univ) fun y _ ↦ (hsum y).mul_left (P x y)
/-- Shift each mapped Laurent series and sum the source-block contributions. -/
noncomputable def transportBlockCoefficients {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (l : L) : LaurentSeries (κ l → ℂ) :=
  ∑ j, HahnSeries.single (m l j) 1 * (a j).map (P l j).mulVecLin

/-- The defining finite Hahn-series sum for block transport. -/
theorem transportBlockCoefficients_def {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (l : L) :
    transportBlockCoefficients P m a l =
      ∑ j, HahnSeries.single (m l j) 1 * (a j).map (P l j).mulVecLin := by rfl

/-- Each coefficient of the block transport is the sum of the shifted block contributions. -/
@[simp]
theorem transportBlockCoefficients_coeff {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (l : L) (n : ℤ) :
    (transportBlockCoefficients P m a l).coeff n =
      ∑ j, blockCoefficientContribution (P l j) (a j) (m l j) n := by
  simp [transportBlockCoefficients, blockCoefficientContribution,
    HahnSeries.coeff_single_mul, HahnSeries.map_coeff]

/-- Block transport `transportBlockCoefficients` with the shift of each block `P l j` given by
the integer lift `exponentLift (source.exponent j) (target.exponent l)`. Under
`BlockMonodromyIntertwines`, the target-gauged sum of this series is the block action on the
source-gauged sums (`hasSum_blockGauge_mulVec_exponentLiftTransportBlockCoefficients` in
`NilpotentIntertwinerTransport.Gauged`); incompatible scalar blocks are zero there. -/
noncomputable def exponentLiftTransportBlockCoefficients {J L : Type*}
    [Fintype J] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (l : L) :
    LaurentSeries (κ l → ℂ) :=
  transportBlockCoefficients P
    (fun l j ↦ exponentLift (source.exponent j) (target.exponent l)) a l

/-- Each coefficient of the exponent-lift transport is the sum of the block contributions shifted
by the integer lifts. -/
@[simp]
theorem exponentLiftTransportBlockCoefficients_coeff {J L : Type*}
    [Fintype J] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (l : L) (n : ℤ) :
    (exponentLiftTransportBlockCoefficients source target P a l).coeff n =
      ∑ j, blockCoefficientContribution (P l j) (a j)
        (exponentLift (source.exponent j) (target.exponent l)) n := by
  rw [exponentLiftTransportBlockCoefficients, transportBlockCoefficients_coeff]
/-- Characterize the exponent-lift transport by the native Laurent transport. -/
theorem exponentLiftTransportBlockCoefficients_def {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι) (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (a : ∀ j, LaurentSeries (ι j → ℂ)) (l : L) :
    exponentLiftTransportBlockCoefficients source target P a l =
      transportBlockCoefficients P (fun l j ↦ exponentLift (source.exponent j)
        (target.exponent l)) a l := by rfl

/-- Acting by `R` with shift `k` on a transport composes the rectangular matrices and adds the
shifts. -/
theorem blockCoefficientContribution_transportBlockCoefficients
    {J L μ : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)] [∀ l, Fintype (κ l)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (l : L)
    (R : Matrix μ (κ l) ℂ) (k n : ℤ) :
    blockCoefficientContribution R (transportBlockCoefficients P m a l) k n =
      fun x ↦ ∑ j, blockCoefficientContribution (R * P l j) (a j) (m l j + k) n x := by
  classical
  funext x
  calc
    blockCoefficientContribution R (transportBlockCoefficients P m a l) k n x =
        ∑ y, ∑ j, R x y *
          blockCoefficientContribution (P l j) (a j) (m l j) (n - k) y := by
      simp only [blockCoefficientContribution_def, Matrix.mulVec, dotProduct,
        transportBlockCoefficients_coeff,
        Finset.sum_apply, Finset.mul_sum]
    _ = ∑ j, ∑ y, R x y *
        blockCoefficientContribution (P l j) (a j) (m l j) (n - k) y :=
      by rw [Finset.sum_comm]
    _ = ∑ j, blockCoefficientContribution (R * P l j) (a j) (m l j + k) n x := by
      apply Finset.sum_congr rfl
      intro j _hj
      simpa only [Matrix.mulVec, dotProduct] using
        (congrFun (blockCoefficientContribution_mul R (P l j) (a j) (m l j) k n) x).symm
/-- Two transports give the double sum over the composed blocks, with the shifts added along
each path. -/
theorem transportBlockCoefficients_comp_coeff {J L U : Type*}
    [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*} {μ : U → Type*}
    [∀ j, Fintype (ι j)] [∀ l, Fintype (κ l)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ) (k : U → L → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (u : U) (n : ℤ) :
    (transportBlockCoefficients R k (fun l ↦ transportBlockCoefficients P m a l) u).coeff n =
      fun x ↦ ∑ l, ∑ j,
        blockCoefficientContribution (R u l * P l j) (a j) (m l j + k u l) n x := by
  classical
  funext x
  simp only [transportBlockCoefficients_coeff, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _hl
  exact congrFun
    (blockCoefficientContribution_transportBlockCoefficients P m a l (R u l) (k u l) n) x

/-- Transport with shifts `m`, then with shifts `k`, is the sum over paths of the composed blocks
with shifts `m l j + k u l`, as an equality of Laurent series. -/
theorem transportBlockCoefficients_comp {J L U : Type*} [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*} {μ : U → Type*}
    [∀ j, Fintype (ι j)] [∀ l, Fintype (κ l)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ) (k : U → L → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (u : U) :
    transportBlockCoefficients R k (fun l ↦ transportBlockCoefficients P m a l) u =
      ∑ l, ∑ j, HahnSeries.single (m l j + k u l) 1 *
        (a j).map (R u l * P l j).mulVecLin := by
  apply HahnSeries.ext
  funext n
  funext x
  simpa [HahnSeries.coeff_single_mul, HahnSeries.map_coeff, blockCoefficientContribution_def,
    Finset.sum_apply] using congrFun (transportBlockCoefficients_comp_coeff P m R k a u n) x

/-- An empty source produces the zero Laurent series. -/
@[simp] theorem transportBlockCoefficients_isEmpty {J L : Type*} [Fintype J] [IsEmpty J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (l : L) : transportBlockCoefficients P m a l = 0 := by
  classical
  simp [transportBlockCoefficients]

/-- If `P` and `R` intertwine the block monodromies, then exponent-lift transport along `P`
followed by `R` equals exponent-lift transport along `composeBlockMaps R P`. -/
theorem exponentLiftTransportBlockCoefficients_comp {J L U : Type*} [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*} {μ : U → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
    (source : NilpotentBlockDecomposition J ι) (middle : NilpotentBlockDecomposition L κ)
    (target : NilpotentBlockDecomposition U μ) (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ)
    (hP : BlockMonodromyIntertwines source middle P)
    (hR : BlockMonodromyIntertwines middle target R)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (u : U) :
    exponentLiftTransportBlockCoefficients middle target R
      (fun l ↦ exponentLiftTransportBlockCoefficients source middle P a l) u =
      exponentLiftTransportBlockCoefficients source target (composeBlockMaps R P) a u := by
  apply HahnSeries.ext
  funext n
  rw [exponentLiftTransportBlockCoefficients_def]
  simp_rw [exponentLiftTransportBlockCoefficients_def]
  rw [transportBlockCoefficients_comp_coeff, transportBlockCoefficients_coeff]
  funext x
  simp only [Finset.sum_apply, blockCoefficientContribution_def, composeBlockMaps_apply,
    Matrix.sum_mulVec, Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hs : Complex.exp ((2 * Real.pi * Complex.I) * source.exponent j) =
      Complex.exp ((2 * Real.pi * Complex.I) * middle.exponent l)
  · by_cases hs' : Complex.exp ((2 * Real.pi * Complex.I) * middle.exponent l) =
        Complex.exp ((2 * Real.pi * Complex.I) * target.exponent u)
    · rw [exponentLift_add hs hs']
    · rw [hR.block_eq_zero_of_scalar_ne middle target R (l := u) (j := l) hs']
      simp
  · rw [hP.block_eq_zero_of_scalar_ne source middle P (l := l) (j := j) hs]
    simp

/-- If the source series shifted by `m l j` sum to `f j y` against the weights `qpow`, then
coordinate `x` of the transported series sums to `∑ j, ∑ y, P l j x y * f j y`. -/
theorem hasSum_transportBlockCoefficients {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) (qpow : ℤ → ℂ)
    (f : ∀ j, ι j → ℂ) (l : L)
    (hsum : ∀ j y, HasSum (fun n : ℤ ↦ (a j).coeff (n - m l j) y * qpow n) (f j y))
    (x : κ l) :
    HasSum (fun n : ℤ ↦ (transportBlockCoefficients P m a l).coeff n x * qpow n)
      (∑ j, ∑ y, P l j x y * f j y) := by
  classical
  have hblock (j : J) :
      HasSum (fun n : ℤ ↦ blockCoefficientContribution (P l j) (a j) (m l j) n x * qpow n)
        (∑ y, P l j x y * f j y) :=
    hasSum_blockCoefficientContribution (P l j) (a j) (m l j) qpow (f j) (hsum j) x
  simpa only [transportBlockCoefficients_coeff, Finset.sum_mul, Finset.sum_apply] using
    hasSum_sum (s := Finset.univ) fun j _ ↦ hblock j
/-- For `q ≠ 0` and arbitrary integer shifts `m l j`, if the source series sum to `f j y`,
the transported series sums to `∑ j, ∑ y, P l j x y * (q ^ m l j * f j y)`. -/
theorem hasSum_transportBlockCoefficients_zpow {J L : Type*}
    [Fintype J] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LaurentSeries (ι j → ℂ)) {q : ℂ} (hq : q ≠ 0)
    (f : ∀ j, ι j → ℂ) (l : L)
    (hsum : ∀ j y, HasSum (fun n : ℤ ↦ (a j).coeff n y * q ^ n) (f j y))
    (x : κ l) :
    HasSum (fun n : ℤ ↦ (transportBlockCoefficients P m a l).coeff n x * q ^ n)
      (∑ j, ∑ y, P l j x y * (q ^ (m l j) * f j y)) := by
  apply hasSum_transportBlockCoefficients P m a (fun n ↦ q ^ n)
    (fun j y ↦ q ^ (m l j) * f j y) l
  intro j y
  exact hasSum_laurent_shift (f := fun n ↦ (a j).coeff n y) hq (m l j) (hsum j y)

end TauCeti.NilpotentIntertwinerTransport
