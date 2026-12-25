/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.PositiveWeightPolynomialContinuation.Matrix
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
public import TauCeti.NumberTheory.ModularForms.QExpansion.PartialSum
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Algebra.Polynomial.Binomial
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.Analysis.Calculus.IteratedDeriv.Polynomial
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Polynomial continuation of positive-weight modular forms

Let `h` be a modular form of weight `k > 0` for a finite-index subgroup `Γ` of `SL(2, ℤ)`. The
functions `τ ↦ τ ^ i h(τ)`, `0 ≤ i ≤ k`, span the space of weight-zero automorphy translates
`h ∣[0] γ`, `γ ∈ Γ`, and transform under `γ` by the matrix of `Symᵏ γ`. This file develops the
monodromy, the q-expansion, the differential equation and the Wronskian of this family:

* Monodromy. The continuation of `-1` is the central sign `(-1) ^ k`, the translation `Tʷ` is
  unipotent with nilpotent part of exact index `k + 1` when `w ≠ 0`, and so is every cusp
  conjugate `g Tʷ g⁻¹`. The signed cusp monodromy `-g Tʷ g⁻¹` is unipotent iff `(-1) ^ k = 1`,
  and its square always is.
* Continuation space. For nonzero continuous `h`, the functions `τ ^ i h` are linearly
  independent, so their span has dimension `k + 1`; for a modular form of weight `k` on a
  finite-index `Γ` it equals the span of the automorphy translates.
* Differential equation. Read in the complex coordinate through Mathlib's extension
  `↑ₕf = f ∘ ofComplex`, the components are annihilated by the operator
  `y ↦ h · D^(k+1)(y / h)`, which is monic where `h` does not vanish. Its coefficients are
  meromorphic on the upper half-plane and holomorphic away from the zeros of `h`. Their
  Wronskian is `(∏ i!) h ^ (k + 1)`, so no
  differential expression of order at most `k` annihilates them all at a point where `h ≠ 0`,
  and on every connected open set avoiding the zeros of `h` they form a basis of solutions.
* Q-expansion. For a modular form with a positive strict period, multiply
  `ModularForm.hasSum_qExpansion` by the component factor to obtain its convergent series.
  Multiply `ModularForm.tendstoLocallyUniformly_qExpansionPartialSum` by that factor to obtain
  locally uniform partial sums. The component terms converge normally on compact subsets.
* Zeros of `h`. For nonzero holomorphic `h`, at a zero of `h` the Wronskian vanishes
  (`derivWronskian_continuationFunction_eq_zero_iff`) while every component stays holomorphic
  (`mdifferentiable_continuationFunction`); a punctured ball around the zero avoids the other
  zeros (apply `TauCeti.UpperHalfPlane.exists_isOpen_zeros_inter` to the singleton
  and use `Metric.isOpen_iff`), and on its connected open
  subsets the components are a basis of solutions. This file does not show that the operator
  coefficients actually have a pole at the zero.

The Wronskian and minimality results need only finite-order regularity at the evaluation point;
for `k = 0` they need no regularity. Component annihilation needs only continuity at that point,
and includes the zeros of `h`. The coefficient regularity results assume meromorphy on the upper
half-plane or analyticity only on the nonzero domain, respectively. Linear
independence and the dimension formula require only continuity and `h ≠ 0`; the local basis assumes
nonvanishing on its connected open domain. The transformation law and translate-span inclusion
use `SlashInvariantFormClass`; the span equality uses `ModularFormClass` and `[Γ.FiniteIndex]`.
The q-expansion terms need only `FunLike`; convergence uses `ModularFormClass` at the GL subgroup
and a positive width in `Γ.strictPeriods`, for any integer weight.

## Main results

* `continuationMatrix_T_zpow_sub_one_pow_eq_zero`, `continuationMatrix_T_zpow_sub_one_pow_ne_zero`:
  the nilpotent part of translation monodromy has exact index `k + 1`.
* `continuationMatrix_neg_one_mul_conj_T_zpow_sub_one_pow_eq_zero_iff`: signed cusp monodromy is
  unipotent iff `(-1) ^ k = 1`.
* `linearIndependent_continuationFunction`, `finrank_continuationSpace`.
* `automorphyTranslateSpace_eq_continuationSpace`.
* `continuationQExpansionTerm`, `summable_norm_continuationQExpansionTerm`: the component terms
  and their normal convergence on compact subsets.
* `positiveWeightOperator_continuationFunction`, `derivWronskian_continuationFunction`,
  `eq_zero_of_sum_mul_iteratedDeriv_continuationFunction_eq_zero`.
* `existsUnique_eqOn_sum_mul_continuationFunction_of_positiveWeightOperator_eq_zero`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  **38** (2025), 627–702, doi:10.1090/jams/1053, arXiv:2109.09040, Remark 7.2.3: a modular form of
  weight `k > 0`, written in a Hauptmodul, satisfies a linear differential equation of order
  `k + 1` whose monodromy is commensurable with `Symᵏ SL(2, ℤ)`.
* P. Stiller, *Special values of Dirichlet series, monodromy, and the periods of automorphic
  forms*, Mem. Amer. Math. Soc. **49** (1984), no. 299.
* D. Zagier, *Elliptic modular forms and their applications*, in *The 1-2-3 of modular forms*,
  Universitext, Springer, 2008, §5.4.
-/

open scoped Manifold Matrix MatrixGroups ModularForm Topology

noncomputable section

public section

open Complex Polynomial UpperHalfPlane
open _root_.ModularForm

namespace TauCeti.ModularForm.PositiveWeightPolynomialContinuation

/-! ### Monodromy -/

/-- The continuation of `-1` is the central sign `(-1) ^ k`. -/
theorem continuationMatrix_neg_one (k : ℕ) :
    continuationMatrix k (-1) = ((-1 : ℂ) ^ k) • 1 := by
  ext i j
  have hM : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (-1 : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.scalar (Fin 2) (-1) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [continuationMatrix_def, Matrix.of_apply, hM,
    homogSubst_scalar _ ((natDegree_X_pow_le _).trans (Fin.is_le i)), coeff_C_mul_X_pow,
    Matrix.smul_apply, Matrix.one_apply]
  simp [Fin.ext_iff, eq_comm]

/-- The continuation matrix of `Tʷ` is the coefficient matrix of the shifted monomials
`(X + w) ^ i`. -/
theorem continuationMatrix_T_zpow_apply (k : ℕ) (w : ℤ) (i j : Fin (k + 1)) :
    continuationMatrix k (ModularGroup.T ^ w) i j =
      ((X + C (w : ℂ)) ^ (i : ℕ)).coeff (j : ℕ) := by
  have hM : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (ModularGroup.T ^ w) :
      Matrix (Fin 2) (Fin 2) ℂ) = !![1, (w : ℂ); 0, 1] := by
    ext a b
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, ModularGroup.coe_T_zpow]
    fin_cases a <;> fin_cases b <;> simp
  rw [continuationMatrix_def, Matrix.of_apply, hM,
    homogSubst_eq_comp _ ((natDegree_X_pow_le _).trans (Fin.is_le i))]
  simp

/-- The nilpotent part of translation monodromy is strictly lower triangular. -/
theorem isStrictlyLowerTriangular_continuationMatrix_T_zpow_sub_one (k : ℕ) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1).IsStrictlyLowerTriangular := by
  intro i j hij
  have hijNat : (i : ℕ) ≤ (j : ℕ) := by exact_mod_cast hij
  rw [Matrix.sub_apply, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
  by_cases hEq : i = j
  · subst j
    simp
  · have hlt : (i : ℕ) < (j : ℕ) :=
      lt_of_le_of_ne hijNat (fun h ↦ hEq (Fin.ext h))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp [hEq]

/-- The nilpotent part of degree-`k` translation monodromy vanishes in power `k + 1`. -/
theorem continuationMatrix_T_zpow_sub_one_pow_eq_zero (k : ℕ) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ (k + 1) = 0 := by
  have hpow := Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le
    (M := continuationMatrix k (ModularGroup.T ^ w) - 1) (b := OrderDual.toDual)
    fun i j h ↦ isStrictlyLowerTriangular_continuationMatrix_T_zpow_sub_one k w h
  rwa [Fintype.card_fin] at hpow

/-- In positive degree, the `(1, 0)` entry of the nilpotent part of `Tʷ` is the width `w`. -/
theorem continuationMatrix_T_zpow_sub_one_apply_one_zero (k : ℕ) (hk : 0 < k) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1)
      ⟨1, Nat.succ_lt_succ hk⟩ 0 = (w : ℂ) := by
  rw [Matrix.sub_apply, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
  simp

/-- The `n`-th power of the continuation of `Tʷ` is the continuation of `T ^ (w n)`. -/
theorem continuationMatrix_T_zpow_pow (k n : ℕ) (w : ℤ) :
    continuationMatrix k (ModularGroup.T ^ w) ^ n =
      continuationMatrix k (ModularGroup.T ^ (w * (n : ℤ))) := by
  rw [zpow_mul, zpow_natCast, ← continuationMonoidHom_apply k ((ModularGroup.T ^ w) ^ n), map_pow,
    continuationMonoidHom_apply]

private theorem translation_binomial_term_apply_last_zero (k c : ℕ) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) ^ c * (-1) ^ (k - c) * (k.choose c))
        ⟨k, Nat.lt_succ_self k⟩ 0 =
      ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (((c : ℂ) * (w : ℂ)) ^ k) := by
  set M := continuationMatrix k (ModularGroup.T ^ w) with hM
  have hMc : M ^ c = continuationMatrix k (ModularGroup.T ^ (w * (c : ℤ))) := by
    rw [hM, continuationMatrix_T_zpow_pow]
  have hneg : (-1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) ^ (k - c) =
      ((-1 : ℂ) ^ (k - c)) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one]
  have hnat : (k.choose c : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      (k.choose c : ℂ) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
  have hscalar : M ^ c * (-1) ^ (k - c) * (k.choose c) =
      (((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) • M ^ c) := by
    rw [hneg, hnat, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_comm]
  rw [hscalar, Matrix.smul_apply, hMc, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Int.cast_mul, Int.cast_natCast, smul_eq_mul]
  ring

/-- The bottom-left entry of the `k`-th power of the nilpotent part of `Tʷ` is `k! w ^ k`. -/
theorem continuationMatrix_T_zpow_sub_one_pow_apply_last_zero (k : ℕ) (w : ℤ) :
    ((continuationMatrix k (ModularGroup.T ^ w) - 1) ^ k)
      ⟨k, Nat.lt_succ_self k⟩ 0 = (k.factorial : ℂ) * (w : ℂ) ^ k := by
  set M := continuationMatrix k (ModularGroup.T ^ w)
  have hcomm : Commute M (-1) := (Commute.one_right M).neg_right
  rw [sub_eq_add_neg, hcomm.add_pow]
  simp only [Matrix.sum_apply]
  calc
    _ = ∑ c ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (((c : ℂ) * (w : ℂ)) ^ k) :=
      Finset.sum_congr rfl fun c _ ↦ translation_binomial_term_apply_last_zero k c w
    _ = (k.factorial : ℂ) * (w : ℂ) ^ k := by
      have hfd := congrFun (fwdDiff_iter_eq_factorial (R := ℂ) (n := k)) 0
      rw [fwdDiff_iter_eq_sum_shift] at hfd
      have hfd' : ∑ c ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (c : ℂ) ^ k =
            (k.factorial : ℂ) := by
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hfd
      simp_rw [mul_pow]
      rw [← hfd', Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- For nonzero width, the nilpotent part of `Tʷ` does not vanish in power `k`. -/
theorem continuationMatrix_T_zpow_sub_one_pow_ne_zero (k : ℕ) (w : ℤ) (hw : w ≠ 0) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ k ≠ 0 := by
  intro hzero
  have hentry := congrArg
    (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦
      M ⟨k, Nat.lt_succ_self k⟩ 0) hzero
  rw [continuationMatrix_T_zpow_sub_one_pow_apply_last_zero] at hentry
  have hfactorial : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hwComplex : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  exact (mul_ne_zero hfactorial (pow_ne_zero k hwComplex)) (by simpa using hentry)

/-- In positive degree, every positive power of the continuation of `Tʷ`, `w ≠ 0`, is not the
identity. -/
theorem continuationMatrix_T_zpow_pow_ne_one (k : ℕ) (hk : 0 < k) (w : ℤ)
    (hw : w ≠ 0) (n : ℕ) (hn : 0 < n) :
    continuationMatrix k (ModularGroup.T ^ w) ^ n ≠ 1 := by
  rw [continuationMatrix_T_zpow_pow]
  intro hOne
  have hEntry := congrArg
    (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ M ⟨1, Nat.succ_lt_succ hk⟩ 0) hOne
  rw [continuationMatrix_T_zpow_apply, coeff_X_add_C_pow] at hEntry
  have hwn : w * (n : ℤ) ≠ 0 := mul_ne_zero hw (Int.ofNat_ne_zero.mpr hn.ne')
  apply hwn
  exact_mod_cast (by simpa using hEntry)

/-- Conjugation by a continuation matrix commutes with powers. -/
private theorem continuationMatrix_conj_pow (k : ℕ) (g : SL(2, ℤ))
    (N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (n : ℕ) :
    (continuationMatrix k g * N * continuationMatrix k g⁻¹) ^ n =
      continuationMatrix k g * N ^ n * continuationMatrix k g⁻¹ := by
  rw [← continuationRepresentation_apply k g, ← continuationRepresentation_inv_apply,
    Units.conj_pow]

/-- A conjugate by a continuation matrix vanishes iff the matrix does. -/
private theorem continuationMatrix_conj_eq_zero_iff (k : ℕ) (g : SL(2, ℤ))
    (N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    continuationMatrix k g * N * continuationMatrix k g⁻¹ = 0 ↔ N = 0 := by
  rw [← continuationRepresentation_apply k g, ← continuationRepresentation_inv_apply]
  refine ⟨fun h ↦ (Units.mul_right_eq_zero _).mp ((Units.mul_left_eq_zero _).mp h), fun h ↦ ?_⟩
  rw [h, mul_zero, zero_mul]

/-- Subtracting the identity commutes with conjugation by a continuation matrix. -/
private theorem continuationMatrix_conj_sub_one (k : ℕ) (g : SL(2, ℤ))
    (N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    continuationMatrix k g * N * continuationMatrix k g⁻¹ - 1 =
      continuationMatrix k g * (N - 1) * continuationMatrix k g⁻¹ := by
  rw [mul_sub, sub_mul, mul_one, ← continuationRepresentation_apply k g,
    ← continuationRepresentation_inv_apply, Units.mul_inv]

/-- The continuation of a cusp conjugate `g Tʷ g⁻¹` is the conjugate of the continuation of
`Tʷ`. -/
theorem continuationMatrix_conj_T_zpow (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) =
      continuationMatrix k g * continuationMatrix k (ModularGroup.T ^ w) *
        continuationMatrix k g⁻¹ := by
  rw [continuationMatrix_mul, continuationMatrix_mul]

/-- The nilpotent part of the continuation of `g Tʷ g⁻¹` is the conjugate of that of `Tʷ`. -/
theorem continuationMatrix_conj_T_zpow_sub_one (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1 = continuationMatrix k g *
        (continuationMatrix k (ModularGroup.T ^ w) - 1) * continuationMatrix k g⁻¹ := by
  rw [continuationMatrix_conj_T_zpow, continuationMatrix_conj_sub_one]

/-- The nilpotent part of the continuation of `g Tʷ g⁻¹` vanishes in power `k + 1`. -/
theorem continuationMatrix_conj_T_zpow_sub_one_pow_eq_zero
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ (k + 1) = 0 := by
  rw [continuationMatrix_conj_T_zpow_sub_one, continuationMatrix_conj_pow,
    continuationMatrix_T_zpow_sub_one_pow_eq_zero, mul_zero, zero_mul]

/-- For nonzero width, the nilpotent part of the continuation of `g Tʷ g⁻¹` does not vanish in
power `k`. -/
theorem continuationMatrix_conj_T_zpow_sub_one_pow_ne_zero
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) (hw : w ≠ 0) :
    (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ k ≠ 0 := by
  rw [continuationMatrix_conj_T_zpow_sub_one, continuationMatrix_conj_pow, Ne,
    continuationMatrix_conj_eq_zero_iff]
  exact continuationMatrix_T_zpow_sub_one_pow_ne_zero k w hw

/-- The continuation of the signed cusp element `-g Tʷ g⁻¹` is `(-1) ^ k` times the conjugate of
the continuation of `Tʷ`. -/
theorem continuationMatrix_neg_one_mul_conj_T_zpow (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) = ((-1 : ℂ) ^ k) •
        (continuationMatrix k g * continuationMatrix k (ModularGroup.T ^ w) *
          continuationMatrix k g⁻¹) := by
  rw [continuationMatrix_mul, continuationMatrix_neg_one, continuationMatrix_conj_T_zpow,
    Matrix.smul_mul, Matrix.one_mul]

/-- The square of the continuation of `-g Tʷ g⁻¹` is the continuation of `g T^(2w) g⁻¹`. -/
theorem continuationMatrix_neg_one_mul_conj_T_zpow_sq (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) ^ 2 =
      continuationMatrix k (g * ModularGroup.T ^ (2 * w) * g⁻¹) := by
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [continuationMatrix_neg_one_mul_conj_T_zpow, smul_pow, hsign, one_smul,
    continuationMatrix_conj_pow, continuationMatrix_T_zpow_pow, continuationMatrix_conj_T_zpow,
    Nat.cast_ofNat, mul_comm w]

/-- The square of every signed cusp monodromy is unipotent. -/
theorem continuationMatrix_neg_one_mul_conj_T_zpow_sq_sub_one_pow_eq_zero
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) ^ 2 - 1) ^
      (k + 1) = 0 := by
  rw [continuationMatrix_neg_one_mul_conj_T_zpow_sq]
  exact continuationMatrix_conj_T_zpow_sub_one_pow_eq_zero k g (2 * w)

private theorem scalar_translation_eq_one_of_pow_sub_one_eq_zero
    (k : ℕ) (w : ℤ) (s : ℂ)
    (hzero : (s • continuationMatrix k (ModularGroup.T ^ w) - 1) ^ (k + 1) = 0) :
    s = 1 := by
  have htri : (s • continuationMatrix k (ModularGroup.T ^ w) - 1)ᵀ.IsUpperTriangular := by
    intro i j hij
    have h0 := isStrictlyLowerTriangular_continuationMatrix_T_zpow_sub_one k w
      (OrderDual.toDual_le_toDual.mpr hij.le)
    have hne : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) j i = 0 := Matrix.one_apply_ne hij.ne
    simp only [id_eq, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      hne, sub_zero] at h0 ⊢
    rw [h0, mul_zero]
  have hentry := congrArg (fun N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ Nᵀ 0 0) hzero
  simp only [Matrix.transpose_pow, Matrix.pow_apply_diag_of_isUpperTriangular htri] at hentry
  simpa [continuationMatrix_T_zpow_apply, sub_eq_zero] using hentry

private theorem signedCuspMatrix_sub_one_eq_conj (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1 = continuationMatrix k g *
        (((-1 : ℂ) ^ k) • continuationMatrix k (ModularGroup.T ^ w) - 1) *
          continuationMatrix k g⁻¹ := by
  rw [continuationMatrix_neg_one_mul_conj_T_zpow, ← Matrix.smul_mul, ← Matrix.mul_smul,
    continuationMatrix_conj_sub_one]

/-- The signed cusp monodromy `-g Tʷ g⁻¹` is unipotent iff its central sign `(-1) ^ k` is
trivial. -/
theorem continuationMatrix_neg_one_mul_conj_T_zpow_sub_one_pow_eq_zero_iff
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^
        (k + 1) = 0 ↔
      (-1 : ℂ) ^ k = 1 := by
  rw [signedCuspMatrix_sub_one_eq_conj, continuationMatrix_conj_pow,
    continuationMatrix_conj_eq_zero_iff]
  refine ⟨scalar_translation_eq_one_of_pow_sub_one_eq_zero k w _, fun hs ↦ ?_⟩
  rw [hs, one_smul, continuationMatrix_T_zpow_sub_one_pow_eq_zero]

/-- At odd `k`, the signed cusp monodromy `-g Tʷ g⁻¹` is not unipotent. -/
theorem continuationMatrix_neg_one_mul_conj_T_zpow_sub_one_pow_ne_zero_of_odd
    (k : ℕ) (hk : Odd k) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^
        (k + 1) ≠ 0 := by
  rw [Ne, continuationMatrix_neg_one_mul_conj_T_zpow_sub_one_pow_eq_zero_iff, hk.neg_one_pow]
  norm_num

/-! ### The continuation space -/

/-- For the zero function every continuation component vanishes; this is why
`linearIndependent_continuationFunction` and `finrank_continuationSpace` assume `h ≠ 0`. -/
@[simp]
theorem continuationFunction_zero (i : ℕ) :
    continuationFunction (0 : ℍ → ℂ) i = 0 := by
  funext τ
  simp

/-- The components `τ ↦ τ ^ i h(τ)` of a holomorphic function are holomorphic. -/
theorem mdifferentiable_continuationFunction {h : ℍ → ℂ} (hh : MDiff h) (i : ℕ) :
    MDiff (continuationFunction h i) := by
  have hfun : continuationFunction h i = fun τ : ℍ ↦ (τ : ℂ) ^ i * h τ :=
    funext (continuationFunction_apply h i)
  rw [hfun]
  exact (UpperHalfPlane.mdifferentiable_coe.pow i).mul hh

end TauCeti.ModularForm.PositiveWeightPolynomialContinuation

namespace ModularForm

/-- One term `τ ^ i aₙ q(τ) ^ n` of the `q`-expansion of the component `τ ^ i h(τ)`, restricted
to a set `K` of the upper half-plane. -/
def continuationQExpansionTerm {F : Type*} [FunLike F ℍ ℂ] (width : ℝ)
    (h : F) (i : ℕ) (K : Set ℍ) (n : ℕ) : C(K, ℂ) :=
  ⟨fun τ ↦ (τ.val : ℂ) ^ i * ((qExpansion width h).coeff n *
    Function.Periodic.qParam width τ.val ^ n), by fun_prop⟩

/-- The defining formula of `continuationQExpansionTerm`. -/
theorem continuationQExpansionTerm_apply {F : Type*} [FunLike F ℍ ℂ] (width : ℝ)
    (h : F) (i : ℕ) (K : Set ℍ) (n : ℕ) (τ : K) :
    continuationQExpansionTerm width h i K n τ =
      (τ.val : ℂ) ^ i * ((qExpansion width h).coeff n * Function.Periodic.qParam width τ.val ^ n) :=
  (rfl)

/-- The `q`-expansion of the component `τ ^ i h(τ)` converges normally on every compact subset
`K` of the upper half-plane: the supremum norms of its terms on `K` are summable. -/
theorem summable_norm_continuationQExpansionTerm {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [ModularFormClass F Γ k]
    (h : F) (width : ℝ) (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) (i : ℕ) (K : Set ℍ) [CompactSpace K] :
    Summable (fun n ↦ ‖continuationQExpansionTerm width h i K n‖) := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hwidth hΓ⟩
  let q : C(K, ℂ) := ⟨fun τ ↦ Function.Periodic.qParam width τ.val, by fun_prop⟩
  let poly : C(K, ℂ) := ⟨fun τ ↦ (τ.val : ℂ) ^ i, by fun_prop⟩
  have hq : ‖q‖ < 1 := (q.norm_lt_iff zero_lt_one).mpr fun τ ↦
    Function.Periodic.norm_qParam_lt_one hwidth τ.val.im_pos
  have hr : (‖q‖₊ : ENNReal) < 1 := by exact_mod_cast hq
  have hp : 1 ≤ (qExpansionFormalMultilinearSeries width h).radius :=
    UpperHalfPlane.qExpansionFormalMultilinearSeries_radius h hwidth
      (SlashInvariantFormClass.periodic_comp_ofComplex h hΓ)
      (ModularFormClass.holo h) (ModularFormClass.bdd_at_infty h)
  have hs : Summable (fun n ↦ ‖(qExpansion width h).coeff n‖ * ‖q‖ ^ n) := by
    simpa only [UpperHalfPlane.qExpansionFormalMultilinearSeries_apply_norm, coe_nnNorm] using
      (qExpansionFormalMultilinearSeries width h).summable_norm_mul_pow (hr.trans_le hp)
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (hs.mul_left ‖poly‖)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun τ ↦ ?_
  rw [continuationQExpansionTerm_apply, norm_mul, norm_mul, norm_pow, norm_pow]
  gcongr
  · simpa only [poly, ContinuousMap.coe_mk, norm_pow] using poly.norm_coe_le_norm τ
  · simpa only [q, ContinuousMap.coe_mk] using q.norm_coe_le_norm τ

end ModularForm

namespace TauCeti.ModularForm.PositiveWeightPolynomialContinuation

open _root_.ModularForm

/-- For a nonzero continuous function `h` on the upper half-plane, the functions `τ ^ i h(τ)`,
`i ∈ ℕ`, are linearly independent over `ℂ`. -/
theorem linearIndependent_continuationFunction {h : ℍ → ℂ} (hh : Continuous h) (h0 : h ≠ 0) :
    LinearIndependent ℂ (continuationFunction h) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  let p : Polynomial ℂ := ∑ j ∈ s, C (c j) * X ^ j
  have hprod : (fun τ : ℍ ↦ p.eval (τ : ℂ)) * h = 0 := by
    funext τ
    have hτ := congrFun hc τ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, continuationFunction_apply,
      Pi.zero_apply] at hτ
    simp only [Pi.mul_apply, Pi.zero_apply, p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      Finset.sum_mul, mul_assoc, hτ]
  obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp h0
  have hopen : IsOpen (UpperHalfPlane.coe '' Function.support h) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hh.isOpen_support
  have hpoly : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (infinite_of_mem_nhds (τ₀ : ℂ)
      (hopen.mem_nhds ⟨τ₀, hτ₀, rfl⟩)).mono ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hτprod : p.eval (τ : ℂ) * h τ = 0 := by
      simpa only [Pi.mul_apply, Pi.zero_apply] using congrFun hprod τ
    exact (mul_eq_zero.mp hτprod).resolve_right hτ
  have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff i) hpoly
  simpa [p, finsetSum_coeff, coeff_C_mul_X_pow, hi] using hcoeff

/-- For a nonzero continuous function `h`, the functions `τ ^ i h(τ)`, `0 ≤ i ≤ k`, are linearly
independent over `ℂ`. -/
theorem linearIndependent_continuationFunction_fin {h : ℍ → ℂ} (hh : Continuous h) (h0 : h ≠ 0)
    (k : ℕ) : LinearIndependent ℂ (fun i : Fin (k + 1) ↦ continuationFunction h i) :=
  (linearIndependent_continuationFunction hh h0).comp _ Fin.val_injective

/-- The span of the components `τ ↦ τ ^ i h(τ)`, `0 ≤ i ≤ k`. -/
def continuationSpace (k : ℕ) (h : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range fun i : Fin (k + 1) ↦ continuationFunction h i)

/-- The elements of the continuation space are the linear combinations of the components. -/
theorem mem_continuationSpace_iff {k : ℕ} {h f : ℍ → ℂ} :
    f ∈ continuationSpace k h ↔ ∃ a : Fin (k + 1) → ℂ, f = ∑ i, a i • continuationFunction h i := by
  simp only [continuationSpace, Submodule.mem_span_range_iff_exists_fun, eq_comm]

/-- Every component `τ ^ i h(τ)`, `i ≤ k`, lies in the continuation space. -/
theorem continuationFunction_mem_continuationSpace (k : ℕ) (h : ℍ → ℂ) (i : Fin (k + 1)) :
    continuationFunction h i ∈ continuationSpace k h :=
  Submodule.subset_span ⟨i, rfl⟩

/-- For a nonzero continuous function `h`, the continuation space has dimension `k + 1`. -/
theorem finrank_continuationSpace (k : ℕ) {h : ℍ → ℂ} (hh : Continuous h) (h0 : h ≠ 0) :
    Module.finrank ℂ (continuationSpace k h) = k + 1 := by
  have hrank := finrank_span_eq_card (linearIndependent_continuationFunction_fin hh h0 k)
  rw [Fintype.card_fin] at hrank
  unfold continuationSpace
  exact hrank

instance (k : ℕ) (h : ℍ → ℂ) : FiniteDimensional ℂ (continuationSpace k h) := by
  unfold continuationSpace
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The span of the weight-zero slash translates `τ ↦ h (γ • τ)` by elements of `Γ`. -/
def automorphyTranslateSpace (Γ : Subgroup SL(2, ℤ)) (h : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range fun γ : Γ ↦ h ∣[(0 : ℤ)] (γ : SL(2, ℤ)))

/-- Every weight-zero slash translate by an element of `Γ` lies in the automorphy translate
space. -/
theorem slash_mem_automorphyTranslateSpace {Γ : Subgroup SL(2, ℤ)} (h : ℍ → ℂ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) : h ∣[(0 : ℤ)] γ ∈ automorphyTranslateSpace Γ h :=
  Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩

end TauCeti.ModularForm.PositiveWeightPolynomialContinuation

namespace ModularForm

open TauCeti.ModularForm.PositiveWeightPolynomialContinuation

/-- For a modular form `h` of weight `k` on `Γ` and `γ ∈ Γ`, the components satisfy
`τ ^ i h(τ) ∘ γ = ∑ⱼ M(γ)ᵢⱼ τ ^ j h(τ)`, where `M(γ)` is the continuation matrix. -/
theorem continuationFunction_smul_eq_sum {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup SL(2, ℤ)} (k : ℕ) [SlashInvariantFormClass F Γ (k : ℤ)] (h : F)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (i : Fin (k + 1)) (τ : ℍ) :
    continuationFunction h i (γ • τ) = ∑ j : Fin (k + 1),
        continuationMatrix k γ i j * continuationFunction h j τ := by
  rw [continuationFunction_apply, SlashInvariantForm.slash_action_eqn_SL'' h hγ τ, zpow_natCast]
  simp_rw [continuationFunction_apply, ← mul_assoc]
  rw [← Finset.sum_mul, ← coe_smul_pow_mul_denom_pow_eq_sum]

/-- Every `Γ`-automorphy translate of a modular form `h` of weight `k` lies in the continuation
space. -/
theorem automorphyTranslateSpace_le_continuationSpace {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup SL(2, ℤ)} (k : ℕ) [SlashInvariantFormClass F Γ (k : ℤ)] (h : F) :
    automorphyTranslateSpace Γ h ≤ continuationSpace k h := by
  rw [automorphyTranslateSpace, Submodule.span_le]
  rintro _ ⟨γ, rfl⟩
  refine mem_continuationSpace_iff.mpr ⟨fun j ↦ continuationMatrix k γ 0 j, ?_⟩
  funext τ
  simpa [TauCeti.ModularForm.SL_slash_zero] using
    continuationFunction_smul_eq_sum k h γ.property (0 : Fin (k + 1)) τ

/-- The coefficient matrix of `(1 + a(r+1)X)^k`, indexed by `0 ≤ r ≤ k`. -/
private def affinePowerCoefficientMatrix (k : ℕ) (a : ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun r j ↦ ((C 1 + C (a * ((r : ℕ) + 1)) * X) ^ k).coeff j

/-- The affine-power coefficient matrix is a Vandermonde matrix followed by the diagonal
matrix of binomial coefficients. -/
private theorem affinePowerCoefficientMatrix_eq (k : ℕ) (a : ℂ) :
    affinePowerCoefficientMatrix k a =
      Matrix.vandermonde (fun r : Fin (k + 1) ↦ a * ((r : ℕ) + 1)) *
        Matrix.diagonal (fun j : Fin (k + 1) ↦ (k.choose (j : ℕ) : ℂ)) := by
  ext r j
  rw [affinePowerCoefficientMatrix, Matrix.of_apply, TauCeti.coeff_C_add_C_mul_X_pow]
  simp [Matrix.vandermonde, mul_comm]

/-- For nonzero spacing, the affine-power coefficient matrix is nonsingular. -/
private theorem det_affinePowerCoefficientMatrix_ne_zero (k : ℕ) {a : ℂ} (ha : a ≠ 0) :
    (affinePowerCoefficientMatrix k a).det ≠ 0 := by
  rw [affinePowerCoefficientMatrix_eq, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_ne_zero
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    intro r s hrs
    have hrs₀ : a * ((((r : ℕ) + 1 : ℕ) : ℂ)) =
        a * ((((s : ℕ) + 1 : ℕ) : ℂ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hrs
    have hrs' : (((r : ℕ) + 1 : ℕ) : ℂ) = ((s : ℕ) + 1 : ℕ) := mul_left_cancel₀ ha hrs₀
    have hrsNat : (r : ℕ) + 1 = (s : ℕ) + 1 := by
      exact_mod_cast hrs'
    exact Fin.ext (Nat.add_right_cancel hrsNat)
  · rw [Finset.prod_ne_zero_iff]
    intro j _hj
    exact_mod_cast Nat.choose_ne_zero (Nat.lt_succ_iff.mp j.isLt)

private theorem exists_linearIndependent_automorphyTranslate {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : ℕ)
    [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)] (h : F) (hh : (h : ℍ → ℂ) ≠ 0) :
    ∃ γ : Fin (k + 1) → Γ,
      LinearIndependent ℂ (fun r ↦ (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ r : SL(2, ℤ))) := by
  set P := ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹ with hP
  obtain ⟨n, hn, -, hnΓ⟩ := Γ.exists_pow_mem_of_index_ne_zero Γ.index_ne_zero P
  obtain ⟨γ, hγdef⟩ : ∃ γ : Fin (k + 1) → Γ, ∀ r, (γ r : SL(2, ℤ)) = (P ^ n) ^ ((r : ℕ) + 1) :=
    ⟨fun r ↦ ⟨(P ^ n) ^ ((r : ℕ) + 1), Subgroup.pow_mem _ hnΓ ((r : ℕ) + 1)⟩, fun _ ↦ rfl⟩
  refine ⟨γ, ?_⟩
  set a : ℂ := -(n : ℂ) with hadef
  set A := affinePowerCoefficientMatrix k a with hA
  set L : (Fin (k + 1) → ℂ) →ₗ[ℂ] (ℍ → ℂ) :=
    Fintype.linearCombination ℂ (fun j : Fin (k + 1) ↦ continuationFunction h j) with hL
  have ha : a ≠ 0 := by
    have hn₀ : (n : ℂ) ≠ 0 := by
      exact_mod_cast hn.ne'
    simpa [hadef] using neg_ne_zero.mpr hn₀
  have hdet : A.det ≠ 0 := det_affinePowerCoefficientMatrix_ne_zero k ha
  have hγ (r : Fin (k + 1)) :
      ((γ r : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -(n * ((r : ℕ) + 1) : ℤ), 1] := by
    rw [hγdef r, hP, ← pow_mul, _root_.conj_pow, ← zpow_natCast ModularGroup.T,
      ModularGroup.S.coe_conj_T_zpow]
    simp [ModularGroup.coe_S]
  have hcoeff (r j : Fin (k + 1)) :
      continuationMatrix k (γ r) 0 j = A r j := by
    rw [continuationMatrix_apply]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero]
    rw [hγ r, hA, affinePowerCoefficientMatrix, Matrix.of_apply, hadef]
    simp [add_comm]
  have ht (r : Fin (k + 1)) : (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ r : SL(2, ℤ)) = L (A.row r) := by
    funext τ
    have htr := continuationFunction_smul_eq_sum k h (γ r).property (0 : Fin (k + 1)) τ
    rw [Fintype.linearCombination_apply]
    simpa [TauCeti.ModularForm.SL_slash_zero, hL, hcoeff, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using htr
  have hinj : Function.Injective L := by
    simpa [hL] using
      (linearIndependent_continuationFunction_fin (ModularFormClass.continuous h)
        hh k).fintypeLinearCombination_injective
  have hrows : (fun r ↦ (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ r : SL(2, ℤ))) = L ∘ A.row := funext ht
  rw [hrows]
  exact (Matrix.linearIndependent_rows_of_det_ne_zero hdet).map' L (LinearMap.ker_eq_bot.mpr hinj)

/-- For a modular form `h` of weight `k` on a finite-index subgroup `Γ`, the automorphy
translates of `h` span exactly the continuation space. -/
theorem automorphyTranslateSpace_eq_continuationSpace {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : ℕ)
    [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)] (h : F) :
    automorphyTranslateSpace Γ h = continuationSpace k h := by
  apply le_antisymm (automorphyTranslateSpace_le_continuationSpace k h)
  by_cases hh : (h : ℍ → ℂ) = 0
  · rw [hh, continuationSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  obtain ⟨γ, hγ⟩ := exists_linearIndependent_automorphyTranslate k h hh
  set W := Submodule.span ℂ (Set.range fun r ↦ (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ r : SL(2, ℤ))) with hW
  have hW_le_translate : W ≤ automorphyTranslateSpace Γ h := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact slash_mem_automorphyTranslateSpace _ (γ r).property
  have hW_le : W ≤ continuationSpace k h :=
    hW_le_translate.trans (automorphyTranslateSpace_le_continuationSpace k h)
  have hfinW : Module.finrank ℂ W = k + 1 := by
    simpa [hW] using finrank_span_eq_card hγ
  have hW_eq : W = continuationSpace k h :=
    Submodule.eq_of_le_of_finrank_eq hW_le (hfinW.trans (finrank_continuationSpace k
      (ModularFormClass.continuous h) hh).symm)
  exact hW_eq ▸ hW_le_translate

end ModularForm

namespace TauCeti.ModularForm.PositiveWeightPolynomialContinuation

open _root_.ModularForm

/-! ### The differential equation -/

/-- The order-`k + 1` ordinary differential operator `y ↦ h · D^(k+1)(y / h)`, read in the
complex coordinate. It is monic where `h` does not vanish; see
`positiveWeightOperatorCoefficient_self`. -/
def positiveWeightOperator (k : ℕ) (h y : ℍ → ℂ) (z : ℂ) : ℂ :=
  (↑ₕh) z * iteratedDeriv (k + 1) (fun w ↦ (↑ₕy) w / (↑ₕh) w) z

/-- The defining formula of `positiveWeightOperator`. -/
theorem positiveWeightOperator_def (k : ℕ) (h y : ℍ → ℂ) (z : ℂ) :
    positiveWeightOperator k h y z =
      (↑ₕh) z * iteratedDeriv (k + 1) (fun w ↦ (↑ₕy) w / (↑ₕh) w) z :=
  (rfl)

/-- The coefficient `h · (n choose r) · D^(n-r)(1 / h)` of the `r`-th derivative in
`h · D^n(y / h)`. -/
def positiveWeightOperatorCoefficient (n r : ℕ) (h : ℍ → ℂ) (z : ℂ) : ℂ :=
  (↑ₕh) z * (n.choose r : ℂ) * iteratedDeriv (n - r) (fun w ↦ ((↑ₕh) w)⁻¹) z

/-- The defining formula of `positiveWeightOperatorCoefficient`. -/
theorem positiveWeightOperatorCoefficient_def (n r : ℕ) (h : ℍ → ℂ) (z : ℂ) :
    positiveWeightOperatorCoefficient n r h z =
      (↑ₕh) z * (n.choose r : ℂ) * iteratedDeriv (n - r) (fun w ↦ ((↑ₕh) w)⁻¹) z :=
  (rfl)

/-- The operator `h · D^(k+1)(y / h)` expanded by the Leibniz rule. -/
theorem positiveWeightOperator_eq_sum (k : ℕ) (h y : ℍ → ℂ) (z : ℂ)
    (hy : ContDiffAt ℂ (k + 1) (↑ₕy) z)
    (hh : ContDiffAt ℂ (k + 1) (fun w ↦ ((↑ₕh) w)⁻¹) z) :
    positiveWeightOperator k h y z =
      ∑ r ∈ Finset.range (k + 2), positiveWeightOperatorCoefficient (k + 1) r h z *
        iteratedDeriv r (↑ₕy) z := by
  have hdiv : (fun w ↦ (↑ₕy) w / (↑ₕh) w) =
      (↑ₕy) * fun w ↦ ((↑ₕh) w)⁻¹ := by
    funext w
    simp [div_eq_mul_inv]
  rw [positiveWeightOperator_def, hdiv, iteratedDeriv_mul hy hh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [positiveWeightOperatorCoefficient_def]
  ring

/-- Where `h` does not vanish, the coefficient of the highest derivative is one. -/
theorem positiveWeightOperatorCoefficient_self (n : ℕ) (h : ℍ → ℂ) (z : ℂ)
    (hh : (↑ₕh) z ≠ 0) :
    positiveWeightOperatorCoefficient n n h z = 1 := by
  have hh' : h (ofComplex z) ≠ 0 := by simpa only [Function.comp_apply] using hh
  simp [positiveWeightOperatorCoefficient_def, hh']

private theorem positiveWeightOperatorCoefficient_eq (n r : ℕ) (h : ℍ → ℂ) :
    positiveWeightOperatorCoefficient n r h = fun z ↦
      (↑ₕh) z * (n.choose r : ℂ) * (deriv^[n - r] fun w ↦ ((↑ₕh) w)⁻¹) z := by
  funext z
  rw [positiveWeightOperatorCoefficient_def, iteratedDeriv_eq_iterate]

/-- If the complex-coordinate lift of `h` is meromorphic on the upper half-plane,
the coefficients of the operator are meromorphic there too. -/
theorem meromorphicOn_positiveWeightOperatorCoefficient (n r : ℕ) {h : ℍ → ℂ}
    (hh : MeromorphicOn (↑ₕh) upperHalfPlaneSet) :
    MeromorphicOn (positiveWeightOperatorCoefficient n r h) upperHalfPlaneSet := by
  rw [positiveWeightOperatorCoefficient_eq]
  generalize (↑ₕh) = H at hh ⊢
  fun_prop

/-- If the complex-coordinate lift of `h` is analytic away from its zeros in the upper
half-plane, the operator coefficients are analytic on that same domain. -/
theorem analyticOnNhd_positiveWeightOperatorCoefficient (n r : ℕ) {h : ℍ → ℂ}
    (hh : AnalyticOnNhd ℂ (↑ₕh) (upperHalfPlaneSet ∩ {z | (↑ₕh) z ≠ 0})) :
    AnalyticOnNhd ℂ (positiveWeightOperatorCoefficient n r h)
      (upperHalfPlaneSet ∩ {z | (↑ₕh) z ≠ 0}) := by
  have hi : AnalyticOnNhd ℂ (fun z ↦ ((↑ₕh) z)⁻¹)
      (upperHalfPlaneSet ∩ {z | (↑ₕh) z ≠ 0}) := hh.inv fun z hz ↦ hz.2
  rw [positiveWeightOperatorCoefficient_eq]
  generalize (↑ₕh) = H at hh hi ⊢
  fun_prop

/-- If the complex-coordinate lift of `h` is continuous at `τ`, every component
`τ ^ i h(τ)`, `i ≤ k`, is annihilated by the order-`k + 1` operator at `τ`.
At a zero of `h`, no continuity is required. -/
theorem positiveWeightOperator_continuationFunction (k : ℕ) {h : ℍ → ℂ}
    (i : Fin (k + 1)) (τ : ℍ) (hh : h τ = 0 ∨ ContinuousAt (↑ₕh) (τ : ℂ)) :
    positiveWeightOperator k h (continuationFunction h i) (τ : ℂ) = 0 := by
  by_cases hτ : h τ = 0
  · rw [positiveWeightOperator_def, comp_ofComplex, hτ, zero_mul]
  have hτ' : (↑ₕh) (τ : ℂ) ≠ 0 := by
    simpa [ofComplex_apply] using hτ
  have hne : ∀ᶠ z in 𝓝 (τ : ℂ), (↑ₕh) z ≠ 0 := (hh.resolve_left hτ).eventually_ne hτ'
  have hquot :
      (fun z ↦ (↑ₕ(continuationFunction h i)) z / (↑ₕh) z) =ᶠ[𝓝 (τ : ℂ)]
        fun z ↦ z ^ (i : ℕ) := by
    filter_upwards [hne, isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz him
    have hz' : h ⟨z, him⟩ ≠ 0 := by
      simpa [ofComplex_apply_of_im_pos him] using hz
    simp [ofComplex_apply_of_im_pos him, hz']
  rw [positiveWeightOperator_def, hquot.iteratedDeriv_eq (k + 1), iteratedDeriv_pow,
    Nat.descFactorial_eq_zero_iff_lt.mpr i.isLt]
  simp

/-- At a point where the complex-coordinate lift of `h` is `C^k`, the Wronskian of the
components `h, τh, ..., τᵏh` is `(∏ i!, i = 0..k) h ^ (k + 1)`. For `k = 0` no regularity
is required. -/
theorem derivWronskian_continuationFunction (k : ℕ) {h : ℍ → ℂ} (τ : ℍ)
    (hh : k = 0 ∨ ContDiffAt ℂ (k : ℕ) (↑ₕh) (τ : ℂ)) :
    TauCeti.derivWronskian (fun i : Fin (k + 1) ↦ ↑ₕ(continuationFunction h i)) τ =
      (∏ i : Fin (k + 1), ((i : ℕ).factorial : ℂ)) * h τ ^ (k + 1) := by
  rcases hh with rfl | hh
  · simp [TauCeti.derivWronskian_fin_one, continuationFunction_apply]
  have hgerm (i : Fin (k + 1)) : (↑ₕ(continuationFunction h i)) =ᶠ[𝓝 (τ : ℂ)]
      (fun w : ℂ ↦ w ^ (i : ℕ)) * (↑ₕh) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [ofComplex_apply_of_im_pos hz]
  rw [TauCeti.derivWronskian_eq_of_eventuallyEq hgerm,
    TauCeti.derivWronskian_mul_right (f := fun i : Fin (k + 1) ↦ fun w : ℂ ↦ w ^ (i : ℕ))
      (fun i ↦ by fun_prop)
      (by simpa only [Nat.add_sub_cancel_right] using hh),
    TauCeti.derivWronskian_pow, comp_ofComplex]

/-- With pointwise `C^k` regularity, or with `k = 0`, the Wronskian vanishes exactly
at the zeros of `h`. -/
theorem derivWronskian_continuationFunction_eq_zero_iff (k : ℕ) {h : ℍ → ℂ} (τ : ℍ)
    (hh : k = 0 ∨ ContDiffAt ℂ (k : ℕ) (↑ₕh) (τ : ℂ)) :
    TauCeti.derivWronskian (fun i : Fin (k + 1) ↦ ↑ₕ(continuationFunction h i)) τ = 0 ↔
      h τ = 0 := by
  rw [derivWronskian_continuationFunction k τ hh]
  have hfactorial : (∏ i : Fin (k + 1), ((i : ℕ).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast Nat.factorial_ne_zero (i : ℕ)
  simp [hfactorial]

/-- With pointwise `C^k` regularity (unneeded when `k = 0`) and `h τ ≠ 0`, no nonzero differential
expression of order at most `k` annihilates all `k + 1` components at `τ`. Thus the order-`k + 1`
operator `positiveWeightOperator` is minimal. -/
theorem eq_zero_of_sum_mul_iteratedDeriv_continuationFunction_eq_zero (k : ℕ) {h : ℍ → ℂ} (τ : ℍ)
    (hh : k = 0 ∨ ContDiffAt ℂ (k : ℕ) (↑ₕh) (τ : ℂ))
    (a : Fin (k + 1) → ℂ) (hτ : h τ ≠ 0)
    (ha : ∀ i : Fin (k + 1), ∑ r : Fin (k + 1),
      a r * iteratedDeriv (r : ℕ) (↑ₕ(continuationFunction h i)) (τ : ℂ) = 0) :
    a = 0 :=
  TauCeti.eq_zero_of_derivWronskian_ne_zero
    ((derivWronskian_continuationFunction_eq_zero_iff k τ hh).not.mpr hτ) ha

/-- On every connected open subset `s` of the upper half-plane avoiding the zeros of `h`, every
solution `y` of `h · D^(k+1)(y / h) = 0` with `y / h` complex-differentiable on `s` is uniquely a
linear combination of the components `τ ^ i h(τ)`, `i ≤ k`. -/
theorem existsUnique_eqOn_sum_mul_continuationFunction_of_positiveWeightOperator_eq_zero
    (k : ℕ) (h : ℍ → ℂ) {s : Set ℂ} (hs : IsOpen s) (hsc : IsPreconnected s) (hsne : s.Nonempty)
    (hupper : s ⊆ upperHalfPlaneSet) (hh : ∀ z ∈ s, (↑ₕh) z ≠ 0) (y : ℍ → ℂ)
    (hy : DifferentiableOn ℂ (fun z ↦ (↑ₕy) z / (↑ₕh) z) s)
    (hLy : ∀ z ∈ s, positiveWeightOperator k h y z = 0) :
    ∃! a : Fin (k + 1) → ℂ, s.EqOn (↑ₕy)
      (fun z ↦ ∑ i, a i * (↑ₕ(continuationFunction h i)) z) := by
  set q : ℂ → ℂ := fun z ↦ (↑ₕy) z / (↑ₕh) z
  have hqzero : s.EqOn (iteratedDeriv (k + 1) q) 0 := fun z hz ↦
    (mul_eq_zero.mp ((positiveWeightOperator_def k h y z).symm.trans (hLy z hz))).resolve_left
      (hh z hz)
  have hqa := hy.analyticOnNhd hs
  obtain ⟨p, hp, hqp⟩ := TauCeti.exists_mem_degreeLT_eqOn_of_iteratedDeriv_eq_zero hs hsc
    (fun j _ ↦ by
      rw [iteratedDeriv_eq_iterate]
      exact (hqa.iterated_deriv j).differentiableOn) hqzero
  have hpdeg : p.degree < (k + 1 : ℕ) := mem_degreeLT.mp hp
  set a := toFn (k + 1) p with ha
  have hq_eval (z : ℂ) (hz : z ∈ s) : q z = ∑ i, a i * z ^ (i : ℕ) := by
    rw [hqp hz, ← eval_ofFn, ha, ofFn_comp_toFn_eq_id_of_degree_lt hpdeg]
  have haY : s.EqOn (↑ₕy)
      (fun z ↦ ∑ i, a i * (↑ₕ(continuationFunction h i)) z) := by
    intro z hz
    calc
      (↑ₕy) z = (↑ₕh) z * q z := (mul_div_cancel₀ _ (hh z hz)).symm
      _ = (↑ₕh) z * ∑ i, a i * z ^ (i : ℕ) := by rw [hq_eval z hz]
      _ = ∑ i, a i * (↑ₕ(continuationFunction h i)) z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Function.comp_apply, continuationFunction_apply,
          ofComplex_apply_of_im_pos (hupper hz)]
        ring
  refine ⟨a, haY, fun b hb ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := hsne
  have heval (z : ℂ) (hz : z ∈ s) :
      (ofFn (k + 1) b).eval z = (ofFn (k + 1) a).eval z := by
    rw [eval_ofFn, eval_ofFn]
    apply mul_right_cancel₀ (hh z hz)
    simpa [ofComplex_apply_of_im_pos (hupper hz), Finset.sum_mul, mul_assoc] using
      (hb hz).symm.trans (haY hz)
  exact injective_ofFn (k + 1) (Polynomial.eq_of_infinite_eval_eq _ _ <|
    (infinite_of_mem_nhds z₀ (hs.mem_nhds hz₀)).mono fun z hz ↦ heval z hz)

end TauCeti.ModularForm.PositiveWeightPolynomialContinuation
