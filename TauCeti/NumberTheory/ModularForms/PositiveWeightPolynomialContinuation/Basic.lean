/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.PositiveWeightPolynomialContinuation.Matrix
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.Ring.Action.ConjAct
import TauCeti.Algebra.Polynomial.AlgebraMap
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import TauCeti.Analysis.Calculus.IteratedDeriv.Indicator
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.GroupTheory.Index
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.Algebra.Polynomial.Binomial
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.LinearAlgebra.Matrix.PolynomialPowers
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.Basic

/-!
# Polynomial continuation of positive-weight modular forms

Let `h` be a modular form of weight `k > 0` for a finite-index subgroup `Γ` of `SL(2, ℤ)`. The
functions `τ ↦ τ ^ i h(τ)`, `0 ≤ i ≤ k`, span the space of weight-zero automorphy translates
`h ∣[0] γ`, `γ ∈ Γ`, and transform under `γ` by the matrix of `Symᵏ γ`. This file develops the
monodromy, the differential equation and the Wronskian of this family:

* Monodromy. The continuation of `-1` is the central sign `(-1) ^ k`, the translation `Tʷ` is
  unipotent with nilpotent part of exact index `k + 1` when `w ≠ 0`, and so is every cusp
  conjugate `g Tʷ g⁻¹`. The signed cusp monodromy `-g Tʷ g⁻¹` is unipotent iff `(-1) ^ k = 1`,
  and its square always is.
* Continuation space. For `h` supported on at least `k + 1` points, the first `k + 1`
  functions `τ ^ i h`
  are linearly independent and their span has dimension `k + 1`; infinite support gives
  independence for all natural exponents and includes nonzero continuous `h`.
  For a modular form of weight `k` on a finite-index `Γ` it equals the automorphy-translate span.
  Slash-invariance suffices
  for this equality, without continuity.
* Differential equation. Read in the complex coordinate through Mathlib's extension
  `↑ₕf = f ∘ ofComplex`, the components are annihilated by the operator
  `y ↦ h · D^(k+1)(y / h)`, whose formal leading coefficient is one where `h` is nonzero.
  Under the regularity hypotheses of `positiveWeightOperator_eq_sum`, these are the actual
  coefficients of its Leibniz expansion. The formal coefficients are
  meromorphic on the upper half-plane and holomorphic away from the zeros of `h`.
  The continuation components have
  Wronskian `(∏ i!) h ^ (k + 1)`, so no linear differential expression of order at most `k`
  with a nonzero coefficient vector at the point annihilates them all where `h ≠ 0`,
  and on every connected open set avoiding the zeros of `h` they form a basis of solutions
  whose quotient `y / h` is complex-differentiable on that domain.
* Zeros of `h`. For nonzero holomorphic `h`, at a zero of `h` the Wronskian vanishes
  (`derivWronskian_continuationFunction_eq_zero_iff`) while every component stays holomorphic
  (`mdifferentiable_continuationFunction`); on connected open subsets avoiding the zeros, the
  components are a basis of solutions with complex-differentiable quotient `y / h`.
  This file does not show that the operator
  coefficients actually have a pole at the zero.

The Wronskian and pointwise lower-order exclusion need only finite-order regularity at the
evaluation point; for `k = 0` they need no regularity. Operator minimality additionally requires
the regularity for the Leibniz expansion in `positiveWeightOperator_eq_sum`. Component
annihilation needs no regularity, even at the zeros of `h`: Mathlib's totalized derivative
is zero when differentiability fails. The coefficient regularity results apply on any supplied
complex domain where the lift of `h`
is meromorphic, or analytic and nonvanishing, respectively. The first `k + 1` components and
the dimension formula require only at least `k + 1` support points; infinite support gives
independence for all natural exponents. Continuity and `h ≠ 0` imply infinite support.
The local basis assumes
nonvanishing and complex differentiability of the solution quotient `y / h` on its connected
open domain. The transformation law and translate-span inclusion
use `SlashInvariantFormClass`; the span equality also uses `[Γ.FiniteIndex]`, without continuity.

## Main results

* `continuationMatrix_T_zpow_sub_one_pow_eq_zero`, `continuationMatrix_T_zpow_sub_one_pow_ne_zero`:
  the nilpotent part of translation monodromy has exact index `k + 1` when `w ≠ 0`.
* `continuationMatrix_neg_one_mul_conj_T_zpow_sub_one_pow_eq_zero_iff`: signed cusp monodromy is
  unipotent iff `(-1) ^ k = 1`.
* `linearIndependent_continuationFunction_of_infinite_support`: all natural exponents.
* `linearIndependent_continuationFunction_fin_of_support_encard`,
  `finrank_continuationSpace_of_support_encard`: the first `k + 1` components.
* `automorphyTranslateSpace_eq_continuationSpace`.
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

open Complex Polynomial UpperHalfPlane Filter Set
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

/-- Negating a group element multiplies its continuation matrix by the central sign. -/
@[simp]
theorem continuationMatrix_neg (k : ℕ) (γ : SL(2, ℤ)) :
    continuationMatrix k (-γ) = ((-1 : ℂ) ^ k) • continuationMatrix k γ := by
  rw [← neg_one_mul γ, continuationMatrix_mul, continuationMatrix_neg_one,
    Matrix.smul_mul, one_mul]

/-- The continuation matrix of `Tʷ` is the coefficient matrix of the shifted monomials
`(X + w) ^ i`. -/
theorem continuationMatrix_T_zpow_apply (k : ℕ) (w : ℤ) (i j : Fin (k + 1)) :
    continuationMatrix k (ModularGroup.T ^ w) i j =
      ((X + C (w : ℂ)) ^ (i : ℕ)).coeff (j : ℕ) := by
  simp [continuationMatrix_apply, ModularGroup.coe_T_zpow]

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

/-- The bottom-left entry of the `k`-th power of the nilpotent part of `Tʷ` is `k! w ^ k`. -/
theorem continuationMatrix_T_zpow_sub_one_pow_apply_last_zero (k : ℕ) (w : ℤ) :
    ((continuationMatrix k (ModularGroup.T ^ w) - 1) ^ k)
      ⟨k, Nat.lt_succ_self k⟩ 0 = (k.factorial : ℂ) * (w : ℂ) ^ k := by
  set M := continuationMatrix k (ModularGroup.T ^ w) with hM
  set p : ℂ[X] := C ((w : ℂ) ^ k) * X ^ k with hpdef
  have hseq : (fun n : ℕ ↦ (M ^ n) ⟨k, Nat.lt_succ_self k⟩ 0) =
      fun n : ℕ ↦ p.eval (n : ℂ) := by
    funext n
    rw [hM, continuationMatrix_T_zpow_pow, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
    simp [hpdef, mul_pow]
  have hΔ : (⇑(LinearMap.funLeft ℂ ℂ Nat.succ - 1) : (ℕ → ℂ) → (ℕ → ℂ)) =
      fwdDiff 1 := by
    funext f n
    simp [LinearMap.funLeft_apply, fwdDiff, Nat.succ_eq_add_one]
  have he := congrFun (Matrix.funLeft_succ_sub_one_pow_apply M
    ⟨k, Nat.lt_succ_self k⟩ 0 k) 0
  rw [pow_apply_eq_iterate, hΔ, hseq,
    Polynomial.fwdDiff_iter_eval_natCast_of_natDegree_le (natDegree_C_mul_X_pow_le _ _)] at he
  have hp : p.coeff k = (w : ℂ) ^ k := by
    rw [hpdef, coeff_C_mul_X_pow]
    simp
  rw [hp] at he
  simpa only [hM, pow_zero, one_mul] using he.symm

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
  have hwn : w * (n : ℤ) ≠ 0 := mul_ne_zero hw (Int.ofNat_ne_zero.mpr hn.ne')
  have hEntry := continuationMatrix_T_zpow_sub_one_apply_one_zero k hk (w * (n : ℤ))
  rw [hOne, sub_self, Matrix.zero_apply] at hEntry
  apply hwn
  exact_mod_cast hEntry.symm

/-- Translate the native conjugation automorphism to the continuation matrix convention. -/
private theorem continuationConj_apply (k : ℕ) (g : SL(2, ℤ))
    (N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    Units.conjRingEquiv (continuationRepresentation k g) N =
      continuationMatrix k g * N * continuationMatrix k g⁻¹ := by
  rw [Units.conjRingEquiv_apply, continuationRepresentation_apply,
    continuationRepresentation_inv_apply]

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
  rw [continuationMatrix_conj_T_zpow, ← continuationConj_apply,
    ← map_one (Units.conjRingEquiv (continuationRepresentation k g)), ← map_sub,
    continuationConj_apply, map_one]

/-- The nilpotent part of the continuation of `g Tʷ g⁻¹` vanishes in power `k + 1`. -/
theorem continuationMatrix_conj_T_zpow_sub_one_pow_eq_zero
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ (k + 1) = 0 := by
  rw [continuationMatrix_conj_T_zpow_sub_one, ← continuationConj_apply, ← map_pow,
    continuationMatrix_T_zpow_sub_one_pow_eq_zero, map_zero]

/-- For nonzero width, the nilpotent part of the continuation of `g Tʷ g⁻¹` does not vanish in
power `k`. -/
theorem continuationMatrix_conj_T_zpow_sub_one_pow_ne_zero
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) (hw : w ≠ 0) :
    (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ k ≠ 0 := by
  rw [continuationMatrix_conj_T_zpow_sub_one, ← continuationConj_apply, ← map_pow, Ne,
    RingEquiv.map_eq_zero_iff]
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
    ← continuationConj_apply, ← map_pow, continuationMatrix_T_zpow_pow,
    continuationConj_apply, continuationMatrix_conj_T_zpow,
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
    have hM := (Matrix.blockTriangular_one.sub_iff_left).mp
      (isStrictlyLowerTriangular_continuationMatrix_T_zpow_sub_one k w).blockTriangular
    exact ((hM.smul s).sub Matrix.blockTriangular_one).transpose
  have hentry := congrArg (fun N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ Nᵀ 0 0) hzero
  simp only [Matrix.transpose_pow, Matrix.pow_apply_diag_of_isUpperTriangular htri] at hentry
  simpa [continuationMatrix_T_zpow_apply, sub_eq_zero] using hentry

private theorem signedCuspMatrix_sub_one_eq_conj (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1 = continuationMatrix k g *
        (((-1 : ℂ) ^ k) • continuationMatrix k (ModularGroup.T ^ w) - 1) *
          continuationMatrix k g⁻¹ := by
  rw [continuationMatrix_neg_one_mul_conj_T_zpow, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← continuationConj_apply,
    ← map_one (Units.conjRingEquiv (continuationRepresentation k g)), ← map_sub,
    continuationConj_apply, map_one]

/-- The signed cusp monodromy `-g Tʷ g⁻¹` is unipotent iff its central sign `(-1) ^ k` is
trivial. -/
theorem continuationMatrix_neg_one_mul_conj_T_zpow_sub_one_pow_eq_zero_iff
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^
        (k + 1) = 0 ↔
      (-1 : ℂ) ^ k = 1 := by
  rw [signedCuspMatrix_sub_one_eq_conj, ← continuationConj_apply, ← map_pow,
    RingEquiv.map_eq_zero_iff]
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

/-- The component `τ ↦ τ ^ i h(τ)` attached to a function `h` on the upper half-plane. -/
def continuationFunction (h : ℍ → ℂ) (i : ℕ) : ℍ → ℂ := fun τ ↦ (τ : ℂ) ^ i * h τ

/-- The defining formula of `continuationFunction`. -/
@[simp]
theorem continuationFunction_apply (h : ℍ → ℂ) (i : ℕ) (τ : ℍ) :
    continuationFunction h i τ = (τ : ℂ) ^ i * h τ :=
  (rfl)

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

/-- Infinite support suffices for linear independence of the components `τ ^ i h(τ)`
for all natural exponents, without any continuity assumption on `h`. -/
theorem linearIndependent_continuationFunction_of_infinite_support {h : ℍ → ℂ}
    (hh : (Function.support h).Infinite) :
    LinearIndependent ℂ (continuationFunction h) := by
  have heq : continuationFunction h = fun n : ℕ =>
      (LinearMap.mulLeft ℂ (fun τ : ℍ => (τ : ℂ)) ^ n) h := by
    funext n τ
    simp only [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, Pi.pow_apply,
      Pi.mul_apply, continuationFunction_apply]
  rw [heq, Polynomial.linearIndependent_powers_iff_aeval]
  intro p hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (hh.image UpperHalfPlane.coe_injective.injOn).mono ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hz := congrFun hp τ
  rw [LinearMap.aeval_mulLeft, LinearMap.mulLeft_apply] at hz
  simp only [Pi.mul_apply, Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval,
    Pi.zero_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_right hτ

/-- For a nonzero continuous function `h`, its continuation components are linearly independent. -/
theorem linearIndependent_continuationFunction {h : ℍ → ℂ} (hh : Continuous h) (h0 : h ≠ 0) :
    LinearIndependent ℂ (continuationFunction h) :=
  linearIndependent_continuationFunction_of_infinite_support
    (TauCeti.UpperHalfPlane.infinite_support_of_continuous_ne_zero hh h0)

/-- Any support containing at least `k + 1` distinct points suffices for independence
of the first `k + 1` components; finite support is allowed. -/
theorem linearIndependent_continuationFunction_fin_of_support_encard {h : ℍ → ℂ}
    (k : ℕ) (hh : (k + 1 : ℕ∞) ≤ (Function.support h).encard) :
    LinearIndependent ℂ (fun i : Fin (k + 1) ↦ continuationFunction h i) := by
  classical
  obtain ⟨nodes, hnodes, hinj⟩ :=
    (Set.le_encard_iff_exists_fin_injective (Function.support h) (k + 1)).mp hh
  rw [linearIndependent_iff']
  intro s c hc i hi
  let p : Polynomial ℂ := ∑ j ∈ s, C (c j) * X ^ (j : ℕ)
  have hpdeg : p.natDegree ≤ k := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Fin.is_le j)
  have hprod : ∀ τ : ℍ, p.eval (τ : ℂ) * h τ = 0 := by
    intro τ
    have hτ := congrFun hc τ
    simpa only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      Finset.sum_mul, mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      continuationFunction_apply, Pi.zero_apply] using hτ
  have hp : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (UpperHalfPlane.coe_injective.comp hinj)
    (fun j => (mul_eq_zero.mp (hprod (nodes j))).resolve_right (hnodes j))
    (by rw [Fintype.card_fin]; omega)
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (i : ℕ)) hp
  have hcoeffi : p.coeff (i : ℕ) = c i := by
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, ← Fin.ext_iff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact ite_eq_right (Ne.symm hji)
    · intro hnot
      exact False.elim (hnot hi)
  rw [hcoeffi, coeff_zero] at hcoeff
  exact hcoeff

/-- Infinite support suffices for independence of the first `k + 1` components. -/
theorem linearIndependent_continuationFunction_fin_of_infinite_support {h : ℍ → ℂ}
    (hh : (Function.support h).Infinite) (k : ℕ) :
    LinearIndependent ℂ (fun i : Fin (k + 1) ↦ continuationFunction h i) :=
  linearIndependent_continuationFunction_fin_of_support_encard k
    (by rw [hh.encard_eq]; exact le_top)

/-- For a nonzero continuous function `h`, its first `k + 1` components are linearly independent. -/
theorem linearIndependent_continuationFunction_fin {h : ℍ → ℂ} (hh : Continuous h) (h0 : h ≠ 0)
    (k : ℕ) : LinearIndependent ℂ (fun i : Fin (k + 1) ↦ continuationFunction h i) :=
  linearIndependent_continuationFunction_fin_of_infinite_support
    (TauCeti.UpperHalfPlane.infinite_support_of_continuous_ne_zero hh h0) k

/-- The span of the components `τ ↦ τ ^ i h(τ)`, `0 ≤ i ≤ k`. -/
def continuationSpace (k : ℕ) (h : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range fun i : Fin (k + 1) ↦ continuationFunction h i)

/-- The continuation space is the span of the continuation components. -/
theorem continuationSpace_def (k : ℕ) (h : ℍ → ℂ) :
    continuationSpace k h =
      Submodule.span ℂ (Set.range fun i : Fin (k + 1) ↦ continuationFunction h i) :=
  (rfl)

/-- The continuation space lies in a subspace exactly when every component lies in it. -/
theorem continuationSpace_le_iff (k : ℕ) (h : ℍ → ℂ) (W : Submodule ℂ (ℍ → ℂ)) :
    continuationSpace k h ≤ W ↔ ∀ i : Fin (k + 1), continuationFunction h i ∈ W := by
  simp only [continuationSpace_def, Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe]

/-- The elements of the continuation space are the linear combinations of the components. -/
theorem mem_continuationSpace_iff {k : ℕ} {h f : ℍ → ℂ} :
    f ∈ continuationSpace k h ↔ ∃ a : Fin (k + 1) → ℂ, f = ∑ i, a i • continuationFunction h i := by
  simp only [continuationSpace, Submodule.mem_span_range_iff_exists_fun, eq_comm]

/-- Every component `τ ^ i h(τ)`, `i ≤ k`, lies in the continuation space. -/
theorem continuationFunction_mem_continuationSpace (k : ℕ) (h : ℍ → ℂ) (i : Fin (k + 1)) :
    continuationFunction h i ∈ continuationSpace k h :=
  Submodule.subset_span ⟨i, rfl⟩

/-- A support of at least `k + 1` points gives continuation-space dimension `k + 1`. -/
theorem finrank_continuationSpace_of_support_encard (k : ℕ) {h : ℍ → ℂ}
    (hh : (k + 1 : ℕ∞) ≤ (Function.support h).encard) :
    Module.finrank ℂ (continuationSpace k h) = k + 1 := by
  have hrank := finrank_span_eq_card
    (linearIndependent_continuationFunction_fin_of_support_encard k hh)
  rw [Fintype.card_fin] at hrank
  unfold continuationSpace
  exact hrank

/-- For infinite-support `h`, the continuation space has dimension `k + 1`. -/
theorem finrank_continuationSpace_of_infinite_support (k : ℕ) {h : ℍ → ℂ}
    (hh : (Function.support h).Infinite) : Module.finrank ℂ (continuationSpace k h) = k + 1 := by
  exact finrank_continuationSpace_of_support_encard k (by rw [hh.encard_eq]; exact le_top)

/-- For a nonzero continuous function `h`, the continuation space has dimension `k + 1`. -/
theorem finrank_continuationSpace (k : ℕ) {h : ℍ → ℂ} (hh : Continuous h) (h0 : h ≠ 0) :
    Module.finrank ℂ (continuationSpace k h) = k + 1 :=
  finrank_continuationSpace_of_infinite_support k
    (TauCeti.UpperHalfPlane.infinite_support_of_continuous_ne_zero hh h0)

instance (k : ℕ) (h : ℍ → ℂ) : FiniteDimensional ℂ (continuationSpace k h) := by
  unfold continuationSpace
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The span of the weight-zero slash translates `τ ↦ h (γ • τ)` by elements of `Γ`. -/
def automorphyTranslateSpace (Γ : Subgroup SL(2, ℤ)) (h : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range fun γ : Γ ↦ h ∣[(0 : ℤ)] (γ : SL(2, ℤ)))

/-- The automorphy translate space is the span of the weight-zero slash translates. -/
theorem automorphyTranslateSpace_def (Γ : Subgroup SL(2, ℤ)) (h : ℍ → ℂ) :
    automorphyTranslateSpace Γ h =
      Submodule.span ℂ (Set.range fun γ : Γ ↦ h ∣[(0 : ℤ)] (γ : SL(2, ℤ))) :=
  (rfl)

/-- Members of the translate space are finite linear combinations of slash translates. -/
theorem mem_automorphyTranslateSpace_iff {Γ : Subgroup SL(2, ℤ)} {h f : ℍ → ℂ} :
    f ∈ automorphyTranslateSpace Γ h ↔ ∃ a : Γ →₀ ℂ,
      f = a.sum fun γ c ↦ c • (h ∣[(0 : ℤ)] (γ : SL(2, ℤ))) := by
  rw [automorphyTranslateSpace_def, Finsupp.mem_span_range_iff_exists_finsupp]
  simp only [eq_comm]

/-- The automorphy translate space lies in a subspace exactly when every translate lies in it. -/
theorem automorphyTranslateSpace_le_iff (Γ : Subgroup SL(2, ℤ)) (h : ℍ → ℂ)
    (W : Submodule ℂ (ℍ → ℂ)) :
    automorphyTranslateSpace Γ h ≤ W ↔ ∀ γ ∈ Γ, h ∣[(0 : ℤ)] γ ∈ W := by
  simp only [automorphyTranslateSpace_def, Submodule.span_le, Set.range_subset_iff,
    Subtype.forall, SetLike.mem_coe]

/-- Every weight-zero slash translate by an element of `Γ` lies in the automorphy translate
space. -/
theorem slash_mem_automorphyTranslateSpace {Γ : Subgroup SL(2, ℤ)} (h : ℍ → ℂ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) : h ∣[(0 : ℤ)] γ ∈ automorphyTranslateSpace Γ h :=
  Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩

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
  rw [automorphyTranslateSpace_le_iff]
  intro γ hγ
  refine mem_continuationSpace_iff.mpr ⟨fun j ↦ continuationMatrix k γ 0 j, ?_⟩
  funext τ
  simpa [TauCeti.ModularForm.SL_slash_zero] using
    continuationFunction_smul_eq_sum k h hγ (0 : Fin (k + 1)) τ

/-- The coefficient matrix of `(1 + a(r+1)X)^k`, indexed by `0 ≤ r ≤ k`. -/
private def affinePowerCoefficientMatrix (k : ℕ) (a : ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun r j ↦ ((C 1 + C (a * ((r : ℕ) + 1)) * X) ^ k).coeff j

/-- For nonzero spacing, the affine-power coefficient matrix is nonsingular. -/
private theorem det_affinePowerCoefficientMatrix_ne_zero (k : ℕ) {a : ℂ} (ha : a ≠ 0) :
    (affinePowerCoefficientMatrix k a).det ≠ 0 := by
  rw [affinePowerCoefficientMatrix, Matrix.det_coeff_one_add_C_mul_X_pow_ne_zero_iff]
  constructor
  · exact (mul_right_injective₀ ha).comp
      ((add_left_injective 1).comp (Nat.cast_injective.comp Fin.val_injective))
  · intro j
    exact_mod_cast Nat.choose_ne_zero (Nat.lt_succ_iff.mp j.isLt)

private theorem exists_span_automorphyTranslate_eq_continuationSpace {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : ℕ)
    [SlashInvariantFormClass F Γ (k : ℤ)] (h : F) :
    ∃ γ : Fin (k + 1) → Γ,
      Submodule.span ℂ (Set.range fun r ↦ (h : ℍ → ℂ) ∣[(0 : ℤ)]
        (γ r : SL(2, ℤ))) = continuationSpace k h := by
  set P := ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹ with hP
  obtain ⟨n, hn, -, hnΓ⟩ := Γ.exists_pow_mem_of_index_ne_zero Γ.index_ne_zero P
  obtain ⟨γ, hγdef⟩ : ∃ γ : Fin (k + 1) → Γ, ∀ r, (γ r : SL(2, ℤ)) = (P ^ n) ^ ((r : ℕ) + 1) :=
    ⟨fun r ↦ ⟨(P ^ n) ^ ((r : ℕ) + 1), Subgroup.pow_mem _ hnΓ ((r : ℕ) + 1)⟩, fun _ ↦ rfl⟩
  refine ⟨γ, ?_⟩
  set a : ℂ := -(n : ℂ) with hadef
  set A := affinePowerCoefficientMatrix k a with hA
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
  set M : Matrix (Fin (k + 1)) ℍ ℂ :=
    Matrix.of fun j τ ↦ continuationFunction h j τ with hM
  have hrows : (A.map (algebraMap ℂ ℂ) * M).row =
      fun r ↦ (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ r : SL(2, ℤ)) := by
    funext r τ
    have htr := continuationFunction_smul_eq_sum k h (γ r).property (0 : Fin (k + 1)) τ
    simpa [hM, Matrix.row, Matrix.mul_apply, Matrix.map_apply, hcoeff,
      TauCeti.ModularForm.SL_slash_zero] using htr.symm
  have hspan : Submodule.span ℂ (Set.range (A.map (algebraMap ℂ ℂ) * M).row) =
      Submodule.span ℂ (Set.range M.row) :=
    by simpa only [Matrix.GeneralLinearGroup.val_mkOfDetNeZero] using
      Matrix.span_row_map_algebraMap_mul (Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet) M
  rw [hrows] at hspan
  have hMrows : M.row = fun j : Fin (k + 1) ↦ continuationFunction h j := by
    funext j τ
    simp only [hM, Matrix.row, Matrix.of_apply]
  rw [hMrows] at hspan
  simpa only [continuationSpace_def] using hspan

/-- For a weight-`k` slash-invariant form on a finite-index subgroup, the automorphy
translates span exactly the continuation space, without any regularity assumption. -/
theorem automorphyTranslateSpace_eq_continuationSpace {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : ℕ)
    [SlashInvariantFormClass F Γ (k : ℤ)] (h : F) :
    automorphyTranslateSpace Γ h = continuationSpace k h := by
  apply le_antisymm (automorphyTranslateSpace_le_continuationSpace k h)
  obtain ⟨γ, hγ⟩ := exists_span_automorphyTranslate_eq_continuationSpace k h
  rw [← hγ, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact slash_mem_automorphyTranslateSpace _ (γ r).property

/-! ### The differential equation -/

/-- The order-`k + 1` ordinary differential operator `y ↦ h · D^(k+1)(y / h)`, read in the
complex coordinate. Its formal leading coefficient is one where `h` is nonzero, by
`positiveWeightOperatorCoefficient_self`; identifying these with the actual operator coefficients
requires the regularity hypotheses of `positiveWeightOperator_eq_sum`. -/
def positiveWeightOperator (k : ℕ) (h y : ℍ → ℂ) (z : ℂ) : ℂ :=
  (↑ₕh) z * iteratedDeriv (k + 1) (fun w ↦ (↑ₕy) w / (↑ₕh) w) z

/-- The defining formula of `positiveWeightOperator`. -/
theorem positiveWeightOperator_def (k : ℕ) (h y : ℍ → ℂ) (z : ℂ) :
    positiveWeightOperator k h y z =
      (↑ₕh) z * iteratedDeriv (k + 1) (fun w ↦ (↑ₕy) w / (↑ₕh) w) z :=
  (rfl)

/-- The formal coefficient `h · (n choose r) · D^(n-r)(1 / h)` of the `r`-th derivative.
These are the actual Leibniz expansion coefficients under the regularity hypotheses of
`positiveWeightOperator_eq_sum`. -/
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
@[simp] theorem positiveWeightOperatorCoefficient_self (n : ℕ) (h : ℍ → ℂ) (z : ℂ)
    (hh : (↑ₕh) z ≠ 0) :
    positiveWeightOperatorCoefficient n n h z = 1 := by
  have hh' : h (ofComplex z) ≠ 0 := by simpa only [Function.comp_apply] using hh
  simp [positiveWeightOperatorCoefficient_def, hh']

private theorem positiveWeightOperatorCoefficient_eq (n r : ℕ) (h : ℍ → ℂ) :
    positiveWeightOperatorCoefficient n r h = fun z ↦
      (↑ₕh) z * (n.choose r : ℂ) * (deriv^[n - r] fun w ↦ ((↑ₕh) w)⁻¹) z := by
  funext z
  rw [positiveWeightOperatorCoefficient_def, iteratedDeriv_eq_iterate]

/-- On any domain where the complex-coordinate lift is meromorphic, the formal operator
coefficients are meromorphic on that same domain. -/
theorem meromorphicOn_positiveWeightOperatorCoefficient (n r : ℕ) {h : ℍ → ℂ} {s : Set ℂ}
    (hh : MeromorphicOn (↑ₕh) s) :
    MeromorphicOn (positiveWeightOperatorCoefficient n r h) s := by
  rw [positiveWeightOperatorCoefficient_eq]
  generalize (↑ₕh) = H at hh ⊢
  fun_prop

/-- On any domain where the lift is analytic and nonvanishing, the formal operator
coefficients are analytic on that same domain. -/
theorem analyticOnNhd_positiveWeightOperatorCoefficient (n r : ℕ) {h : ℍ → ℂ} {s : Set ℂ}
    (hh : AnalyticOnNhd ℂ (↑ₕh) s) (hne : ∀ z ∈ s, (↑ₕh) z ≠ 0) :
    AnalyticOnNhd ℂ (positiveWeightOperatorCoefficient n r h) s := by
  have hi : AnalyticOnNhd ℂ (fun z ↦ ((↑ₕh) z)⁻¹) s := hh.inv hne
  rw [positiveWeightOperatorCoefficient_eq]
  generalize (↑ₕh) = H at hh hi ⊢
  fun_prop

/-- Every component `τ ^ i h(τ)`, `i ≤ k`, is annihilated by the order-`k + 1` operator
at every point of the upper half-plane, without any regularity assumption on `h`. -/
@[simp] theorem positiveWeightOperator_continuationFunction (k : ℕ) {h : ℍ → ℂ}
    (i : Fin (k + 1)) (τ : ℍ) :
    positiveWeightOperator k h (continuationFunction h i) (τ : ℂ) = 0 := by
  let q : ℂ → ℂ := fun z ↦ (↑ₕ(continuationFunction h i)) z / (↑ₕh) z
  have hsel : ∀ᶠ z in 𝓝 (τ : ℂ), q z = z ^ (i : ℕ) ∨ q z = 0 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    by_cases h0 : (↑ₕh) z = 0
    · right
      simp only [q, h0, div_zero]
    · left
      change h (ofComplex z) ≠ 0 at h0
      rw [ofComplex_apply_of_im_pos hz] at h0
      simp [q, continuationFunction_apply, ofComplex_apply_of_im_pos hz, h0]
  have hzero : iteratedDeriv (k + 1) q (τ : ℂ) = 0 := by
    rcases TauCeti.iteratedDeriv_eq_or_zero_of_eventually_eq_or_zero
      (k + 1) (Or.inr (by fun_prop)) hsel with he | he
    · rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr i.isLt,
        Nat.cast_zero, zero_mul] at he
      exact he
    · exact he
  rw [positiveWeightOperator_def, show (fun z ↦
    (↑ₕ(continuationFunction h i)) z / (↑ₕh) z) = q from rfl, hzero, mul_zero]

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
expression of order at most `k` annihilates all `k + 1` components at `τ`. This is a pointwise
lower bound; identifying it with operator minimality additionally needs the regularity
for the Leibniz expansion in `positiveWeightOperator_eq_sum`. -/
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
  obtain ⟨z₀, hz₀⟩ := hsne
  let E : TauCeti.LinearEquation ⟨s, hs⟩ (k + 1) := ⟨Nat.succ_pos k, fun _ ↦ 0⟩
  let w : Fin (k + 1) → ℂ → ℂ := fun i z ↦ z ^ (i : ℕ)
  have hsol : E.IsSolution q := by
    refine (TauCeti.LinearEquation.isSolution_iff E q).mpr ⟨hqa, fun z hz ↦ ?_⟩
    simpa [E] using hqzero hz
  have hw : ∀ i, E.IsSolution (w i) := by
    intro i
    refine (TauCeti.LinearEquation.isSolution_iff E (w i)).mpr
      ⟨by dsimp [w]; fun_prop, fun z _ ↦ ?_⟩
    dsimp only [E, w]
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr i.isLt]
    simp
  have hW : TauCeti.derivWronskian w z₀ ≠ 0 := by
    rw [show w = (fun i : Fin (k + 1) ↦ fun z : ℂ ↦ z ^ (i : ℕ)) from rfl,
      TauCeti.derivWronskian_pow]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast Nat.factorial_ne_zero (i : ℕ)
  obtain ⟨a, ha, hau⟩ :=
    TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero
      (E := E) hsc hw hz₀ hW hsol
  have htransport (b : Fin (k + 1) → ℂ) :
      s.EqOn (↑ₕy) (fun z ↦ ∑ i, b i * (↑ₕ(continuationFunction h i)) z) ↔
        s.EqOn q (∑ i, b i • w i) := by
    constructor <;> intro hb z hz
    · apply (div_eq_iff (hh z hz)).mpr
      simpa [q, w, continuationFunction_apply, ofComplex_apply_of_im_pos (hupper hz),
        Finset.sum_mul, mul_assoc] using hb hz
    · calc
        (↑ₕy) z = q z * (↑ₕh) z := (div_mul_cancel₀ _ (hh z hz)).symm
        _ = (∑ i, b i • w i) z * (↑ₕh) z := by rw [hb hz]
        _ = ∑ i, b i * (↑ₕ(continuationFunction h i)) z := by
          simp [w, continuationFunction_apply, ofComplex_apply_of_im_pos (hupper hz),
            Finset.sum_mul, mul_assoc]
  exact ⟨a, (htransport a).mpr ha, fun b hb ↦ hau b ((htransport b).mp hb)⟩

end TauCeti.ModularForm.PositiveWeightPolynomialContinuation
