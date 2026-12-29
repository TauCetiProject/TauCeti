/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.LinearAlgebra.Matrix.Adjugate.UpdateCol
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# The Wronskian of a finite family of functions

For functions `f₀, …, f_{n-1} : 𝕜 → 𝕜` over a nontrivially normed field, the Wronskian at `x` is
the determinant `det (f_i^{(j)}(x))_{i, j < n}` whose row `i` lists the derivatives of `f_i` of
orders `0, …, n - 1`. This file develops the identities of the Wronskian that hold over any such
field. It also constructs the monic equation via Cramer’s rule and proves analyticity and
meromorphicity results for its coefficients. The pointwise identities include:

* multiplying every member of the family by the same function `g` multiplies the Wronskian by
  `g ^ n`;
* a family whose first member is the constant `1` has the Wronskian of the derivatives of the
  remaining members;
* consequently, near a point where `f₀` does not vanish, the Wronskian of `f₀, …, f_n` is
  `f₀ ^ (n + 1)` times the Wronskian of the derivatives of the quotients `f_{i+1} / f₀`;
* a nontrivial constant linear relation among the members near `x` forces the Wronskian to vanish
  at `x`, so a family with a nonzero Wronskian at a point is linearly independent on every
  neighborhood of that point;
* the derivative of the Wronskian of `f₀, …, f_n` is the determinant in which the derivatives of
  order `n` are replaced by those of order `n + 1`. So if every `f_i` satisfies
  `y⁽ⁿ⁺¹⁾ + c_n y⁽ⁿ⁾ + ⋯ + c₀ y = 0` at `x`, the Wronskian has derivative `-c_n W` at `x`
  (Abel's identity).

The quotient identity reduces the nonvanishing of the Wronskian of a linearly independent family
of analytic functions to a family with one member fewer; see
`TauCeti.Analysis.Analytic.Wronskian`.

## Main definitions

* `TauCeti.derivWronskian f x`: the Wronskian `det (iteratedDeriv j (f i) x)` of
  `f : Fin n → 𝕜 → 𝕜` at `x`.
* `TauCeti.wronskianMatrix f x`: the derivative matrix underlying that determinant.
* `TauCeti.wronskianCramerNumerator f j x` and `TauCeti.wronskianMonicCoefficient f j x`:
  Cramer's numerator and the resulting coefficient of the monic scalar equation determined by
  the family at points where its Wronskian is nonzero.

## Main results

* `TauCeti.derivWronskian_mul_right`: `W(f₀ g, …, f_{n-1} g) = W(f₀, …, f_{n-1}) g ^ n`.
* `TauCeti.derivWronskian_cons_one`: `W(1, f₀, …, f_{n-1}) = W(f₀', …, f_{n-1}')`.
* `TauCeti.derivWronskian_eq_pow_mul_derivWronskian_deriv_div`:
  `W(f₀, …, f_n) = f₀ ^ (n + 1) W((f₁ / f₀)', …, (f_n / f₀)')` where `f₀ ≠ 0`.
* `TauCeti.derivWronskian_eq_zero_of_sum_smul_eventuallyEq_zero`: a nontrivial linear relation
  near `x` forces `W(f)(x) = 0`.
* `TauCeti.linearIndependent_domRestrict_of_derivWronskian_ne_zero`,
  `TauCeti.linearIndependent_of_derivWronskian_ne_zero`: a nonzero Wronskian at `x` makes the
  family linearly independent on every neighborhood of `x`, and in particular on `𝕜`.
* `TauCeti.hasDerivAt_derivWronskian`: the derivative of the Wronskian.
* `TauCeti.hasDerivAt_derivWronskian_of_iteratedDeriv_add_sum_eq_zero`: Abel's identity
  `W' = -c_n W` at a point where every member satisfies a linear equation of order `n + 1`.
* `TauCeti.iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero`: every member satisfies
  the monic equation obtained from the Cramer coefficients at a nonsingular point.
* `TauCeti.iteratedDeriv_sum_smul_add_sum_wronskianMonicCoefficient_mul_eq_zero`: so does every
  constant combination of the family, when each member is `n` times differentiable there.
* `TauCeti.wronskianMonicCoefficient_eq_of_iteratedDeriv_add_sum_eq_zero`: those coefficients are
  the unique coefficients of a monic equation satisfied by the family at a nonsingular point.
* `TauCeti.analyticAt_wronskianMatrix`, `TauCeti.analyticAt_derivWronskian`,
  `TauCeti.analyticAt_wronskianCramerNumerator`, and
  `TauCeti.analyticAt_wronskianMonicCoefficient`: the matrix, determinant, numerator, and quotient
  are analytic at a point where the family is analytic over a complete field. For the quotient
  this also requires a nonzero Wronskian at the point.
* `TauCeti.meromorphicAt_wronskianMonicCoefficient`: the quotient is meromorphic wherever the
  family is analytic.

## References

* E. A. Coddington, N. Levinson, *Theory of Ordinary Differential Equations*, McGraw-Hill, 1955,
  Chapter 3 (the Wronskian of a linear equation of order `n`).
-/

public section

noncomputable section

open Matrix Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

/-- A function that is `C^(n-1)` at `x` is `C^j` at `x` for every `j < n`: the derivative orders
that occur in a Wronskian of size `n`. -/
private theorem contDiffAt_of_fin {g : 𝕜 → 𝕜} {x : 𝕜} (hg : ContDiffAt 𝕜 (n - 1 : ℕ) g x)
    (j : Fin n) : ContDiffAt 𝕜 j g x :=
  hg.of_le (by exact_mod_cast (by omega : (j : ℕ) ≤ n - 1))

/-- The Wronskian of the family `f : Fin n → 𝕜 → 𝕜` at `x`: the determinant whose entry in row `i`
and column `j` is the `j`-th derivative of `f i` at `x`. The empty family has Wronskian `1`. -/
def derivWronskian (f : Fin n → 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (of fun i j : Fin n ↦ iteratedDeriv j (f i) x).det

theorem derivWronskian_apply (f : Fin n → 𝕜 → 𝕜) (x : 𝕜) :
    derivWronskian f x = (of fun i j : Fin n ↦ iteratedDeriv j (f i) x).det :=
  (rfl)

/-- The Wronskian matrix, with functions in rows and derivative orders in columns. -/
def wronskianMatrix (f : Fin n → 𝕜 → 𝕜) (x : 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  fun i j ↦ iteratedDeriv j (f i) x

@[simp] theorem wronskianMatrix_apply (f : Fin n → 𝕜 → 𝕜) (x : 𝕜) (i j : Fin n) :
    wronskianMatrix f x i j = iteratedDeriv j (f i) x :=
  by rw [wronskianMatrix]

@[simp] theorem det_wronskianMatrix (f : Fin n → 𝕜 → 𝕜) (x : 𝕜) :
    (wronskianMatrix f x).det = derivWronskian f x := by
  rw [derivWronskian_apply]
  congr 1

/-- The determinant of the Wronskian matrix with column `j` replaced by `-f_i⁽ⁿ⁾`. -/
def wronskianCramerNumerator (f : Fin n → 𝕜 → 𝕜) (j : Fin n) (x : 𝕜) : 𝕜 :=
  ((wronskianMatrix f x).updateCol j fun i ↦ -iteratedDeriv n (f i) x).det

theorem wronskianCramerNumerator_apply (f : Fin n → 𝕜 → 𝕜) (j : Fin n) (x : 𝕜) :
    wronskianCramerNumerator f j x =
      ((wronskianMatrix f x).updateCol j fun i ↦ -iteratedDeriv n (f i) x).det :=
  by rw [wronskianCramerNumerator]

/-- The coefficient `a_j` of `y⁽ʲ⁾` in the monic equation
`y⁽ⁿ⁾ + ∑ j, a_j y⁽ʲ⁾ = 0` determined by `f` where its Wronskian is nonzero. -/
def wronskianMonicCoefficient (f : Fin n → 𝕜 → 𝕜) (j : Fin n) (x : 𝕜) : 𝕜 :=
  wronskianCramerNumerator f j x / derivWronskian f x

theorem wronskianMonicCoefficient_apply (f : Fin n → 𝕜 → 𝕜) (j : Fin n) (x : 𝕜) :
    wronskianMonicCoefficient f j x = wronskianCramerNumerator f j x / derivWronskian f x :=
  by rw [wronskianMonicCoefficient]

/-- At a point where the Wronskian is nonzero, every member of an arbitrary family satisfies the
monic scalar equation determined by Cramer's rule. -/
theorem iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero
    (f : Fin n → 𝕜 → 𝕜) (x : 𝕜) (hx : derivWronskian f x ≠ 0) (i : Fin n) :
    iteratedDeriv n (f i) x +
      ∑ j, wronskianMonicCoefficient f j x * iteratedDeriv (j : ℕ) (f i) x = 0 := by
  rw [← det_wronskianMatrix] at hx
  let W := wronskianMatrix f x
  let b : Fin n → 𝕜 := fun r ↦ -iteratedDeriv n (f r) x
  have hcramer := Matrix.sum_mul_det_updateCol_div_det W b hx i
  have hsum : ∑ j, wronskianMonicCoefficient f j x * iteratedDeriv (j : ℕ) (f i) x = b i := by
    rw [← hcramer]
    apply Finset.sum_congr rfl
    intro j _
    rw [wronskianMonicCoefficient_apply, wronskianCramerNumerator_apply, ← det_wronskianMatrix]
    simp only [W, b, wronskianMatrix_apply]
    ring
  rw [hsum]
  simp [b]

/-- At a point where the Wronskian is nonzero and every member is `n` times differentiable, every
constant combination of the family satisfies the monic scalar equation determined by Cramer's
rule. -/
theorem iteratedDeriv_sum_smul_add_sum_wronskianMonicCoefficient_mul_eq_zero
    {f : Fin n → 𝕜 → 𝕜} {x : 𝕜} (hf : ∀ i, ContDiffAt 𝕜 n (f i) x)
    (hx : derivWronskian f x ≠ 0) (c : Fin n → 𝕜) :
    iteratedDeriv n (∑ i, c i • f i) x +
      ∑ j, wronskianMonicCoefficient f j x * iteratedDeriv (j : ℕ) (∑ i, c i • f i) x = 0 := by
  have hcomb (k : ℕ) (hk : k ≤ n) :
      iteratedDeriv k (∑ i, c i • f i) x = ∑ i, c i * iteratedDeriv k (f i) x := by
    have hfk (i : Fin n) : ContDiffAt 𝕜 k (f i) x := (hf i).of_le (by exact_mod_cast hk)
    have hsmul : ∀ i ∈ (Finset.univ : Finset (Fin n)), ContDiffAt 𝕜 k (c i • f i) x :=
      fun i _ ↦ (hfk i).const_smul (c i)
    rw [iteratedDeriv_sum hsmul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_const_smul (hfk i), smul_eq_mul]
  have hcombj (j : Fin n) := hcomb j j.isLt.le
  rw [hcomb n le_rfl]
  simp only [hcombj]
  have hzero (i : Fin n) := iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero f x hx i
  calc (∑ i, c i * iteratedDeriv n (f i) x) +
        ∑ j, wronskianMonicCoefficient f j x * ∑ i, c i * iteratedDeriv (j : ℕ) (f i) x
      = ∑ i, c i * (iteratedDeriv n (f i) x +
          ∑ j, wronskianMonicCoefficient f j x * iteratedDeriv (j : ℕ) (f i) x) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by simp [hzero]

/-- Uniqueness of the coefficients of a monic scalar equation satisfied by a family with nonzero
Wronskian. -/
theorem wronskianMonicCoefficient_eq_of_iteratedDeriv_add_sum_eq_zero
    (f : Fin n → 𝕜 → 𝕜) (x : 𝕜)
    (hx : derivWronskian f x ≠ 0) (a : Fin n → 𝕜)
    (ha : ∀ i, iteratedDeriv n (f i) x +
      ∑ j, a j * iteratedDeriv (j : ℕ) (f i) x = 0) (j : Fin n) :
    wronskianMonicCoefficient f j x = a j := by
  let W := wronskianMatrix f x
  let c : Fin n → 𝕜 := fun k ↦ wronskianMonicCoefficient f k x
  let b : Fin n → 𝕜 := fun i ↦ -iteratedDeriv n (f i) x
  have hc : W.mulVec c = b := by
    funext i
    have hi := iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero f x hx i
    have hi' := eq_neg_of_add_eq_zero_right hi
    simpa [W, c, b, Matrix.mulVec, dotProduct, mul_comm] using hi'
  have ha' : W.mulVec a = b := by
    funext i
    have hi' := eq_neg_of_add_eq_zero_right (ha i)
    simpa [W, b, Matrix.mulVec, dotProduct, mul_comm] using hi'
  have hca : c = a := Matrix.mulVec_injective_of_det_ne_zero
    (by simpa [W] using hx) (hc.trans ha'.symm)
  exact congrFun hca j

section Analytic

variable [CompleteSpace 𝕜] {f : Fin n → 𝕜 → 𝕜} {x : 𝕜}

/-- The Wronskian matrix of a pointwise analytic family has analytic entries. -/
theorem analyticAt_wronskianMatrix (hf : ∀ i, AnalyticAt 𝕜 (f i) x) (i j : Fin n) :
    AnalyticAt 𝕜 (fun z ↦ (wronskianMatrix f z) i j) x := by
  simp only [wronskianMatrix_apply]
  simpa only [iteratedDeriv_eq_iterate] using (hf i).iterated_deriv (j : ℕ)

/-- The Wronskian of a pointwise analytic family is analytic. -/
theorem analyticAt_derivWronskian (hf : ∀ i, AnalyticAt 𝕜 (f i) x) :
    AnalyticAt 𝕜 (derivWronskian f) x := by
  simpa only [det_wronskianMatrix] using
    AnalyticAt.matrix_det (analyticAt_wronskianMatrix hf)

/-- Every Cramer numerator of a pointwise analytic family is analytic. -/
theorem analyticAt_wronskianCramerNumerator (hf : ∀ i, AnalyticAt 𝕜 (f i) x) (j : Fin n) :
    AnalyticAt 𝕜 (wronskianCramerNumerator f j) x := by
  rw [show wronskianCramerNumerator f j = _ from funext (wronskianCramerNumerator_apply f j)]
  refine AnalyticAt.matrix_det fun i k ↦ ?_
  by_cases hkj : k = j
  · subst k
    simp only [Matrix.updateCol_self]
    have hd : AnalyticAt 𝕜 (iteratedDeriv n (f i)) x := by
      simpa only [iteratedDeriv_eq_iterate] using (hf i).iterated_deriv n
    exact hd.fun_neg
  · simpa only [Matrix.updateCol_ne hkj] using
      analyticAt_wronskianMatrix hf i k

/-- A Cramer coefficient is analytic wherever the input family is analytic and its Wronskian
does not vanish. -/
theorem analyticAt_wronskianMonicCoefficient (hf : ∀ i, AnalyticAt 𝕜 (f i) x)
    (j : Fin n) (hx : derivWronskian f x ≠ 0) : AnalyticAt 𝕜 (wronskianMonicCoefficient f j) x := by
  rw [show wronskianMonicCoefficient f j = _ from funext (wronskianMonicCoefficient_apply f j)]
  exact (analyticAt_wronskianCramerNumerator hf j).div (analyticAt_derivWronskian hf) hx

/-- Every Cramer coefficient is meromorphic wherever the input family is analytic. -/
theorem meromorphicAt_wronskianMonicCoefficient (hf : ∀ i, AnalyticAt 𝕜 (f i) x)
    (j : Fin n) : MeromorphicAt (wronskianMonicCoefficient f j) x := by
  rw [show wronskianMonicCoefficient f j = _ from funext (wronskianMonicCoefficient_apply f j)]
  exact (analyticAt_wronskianCramerNumerator hf j).meromorphicAt.div
    (analyticAt_derivWronskian hf).meromorphicAt

end Analytic

/-- The Wronskian of the empty family is the constant `1`. -/
@[simp]
theorem derivWronskian_fin_zero (f : Fin 0 → 𝕜 → 𝕜) : derivWronskian f = 1 := by
  ext x
  simp [derivWronskian_apply]

/-- The Wronskian of a single function is the function itself. -/
@[simp]
theorem derivWronskian_fin_one (f : Fin 1 → 𝕜 → 𝕜) : derivWronskian f = f 0 := by
  ext x
  simp [derivWronskian_apply]

/-- The Wronskian of two functions is `f₀ f₁' - f₀' f₁`. -/
theorem derivWronskian_fin_two (f : Fin 2 → 𝕜 → 𝕜) (x : 𝕜) :
    derivWronskian f x = f 0 x * deriv (f 1) x - deriv (f 0) x * f 1 x := by
  simp [derivWronskian_apply, det_fin_two]

/-- The Wronskian at `x` only depends on the germs of the functions at `x`. -/
theorem derivWronskian_eq_of_eventuallyEq {f g : Fin n → 𝕜 → 𝕜} {x : 𝕜}
    (h : ∀ i, f i =ᶠ[𝓝 x] g i) : derivWronskian f x = derivWronskian g x := by
  rw [derivWronskian_apply, derivWronskian_apply]
  congr 1
  ext i j
  exact ((h i).iteratedDeriv j).eq_of_nhds

/-- Multiplying every member of a family of `C^(n-1)` functions by the same `C^(n-1)` function `g`
multiplies the Wronskian by `g ^ n`. -/
theorem derivWronskian_mul_right {f : Fin n → 𝕜 → 𝕜} {g : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ∀ i, ContDiffAt 𝕜 (n - 1 : ℕ) (f i) x) (hg : ContDiffAt 𝕜 (n - 1 : ℕ) g x) :
    derivWronskian (fun i ↦ f i * g) x = derivWronskian f x * g x ^ n := by
  -- By Leibniz's rule, the derivatives of the `f i * g` arise from those of the `f i` by an upper
  -- triangular column operation `T` with diagonal entries `g x`. Its entry `T l j` is the
  -- coefficient of the `l`-th derivative of `f i` in the `j`-th derivative of `f i * g`.
  let c : ℕ → ℕ → 𝕜 := fun l j ↦ if l ≤ j then (j.choose l : 𝕜) * iteratedDeriv (j - l) g x else 0
  let T : Matrix (Fin n) (Fin n) 𝕜 := of fun l j ↦ c l j
  have hT : T.IsUpperTriangular := fun l j hlj ↦ by
    have : ¬ l ≤ j := not_le.mpr hlj
    simp [T, c, this]
  have hmat : (of fun i j : Fin n ↦ iteratedDeriv j (f i * g) x) =
      (of fun i j : Fin n ↦ iteratedDeriv j (f i) x) * T := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, T]
    rw [iteratedDeriv_mul (contDiffAt_of_fin (hf i) j) (contDiffAt_of_fin hg j),
      Fin.sum_univ_eq_sum_range (fun l ↦ iteratedDeriv l (f i) x * c l j) n]
    refine (Finset.sum_congr rfl fun l hl ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega : (j : ℕ) + 1 ≤ n)) fun l _ hl ↦ ?_)
    · have : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      simp only [c, this, ↓reduceIte]
      ring
    · have : ¬ l ≤ j := fun h ↦ hl (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [c, this]
  rw [derivWronskian_apply, hmat, det_mul, det_of_isUpperTriangular hT, ← derivWronskian_apply]
  simp [T, c, Finset.prod_const]

/-- A family whose first member is the constant function `1` has the Wronskian of the derivatives
of its remaining members. -/
theorem derivWronskian_cons_one (f : Fin n → 𝕜 → 𝕜) :
    derivWronskian (Fin.cons 1 f : Fin (n + 1) → 𝕜 → 𝕜) =
      derivWronskian fun i ↦ deriv (f i) := by
  ext x
  rw [derivWronskian_apply, det_succ_row_zero, Fin.sum_univ_succ, derivWronskian_apply]
  have hone (j : ℕ) : iteratedDeriv (j + 1) (1 : 𝕜 → 𝕜) x = 0 := by
    simp [Pi.one_def, iteratedDeriv_const]
  simp [hone, submatrix, iteratedDeriv_succ']

/-- Dividing by the first member of a family that does not vanish at `x`: the Wronskian of `f` at
`x` is `f₀(x) ^ (n + 1)` times the Wronskian of the derivatives of the quotients `f_{i+1} / f₀`. -/
theorem derivWronskian_eq_pow_mul_derivWronskian_deriv_div {f : Fin (n + 1) → 𝕜 → 𝕜} {x : 𝕜}
    (hf : ∀ i, ContDiffAt 𝕜 n (f i) x) (h0 : f 0 x ≠ 0) :
    derivWronskian f x =
      f 0 x ^ (n + 1) * derivWronskian (fun i ↦ deriv fun y ↦ f i.succ y / f 0 y) x := by
  let e : Fin (n + 1) → 𝕜 → 𝕜 := Fin.cons 1 fun i y ↦ f i.succ y / f 0 y
  have he : ∀ i, ContDiffAt 𝕜 (n + 1 - 1 : ℕ) (e i) x := by
    refine Fin.cases ?_ fun i ↦ ?_
    · simp only [e, Fin.cons_zero, Nat.add_sub_cancel]
      exact contDiffAt_const
    · simp only [e, Fin.cons_succ, Nat.add_sub_cancel]
      exact (hf i.succ).div (hf 0) h0
  have hfe : ∀ i, f i =ᶠ[𝓝 x] e i * f 0 := by
    refine Fin.cases ?_ fun i ↦ ?_
    · simp [e]
    · filter_upwards [(hf 0).continuousAt.eventually_ne h0] with y hy
      simp [e, div_mul_cancel₀ _ hy]
  rw [derivWronskian_eq_of_eventuallyEq hfe, derivWronskian_mul_right he (by simpa using hf 0),
    derivWronskian_cons_one, mul_comm]

/-- If a nontrivial constant linear combination of the functions `f i` vanishes near `x`, and the
`f i` are `C^(n-1)` at `x`, then their Wronskian vanishes at `x`. -/
theorem derivWronskian_eq_zero_of_sum_smul_eventuallyEq_zero {f : Fin n → 𝕜 → 𝕜} {x : 𝕜}
    (hf : ∀ i, ContDiffAt 𝕜 (n - 1 : ℕ) (f i) x) {c : Fin n → 𝕜} (hc : c ≠ 0)
    (h : ∑ i, c i • f i =ᶠ[𝓝 x] 0) : derivWronskian f x = 0 := by
  rw [derivWronskian_apply, ← exists_vecMul_eq_zero_iff]
  refine ⟨c, hc, funext fun j ↦ ?_⟩
  have hsum := (h.iteratedDeriv j).eq_of_nhds
  rw [iteratedDeriv_sum (I := Finset.univ) (f := fun i ↦ c i • f i)
    fun i _ ↦ (contDiffAt_of_fin (hf i) j).const_smul (c i)] at hsum
  simpa [vecMul, dotProduct, iteratedDeriv_const_smul_field, iteratedDeriv_const] using hsum

/-- A family of `C^(n-1)` functions whose Wronskian does not vanish at `x` is linearly independent
on every neighborhood `U` of `x`. -/
theorem linearIndependent_domRestrict_of_derivWronskian_ne_zero {f : Fin n → 𝕜 → 𝕜} {x : 𝕜}
    {U : Set 𝕜} (hU : U ∈ 𝓝 x) (hf : ∀ i, ContDiffAt 𝕜 (n - 1 : ℕ) (f i) x)
    (hW : derivWronskian f x ≠ 0) : LinearIndependent 𝕜 fun i ↦ U.domRestrict (f i) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  refine hW (derivWronskian_eq_zero_of_sum_smul_eventuallyEq_zero hf
    (fun h ↦ hi (congrFun h i)) ?_)
  filter_upwards [hU] with y hy
  simpa using congrFun hc ⟨y, hy⟩

/-- A family of functions that are `C^(n-1)` at a point where their Wronskian does not vanish is
linearly independent. -/
theorem linearIndependent_of_derivWronskian_ne_zero {f : Fin n → 𝕜 → 𝕜} {x : 𝕜}
    (hf : ∀ i, ContDiffAt 𝕜 (n - 1 : ℕ) (f i) x) (hW : derivWronskian f x ≠ 0) :
    LinearIndependent 𝕜 f := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ funext_iff.mp (?_ : c = 0)
  by_contra hc0
  exact hW (derivWronskian_eq_zero_of_sum_smul_eventuallyEq_zero hf hc0 (.of_eq hc))

/-- **The derivative of the Wronskian.** If the derivatives of orders `0, …, n` of every `f i` are
differentiable at `x`, the Wronskian of `f₀, …, f_n` has at `x` the derivative obtained from
`W(f)(x)` by replacing the derivatives of order `n` with those of order `n + 1`. -/
theorem hasDerivAt_derivWronskian {f : Fin (n + 1) → 𝕜 → 𝕜} {x : 𝕜}
    (hf : ∀ i, ∀ k ≤ n, DifferentiableAt 𝕜 (iteratedDeriv k (f i)) x) :
    HasDerivAt (derivWronskian f)
      ((of fun i j : Fin (n + 1) ↦ iteratedDeriv j (f i) x).updateCol (Fin.last n)
        fun i ↦ iteratedDeriv (n + 1) (f i) x).det x := by
  -- Work with the transpose, whose row `k` lists the derivatives of order `k`, so that
  -- differentiating row `k` gives row `k + 1`.
  let B : 𝕜 → Fin (n + 1) → Fin (n + 1) → 𝕜 := fun y k l ↦ iteratedDeriv k (f l) y
  have hWB : derivWronskian f = fun y ↦ (of (B y)).det := by
    funext y
    rw [derivWronskian_apply, ← det_transpose, transpose_of]
  have hB (k l : Fin (n + 1)) : DifferentiableAt 𝕜 (fun y ↦ B y k l) x :=
    hf l k (Fin.is_le k)
  have hd : DifferentiableAt 𝕜 (fun y ↦ (of (B y)).det) x := by
    simp only [det_apply, of_apply]
    fun_prop
  have hrow (k : Fin (n + 1)) :
      (fun l ↦ fderiv 𝕜 (fun y ↦ B y k l) x 1) = fun l ↦ iteratedDeriv (k + 1) (f l) x := by
    funext l
    rw [fderiv_apply_one_eq_deriv, iteratedDeriv_succ]
  rw [hWB]
  convert hd.hasFDerivAt.hasDerivAt using 1
  simp only [fderiv_det_comp_eq_sum_updateRow B x hB, hrow, Fin.sum_univ_castSucc]
  -- Replacing row `k < n` by its derivative duplicates row `k + 1`, so those terms vanish.
  rw [Finset.sum_eq_zero fun k _ ↦ det_zero_of_row_eq (Fin.castSucc_lt_succ (i := k)).ne
      (by ext l; simp [B, updateRow_ne (Fin.castSucc_lt_succ (i := k)).ne']),
    zero_add, ← det_transpose, ← updateRow_transpose, transpose_of, Fin.val_last]

/-- **Abel's identity** at a point. If the derivatives of orders `0, …, n` of every `f i` are
differentiable at `x`, and every `f i` satisfies the linear equation
`y⁽ⁿ⁺¹⁾ + c_n y⁽ⁿ⁾ + ⋯ + c₀ y = 0` at `x`, then the Wronskian of `f₀, …, f_n` has derivative
`-c_n W(f)(x)` at `x`. -/
theorem hasDerivAt_derivWronskian_of_iteratedDeriv_add_sum_eq_zero {f : Fin (n + 1) → 𝕜 → 𝕜}
    {x : 𝕜} (hf : ∀ i, ∀ k ≤ n, DifferentiableAt 𝕜 (iteratedDeriv k (f i)) x)
    {c : Fin (n + 1) → 𝕜}
    (h : ∀ i, iteratedDeriv (n + 1) (f i) x + ∑ k, c k * iteratedDeriv k (f i) x = 0) :
    HasDerivAt (derivWronskian f) (-c (Fin.last n) * derivWronskian f x) x := by
  convert hasDerivAt_derivWronskian hf using 1
  -- The column of derivatives of order `n + 1` is the combination `-∑ c_k` of the columns.
  have hcol : (fun i ↦ iteratedDeriv (n + 1) (f i) x) = fun i ↦
      ∑ k, (-c k) • (of fun i j : Fin (n + 1) ↦ iteratedDeriv j (f i) x) i k := by
    funext i
    simp only [of_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left (h i)
  rw [hcol, det_updateCol_sum, derivWronskian_apply, smul_eq_mul]

end TauCeti
