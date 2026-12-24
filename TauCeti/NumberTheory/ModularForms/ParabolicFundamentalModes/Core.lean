/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import TauCeti.Analysis.Matrix.Exponential.Nilpotent
import TauCeti.Algebra.Ring.Commute
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Matrix.Exponential.Diagonal
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Normalized parabolic fundamental modes

This file constructs real-height fundamental modes for `A = β • 1 + N`, where `N` is nilpotent.
They solve `F'' + (k / y) F' + (2πk / y) F A - 4π² F A² = 0`. The first mode is
`E(y) = exp (-2πy A)`. A second mode is `E(y) J(y)` for a primitive `J` of the kernel
`y ^ (-k) exp (4πy A)`; it is normalized at infinity when `β.re < 0` (`JAtTop`) and at height
one otherwise (`JAtOne`). The derivative, equation and Wronskian identities are proved once for
an arbitrary such primitive. The main results include the Wronskian `y ^ (-k) • 1` and an
equivalence with height-one Cauchy data.

Derivatives of matrix-valued functions are stated entrywise, as in
`Matrix.hasDerivWithinAt_mul_of_entries`.

The reduction-of-order basis follows Bruinier–Funke §3; its Jordan-block treatment follows
Knopp–Mason §2.2.

## References

* Jan Hendrik Bruinier and Jens Funke, *On Two Geometric Theta Lifts*,
  [arXiv:math/0212286v4](https://arxiv.org/abs/math/0212286v4), §3, p. 9.
* Marvin Knopp and Geoffrey Mason, *Logarithmic vector-valued modular forms*,
  [arXiv:0910.3976v1](https://arxiv.org/abs/0910.3976v1), §2.2, Lemma 2.1,
  Theorem 2.2, and Lemma 2.3 (pp. 4–6).
-/

public section

noncomputable section

open scoped Interval
open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti
namespace ParabolicFundamentalModes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite complex square matrix, used for one parabolic exponent block. -/
abbrev Block (ι : Type*) := Matrix ι ι ℂ

/-- The matrix with semisimple part `β` and nilpotent part `N`. -/
def exponentBlock (β : ℂ) (N : Block ι) : Block ι := Matrix.scalar ι β + N

theorem exponentBlock_def (β : ℂ) (N : Block ι) :
    exponentBlock β N = Matrix.scalar ι β + N := (rfl)

/-- The explicit exponential of the block `β I + N`, truncated at a nilpotence bound. -/
def blockExp (β : ℂ) (N : Block ι) (ell : ℕ) (z : ℂ) : Block ι :=
  Complex.exp (β * z) • Matrix.expSeries N ell z

theorem blockExp_def (β : ℂ) (N : Block ι) (ell : ℕ) (z : ℂ) :
    blockExp β N ell z = Complex.exp (β * z) • Matrix.expSeries N ell z := (rfl)

/-- The explicit block formula is the matrix exponential of the exponent block. -/
theorem blockExp_eq_exp (β : ℂ) (N : Block ι) (ell : ℕ) (z : ℂ)
    (hN : N ^ ell = 0) :
    blockExp β N ell z = NormedSpace.exp (z • exponentBlock β N) := by
  rw [exponentBlock, smul_add, Matrix.exp_add_of_commute _ _
      (((Matrix.scalar_commute β (fun r ↦ Commute.all _ r) N).smul_left z).smul_right z),
    show z • Matrix.scalar ι β = Matrix.scalar ι (z * β) by
      rw [Matrix.scalar_apply, ← Matrix.diagonal_smul, Matrix.scalar_apply]
      rfl,
    Matrix.exp_scalar, ← Complex.exp_eq_exp_ℂ, ← Matrix.expSeries_eq_exp N ell z hN,
    blockExp, smul_mul_assoc, one_mul, mul_comm]

/-- The one-parameter block exponential with real rate `c`. -/
def modeExp (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ) : Block ι :=
  blockExp β N ell (c * y)

theorem modeExp_def (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ) :
    modeExp β N ell c y = blockExp β N ell (c * y) := (rfl)

/-- A mode with zero nilpotent part is a scalar exponential times the identity. -/
@[simp]
theorem modeExp_zero_right {ell : ℕ} (hell : 0 < ell) (β : ℂ) (c y : ℝ) :
    modeExp β (0 : Block ι) ell c y = Complex.exp (β * (c * y)) • (1 : Block ι) := by
  rw [modeExp_def, blockExp_def, Matrix.expSeries_zero_left hell]

/-- Under the nilpotence bound, the real-height block exponentials satisfy the additive rate
law. -/
theorem modeExp_mul (β : ℂ) (N : Block ι) (ell : ℕ) (c d y : ℝ)
    (hN : N ^ ell = 0) :
    modeExp β N ell c y * modeExp β N ell d y = modeExp β N ell (c + d) y := by
  rw [modeExp, modeExp, modeExp, blockExp, blockExp, blockExp, smul_mul_smul,
    Matrix.expSeries_mul N ell _ _ hN, ← Complex.exp_add]
  congr 2 <;> push_cast <;> ring

/-- Under the nilpotence bound, the zero-rate block mode is the identity matrix. -/
@[simp]
theorem modeExp_zero (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) : modeExp β N ell 0 y = 1 := by
  simp [modeExp, blockExp, Matrix.expSeries_eq_exp N ell 0 hN]

/-- The exponent block commutes with each member of its one-parameter exponential family: both
are polynomials in `N` up to central scalars. -/
theorem commute_exponentBlock_modeExp (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ) :
    Commute (exponentBlock β N) (modeExp β N ell c y) := by
  rw [modeExp, blockExp, Matrix.expSeries_eq_sum_div]
  refine Commute.smul_right (Commute.add_left
    (Matrix.scalar_commute β (fun r ↦ Commute.all _ r) _) ?_) _
  exact Commute.sum_right _ _ _ fun m _ ↦ (Commute.self_pow N m).smul_right _

/-- The explicit derivative of `modeExp`, before simplifying the finite nilpotent polynomial. -/
def modeExpDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ) : Block ι :=
  ∑ m ∈ Finset.range ell,
    (Complex.exp (β * ((c * y : ℝ) : ℂ)) * (β * c) *
          (((c * y : ℝ) : ℂ) ^ m / m.factorial) +
        Complex.exp (β * ((c * y : ℝ) : ℂ)) *
          (((m : ℂ) * ((c * y : ℝ) : ℂ) ^ (m - 1) * c) / m.factorial)) • N ^ m

theorem modeExpDeriv_def (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ) :
    modeExpDeriv β N ell c y = ∑ m ∈ Finset.range ell,
      (Complex.exp (β * ((c * y : ℝ) : ℂ)) * (β * c) *
            (((c * y : ℝ) : ℂ) ^ m / m.factorial) +
          Complex.exp (β * ((c * y : ℝ) : ℂ)) *
            (((m : ℂ) * ((c * y : ℝ) : ℂ) ^ (m - 1) * c) / m.factorial)) • N ^ m := (rfl)

/-- Every entry of the real-height block mode has the corresponding entry of `modeExpDeriv` as
its derivative. -/
theorem hasDerivAt_modeExp_apply (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ) (i j : ι) :
    HasDerivAt (fun t ↦ modeExp β N ell c t i j) (modeExpDeriv β N ell c y i j) y := by
  simp only [modeExp, blockExp, Matrix.expSeries_eq_sum_div, modeExpDeriv, Finset.smul_sum,
    Matrix.sum_apply, Matrix.smul_apply]
  apply HasDerivAt.fun_sum
  intro m _
  have hline := (hasDerivAt_id (y : ℂ)).const_mul (c : ℂ)
  have hcoef :=
    ((hline.const_mul β).cexp.mul
      ((hline.pow m).div_const (m.factorial : ℂ))).comp_ofReal
  simpa [smul_eq_mul, smul_smul, mul_add, mul_assoc] using hcoef.mul_const ((N ^ m) i j)

section GeneratorDerivatives

open scoped Matrix.Norms.Operator

/-- Under the nilpotence bound and the operator norm, the block mode has its generator
derivative. -/
theorem hasDerivAt_modeExp (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ)
    (hN : N ^ ell = 0) :
    HasDerivAt (modeExp β N ell c) (c • (modeExp β N ell c y * exponentBlock β N)) y := by
  have hscalar (r : ℝ) : r • exponentBlock β N = (r : ℂ) • exponentBlock β N := by
    ext i j
    simp
  have hmode (t : ℝ) : modeExp β N ell c t = NormedSpace.exp ((c * t) • exponentBlock β N) := by
    -- The operator-norm matrix topology is definitionally the entrywise topology used by
    -- `blockExp_eq_exp`.
    rw [modeExp, hscalar, Complex.ofReal_mul]
    exact blockExp_eq_exp β N ell _ hN
  have hreal := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (exponentBlock β N) (c * y)).scomp y
    ((hasDerivAt_id y).const_mul c)
  -- `hreal` is stated with the operator-norm group, module and topology instances on matrices;
  -- they agree definitionally with the entrywise instances of the statement, so `apply` unifies.
  have hmode' : HasDerivAt (modeExp β N ell c)
      ((c * 1) • (NormedSpace.exp ((c * y) • exponentBlock β N) * exponentBlock β N)) y := by
    apply hreal.congr_of_eventuallyEq
    filter_upwards with t
    exact hmode t
  rw [hmode y]
  simpa only [mul_one] using hmode'

/-- Under the nilpotence bound, every entry of the block mode has the corresponding entry of its
generator derivative. -/
theorem hasDerivAt_modeExp_generator_apply (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ)
    (hN : N ^ ell = 0) (i j : ι) :
    HasDerivAt (fun t ↦ modeExp β N ell c t i j)
      ((c • (modeExp β N ell c y * exponentBlock β N)) i j) y :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_modeExp β N ell c y hN) i) j

end GeneratorDerivatives

/-- The first fundamental block mode, given by `modeExp` at rate `-2π`. -/
def E (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  modeExp β N ell (-2 * Real.pi) y

theorem E_def (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    E β N ell y = modeExp β N ell (-2 * Real.pi) y := (rfl)

/-- The explicit entrywise derivative of the first fundamental block mode. -/
def EDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  modeExpDeriv β N ell (-2 * Real.pi) y

theorem EDeriv_def (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    EDeriv β N ell y = modeExpDeriv β N ell (-2 * Real.pi) y := (rfl)

/-- The generator form of the first derivative of the first fundamental mode. -/
def EGeneratorDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  (-2 * Real.pi) • (E β N ell y * exponentBlock β N)

theorem EGeneratorDeriv_def (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    EGeneratorDeriv β N ell y = (-2 * Real.pi) • (E β N ell y * exponentBlock β N) := (rfl)

/-- The generator form of the second derivative of the first fundamental mode. -/
def EGeneratorSecond (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  ((-2 * Real.pi) * (-2 * Real.pi)) •
    (E β N ell y * (exponentBlock β N * exponentBlock β N))

theorem EGeneratorSecond_def (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    EGeneratorSecond β N ell y = ((-2 * Real.pi) * (-2 * Real.pi)) •
      (E β N ell y * (exponentBlock β N * exponentBlock β N)) := (rfl)

/-- The matrix expression for the fixed real-height Fourier-mode differential equation. -/
def modeODE (k y : ℝ) (B F F' F'' : Block ι) : Block ι :=
  F'' + (k / y) • F' + (2 * Real.pi * k / y) • (F * B) -
    (4 * Real.pi ^ 2) • (F * (B * B))

omit [DecidableEq ι] in
theorem modeODE_def (k y : ℝ) (B F F' F'' : Block ι) :
    modeODE k y B F F' F'' = F'' + (k / y) • F' + (2 * Real.pi * k / y) • (F * B) -
      (4 * Real.pi ^ 2) • (F * (B * B)) := (rfl)

/-- The fixed-height Fourier-mode equation on column vectors. -/
def vectorModeODE (k y : ℝ) (B : Block ι) (v v' v'' : ι → ℂ) : ι → ℂ :=
  v'' + (k / y) • v' +
    (2 * Real.pi * k / y) • Matrix.mulVec B v -
      (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) v

omit [DecidableEq ι] in
theorem vectorModeODE_def (k y : ℝ) (B : Block ι) (v v' v'' : ι → ℂ) :
    vectorModeODE k y B v v' v'' = v'' + (k / y) • v' +
      (2 * Real.pi * k / y) • Matrix.mulVec B v -
        (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) v := (rfl)

omit [DecidableEq ι] in
/-- The column-vector mode expression is additive in the solution and its derivatives. -/
theorem vectorModeODE_add (k y : ℝ) (B : Block ι) (u u' u'' v v' v'' : ι → ℂ) :
    vectorModeODE k y B (u + v) (u' + v') (u'' + v'') =
      vectorModeODE k y B u u' u'' + vectorModeODE k y B v v' v'' := by
  ext i
  simp only [vectorModeODE, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_add]
  module

omit [DecidableEq ι] in
/-- Applying a commuting matrix solution to a constant column vector transports the matrix ODE
to the column-vector ODE. -/
theorem vectorModeODE_mulVec_eq (k y : ℝ) (B F F' F'' : Block ι) (v : ι → ℂ)
    (hBF : Commute B F) :
    vectorModeODE k y B (Matrix.mulVec F v) (Matrix.mulVec F' v) (Matrix.mulVec F'' v) =
      Matrix.mulVec (modeODE k y B F F' F'') v := by
  have hB2F : B * B * F = F * (B * B) := (hBF.mul_left hBF).eq
  simp only [vectorModeODE, modeODE, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec, hBF.eq, hB2F]

/-- The generator-form expressions `E`, `EGeneratorDeriv`, `EGeneratorSecond` satisfy the
algebraic identity `modeODE … = 0`, for every truncation bound. Under `N ^ ell = 0` these are
the first and second derivatives of `E` (`hasDerivAt_E_generator_apply`,
`hasDerivAt_EGeneratorDeriv_apply`), so the identity is the Fourier-mode differential equation
for `E`. -/
theorem modeODE_E_eq_zero (k y : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) :
    modeODE k y (exponentBlock β N) (E β N ell y)
      (EGeneratorDeriv β N ell y) (EGeneratorSecond β N ell y) = 0 := by
  unfold modeODE EGeneratorDeriv EGeneratorSecond
  module

/-- Every entry of the first fundamental block mode has the corresponding entry of `EDeriv` as
its derivative. -/
theorem hasDerivAt_E_apply (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) (i j : ι) :
    HasDerivAt (fun t ↦ E β N ell t i j) (EDeriv β N ell y i j) y :=
  hasDerivAt_modeExp_apply β N ell (-2 * Real.pi) y i j

/-- Under the nilpotence bound, every entry of `E` has the corresponding entry of
`EGeneratorDeriv` as its derivative. -/
theorem hasDerivAt_E_generator_apply (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) (i j : ι) :
    HasDerivAt (fun t ↦ E β N ell t i j) (EGeneratorDeriv β N ell y i j) y :=
  hasDerivAt_modeExp_generator_apply β N ell (-2 * Real.pi) y hN i j

/-- Under the nilpotence bound, the explicit finite derivative agrees with the generator form. -/
theorem EDeriv_eq_EGeneratorDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    EDeriv β N ell y = EGeneratorDeriv β N ell y := by
  ext i j
  exact (hasDerivAt_E_apply β N ell y i j).unique (hasDerivAt_E_generator_apply β N ell y hN i j)

/-- Under the nilpotence bound, every entry of `EGeneratorDeriv` has the corresponding entry of
`EGeneratorSecond` as its derivative. -/
theorem hasDerivAt_EGeneratorDeriv_apply (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) (i j : ι) :
    HasDerivAt (fun t ↦ EGeneratorDeriv β N ell t i j) (EGeneratorSecond β N ell y i j) y := by
  have h := hasDerivWithinAt_univ.mp (Matrix.hasDerivWithinAt_mul_of_entries (s := univ)
    (B' := 0) (fun i j ↦ (hasDerivAt_E_generator_apply β N ell y hN i j).hasDerivWithinAt)
    (fun i j ↦ (hasDerivAt_const y (exponentBlock β N i j)).hasDerivWithinAt) i j)
  convert h.const_mul ((-2 * Real.pi : ℝ) : ℂ) using 1
  · funext t
    simp [EGeneratorDeriv, Complex.real_smul]
  · simp only [EGeneratorDeriv, EGeneratorSecond, Complex.real_smul, Matrix.mul_zero,
      add_zero, smul_mul_assoc, Matrix.smul_apply, Complex.ofReal_mul, mul_assoc]

/-- Under the nilpotence bound, every entry of `EDeriv` has the corresponding entry of
`EGeneratorSecond` as its derivative. -/
theorem hasDerivAt_EDeriv_apply (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) (i j : ι) :
    HasDerivAt (fun t ↦ EDeriv β N ell t i j) (EGeneratorSecond β N ell y i j) y := by
  simpa only [EDeriv_eq_EGeneratorDeriv β N ell _ hN] using
    hasDerivAt_EGeneratorDeriv_apply β N ell y hN i j

/-- The block mode commutes with its explicit derivative, since both are finite polynomials in
the same nilpotent matrix up to central complex scalars. -/
theorem commute_E_EDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    Commute (E β N ell y) (EDeriv β N ell y) := by
  rw [E, EDeriv, modeExp, blockExp, Matrix.expSeries_eq_sum_div, modeExpDeriv]
  exact (Commute.sum_smul_pow N _ _ _ _).smul_left _

/-- The exponent block commutes with the first fundamental mode. -/
theorem commute_exponentBlock_E (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    Commute (exponentBlock β N) (E β N ell y) :=
  commute_exponentBlock_modeExp β N ell (-2 * Real.pi) y

/-- The scalar integrand for the one-dimensional modes. -/
def scalarKernel (k : ℝ) (β : ℂ) (y : ℝ) : ℂ :=
  y ^ (-k) • Complex.exp ((4 * Real.pi * y) * β)

/-- The scalar kernel is the power weight times the scalar exponential. -/
theorem scalarKernel_def (k : ℝ) (β : ℂ) (y : ℝ) :
    scalarKernel k β y = y ^ (-k) • Complex.exp ((4 * Real.pi * y) * β) := (rfl)

/-- The integrand whose primitive supplies the second fundamental mode. -/
def kernel (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  y ^ (-k) • modeExp β N ell (4 * Real.pi) y

theorem kernel_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    kernel k β N ell y = y ^ (-k) • modeExp β N ell (4 * Real.pi) y := (rfl)

/-- The explicit first derivative of the reduction-of-order kernel. -/
def kernelDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  ((-k) * y ^ (-k - 1)) • modeExp β N ell (4 * Real.pi) y +
    y ^ (-k) • ((4 * Real.pi) •
      (modeExp β N ell (4 * Real.pi) y * exponentBlock β N))

theorem kernelDeriv_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    kernelDeriv k β N ell y = ((-k) * y ^ (-k - 1)) • modeExp β N ell (4 * Real.pi) y +
      y ^ (-k) • ((4 * Real.pi) • (modeExp β N ell (4 * Real.pi) y * exponentBlock β N)) := (rfl)

/-- Under the nilpotence bound, at a nonzero height, every entry of the reduction-of-order kernel
has the corresponding entry of `kernelDeriv` as its derivative. -/
theorem hasDerivAt_kernel_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : y ≠ 0) (hN : N ^ ell = 0) (i j : ι) :
    HasDerivAt (fun t ↦ kernel k β N ell t i j) (kernelDeriv k β N ell y i j) y := by
  have h := (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hy)).ofReal_comp.mul
    (hasDerivAt_modeExp_generator_apply β N ell (4 * Real.pi) y hN i j)
  convert h using 1
  · funext t
    simp [kernel, Complex.real_smul]
  · simp [kernelDeriv, Complex.real_smul]

/-- The kernel with zero nilpotent part is the scalar kernel times the identity. -/
@[simp]
theorem kernel_zero_right {ell : ℕ} (hell : 0 < ell) (k : ℝ) (β : ℂ) (t : ℝ) :
    kernel k β (0 : Block ι) ell t = scalarKernel k β t • (1 : Block ι) := by
  rw [kernel_def, modeExp_zero_right hell, scalarKernel, smul_assoc]
  congr 3
  push_cast
  ring

/-- The exponent block commutes with the reduction-of-order kernel. -/
theorem commute_exponentBlock_kernel (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    Commute (exponentBlock β N) (kernel k β N ell y) :=
  (commute_exponentBlock_modeExp β N ell (4 * Real.pi) y).smul_right _

/-- At positive height, each kernel entry is a finite sum of powers times the same exponential. -/
theorem kernel_apply_eq_sum (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) {t : ℝ}
    (ht : 0 < t) (i j : ι) :
    kernel k β N ell t i j = ∑ m ∈ Finset.range ell,
      ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j) *
        ((t : ℂ) ^ (((m : ℝ) - k : ℝ) : ℂ) *
          Complex.exp ((((4 * Real.pi : ℝ) : ℂ) * β) * t)) := by
  simp only [kernel, modeExp, blockExp, Matrix.expSeries_eq_sum_div, Matrix.smul_apply,
    Matrix.sum_apply, Finset.smul_sum, smul_eq_mul, Complex.real_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Complex.ofReal_cpow ht.le, Real.rpow_sub ht, Real.rpow_natCast, Real.rpow_neg ht.le]
  push_cast
  field_simp
  ring_nf

/-- For a negative frequency, every matrix entry of the kernel is integrable on every positive
half-line. -/
theorem integrableOn_kernel_apply {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) {y : ℝ} (hy : 0 < y) (i j : ι) :
    IntegrableOn (fun t ↦ kernel k β N ell t i j) (Ioi y) := by
  have hz : 0 < (-(((4 * Real.pi : ℝ) : ℂ) * β)).re := by
    simpa using mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ m ∈ Finset.range ell,
      ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j) *
        ((t : ℂ) ^ (((m : ℝ) - k : ℝ) : ℂ) *
          Complex.exp (-(-(((4 * Real.pi : ℝ) : ℂ) * β) * t)))) (Ioi y) :=
    integrable_finsetSum _ fun m _ ↦
      (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi_of_pos _ hz hy).const_mul _
  refine hsum.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [neg_mul, neg_neg] using (kernel_apply_eq_sum k β N ell (hy.trans ht) i j).symm

/-- Every entry of the kernel is continuous at a nonzero height. -/
theorem continuousAt_kernel_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : y ≠ 0) (i j : ι) :
    ContinuousAt (fun t ↦ kernel k β N ell t i j) y := by
  have hp : ContinuousAt (fun t : ℝ ↦ ((t ^ (-k) : ℝ) : ℂ)) y :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const y (-k) (Or.inl hy))
  simpa [kernel, Complex.real_smul] using
    hp.fun_mul (hasDerivAt_modeExp_apply β N ell (4 * Real.pi) y i j).continuousAt

/-- On a positive height interval, every kernel entry is interval integrable. -/
theorem intervalIntegrable_kernel_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (i j : ι) :
    IntervalIntegrable (fun t ↦ kernel k β N ell t i j) volume 1 y := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦
    (continuousAt_kernel_apply k β N ell ?_ i j).continuousWithinAt
  rcases Set.mem_uIcc.mp hx with hx | hx
  · exact (zero_lt_one.trans_le hx.1).ne'
  · exact (hy.trans_le hx.1).ne'

/-- The first derivative `E' J + E J'` of the second mode `E J`, for a primitive `J` of the
kernel, written in terms of the value `J` of the primitive at the height `y`. -/
def secondModeDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (J : Block ι) (y : ℝ) :
    Block ι :=
  EDeriv β N ell y * J + E β N ell y * kernel k β N ell y

theorem secondModeDeriv_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (J : Block ι) (y : ℝ) :
    secondModeDeriv k β N ell J y = EDeriv β N ell y * J + E β N ell y * kernel k β N ell y :=
  (rfl)

/-- The second derivative of the second mode `E J`, for a primitive `J` of the kernel, written in
terms of the value `J` of the primitive at the height `y`. -/
def secondModeSecond (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (J : Block ι) (y : ℝ) :
    Block ι :=
  EGeneratorSecond β N ell y * J + EDeriv β N ell y * kernel k β N ell y +
    (EDeriv β N ell y * kernel k β N ell y + E β N ell y * kernelDeriv k β N ell y)

theorem secondModeSecond_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (J : Block ι) (y : ℝ) :
    secondModeSecond k β N ell J y =
      EGeneratorSecond β N ell y * J + EDeriv β N ell y * kernel k β N ell y +
        (EDeriv β N ell y * kernel k β N ell y + E β N ell y * kernelDeriv k β N ell y) := (rfl)

/-- If every entry of `J` has the corresponding entry of the kernel as its derivative, then every
entry of the second mode `E J` has the corresponding entry of `secondModeDeriv` as its
derivative. -/
theorem hasDerivAt_E_mul_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) {J : ℝ → Block ι}
    {y : ℝ} (hJ : ∀ i j, HasDerivAt (fun t ↦ J t i j) (kernel k β N ell y i j) y) (i j : ι) :
    HasDerivAt (fun t ↦ (E β N ell t * J t) i j) (secondModeDeriv k β N ell (J y) y i j) y :=
  hasDerivWithinAt_univ.mp (Matrix.hasDerivWithinAt_mul_of_entries (s := univ)
    (fun i j ↦ (hasDerivAt_E_apply β N ell y i j).hasDerivWithinAt)
    (fun i j ↦ (hJ i j).hasDerivWithinAt) i j)

/-- Under the nilpotence bound, if every entry of `J` has the corresponding entry of the kernel as
its derivative at a nonzero height, then every entry of `secondModeDeriv` along `J` has the
corresponding entry of `secondModeSecond` as its derivative. -/
theorem hasDerivAt_secondModeDeriv_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {J : ℝ → Block ι} {y : ℝ} (hy : y ≠ 0) (hN : N ^ ell = 0)
    (hJ : ∀ i j, HasDerivAt (fun t ↦ J t i j) (kernel k β N ell y i j) y) (i j : ι) :
    HasDerivAt (fun t ↦ secondModeDeriv k β N ell (J t) t i j)
      (secondModeSecond k β N ell (J y) y i j) y := by
  have h₁ := Matrix.hasDerivWithinAt_mul_of_entries (s := univ)
    (fun i j ↦ (hasDerivAt_EDeriv_apply β N ell y hN i j).hasDerivWithinAt)
    (fun i j ↦ (hJ i j).hasDerivWithinAt) i j
  have h₂ := Matrix.hasDerivWithinAt_mul_of_entries (s := univ)
    (fun i j ↦ (hasDerivAt_E_apply β N ell y i j).hasDerivWithinAt)
    (fun i j ↦ (hasDerivAt_kernel_apply k β N ell hy hN i j).hasDerivWithinAt) i j
  simp only [secondModeDeriv, secondModeSecond, Matrix.add_apply]
  exact (hasDerivWithinAt_univ.mp h₁).fun_add (hasDerivWithinAt_univ.mp h₂)

/-- At a nonzero height, the explicit mode expressions satisfy the algebraic Fourier-mode
identity under the nilpotence and commutation hypotheses. For a primitive of the kernel,
`hasDerivAt_E_mul_apply` and `hasDerivAt_secondModeDeriv_apply` identify the derivative
expressions with the actual first and second derivatives. -/
theorem modeODE_E_mul_eq_zero (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) {y : ℝ} (hy : y ≠ 0)
    (hN : N ^ ell = 0) {J : Block ι} (hJ : Commute (exponentBlock β N) J) :
    modeODE k y (exponentBlock β N) (E β N ell y * J) (secondModeDeriv k β N ell J y)
      (secondModeSecond k β N ell J y) = 0 := by
  unfold modeODE secondModeDeriv secondModeSecond
  rw [EDeriv_eq_EGeneratorDeriv β N ell y hN]
  unfold EGeneratorDeriv EGeneratorSecond kernelDeriv kernel
  have hJ2 := (hJ.mul_left hJ).eq
  have hM := (commute_exponentBlock_modeExp β N ell (4 * Real.pi) y).eq
  have hry : (-k) * y ^ (-k - 1) + (k / y) * y ^ (-k) = 0 := by
    rw [Real.rpow_sub_one hy (-k)]
    field_simp
    ring
  simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    sub_eq_add_neg, ← hJ.eq, ← hM]
  rw [← mul_assoc (exponentBlock β N) (exponentBlock β N) J, hJ2]
  calc
    _ = ((-k) * y ^ (-k - 1) + (k / y) * y ^ (-k)) •
        (E β N ell y * modeExp β N ell (4 * Real.pi) y) := by
      module
    _ = 0 := by rw [hry, zero_smul]

/-- Matrix Wronskian of two modes together with their explicit derivative matrices. -/
def matrixWronskian (F F' G G' : Block ι) : Block ι := F * G' - F' * G

omit [DecidableEq ι] in
theorem matrixWronskian_def (F F' G G' : Block ι) :
    matrixWronskian F F' G G' = F * G' - F' * G := (rfl)

/-- Under the nilpotence bound, `E(y) * E(y) * modeExp(4π)(y) = 1`. -/
theorem E_mul_E_mul_modeExp (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    E β N ell y * E β N ell y * modeExp β N ell (4 * Real.pi) y = 1 := by
  rw [E, modeExp_mul β N ell _ _ y hN, modeExp_mul β N ell _ _ y hN,
    show (-2 * Real.pi + -2 * Real.pi) + 4 * Real.pi = 0 by ring, modeExp_zero β N ell y hN]

/-- The algebraic Wronskian of the explicit mode expressions is `y ^ (-k) • 1`.
It is the Wronskian of the actual derivatives when `J` is a primitive of the kernel, by
`hasDerivAt_E_mul_apply`. -/
theorem matrixWronskian_E_mul_eq_smul_one (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (J : Block ι) (y : ℝ) (hN : N ^ ell = 0) :
    matrixWronskian (E β N ell y) (EDeriv β N ell y) (E β N ell y * J)
      (secondModeDeriv k β N ell J y) = y ^ (-k) • (1 : Block ι) := by
  have hcancel : E β N ell y * (EDeriv β N ell y * J) = EDeriv β N ell y * (E β N ell y * J) := by
    rw [← mul_assoc, (commute_E_EDeriv β N ell y).eq, mul_assoc]
  have h : matrixWronskian (E β N ell y) (EDeriv β N ell y) (E β N ell y * J)
      (secondModeDeriv k β N ell J y) = E β N ell y * E β N ell y * kernel k β N ell y := by
    simp only [matrixWronskian, secondModeDeriv]
    noncomm_ring [hcancel]
  rw [h, kernel, mul_smul_comm, E_mul_E_mul_modeExp β N ell y hN]

/-- The height-one primitive of the kernel. -/
def JAtOne (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  Matrix.of fun i j ↦ ∫ t in (1 : ℝ)..y, kernel k β N ell t i j

theorem JAtOne_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) (i j : ι) :
    JAtOne k β N ell y i j = ∫ t in (1 : ℝ)..y, kernel k β N ell t i j := (rfl)

@[simp]
theorem JAtOne_one (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) :
    JAtOne k β N ell 1 = 0 := by
  ext i j
  simp [JAtOne_apply]

/-- The exponent block commutes with the height-one primitive. -/
theorem commute_exponentBlock_JAtOne (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) :
    Commute (exponentBlock β N) (JAtOne k β N ell y) := by
  ext i j
  simp only [Matrix.mul_apply, JAtOne_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum
      fun x _ ↦ (intervalIntegrable_kernel_apply k β N ell hy x j).const_mul _,
    ← intervalIntegral.integral_finsetSum
      fun x _ ↦ (intervalIntegrable_kernel_apply k β N ell hy i x).mul_const _]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simpa [Matrix.mul_apply] using
    congrFun (congrFun (commute_exponentBlock_kernel k β N ell t).eq i) j

/-- At every positive height, every entry of the height-one primitive has the corresponding entry
of the kernel as its derivative. -/
theorem hasDerivAt_JAtOne_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ JAtOne k β N ell t i j) (kernel k β N ell y i j) y :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_kernel_apply k β N ell hy i j)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun _ hx ↦ continuousAt_kernel_apply k β N ell (ne_of_gt hx) i j) y hy)
    (continuousAt_kernel_apply k β N ell hy.ne' i j)

/-- The negative-frequency primitive of the kernel, normalized to vanish at infinity. -/
def JAtTop (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  Matrix.of fun i j ↦ -∫ t in Ioi y, kernel k β N ell t i j

theorem JAtTop_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) (i j : ι) :
    JAtTop k β N ell y i j = -∫ t in Ioi y, kernel k β N ell t i j := (rfl)

/-- The tail primitive tends to zero as the height tends to infinity. For negative frequency
this integral converges on every positive half-line by `integrableOn_kernel_apply`. -/
theorem tendsto_JAtTop_atTop (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) :
    Tendsto (JAtTop k β N ell) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa only [JAtTop_apply, Matrix.zero_apply, id_eq, neg_zero] using
    (tendsto_integral_Ioi_zero (f := fun t ↦ kernel k β N ell t i j)
      (μ := volume) tendsto_id).neg

/-- The exponent block commutes with the negative-frequency primitive. -/
theorem commute_exponentBlock_JAtTop {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) {y : ℝ} (hy : 0 < y) :
    Commute (exponentBlock β N) (JAtTop k β N ell y) := by
  ext i j
  simp only [Matrix.mul_apply, JAtTop_apply, mul_neg, neg_mul, Finset.sum_neg_distrib,
    ← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ fun x _ ↦ (integrableOn_kernel_apply hβ N ell hy x j).const_mul _,
    ← integral_finsetSum _ fun x _ ↦ (integrableOn_kernel_apply hβ N ell hy i x).mul_const _]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simpa [Matrix.mul_apply] using
    congrFun (congrFun (commute_exponentBlock_kernel k β N ell t).eq i) j

/-- For a negative frequency, at every positive height, every entry of the improper primitive has
the corresponding entry of the kernel as its derivative. -/
theorem hasDerivAt_JAtTop_apply {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) {y : ℝ} (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ JAtTop k β N ell t i j) (kernel k β N ell y i j) y := by
  simpa [JAtTop_apply] using (MeasureTheory.hasDerivAt_integral_Ioi_of_continuousOn
    (fun t ht ↦ integrableOn_kernel_apply hβ N ell ht i j)
    (fun t ht ↦ (continuousAt_kernel_apply k β N ell (ne_of_gt ht) i j).continuousWithinAt)
    hy).fun_neg

/-- The height-one normalized second fundamental mode. -/
def KAtOne (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  E β N ell y * JAtOne k β N ell y

theorem KAtOne_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    KAtOne k β N ell y = E β N ell y * JAtOne k β N ell y := (rfl)

@[simp]
theorem KAtOne_one (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) :
    KAtOne k β N ell 1 = 0 := by
  rw [KAtOne, JAtOne_one, mul_zero]

/-- The negative-frequency second fundamental mode, obtained by multiplying `E` by the
tail primitive `JAtTop`. The primitive supplies the normalization at infinity. -/
def KAtTop (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  E β N ell y * JAtTop k β N ell y

theorem KAtTop_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    KAtTop k β N ell y = E β N ell y * JAtTop k β N ell y := (rfl)

/-- The primitive used by the normalized second mode: the convergent improper primitive at
negative frequency and the height-one primitive otherwise. -/
def normalizedJ (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  if β.re < 0 then JAtTop k β N ell y else JAtOne k β N ell y

theorem normalizedJ_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    normalizedJ k β N ell y = if β.re < 0 then JAtTop k β N ell y else JAtOne k β N ell y :=
  (rfl)

@[simp]
theorem normalizedJ_of_re_neg {k : ℝ} {β : ℂ} (hβ : β.re < 0) (N : Block ι) (ell : ℕ) (y : ℝ) :
    normalizedJ k β N ell y = JAtTop k β N ell y := by
  simp [normalizedJ, hβ]

@[simp]
theorem normalizedJ_of_re_nonneg {k : ℝ} {β : ℂ} (hβ : 0 ≤ β.re) (N : Block ι) (ell : ℕ)
    (y : ℝ) : normalizedJ k β N ell y = JAtOne k β N ell y := by
  simp [normalizedJ, hβ.not_gt]

/-- At negative frequency, the normalized primitive tends to zero at infinity. -/
theorem tendsto_normalizedJ_atTop {k : ℝ} {β : ℂ} (hβ : β.re < 0) (N : Block ι) (ell : ℕ) :
    Tendsto (normalizedJ k β N ell) atTop (𝓝 0) := by
  exact (tendsto_JAtTop_atTop k β N ell).congr fun y ↦ (normalizedJ_of_re_neg hβ N ell y).symm

/-- At every positive height, every entry of `normalizedJ` has the corresponding entry of the
kernel as its derivative. -/
theorem hasDerivAt_normalizedJ_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) {y : ℝ}
    (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ normalizedJ k β N ell t i j) (kernel k β N ell y i j) y := by
  rcases lt_or_ge β.re 0 with hβ | hβ
  · simpa [hβ] using hasDerivAt_JAtTop_apply (k := k) hβ N ell hy i j
  · simpa [hβ] using hasDerivAt_JAtOne_apply k β N ell hy i j

/-- The exponent block commutes with `normalizedJ` at every positive height. -/
theorem commute_exponentBlock_normalizedJ (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) {y : ℝ}
    (hy : 0 < y) : Commute (exponentBlock β N) (normalizedJ k β N ell y) := by
  rcases lt_or_ge β.re 0 with hβ | hβ
  · simpa [hβ] using commute_exponentBlock_JAtTop (k := k) hβ N ell hy
  · simpa [hβ] using commute_exponentBlock_JAtOne k β N ell hy

/-- The second mode obtained from `normalizedJ`: the primitive tends to zero at infinity
when `β.re < 0` and vanishes at height one otherwise. -/
def normalizedK (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  E β N ell y * normalizedJ k β N ell y

/-- The explicit derivative of the normalized second mode. -/
def normalizedKDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  secondModeDeriv k β N ell (normalizedJ k β N ell y) y

/-- The explicit second derivative of the normalized second mode. -/
def normalizedKSecond (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  secondModeSecond k β N ell (normalizedJ k β N ell y) y

theorem normalizedK_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    normalizedK k β N ell y = E β N ell y * normalizedJ k β N ell y := (rfl)

theorem normalizedKDeriv_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    normalizedKDeriv k β N ell y = secondModeDeriv k β N ell (normalizedJ k β N ell y) y := (rfl)

theorem normalizedKSecond_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    normalizedKSecond k β N ell y = secondModeSecond k β N ell (normalizedJ k β N ell y) y :=
  (rfl)

@[simp]
theorem normalizedK_of_re_neg {k : ℝ} {β : ℂ} (hβ : β.re < 0) (N : Block ι) (ell : ℕ) (y : ℝ) :
    normalizedK k β N ell y = KAtTop k β N ell y := by
  rw [normalizedK, normalizedJ_of_re_neg hβ, KAtTop]

@[simp]
theorem normalizedK_of_re_nonneg {k : ℝ} {β : ℂ} (hβ : 0 ≤ β.re) (N : Block ι) (ell : ℕ)
    (y : ℝ) : normalizedK k β N ell y = KAtOne k β N ell y := by
  rw [normalizedK, normalizedJ_of_re_nonneg hβ, KAtOne]

@[simp]
theorem normalizedKDeriv_of_re_neg {k : ℝ} {β : ℂ} (hβ : β.re < 0) (N : Block ι) (ell : ℕ)
    (y : ℝ) :
    normalizedKDeriv k β N ell y = secondModeDeriv k β N ell (JAtTop k β N ell y) y := by
  rw [normalizedKDeriv, normalizedJ_of_re_neg hβ]

@[simp]
theorem normalizedKDeriv_of_re_nonneg {k : ℝ} {β : ℂ} (hβ : 0 ≤ β.re) (N : Block ι) (ell : ℕ)
    (y : ℝ) :
    normalizedKDeriv k β N ell y = secondModeDeriv k β N ell (JAtOne k β N ell y) y := by
  rw [normalizedKDeriv, normalizedJ_of_re_nonneg hβ]

@[simp]
theorem normalizedKSecond_of_re_neg {k : ℝ} {β : ℂ} (hβ : β.re < 0) (N : Block ι) (ell : ℕ)
    (y : ℝ) :
    normalizedKSecond k β N ell y = secondModeSecond k β N ell (JAtTop k β N ell y) y := by
  rw [normalizedKSecond, normalizedJ_of_re_neg hβ]

@[simp]
theorem normalizedKSecond_of_re_nonneg {k : ℝ} {β : ℂ} (hβ : 0 ≤ β.re) (N : Block ι)
    (ell : ℕ) (y : ℝ) :
    normalizedKSecond k β N ell y = secondModeSecond k β N ell (JAtOne k β N ell y) y := by
  rw [normalizedKSecond, normalizedJ_of_re_nonneg hβ]

/-- For `0 ≤ β.re`, the normalized second mode vanishes at height one. -/
theorem normalizedK_one_of_re_nonneg (k : ℝ) {β : ℂ} (hβ : 0 ≤ β.re) (N : Block ι)
    (ell : ℕ) : normalizedK k β N ell 1 = 0 := by
  rw [normalizedK_of_re_nonneg hβ, KAtOne_one]

/-- Under the nilpotence bound, the height-one derivative of the second mode with the height-one
primitive is the exponential of `2π` times the exponent block. -/
theorem secondModeDeriv_JAtOne_one (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (hN : N ^ ell = 0) :
    secondModeDeriv k β N ell (JAtOne k β N ell 1) 1 =
      NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N) := by
  rw [secondModeDeriv, JAtOne_one, mul_zero, zero_add, kernel, Real.one_rpow, one_smul, E,
    modeExp_mul β N ell _ _ 1 hN, show -2 * Real.pi + 4 * Real.pi = 2 * Real.pi by ring,
    modeExp, blockExp_eq_exp β N ell _ hN, Complex.ofReal_one, mul_one]

/-- For `0 ≤ β.re`, under the nilpotence bound, the height-one derivative of the normalized
second mode is the exponential of `2π` times the exponent block. -/
theorem normalizedKDeriv_one_of_re_nonneg (k : ℝ) {β : ℂ} (hβ : 0 ≤ β.re) (N : Block ι)
    (ell : ℕ) (hN : N ^ ell = 0) :
    normalizedKDeriv k β N ell 1 =
      NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N) := by
  rw [normalizedKDeriv_of_re_nonneg hβ, secondModeDeriv_JAtOne_one k β N ell hN]

/-- At every positive height, every entry of the normalized second mode has the corresponding
entry of `normalizedKDeriv` as its derivative. -/
theorem hasDerivAt_normalizedK_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ normalizedK k β N ell t i j) (normalizedKDeriv k β N ell y i j) y :=
  hasDerivAt_E_mul_apply k β N ell (hasDerivAt_normalizedJ_apply k β N ell hy) i j

/-- Under the nilpotence bound, at every positive height, every entry of `normalizedKDeriv` has the
corresponding entry of `normalizedKSecond` as its derivative. -/
theorem hasDerivAt_normalizedKDeriv_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) (i j : ι) :
    HasDerivAt (fun t ↦ normalizedKDeriv k β N ell t i j)
      (normalizedKSecond k β N ell y i j) y :=
  hasDerivAt_secondModeDeriv_apply k β N ell hy.ne' hN
    (hasDerivAt_normalizedJ_apply k β N ell hy) i j

/-- Under the nilpotence bound, the normalized second mode satisfies the fixed-height Fourier-mode
equation at every positive height. -/
theorem modeODE_normalizedK_eq_zero (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    modeODE k y (exponentBlock β N) (normalizedK k β N ell y)
      (normalizedKDeriv k β N ell y) (normalizedKSecond k β N ell y) = 0 :=
  modeODE_E_mul_eq_zero k β N ell hy.ne' hN (commute_exponentBlock_normalizedJ k β N ell hy)

/-- The exponent block commutes with the normalized second mode at every positive height. -/
theorem commute_exponentBlock_normalizedK (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) :
    Commute (exponentBlock β N) (normalizedK k β N ell y) :=
  (commute_exponentBlock_E β N ell y).mul_right (commute_exponentBlock_normalizedJ k β N ell hy)

/-- Under the nilpotence bound, the normalized fundamental pair has the scalar matrix Wronskian
`y ^ (-k) • 1`. -/
theorem matrixWronskian_normalizedK_eq_smul_one (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (y : ℝ) (hN : N ^ ell = 0) :
    matrixWronskian (E β N ell y) (EDeriv β N ell y) (normalizedK k β N ell y)
      (normalizedKDeriv k β N ell y) = y ^ (-k) • (1 : Block ι) :=
  matrixWronskian_E_mul_eq_smul_one k β N ell _ y hN

/-- The normalized column-vector solution with constant coefficients. -/
def normalizedVectorSolution (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (a b : ι → ℂ) (y : ℝ) : ι → ℂ :=
  Matrix.mulVec (E β N ell y) a + Matrix.mulVec (normalizedK k β N ell y) b

/-- The explicit first derivative of the normalized column-vector solution. -/
def normalizedVectorSolutionDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (a b : ι → ℂ) (y : ℝ) : ι → ℂ :=
  Matrix.mulVec (EDeriv β N ell y) a + Matrix.mulVec (normalizedKDeriv k β N ell y) b

/-- The explicit second derivative of the normalized column-vector solution. -/
def normalizedVectorSolutionSecond (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (a b : ι → ℂ) (y : ℝ) : ι → ℂ :=
  Matrix.mulVec (EGeneratorSecond β N ell y) a +
    Matrix.mulVec (normalizedKSecond k β N ell y) b

theorem normalizedVectorSolution_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (a b : ι → ℂ) (y : ℝ) :
    normalizedVectorSolution k β N ell a b y =
      Matrix.mulVec (E β N ell y) a + Matrix.mulVec (normalizedK k β N ell y) b := (rfl)

theorem normalizedVectorSolutionDeriv_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (a b : ι → ℂ) (y : ℝ) :
    normalizedVectorSolutionDeriv k β N ell a b y =
      Matrix.mulVec (EDeriv β N ell y) a + Matrix.mulVec (normalizedKDeriv k β N ell y) b := (rfl)

theorem normalizedVectorSolutionSecond_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (a b : ι → ℂ) (y : ℝ) :
    normalizedVectorSolutionSecond k β N ell a b y =
      Matrix.mulVec (EGeneratorSecond β N ell y) a +
        Matrix.mulVec (normalizedKSecond k β N ell y) b := (rfl)

/-- Constant-coefficient normalized column-vector solutions have the stated first derivative at
every positive height. -/
theorem hasDerivAt_normalizedVectorSolution (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (a b : ι → ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (normalizedVectorSolution k β N ell a b)
      (normalizedVectorSolutionDeriv k β N ell a b y) y := by
  have h₁ := Matrix.hasDerivAt_mulVec_of_entries (hasDerivAt_E_apply β N ell y)
    (hasDerivAt_const y a)
  have h₂ := Matrix.hasDerivAt_mulVec_of_entries (hasDerivAt_normalizedK_apply k β N ell hy)
    (hasDerivAt_const y b)
  rw [Matrix.mulVec_zero, add_zero] at h₁ h₂
  rw [normalizedVectorSolutionDeriv_def]
  exact (h₁.fun_add h₂).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ normalizedVectorSolution_def k β N ell a b t)

/-- Under the nilpotence bound, constant-coefficient normalized column-vector solutions have the
stated second derivative at every positive height. -/
theorem hasDerivAt_normalizedVectorSolutionDeriv (k : ℝ) (β : ℂ)
    (N : Block ι) (ell : ℕ) (a b : ι → ℂ) {y : ℝ} (hy : 0 < y)
    (hN : N ^ ell = 0) :
    HasDerivAt (normalizedVectorSolutionDeriv k β N ell a b)
      (normalizedVectorSolutionSecond k β N ell a b y) y := by
  have h₁ := Matrix.hasDerivAt_mulVec_of_entries (hasDerivAt_EDeriv_apply β N ell y hN)
    (hasDerivAt_const y a)
  have h₂ := Matrix.hasDerivAt_mulVec_of_entries
    (hasDerivAt_normalizedKDeriv_apply k β N ell hy hN) (hasDerivAt_const y b)
  rw [Matrix.mulVec_zero, add_zero] at h₁ h₂
  exact (h₁.fun_add h₂).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ normalizedVectorSolutionDeriv_def k β N ell a b t)

/-- Under the nilpotence bound, every constant-coefficient normalized column-vector combination
solves the Fourier-mode equation at every positive height. -/
theorem vectorModeODE_normalizedVectorSolution_eq_zero (k : ℝ) (β : ℂ)
    (N : Block ι) (ell : ℕ) (a b : ι → ℂ) {y : ℝ} (hy : 0 < y)
    (hN : N ^ ell = 0) :
    vectorModeODE k y (exponentBlock β N) (normalizedVectorSolution k β N ell a b y)
      (normalizedVectorSolutionDeriv k β N ell a b y)
      (normalizedVectorSolutionSecond k β N ell a b y) = 0 := by
  rw [normalizedVectorSolution, normalizedVectorSolutionDeriv, normalizedVectorSolutionSecond,
    EDeriv_eq_EGeneratorDeriv β N ell y hN, vectorModeODE_add,
    vectorModeODE_mulVec_eq _ _ _ _ _ _ _ (commute_exponentBlock_E β N ell y),
    vectorModeODE_mulVec_eq _ _ _ _ _ _ _ (commute_exponentBlock_normalizedK k β N ell hy),
    modeODE_E_eq_zero, modeODE_normalizedK_eq_zero k β N ell hy hN]
  simp

/-- Height-one value and derivative of the normalized vector solution, as a linear map of the
coefficient pair. -/
def normalizedHeightOneVectorInitialData (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) :
    ((ι → ℂ) × (ι → ℂ)) →ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)) :=
  ((Matrix.mulVecLin (E β N ell 1)).coprod (Matrix.mulVecLin (normalizedK k β N ell 1))).prod
    ((Matrix.mulVecLin (EDeriv β N ell 1)).coprod (Matrix.mulVecLin (normalizedKDeriv k β N ell 1)))

/-- The height-one data map evaluates the normalized vector solution and its derivative at
height one. -/
@[simp]
theorem normalizedHeightOneVectorInitialData_apply (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (ab : (ι → ℂ) × (ι → ℂ)) :
    normalizedHeightOneVectorInitialData k β N ell ab =
      (normalizedVectorSolution k β N ell ab.1 ab.2 1,
        normalizedVectorSolutionDeriv k β N ell ab.1 ab.2 1) := (rfl)

/-- The second normalized coefficient recovered from height-one Cauchy data. -/
def normalizedHeightOneSecondCoefficient (β : ℂ) (N : Block ι) (ell : ℕ)
    (uv : (ι → ℂ) × (ι → ℂ)) : ι → ℂ :=
  Matrix.mulVec (E β N ell 1) uv.2 - Matrix.mulVec (EDeriv β N ell 1) uv.1

theorem normalizedHeightOneSecondCoefficient_def (β : ℂ) (N : Block ι) (ell : ℕ)
    (uv : (ι → ℂ) × (ι → ℂ)) :
    normalizedHeightOneSecondCoefficient β N ell uv =
      Matrix.mulVec (E β N ell 1) uv.2 - Matrix.mulVec (EDeriv β N ell 1) uv.1 := (rfl)

/-- Recover both normalized coefficients from height-one Cauchy data. -/
def normalizedHeightOneVectorCoefficients (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (uv : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  (Matrix.mulVec
      (NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N))
      (uv.1 - Matrix.mulVec (normalizedK k β N ell 1)
        (normalizedHeightOneSecondCoefficient β N ell uv)),
    normalizedHeightOneSecondCoefficient β N ell uv)

theorem normalizedHeightOneVectorCoefficients_def (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (uv : (ι → ℂ) × (ι → ℂ)) :
    normalizedHeightOneVectorCoefficients k β N ell uv =
      (Matrix.mulVec (NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N))
        (uv.1 - Matrix.mulVec (normalizedK k β N ell 1)
          (normalizedHeightOneSecondCoefficient β N ell uv)),
      normalizedHeightOneSecondCoefficient β N ell uv) := (rfl)

/-- Under the nilpotence bound, the exponential of `2π` times the exponent block is a left
inverse to `E(1)`. -/
theorem exp_two_pi_mul_E_one (β : ℂ) (N : Block ι) (ell : ℕ)
    (hN : N ^ ell = 0) :
    NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N) * E β N ell 1 = 1 := by
  have hb : blockExp β N ell ((2 * Real.pi : ℝ) : ℂ) = modeExp β N ell (2 * Real.pi) 1 := by
    rw [modeExp_def, Complex.ofReal_one, mul_one]
  rw [← blockExp_eq_exp β N ell _ hN, hb, E, modeExp_mul β N ell _ _ 1 hN,
    show 2 * Real.pi + -2 * Real.pi = 0 by ring, modeExp_zero β N ell 1 hN]

/-- Under the nilpotence bound, recovering normalized coefficients is a left inverse to taking
height-one data. -/
theorem normalizedHeightOneVectorCoefficients_leftInverse (k : ℝ) (β : ℂ)
    (N : Block ι) (ell : ℕ) (hN : N ^ ell = 0) :
    Function.LeftInverse (normalizedHeightOneVectorCoefficients k β N ell)
      (normalizedHeightOneVectorInitialData k β N ell) := by
  rintro ⟨a, b⟩
  have hW : E β N ell 1 * normalizedKDeriv k β N ell 1 -
      EDeriv β N ell 1 * normalizedK k β N ell 1 = 1 := by
    simpa [matrixWronskian] using matrixWronskian_normalizedK_eq_smul_one k β N ell 1 hN
  -- The Wronskian recovers the second coefficient.
  have hb : normalizedHeightOneSecondCoefficient β N ell
      (normalizedHeightOneVectorInitialData k β N ell (a, b)) = b := by
    simp only [normalizedHeightOneSecondCoefficient, normalizedHeightOneVectorInitialData_apply,
      normalizedVectorSolution, normalizedVectorSolutionDeriv, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, (commute_E_EDeriv β N ell 1).eq]
    rw [add_sub_add_left_eq_sub, ← Matrix.sub_mulVec, hW, Matrix.one_mulVec]
  simp only [normalizedHeightOneVectorCoefficients, hb, Prod.mk.injEq, and_true]
  rw [normalizedHeightOneVectorInitialData_apply, normalizedVectorSolution, add_sub_cancel_right,
    Matrix.mulVec_mulVec, exp_two_pi_mul_E_one β N ell hN, Matrix.one_mulVec]

/-- Under the nilpotence bound, recovering normalized coefficients is a right inverse to taking
height-one data. -/
theorem normalizedHeightOneVectorCoefficients_rightInverse (k : ℝ) (β : ℂ)
    (N : Block ι) (ell : ℕ) (hN : N ^ ell = 0) :
    Function.RightInverse (normalizedHeightOneVectorCoefficients k β N ell)
      (normalizedHeightOneVectorInitialData k β N ell) := by
  have hleft := normalizedHeightOneVectorCoefficients_leftInverse k β N ell hN
  exact hleft.rightInverse_of_surjective (LinearMap.surjective_of_injective hleft.injective)

/-- Under the nilpotence bound, normalized coefficients and height-one Cauchy data are
linearly equivalent over `ℂ`. -/
def normalizedHeightOneVectorInitialDataEquiv (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (hN : N ^ ell = 0) :
    ((ι → ℂ) × (ι → ℂ)) ≃ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)) where
  __ := normalizedHeightOneVectorInitialData k β N ell
  invFun := normalizedHeightOneVectorCoefficients k β N ell
  left_inv := normalizedHeightOneVectorCoefficients_leftInverse k β N ell hN
  right_inv := normalizedHeightOneVectorCoefficients_rightInverse k β N ell hN

@[simp]
theorem normalizedHeightOneVectorInitialDataEquiv_apply (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (hN : N ^ ell = 0) (ab : (ι → ℂ) × (ι → ℂ)) :
    normalizedHeightOneVectorInitialDataEquiv k β N ell hN ab =
      normalizedHeightOneVectorInitialData k β N ell ab := (rfl)

@[simp]
theorem normalizedHeightOneVectorInitialDataEquiv_symm_apply (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (hN : N ^ ell = 0) (uv : (ι → ℂ) × (ι → ℂ)) :
    (normalizedHeightOneVectorInitialDataEquiv k β N ell hN).symm uv =
      normalizedHeightOneVectorCoefficients k β N ell uv := (rfl)

/-- Under the nilpotence bound, a normalized vector solution has unique constant coefficients once
its height-one value and derivative are fixed. -/
theorem normalizedVectorSolution_coefficients_unique (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (hN : N ^ ell = 0) (a b c d : ι → ℂ)
    (hvalue : normalizedVectorSolution k β N ell a b 1 =
      normalizedVectorSolution k β N ell c d 1)
    (hderiv : normalizedVectorSolutionDeriv k β N ell a b 1 =
      normalizedVectorSolutionDeriv k β N ell c d 1) : (a, b) = (c, d) :=
  (normalizedHeightOneVectorCoefficients_leftInverse k β N ell hN).injective
    (by simp [hvalue, hderiv])

end ParabolicFundamentalModes
end TauCeti
