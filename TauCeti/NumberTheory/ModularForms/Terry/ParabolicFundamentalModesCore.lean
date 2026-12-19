/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Normalized parabolic fundamental modes

This file constructs real-height fundamental modes for `A = β • 1 + N`, where `N` is nilpotent.
They solve `F'' + (k / y) F' + (2πk / y) F A - 4π² F A² = 0`. The second mode is
normalized at infinity when `β.re < 0` and at height one otherwise. The main results include the
Wronskian `y ^ (-k) • 1` and an equivalence with height-one Cauchy data.

The reduction-of-order basis follows Bruinier–Funke §3; its Jordan-block treatment follows
Knopp–Mason §2.2.

## References

* Jan Hendrik Bruinier and Jens Funke, *On Two Geometric Theta Lifts*,
  [arXiv:math/0212286v4](https://arxiv.org/abs/math/0212286v4), §3, p. 9.
* Marvin Knopp and Geoffrey Mason, *Logarithmic vector-valued modular forms*,
  [arXiv:0910.3976v1](https://arxiv.org/abs/0910.3976v1), §2.2, Lemma 2.1,
  Theorem 2.2, and Lemma 2.3 (pp. 4–6).
-/

@[expose] public section

noncomputable section

open scoped Interval
open MeasureTheory Set

namespace TauCeti
namespace ParabolicFundamentalModes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- A finite complex square matrix, used for one parabolic exponent block. -/
abbrev Block (ι : Type*) := Matrix ι ι ℂ
/-- Entrywise differentiability for matrix-valued functions of a real variable. -/
def HasMatrixDerivAt (f : ℝ → Block ι) (f' : Block ι) (y : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t ↦ f t i j) (f' i j) y
/-- Entrywise differentiability for column-vector-valued functions of a real variable. -/
def HasVectorDerivAt (f : ℝ → (ι → ℂ)) (f' : ι → ℂ) (y : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun t ↦ f t i) (f' i) y
private theorem complexNormedAddCommGroup_eq :
    (inferInstance : NormedAddCommGroup ℂ).toAddCommGroup = Complex.addCommGroup :=
  rfl
private theorem complexNormedFieldAddCommGroup_eq :
    (inferInstance : NormedField ℂ).toNormedCommRing.toAddCommGroup = Complex.addCommGroup :=
  rfl
private theorem complexRealNormedAlgebraModule_eq :
    (inferInstance : NormedAlgebra ℝ ℂ).toNormedSpace.toModule =
      instInnerProductSpaceRealComplex.toModule :=
  rfl
omit [DecidableEq ι] in
/-- The entrywise derivative obeys the matrix product rule. -/
theorem HasMatrixDerivAt.mul {f g : ℝ → Block ι} {f' g' : Block ι} {y : ℝ}
    (hf : HasMatrixDerivAt f f' y) (hg : HasMatrixDerivAt g g' y) :
    HasMatrixDerivAt (fun t ↦ f t * g t) (f' * g y + f y * g') y := by
  classical
  intro i j
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun x _ ↦ (hf i x).mul (hg x j)))
omit [Fintype ι] [DecidableEq ι] in
/-- The entrywise derivative obeys the sum rule. -/
theorem HasMatrixDerivAt.add {f g : ℝ → Block ι} {f' g' : Block ι} {y : ℝ}
    (hf : HasMatrixDerivAt f f' y) (hg : HasMatrixDerivAt g g' y) :
    HasMatrixDerivAt (fun t ↦ f t + g t) (f' + g') y := by
  intro i j
  have h := (hf i j).add (hg i j)
  simp only [complexNormedAddCommGroup_eq] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  rfl
omit [DecidableEq ι] in
/-- Applying a differentiable matrix family to a constant column vector preserves its
entrywise derivative. -/
theorem HasMatrixDerivAt.mulVec_const {f : ℝ → Block ι} {f' : Block ι} {y : ℝ}
    (hf : HasMatrixDerivAt f f' y) (v : ι → ℂ) :
    HasVectorDerivAt (fun t ↦ Matrix.mulVec (f t) v) (Matrix.mulVec f' v) y := by
  classical
  intro i
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ ↦ (hf i j).mul_const (v j))
  simp only [complexNormedAddCommGroup_eq] at h
  change HasDerivAt
    (fun t ↦ ∑ j, f t i j * v j)
    (∑ j, f' i j * v j) y
  exact h
omit [Fintype ι] [DecidableEq ι] in
/-- The entrywise derivative of vector-valued functions obeys the sum rule. -/
theorem HasVectorDerivAt.add {f g : ℝ → (ι → ℂ)} {f' g' : ι → ℂ} {y : ℝ}
    (hf : HasVectorDerivAt f f' y) (hg : HasVectorDerivAt g g' y) :
    HasVectorDerivAt (fun t ↦ f t + g t) (f' + g') y := by
  intro i
  have h := (hf i).add (hg i)
  simp only [complexNormedAddCommGroup_eq] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  rfl
/-- The matrix with semisimple part `β` and nilpotent part `N`. -/
def exponentBlock (β : ℂ) (N : Block ι) : Block ι := Matrix.scalar ι β + N
/-- The finite exponential polynomial of a nilpotent matrix. The parameter `ell` is an explicit
nilpotence bound; exact exponential identities assume `N ^ ell = 0`. -/
def nilpotentExp (N : Block ι) (ell : ℕ) (z : ℂ) : Block ι :=
  ∑ m ∈ Finset.range ell, (z ^ m / m.factorial) • N ^ m
/-- For an explicit nilpotence bound, the finite polynomial is the matrix exponential. -/
theorem nilpotentExp_eq_exp (N : Block ι) (ell : ℕ) (z : ℂ) (hN : N ^ ell = 0) :
    nilpotentExp N ell z = NormedSpace.exp (z • N) := by
  open scoped Matrix.Norms.Operator in
    rw [NormedSpace.exp_eq_tsum ℂ]
    change nilpotentExp N ell z =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (z • N) ^ n
    rw [tsum_eq_sum (s := Finset.range ell)]
    · apply Finset.sum_congr rfl
      intro n _
      rw [smul_pow]
      simp [smul_smul, div_eq_mul_inv, mul_comm]
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      rw [smul_pow, pow_eq_zero_of_le hn hN, smul_zero, smul_zero]
/-- Finite nilpotent exponentials satisfy the additive one-parameter group law. -/
theorem nilpotentExp_mul (N : Block ι) (ell : ℕ) (z w : ℂ) (hN : N ^ ell = 0) :
    nilpotentExp N ell z * nilpotentExp N ell w = nilpotentExp N ell (z + w) := by
  open scoped Matrix.Norms.Operator in
    rw [nilpotentExp_eq_exp N ell z hN, nilpotentExp_eq_exp N ell w hN,
      nilpotentExp_eq_exp N ell (z + w) hN, add_smul]
    exact (NormedSpace.exp_add_of_commute
      (((Commute.refl N).smul_left z).smul_right w)).symm
/-- Any two finite scalar polynomials in the same matrix commute. -/
theorem commute_sum_smul_pow (N : Block ι) (s t : Finset ℕ) (a b : ℕ → ℂ) :
    Commute (∑ m ∈ s, a m • N ^ m) (∑ n ∈ t, b n • N ^ n) := by
  apply Commute.sum_left
  intro m _
  apply Commute.sum_right
  intro n _
  exact ((Commute.pow_pow_self N m n).smul_left (a m)).smul_right (b n)
/-- The entrywise derivative of the finite nilpotent exponential along the real line `z = c y`. -/
def nilpotentExpDeriv (N : Block ι) (ell : ℕ) (c y : ℝ) : Block ι :=
  ∑ m ∈ Finset.range ell,
    (((m : ℂ) * ((c * y : ℝ) : ℂ) ^ (m - 1) * c) / m.factorial) • N ^ m
/-- The explicit finite nilpotent exponential has the expected termwise real derivative. -/
theorem hasMatrixDerivAt_nilpotentExp (N : Block ι) (ell : ℕ) (c y : ℝ) :
    HasMatrixDerivAt (fun t ↦ nilpotentExp N ell ((c * t : ℝ) : ℂ))
      (nilpotentExpDeriv N ell c y) y := by
  classical
  intro i j
  simp only [nilpotentExp, nilpotentExpDeriv, Matrix.sum_apply, Matrix.smul_apply]
  apply HasDerivAt.fun_sum
  intro m _
  simpa [smul_eq_mul, mul_assoc] using
    (((((hasDerivAt_id y).const_mul c).ofReal_comp.pow m).div_const
      (m.factorial : ℂ)).mul_const ((N ^ m) i j))
/-- The explicit exponential of the block `β I + N`, truncated at a nilpotence bound. -/
def blockExp (β : ℂ) (N : Block ι) (ell : ℕ) (z : ℂ) : Block ι :=
  Complex.exp (β * z) • nilpotentExp N ell z
/-- The exponential of a scalar matrix is the corresponding scalar exponential. -/
theorem exp_smul_scalar (β z : ℂ) :
    NormedSpace.exp (z • Matrix.scalar ι β) =
      Complex.exp (z * β) • (1 : Block ι) := by
  open scoped Matrix.Norms.Operator in
    have hscalar : z • Matrix.scalar ι β = Matrix.diagonal (fun _ ↦ z * β) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply, hij]
    rw [hscalar, Matrix.exp_diagonal, Complex.exp_eq_exp_ℂ]
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
/-- The explicit block formula is the matrix exponential of the exponent block. -/
theorem blockExp_eq_exp (β : ℂ) (N : Block ι) (ell : ℕ) (z : ℂ)
    (hN : N ^ ell = 0) :
    blockExp β N ell z = NormedSpace.exp (z • exponentBlock β N) := by
  open scoped Matrix.Norms.Operator in
    rw [exponentBlock, smul_add, Matrix.exp_add_of_commute]
    · rw [exp_smul_scalar, ← nilpotentExp_eq_exp N ell z hN]
      simp only [blockExp, smul_mul_assoc, one_mul]
      congr 2
      ring
    · exact ((Matrix.scalar_commute β (fun r ↦ Commute.all _ r) N).smul_left z).smul_right z
/-- The one-parameter block exponential with real rate `c`. -/
def modeExp (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ) : Block ι :=
  blockExp β N ell (c * y)
/-- The real-height block exponentials satisfy the additive rate law. -/
theorem modeExp_mul (β : ℂ) (N : Block ι) (ell : ℕ) (c d y : ℝ)
    (hN : N ^ ell = 0) :
    modeExp β N ell c y * modeExp β N ell d y = modeExp β N ell (c + d) y := by
  unfold modeExp blockExp
  rw [smul_mul_smul, nilpotentExp_mul N ell _ _ hN, ← Complex.exp_add]
  congr 2 <;> push_cast <;> ring
/-- The exponent block commutes with each member of its one-parameter exponential family. -/
theorem commute_exponentBlock_modeExp (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ)
    (hN : N ^ ell = 0) :
    Commute (exponentBlock β N) (modeExp β N ell c y) := by
  open scoped Matrix.Norms.Operator in
    rw [modeExp, blockExp_eq_exp β N ell _ hN]
    have h : Commute (exponentBlock β N)
        (((c * y : ℝ) : ℂ) • exponentBlock β N) :=
      (Commute.refl (exponentBlock β N)).smul_right _
    convert h.exp_right using 1
    push_cast
    rfl
omit [DecidableEq ι] in
private theorem operatorTopology_eq_entrywise :
    (((Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℂ)).toPseudoMetricSpace
        ).toUniformSpace).toTopologicalSpace =
      instTopologicalSpaceMatrix :=
  rfl
omit [DecidableEq ι] in
private theorem operatorAddCommGroup_eq_entrywise :
    (Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℂ)).toAddCommGroup =
      Matrix.addCommGroup :=
  rfl
omit [DecidableEq ι] in
private theorem operatorModule_eq_entrywise :
    (Matrix.linftyOpNormedSpace (m := ι) (n := ι) (R := ℝ) (α := ℂ)).toModule =
      Matrix.module :=
  rfl
section GeneratorDerivatives
open scoped Matrix.Norms.Operator
/-- As a normed-space-valued function, the block mode has its generator derivative. -/
theorem hasDerivAt_modeExp_matrix (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ)
    (hN : N ^ ell = 0) :
    HasDerivAt (modeExp β N ell c)
      (c • (modeExp β N ell c y * exponentBlock β N)) y := by
  have hscalar (r : ℝ) :
      r • exponentBlock β N = (r : ℂ) • exponentBlock β N := by
    ext i j
    simp
  have hbase :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) (exponentBlock β N) (c * y)
  have hreal := hbase.scomp y ((hasDerivAt_id y).const_mul c)
  have hmode :
      HasDerivAt (modeExp β N ell c)
        ((c * 1) • (NormedSpace.exp ((c * y) • exponentBlock β N) *
          exponentBlock β N)) y := by
    apply hreal.congr_of_eventuallyEq
    filter_upwards with t
    change modeExp β N ell c t =
      NormedSpace.exp ((c * t) • exponentBlock β N)
    rw [modeExp, blockExp_eq_exp β N ell _ hN]
    rw [hscalar]
    push_cast
    rfl
  apply hmode.congr_deriv
  simp only [mul_one]
  rw [modeExp, blockExp_eq_exp β N ell _ hN]
  rw [hscalar]
  push_cast
  rfl
/-- The generator derivative of a block mode is itself differentiable, with the expected
generator square. -/
theorem hasDerivAt_modeExp_generatorDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ)
    (hN : N ^ ell = 0) :
    HasDerivAt (fun t ↦ c • (modeExp β N ell c t * exponentBlock β N))
      ((c * c) • (modeExp β N ell c y *
        (exponentBlock β N * exponentBlock β N))) y := by
  have h := (hasDerivAt_modeExp_matrix β N ell c y hN).mul_const (exponentBlock β N)
  have h' := h.const_smul c
  simp only [smul_mul_assoc, smul_smul, mul_assoc] at h'
  have h'' :
      HasDerivAt (c • fun t ↦ modeExp β N ell c t * exponentBlock β N)
        ((c * c) • (modeExp β N ell c y *
          (exponentBlock β N * exponentBlock β N))) y := by
    simpa only [operatorTopology_eq_entrywise, operatorAddCommGroup_eq_entrywise,
      operatorModule_eq_entrywise] using h'
  apply h''.congr_of_eventuallyEq
  filter_upwards with t
  rfl
/-- The generator derivative also holds entrywise. -/
theorem hasMatrixDerivAt_modeExp_generator (β : ℂ) (N : Block ι) (ell : ℕ)
    (c y : ℝ) (hN : N ^ ell = 0) :
    HasMatrixDerivAt (modeExp β N ell c)
      (c • (modeExp β N ell c y * exponentBlock β N)) y := by
  intro i j
  exact hasDerivAt_pi.mp
    (hasDerivAt_pi.mp (hasDerivAt_modeExp_matrix β N ell c y hN) i) j
/-- The zero-rate block mode is the identity matrix. -/
@[simp]
theorem modeExp_zero (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) : modeExp β N ell 0 y = 1 := by
  open scoped Matrix.Norms.Operator in
    simp [modeExp, blockExp, nilpotentExp_eq_exp N ell 0 hN]
/-- The explicit derivative of `modeExp`, before simplifying the finite nilpotent polynomial. -/
def modeExpDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ) : Block ι :=
  ∑ m ∈ Finset.range ell,
    (Complex.exp (β * ((c * y : ℝ) : ℂ)) * (β * c) *
          (((c * y : ℝ) : ℂ) ^ m / m.factorial) +
        Complex.exp (β * ((c * y : ℝ) : ℂ)) *
          (((m : ℂ) * ((c * y : ℝ) : ℂ) ^ (m - 1) * c) / m.factorial)) • N ^ m
/-- The real-height block mode has the explicit finite derivative `modeExpDeriv`. -/
theorem hasMatrixDerivAt_modeExp (β : ℂ) (N : Block ι) (ell : ℕ) (c y : ℝ) :
    HasMatrixDerivAt (modeExp β N ell c) (modeExpDeriv β N ell c y) y := by
  classical
  intro i j
  simp only [modeExp, blockExp, nilpotentExp, modeExpDeriv, Finset.smul_sum,
    Matrix.sum_apply, Matrix.smul_apply]
  apply HasDerivAt.fun_sum
  intro m _
  have hline := (hasDerivAt_id (y : ℂ)).const_mul (c : ℂ)
  have hcoef :=
    ((hline.const_mul β).cexp.mul
      ((hline.pow m).div_const (m.factorial : ℂ))).comp_ofReal
  simpa [smul_eq_mul, smul_smul, mul_add, mul_assoc] using hcoef.mul_const ((N ^ m) i j)
/-- The first fundamental block mode, given by `modeExp` at rate `-2π`. -/
def E (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  modeExp β N ell (-2 * Real.pi) y
/-- The explicit entrywise derivative of the first fundamental block mode. -/
def EDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  modeExpDeriv β N ell (-2 * Real.pi) y
/-- The generator form of the first derivative of the first fundamental mode. -/
def EGeneratorDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  (-2 * Real.pi) • (E β N ell y * exponentBlock β N)
/-- The generator form of the second derivative of the first fundamental mode. -/
def EGeneratorSecond (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  ((-2 * Real.pi) * (-2 * Real.pi)) •
    (E β N ell y * (exponentBlock β N * exponentBlock β N))
open scoped Matrix.Norms.Operator in
/-- The first block mode has its generator derivative as a normed-space-valued function. -/
theorem hasDerivAt_E_generator (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    HasDerivAt (E β N ell) (EGeneratorDeriv β N ell y) y := by
  exact hasDerivAt_modeExp_matrix β N ell (-2 * Real.pi) y hN
open scoped Matrix.Norms.Operator in
/-- The generator derivative of the first mode has the stated second derivative. -/
theorem hasDerivAt_E_generatorDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    HasDerivAt (EGeneratorDeriv β N ell) (EGeneratorSecond β N ell y) y := by
  exact hasDerivAt_modeExp_generatorDeriv β N ell (-2 * Real.pi) y hN
end GeneratorDerivatives
/-- The matrix expression for the fixed real-height Fourier-mode differential equation. -/
def modeODE (k y : ℝ) (B F F' F'' : Block ι) : Block ι :=
  F'' + (k / y) • F' + (2 * Real.pi * k / y) • (F * B) -
    (4 * Real.pi ^ 2) • (F * (B * B))
/-- The fixed-height Fourier-mode equation on column vectors. -/
def vectorModeODE (k y : ℝ) (B : Block ι) (v v' v'' : ι → ℂ) : ι → ℂ :=
  v'' + (k / y) • v' +
    (2 * Real.pi * k / y) • Matrix.mulVec B v -
      (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) v
omit [DecidableEq ι] in
/-- Applying a commuting matrix solution to a constant column vector transports the matrix ODE
to the column-vector ODE. -/
theorem vectorModeODE_mulVec_eq (k y : ℝ) (B F F' F'' : Block ι) (v : ι → ℂ)
    (hBF : Commute B F) :
    vectorModeODE k y B (Matrix.mulVec F v) (Matrix.mulVec F' v) (Matrix.mulVec F'' v) =
      Matrix.mulVec (modeODE k y B F F' F'') v := by
  have hB2F : B * B * F = F * (B * B) := by
    calc
      B * B * F = B * (B * F) := mul_assoc _ _ _
      _ = B * (F * B) := by rw [hBF.eq]
      _ = (B * F) * B := (mul_assoc _ _ _).symm
      _ = (F * B) * B := by rw [hBF.eq]
      _ = F * (B * B) := mul_assoc _ _ _
  have hBFv : Matrix.mulVec B (Matrix.mulVec F v) = Matrix.mulVec (F * B) v := by
    rw [Matrix.mulVec_mulVec, hBF.eq]
  have hB2Fv : Matrix.mulVec (B * B) (Matrix.mulVec F v) =
      Matrix.mulVec (F * (B * B)) v := by
    rw [Matrix.mulVec_mulVec, hB2F]
  unfold vectorModeODE modeODE
  rw [hBFv, hB2Fv]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
/-- The first fundamental mode satisfies the exact Fourier-mode equation. -/
theorem modeODE_E_eq_zero (k y : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) :
    modeODE k y (exponentBlock β N) (E β N ell y)
      (EGeneratorDeriv β N ell y) (EGeneratorSecond β N ell y) = 0 := by
  unfold modeODE EGeneratorDeriv EGeneratorSecond
  module
/-- The first fundamental block mode has derivative `EDeriv`. -/
theorem hasMatrixDerivAt_E (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    HasMatrixDerivAt (E β N ell) (EDeriv β N ell y) y := by
  exact hasMatrixDerivAt_modeExp β N ell (-2 * Real.pi) y
/-- The normed-space generator derivative gives the same derivative entrywise. -/
theorem hasMatrixDerivAt_E_generator (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    HasMatrixDerivAt (E β N ell) (EGeneratorDeriv β N ell y) y := by
  intro i j
  exact hasDerivAt_pi.mp
    (hasDerivAt_pi.mp (hasDerivAt_E_generator β N ell y hN) i) j
/-- The explicit finite derivative agrees with the generator form. -/
theorem EDeriv_eq_EGeneratorDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    EDeriv β N ell y = EGeneratorDeriv β N ell y := by
  ext i j
  exact (hasMatrixDerivAt_E β N ell y i j).unique
    (hasMatrixDerivAt_E_generator β N ell y hN i j)
/-- The explicit first derivative of the first fundamental mode has the generator-form second
derivative. -/
theorem hasMatrixDerivAt_EDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    HasMatrixDerivAt (EDeriv β N ell) (EGeneratorSecond β N ell y) y := by
  intro i j
  have h := hasDerivAt_pi.mp
    (hasDerivAt_pi.mp (hasDerivAt_E_generatorDeriv β N ell y hN) i) j
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  rw [EDeriv_eq_EGeneratorDeriv β N ell t hN]
/-- The block mode commutes with its explicit derivative, since both are finite polynomials in
the same nilpotent matrix up to central complex scalars. -/
theorem commute_E_EDeriv (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    Commute (E β N ell y) (EDeriv β N ell y) := by
  unfold E EDeriv modeExp blockExp nilpotentExp modeExpDeriv
  apply Commute.smul_left
  exact commute_sum_smul_pow N (Finset.range ell) (Finset.range ell) _ _
/-- The integrand whose primitive supplies the second fundamental mode. -/
def kernel (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  y ^ (-k) • modeExp β N ell (4 * Real.pi) y
/-- The explicit first derivative of the reduction-of-order kernel. -/
def kernelDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  ((-k) * y ^ (-k - 1)) • modeExp β N ell (4 * Real.pi) y +
    y ^ (-k) • ((4 * Real.pi) •
      (modeExp β N ell (4 * Real.pi) y * exponentBlock β N))
/-- On positive heights, the reduction-of-order kernel has the stated entrywise derivative. -/
theorem hasMatrixDerivAt_kernel (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    HasMatrixDerivAt (kernel k β N ell) (kernelDeriv k β N ell y) y := by
  intro i j
  have hp := (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hy.ne')).ofReal_comp
  have hm := hasMatrixDerivAt_modeExp_generator β N ell (4 * Real.pi) y hN i j
  have h := hp.mul hm
  simp only [complexNormedFieldAddCommGroup_eq, complexRealNormedAlgebraModule_eq] at h
  have h' : HasDerivAt
      ((fun t : ℝ ↦ ((t ^ (-k) : ℝ) : ℂ)) *
        (fun t ↦ modeExp β N ell (4 * Real.pi) t i j))
      (kernelDeriv k β N ell y i j) y := by
    simpa [kernelDeriv, Matrix.add_apply, Matrix.smul_apply,
      RCLike.real_smul_eq_coe_mul, complexNormedAddCommGroup_eq] using h
  change HasDerivAt
    (fun t ↦ ((t ^ (-k) : ℝ) : ℂ) * modeExp β N ell (4 * Real.pi) t i j) _ y
  apply h'.congr_of_eventuallyEq
  filter_upwards with t
  rfl
/-- The exponent block commutes with the reduction-of-order kernel. -/
theorem commute_exponentBlock_kernel (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (y : ℝ) (hN : N ^ ell = 0) :
    Commute (exponentBlock β N) (kernel k β N ell y) := by
  exact (commute_exponentBlock_modeExp β N ell (4 * Real.pi) y hN).smul_right _
/-- On a positive half-line, every real power remains integrable after multiplication by a
strictly decaying real exponential. -/
theorem integrableOn_exp_neg_mul_rpow_Ici (a b : ℝ) {y : ℝ} (hy : 0 < y) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t) * t ^ a) (Ici y) := by
  apply integrableOn_exp_neg_mul_of_isBigO_exp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ a) (Ici y) := by
      intro t ht
      exact (Real.continuousAt_rpow_const t a
        (Or.inl (hy.trans_le ht).ne')).continuousWithinAt
    exact hcont.locallyIntegrableOn measurableSet_Ici
  · exact (isLittleO_rpow_exp_pos_mul_atTop a (half_pos hb)).isBigO
  · linarith
/-- A real power times a complex exponential is integrable on every positive half-line when the
exponent has negative real part. -/
theorem integrableOn_rpow_mul_cexp_Ici (a : ℝ) {z : ℂ} (hz : z.re < 0)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ a : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z)) (Ici y) := by
  rw [IntegrableOn, ← integrable_norm_iff (by fun_prop)]
  have h := integrableOn_exp_neg_mul_rpow_Ici a (-z.re) hy (neg_pos.mpr hz)
  rw [IntegrableOn] at h
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  symm
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg (hy.le.trans ht) a)]
  simp
  ring_nf

private theorem integrableOn_rpow_mul_natPow_mul_cexp_Ici (a : ℝ) (m : ℕ)
    {z : ℂ} (hz : z.re < 0) {y : ℝ} (hy : 0 < y) :
    IntegrableOn
      (fun t : ℝ ↦ (((t ^ a * t ^ m : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z)))
      (Ici y) := by
  have h := integrableOn_rpow_mul_cexp_Ici (a + m) hz hy
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.rpow_add (hy.trans_le ht) a m, Real.rpow_natCast]
/-- For a negative frequency, every matrix entry of the kernel is integrable on a positive
half-line. -/
theorem integrableOn_kernel_entry {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) {y : ℝ} (hy : 0 < y) (i j : ι) :
    IntegrableOn (fun t ↦ kernel k β N ell t i j) (Ici y) := by
  let z : ℂ := ((4 * Real.pi : ℝ) : ℂ) * β
  have hz : z.re < 0 := by
    simpa [z] using mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ
  have hterm (m : ℕ) :
      IntegrableOn
        (fun t : ℝ ↦
          (((t ^ (-k) * t ^ m : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z)) *
            ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j))
        (Ici y) :=
    (integrableOn_rpow_mul_natPow_mul_cexp_Ici (-k) m hz hy).mul_const _
  have hsum :
      IntegrableOn
        (fun t : ℝ ↦ ∑ m ∈ Finset.range ell,
          (((t ^ (-k) * t ^ m : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z)) *
            ((((4 * Real.pi : ℝ) : ℂ) ^ m / m.factorial) * (N ^ m) i j))
        (Ici y) := by
    rw [IntegrableOn]
    exact integrable_finsetSum (Finset.range ell) (fun m _ ↦ hterm m)
  refine hsum.congr ?_
  filter_upwards with t
  simp only [kernel, modeExp, blockExp, nilpotentExp, Matrix.smul_apply,
    Matrix.sum_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul, z]
  push_cast
  simp_rw [mul_pow]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring_nf
  congr 1
  simp only [mul_assoc]
  rw [mul_comm (((t ^ (-k) : ℝ) : ℂ))]
  simp only [mul_assoc]
  rfl
/-- Every entry of the kernel is continuous at a nonzero height. -/
theorem continuousAt_kernel (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : y ≠ 0) (i j : ι) :
    ContinuousAt (fun t ↦ kernel k β N ell t i j) y := by
  have hp : ContinuousAt (fun t : ℝ ↦ t ^ (-k)) y :=
    Real.continuousAt_rpow_const y (-k) (Or.inl hy)
  have hpC : ContinuousAt (fun t : ℝ ↦ ((t ^ (-k) : ℝ) : ℂ)) y :=
    Complex.continuous_ofReal.continuousAt.comp hp
  have hm := (hasMatrixDerivAt_modeExp β N ell (4 * Real.pi) y i j).continuousAt
  change ContinuousAt
    ((fun t : ℝ ↦ ((t ^ (-k) : ℝ) : ℂ)) *
      (fun t ↦ modeExp β N ell (4 * Real.pi) t i j)) y
  exact hpC.mul hm
/-- On a positive height interval, every kernel entry is interval integrable. -/
theorem intervalIntegrable_kernel_of_pos (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (i j : ι) :
    IntervalIntegrable (fun t ↦ kernel k β N ell t i j) volume 1 y := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  apply (continuousAt_kernel k β N ell ?_ i j).continuousWithinAt
  rcases Set.mem_uIcc.mp hx with hx | hx
  · exact (zero_lt_one.trans_le hx.1).ne'
  · exact (hy.trans_le hx.1).ne'
/-- The entrywise interval integral of a complex matrix-valued function. -/
def matrixIntervalIntegral (f : ℝ → Block ι) (a b : ℝ) : Block ι :=
  fun i j ↦ ∫ t in a..b, f t i j
/-- The entrywise integral over a measurable set. -/
def matrixSetIntegral (f : ℝ → Block ι) (s : Set ℝ) : Block ι :=
  fun i j ↦ ∫ t in s, f t i j
/-- The height-one primitive used when the improper integral at infinity is unavailable. -/
def JAtOne (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  matrixIntervalIntegral (kernel k β N ell) 1 y
/-- The exponent block commutes with the height-one reduction-of-order primitive. -/
theorem commute_exponentBlock_JAtOne (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    Commute (exponentBlock β N) (JAtOne k β N ell y) := by
  classical
  rw [Commute]
  ext i j
  simp only [Matrix.mul_apply, JAtOne, matrixIntervalIntegral]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · simp_rw [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro t _
      have hc := congrFun
        (congrFun (commute_exponentBlock_kernel k β N ell t hN).eq i) j
      simpa [Matrix.mul_apply] using hc
    · intro x _
      exact (intervalIntegrable_kernel_of_pos k β N ell hy i x).mul_const _
  · intro x _
    exact (intervalIntegrable_kernel_of_pos k β N ell hy x j).const_mul _
/-- Entrywise FTC for the height-one primitive at every positive height. -/
theorem hasMatrixDerivAt_JAtOne (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) :
    HasMatrixDerivAt (JAtOne k β N ell) (kernel k β N ell y) y := by
  intro i j
  have hcont := continuousAt_kernel k β N ell hy.ne' i j
  simpa [JAtOne, matrixIntervalIntegral] using
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_kernel_of_pos k β N ell hy i j)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun x hx ↦ continuousAt_kernel k β N ell hx.ne' i j) y hy)
      hcont
/-- The height-one normalized second fundamental mode. -/
def KAtOne (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  E β N ell y * JAtOne k β N ell y
/-- The explicit derivative matrix of the height-one second mode. -/
def KAtOneDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  EDeriv β N ell y * JAtOne k β N ell y + E β N ell y * kernel k β N ell y
/-- Product-rule derivative of the height-one second mode. -/
theorem hasMatrixDerivAt_KAtOne (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) :
    HasMatrixDerivAt (KAtOne k β N ell) (KAtOneDeriv k β N ell y) y := by
  change HasMatrixDerivAt (fun t ↦ E β N ell t * JAtOne k β N ell t) _ y
  exact (hasMatrixDerivAt_E β N ell y).mul (hasMatrixDerivAt_JAtOne k β N ell hy)
/-- The explicit second derivative matrix of the height-one second mode. -/
def KAtOneSecond (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  EGeneratorSecond β N ell y * JAtOne k β N ell y +
    EDeriv β N ell y * kernel k β N ell y +
    (EDeriv β N ell y * kernel k β N ell y +
      E β N ell y * kernelDeriv k β N ell y)
/-- The height-one second mode is twice entrywise differentiable on positive heights. -/
theorem hasMatrixDerivAt_KAtOneDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    HasMatrixDerivAt (KAtOneDeriv k β N ell) (KAtOneSecond k β N ell y) y := by
  unfold KAtOneDeriv KAtOneSecond
  exact ((hasMatrixDerivAt_EDeriv β N ell y hN).mul
      (hasMatrixDerivAt_JAtOne k β N ell hy)).add
    ((hasMatrixDerivAt_E β N ell y).mul
      (hasMatrixDerivAt_kernel k β N ell hy hN))
/-- The height-one normalized second fundamental mode satisfies the exact Fourier-mode
differential equation. -/
theorem modeODE_KAtOne_eq_zero (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    modeODE k y (exponentBlock β N) (KAtOne k β N ell y)
      (KAtOneDeriv k β N ell y) (KAtOneSecond k β N ell y) = 0 := by
  unfold modeODE KAtOne KAtOneDeriv KAtOneSecond
  rw [EDeriv_eq_EGeneratorDeriv β N ell y hN]
  unfold EGeneratorDeriv EGeneratorSecond kernelDeriv kernel
  have hJ := (commute_exponentBlock_JAtOne k β N ell hy hN).eq
  have hM := (commute_exponentBlock_modeExp β N ell (4 * Real.pi) y hN).eq
  have hA2J :
      E β N ell y * (exponentBlock β N * (exponentBlock β N * JAtOne k β N ell y)) =
        E β N ell y * (JAtOne k β N ell y * (exponentBlock β N * exponentBlock β N)) := by
    congr 1
    calc
      _ = exponentBlock β N * (JAtOne k β N ell y * exponentBlock β N) := by rw [hJ]
      _ = (exponentBlock β N * JAtOne k β N ell y) * exponentBlock β N := by
        rw [mul_assoc]
      _ = (JAtOne k β N ell y * exponentBlock β N) * exponentBlock β N := by
        rw [hJ]
      _ = _ := by rw [mul_assoc]
  have hAJ :
      E β N ell y * (exponentBlock β N * JAtOne k β N ell y) =
        E β N ell y * (JAtOne k β N ell y * exponentBlock β N) := by
    rw [hJ]
  have hAM :
      E β N ell y * (exponentBlock β N * modeExp β N ell (4 * Real.pi) y) =
        E β N ell y * (modeExp β N ell (4 * Real.pi) y * exponentBlock β N) := by
    rw [hM]
  have hry :
      (-k) * y ^ (-k - 1) + (k / y) * y ^ (-k) = 0 := by
    rw [Real.rpow_sub_one hy.ne' (-k)]
    field_simp
    ring
  simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    sub_eq_add_neg]
  rw [hA2J, hAJ, hAM]
  calc
    _ = ((-k) * y ^ (-k - 1) + (k / y) * y ^ (-k)) •
        (E β N ell y * modeExp β N ell (4 * Real.pi) y) := by module
    _ = 0 := by rw [hry, zero_smul]
/-- Matrix Wronskian of two modes together with their explicit derivative matrices. -/
def matrixWronskian (F F' G G' : Block ι) : Block ι := F * G' - F' * G
/-- The Wronskian of `E` and `KAtOne` reduces to the exponential square times the kernel. -/
theorem matrixWronskian_KAtOne (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    matrixWronskian (E β N ell y) (EDeriv β N ell y) (KAtOne k β N ell y)
      (KAtOneDeriv k β N ell y) =
        E β N ell y * E β N ell y * kernel k β N ell y := by
  simp only [matrixWronskian, KAtOneDeriv, KAtOne]
  have hcomm := (commute_E_EDeriv β N ell y).eq
  have hcancel :
      E β N ell y * (EDeriv β N ell y * JAtOne k β N ell y) =
        EDeriv β N ell y * (E β N ell y * JAtOne k β N ell y) := by
    rw [← mul_assoc, hcomm, mul_assoc]
  noncomm_ring [hcancel]
/-- Under the nilpotence bound, `E(y) * E(y) * modeExp(4π)(y) = 1`. -/
theorem E_mul_E_mul_modeExp (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    E β N ell y * E β N ell y * modeExp β N ell (4 * Real.pi) y = 1 := by
  rw [E, modeExp_mul β N ell _ _ y hN, modeExp_mul β N ell _ _ y hN]
  have hr : (-2 * Real.pi + -2 * Real.pi) + 4 * Real.pi = 0 := by ring
  rw [hr, modeExp_zero β N ell y hN]
/-- The positive and negative half-rate block modes are exact inverses. -/
theorem E_mul_modeExp_two_pi (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    E β N ell y * modeExp β N ell (2 * Real.pi) y = 1 := by
  rw [E, modeExp_mul β N ell _ _ y hN]
  have hr : -2 * Real.pi + 2 * Real.pi = 0 := by ring
  rw [hr, modeExp_zero β N ell y hN]
/-- The positive and negative half-rate block modes are also inverses in the reverse order. -/
theorem modeExp_two_pi_mul_E (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) :
    modeExp β N ell (2 * Real.pi) y * E β N ell y = 1 := by
  rw [E, modeExp_mul β N ell _ _ y hN]
  have hr : 2 * Real.pi + -2 * Real.pi = 0 := by ring
  rw [hr, modeExp_zero β N ell y hN]
/-- The normalized fundamental pair has the exact scalar matrix Wronskian. -/
theorem matrixWronskian_KAtOne_eq_smul_one (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hN : N ^ ell = 0) :
    matrixWronskian (E β N ell y) (EDeriv β N ell y) (KAtOne k β N ell y)
      (KAtOneDeriv k β N ell y) = y ^ (-k) • (1 : Block ι) := by
  rw [matrixWronskian_KAtOne, kernel, mul_smul_comm,
    E_mul_E_mul_modeExp β N ell y hN]
/-- The negative-frequency primitive, provided every entry is integrable at infinity. -/
def JAtTop (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  -matrixSetIntegral (kernel k β N ell) (Ici y)
/-- The exponent block commutes with the negative-frequency improper primitive. -/
theorem commute_exponentBlock_JAtTop {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    Commute (exponentBlock β N) (JAtTop k β N ell y) := by
  classical
  rw [Commute]
  ext i j
  simp only [Matrix.mul_apply, JAtTop, matrixSetIntegral, Matrix.neg_apply,
    mul_neg, neg_mul, Finset.sum_neg_distrib]
  congr 1
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · simp_rw [← integral_mul_const]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards with t
      have hc := congrFun
        (congrFun (commute_exponentBlock_kernel k β N ell t hN).eq i) j
      simpa [Matrix.mul_apply] using hc
    · intro x _
      exact (integrableOn_kernel_entry hβ N ell hy i x).mul_const _
  · intro x _
    exact (integrableOn_kernel_entry hβ N ell hy x j).const_mul _
/-- The negative-frequency second fundamental mode. -/
def KAtTop (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  E β N ell y * JAtTop k β N ell y
/-- For a negative frequency, the improper primitive has entrywise derivative equal to the
kernel at every positive height. -/
theorem hasMatrixDerivAt_JAtTop {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) {y : ℝ} (hy : 0 < y) :
    HasMatrixDerivAt (JAtTop k β N ell) (kernel k β N ell y) y := by
  intro i j
  have hbase :
      HasDerivAt
        (fun t ↦ ∫ x in y..t, kernel k β N ell x i j)
        (kernel k β N ell y i j) y := by
    apply intervalIntegral.integral_hasDerivAt_right (by simp)
    · exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun x hx ↦ continuousAt_kernel k β N ell hx.ne' i j) y hy
    · exact continuousAt_kernel k β N ell hy.ne' i j
  have hmodel := hbase.const_add
    (-(∫ x in Ici y, kernel k β N ell x i j))
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  have hyInt := integrableOn_kernel_entry (k := k) hβ N ell hy i j
  have htInt := integrableOn_kernel_entry (k := k) hβ N ell ht i j
  have hdiff := intervalIntegral.integral_Ici_sub_Ici' hyInt htInt
  change -(∫ x in Ici t, kernel k β N ell x i j) =
    -(∫ x in Ici y, kernel k β N ell x i j) +
      ∫ x in y..t, kernel k β N ell x i j
  rw [← hdiff]
  abel
/-- The explicit derivative matrix of the negative-frequency second mode. -/
def KAtTopDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  EDeriv β N ell y * JAtTop k β N ell y + E β N ell y * kernel k β N ell y
/-- Product-rule derivative of the negative-frequency second mode. -/
theorem hasMatrixDerivAt_KAtTop {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) {y : ℝ} (hy : 0 < y) :
    HasMatrixDerivAt (KAtTop k β N ell) (KAtTopDeriv k β N ell y) y := by
  change HasMatrixDerivAt (fun t ↦ E β N ell t * JAtTop k β N ell t) _ y
  exact (hasMatrixDerivAt_E β N ell y).mul (hasMatrixDerivAt_JAtTop hβ N ell hy)
/-- The explicit second derivative matrix of the negative-frequency second mode. -/
def KAtTopSecond (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  EGeneratorSecond β N ell y * JAtTop k β N ell y +
    EDeriv β N ell y * kernel k β N ell y +
    (EDeriv β N ell y * kernel k β N ell y +
      E β N ell y * kernelDeriv k β N ell y)
/-- The negative-frequency second mode is twice entrywise differentiable on positive heights. -/
theorem hasMatrixDerivAt_KAtTopDeriv {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    HasMatrixDerivAt (KAtTopDeriv k β N ell) (KAtTopSecond k β N ell y) y := by
  unfold KAtTopDeriv KAtTopSecond
  exact ((hasMatrixDerivAt_EDeriv β N ell y hN).mul
      (hasMatrixDerivAt_JAtTop hβ N ell hy)).add
    ((hasMatrixDerivAt_E β N ell y).mul
      (hasMatrixDerivAt_kernel k β N ell hy hN))
/-- The negative-frequency normalized second fundamental mode satisfies the exact Fourier-mode
differential equation. -/
theorem modeODE_KAtTop_eq_zero {k : ℝ} {β : ℂ} (hβ : β.re < 0)
    (N : Block ι) (ell : ℕ) {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    modeODE k y (exponentBlock β N) (KAtTop k β N ell y)
      (KAtTopDeriv k β N ell y) (KAtTopSecond k β N ell y) = 0 := by
  unfold modeODE KAtTop KAtTopDeriv KAtTopSecond
  rw [EDeriv_eq_EGeneratorDeriv β N ell y hN]
  unfold EGeneratorDeriv EGeneratorSecond kernelDeriv kernel
  have hJ := (commute_exponentBlock_JAtTop (k := k) hβ N ell hy hN).eq
  have hM := (commute_exponentBlock_modeExp β N ell (4 * Real.pi) y hN).eq
  have hA2J :
      E β N ell y * (exponentBlock β N * (exponentBlock β N * JAtTop k β N ell y)) =
        E β N ell y * (JAtTop k β N ell y * (exponentBlock β N * exponentBlock β N)) := by
    congr 1
    calc
      _ = exponentBlock β N * (JAtTop k β N ell y * exponentBlock β N) := by rw [hJ]
      _ = (exponentBlock β N * JAtTop k β N ell y) * exponentBlock β N := by
        rw [mul_assoc]
      _ = (JAtTop k β N ell y * exponentBlock β N) * exponentBlock β N := by
        rw [hJ]
      _ = _ := by rw [mul_assoc]
  have hAJ :
      E β N ell y * (exponentBlock β N * JAtTop k β N ell y) =
        E β N ell y * (JAtTop k β N ell y * exponentBlock β N) := by
    rw [hJ]
  have hAM :
      E β N ell y * (exponentBlock β N * modeExp β N ell (4 * Real.pi) y) =
        E β N ell y * (modeExp β N ell (4 * Real.pi) y * exponentBlock β N) := by
    rw [hM]
  have hry :
      (-k) * y ^ (-k - 1) + (k / y) * y ^ (-k) = 0 := by
    rw [Real.rpow_sub_one hy.ne' (-k)]
    field_simp
    ring
  simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    sub_eq_add_neg]
  rw [hA2J, hAJ, hAM]
  calc
    _ = ((-k) * y ^ (-k - 1) + (k / y) * y ^ (-k)) •
        (E β N ell y * modeExp β N ell (4 * Real.pi) y) := by module
    _ = 0 := by rw [hry, zero_smul]
/-- The normalized second mode uses the convergent improper primitive at negative frequency and
the height-one primitive otherwise. -/
def normalizedK (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  if β.re < 0 then KAtTop k β N ell y else KAtOne k β N ell y
/-- The explicit derivative of the normalized second mode in its two frequency branches. -/
def normalizedKDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  if β.re < 0 then KAtTopDeriv k β N ell y else KAtOneDeriv k β N ell y
/-- The explicit second derivative of the normalized second mode in its two frequency branches. -/
def normalizedKSecond (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) : Block ι :=
  if β.re < 0 then KAtTopSecond k β N ell y else KAtOneSecond k β N ell y
/-- The normalized second mode has the stated first derivative on every positive height. -/
theorem hasMatrixDerivAt_normalizedK (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) :
    HasMatrixDerivAt (normalizedK k β N ell) (normalizedKDeriv k β N ell y) y := by
  by_cases hβ : β.re < 0
  · have hK : normalizedK k β N ell = KAtTop k β N ell := by
      funext t
      simp [normalizedK, hβ]
    rw [hK]
    simpa [normalizedKDeriv, hβ] using
      hasMatrixDerivAt_KAtTop (k := k) hβ N ell hy
  · have hK : normalizedK k β N ell = KAtOne k β N ell := by
      funext t
      simp [normalizedK, hβ]
    rw [hK]
    simpa [normalizedKDeriv, hβ] using
      hasMatrixDerivAt_KAtOne k β N ell hy
/-- The normalized second mode has the stated second derivative on every positive height. -/
theorem hasMatrixDerivAt_normalizedKDeriv (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    HasMatrixDerivAt (normalizedKDeriv k β N ell) (normalizedKSecond k β N ell y) y := by
  by_cases hβ : β.re < 0
  · have hK' : normalizedKDeriv k β N ell = KAtTopDeriv k β N ell := by
      funext t
      simp [normalizedKDeriv, hβ]
    rw [hK']
    simpa [normalizedKSecond, hβ] using
      hasMatrixDerivAt_KAtTopDeriv (k := k) hβ N ell hy hN
  · have hK' : normalizedKDeriv k β N ell = KAtOneDeriv k β N ell := by
      funext t
      simp [normalizedKDeriv, hβ]
    rw [hK']
    simpa [normalizedKSecond, hβ] using
      hasMatrixDerivAt_KAtOneDeriv k β N ell hy hN
/-- The branch-normalized second mode satisfies the exact fixed-height Fourier-mode equation. -/
theorem modeODE_normalizedK_eq_zero (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    modeODE k y (exponentBlock β N) (normalizedK k β N ell y)
      (normalizedKDeriv k β N ell y) (normalizedKSecond k β N ell y) = 0 := by
  by_cases hβ : β.re < 0
  · simpa [normalizedK, normalizedKDeriv, normalizedKSecond, hβ] using
      modeODE_KAtTop_eq_zero hβ N ell hy hN
  · simpa [normalizedK, normalizedKDeriv, normalizedKSecond, hβ] using
      modeODE_KAtOne_eq_zero k β N ell hy hN
/-- The exponent block commutes with the first fundamental mode. -/
theorem commute_exponentBlock_E (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ)
    (hN : N ^ ell = 0) : Commute (exponentBlock β N) (E β N ell y) := by
  simpa [E] using commute_exponentBlock_modeExp β N ell (-2 * Real.pi) y hN
/-- The exponent block commutes with the branch-normalized second mode. -/
theorem commute_exponentBlock_normalizedK (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hy : 0 < y) (hN : N ^ ell = 0) :
    Commute (exponentBlock β N) (normalizedK k β N ell y) := by
  have hE := commute_exponentBlock_E β N ell y hN
  by_cases hβ : β.re < 0
  · have hJ := commute_exponentBlock_JAtTop (k := k) hβ N ell hy hN
    simpa only [normalizedK, hβ, ↓reduceIte, KAtTop] using hE.mul_right hJ
  · have hJ := commute_exponentBlock_JAtOne k β N ell hy hN
    simpa only [normalizedK, hβ, ↓reduceIte, KAtOne] using hE.mul_right hJ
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
/-- Constant-coefficient normalized column-vector solutions have the stated first derivative. -/
theorem hasVectorDerivAt_normalizedVectorSolution (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (a b : ι → ℂ) {y : ℝ} (hy : 0 < y) :
    HasVectorDerivAt (normalizedVectorSolution k β N ell a b)
      (normalizedVectorSolutionDeriv k β N ell a b y) y := by
  unfold normalizedVectorSolution normalizedVectorSolutionDeriv
  exact ((hasMatrixDerivAt_E β N ell y).mulVec_const a).add
    ((hasMatrixDerivAt_normalizedK k β N ell hy).mulVec_const b)
/-- Constant-coefficient normalized column-vector solutions have the stated second derivative. -/
theorem hasVectorDerivAt_normalizedVectorSolutionDeriv (k : ℝ) (β : ℂ)
    (N : Block ι) (ell : ℕ) (a b : ι → ℂ) {y : ℝ} (hy : 0 < y)
    (hN : N ^ ell = 0) :
    HasVectorDerivAt (normalizedVectorSolutionDeriv k β N ell a b)
      (normalizedVectorSolutionSecond k β N ell a b y) y := by
  unfold normalizedVectorSolutionDeriv normalizedVectorSolutionSecond
  exact ((hasMatrixDerivAt_EDeriv β N ell y hN).mulVec_const a).add
    ((hasMatrixDerivAt_normalizedKDeriv k β N ell hy hN).mulVec_const b)

omit [DecidableEq ι] in
private theorem vectorModeODE_add (k y : ℝ) (B : Block ι)
    (u u' u'' v v' v'' : ι → ℂ) :
    vectorModeODE k y B (u + v) (u' + v') (u'' + v'') =
      vectorModeODE k y B u u' u'' + vectorModeODE k y B v v' v'' := by
  ext i
  simp only [vectorModeODE, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_add]
  module
/-- Every constant-coefficient normalized column-vector combination solves the exact
Fourier-mode equation on positive heights. -/
theorem vectorModeODE_normalizedVectorSolution_eq_zero (k : ℝ) (β : ℂ)
    (N : Block ι) (ell : ℕ) (a b : ι → ℂ) {y : ℝ} (hy : 0 < y)
    (hN : N ^ ell = 0) :
    vectorModeODE k y (exponentBlock β N) (normalizedVectorSolution k β N ell a b y)
      (normalizedVectorSolutionDeriv k β N ell a b y)
      (normalizedVectorSolutionSecond k β N ell a b y) = 0 := by
  have hE := vectorModeODE_mulVec_eq k y (exponentBlock β N)
    (E β N ell y) (EGeneratorDeriv β N ell y) (EGeneratorSecond β N ell y) a
    (commute_exponentBlock_E β N ell y hN)
  have hK := vectorModeODE_mulVec_eq k y (exponentBlock β N)
    (normalizedK k β N ell y) (normalizedKDeriv k β N ell y)
    (normalizedKSecond k β N ell y) b
    (commute_exponentBlock_normalizedK k β N ell hy hN)
  rw [normalizedVectorSolution, normalizedVectorSolutionDeriv, normalizedVectorSolutionSecond,
    EDeriv_eq_EGeneratorDeriv β N ell y hN, vectorModeODE_add, hE, hK,
    modeODE_E_eq_zero, modeODE_normalizedK_eq_zero k β N ell hy hN]
  simp
/-- The Wronskian of the negative-frequency pair reduces to the exponential square times the
kernel. -/
theorem matrixWronskian_KAtTop (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) (y : ℝ) :
    matrixWronskian (E β N ell y) (EDeriv β N ell y) (KAtTop k β N ell y)
      (KAtTopDeriv k β N ell y) =
        E β N ell y * E β N ell y * kernel k β N ell y := by
  simp only [matrixWronskian, KAtTopDeriv, KAtTop]
  have hcomm := (commute_E_EDeriv β N ell y).eq
  have hcancel :
      E β N ell y * (EDeriv β N ell y * JAtTop k β N ell y) =
        EDeriv β N ell y * (E β N ell y * JAtTop k β N ell y) := by
    rw [← mul_assoc, hcomm, mul_assoc]
  noncomm_ring [hcancel]
/-- Under the nilpotence bound, the negative-frequency pair has the exact scalar matrix
Wronskian. -/
theorem matrixWronskian_KAtTop_eq_smul_one (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    {y : ℝ} (hN : N ^ ell = 0) :
    matrixWronskian (E β N ell y) (EDeriv β N ell y) (KAtTop k β N ell y)
      (KAtTopDeriv k β N ell y) = y ^ (-k) • (1 : Block ι) := by
  rw [matrixWronskian_KAtTop, kernel, mul_smul_comm,
    E_mul_E_mul_modeExp β N ell y hN]
/-- The branch-normalized fundamental pair has the exact scalar matrix Wronskian. -/
theorem matrixWronskian_normalizedK_eq_smul_one (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) {y : ℝ} (hN : N ^ ell = 0) :
    matrixWronskian (E β N ell y) (EDeriv β N ell y) (normalizedK k β N ell y)
      (normalizedKDeriv k β N ell y) = y ^ (-k) • (1 : Block ι) := by
  by_cases hβ : β.re < 0
  · simpa [normalizedK, normalizedKDeriv, hβ] using
      matrixWronskian_KAtTop_eq_smul_one (k := k) β N ell (y := y) hN
  · simpa [normalizedK, normalizedKDeriv, hβ] using
      matrixWronskian_KAtOne_eq_smul_one k β N ell (y := y) hN

private theorem recover_second_vector_coefficient (E₀ E₀' K₀ K₀' : Block ι)
    (a b : ι → ℂ) (hEE' : E₀ * E₀' = E₀' * E₀)
    (hW : E₀ * K₀' - E₀' * K₀ = 1) :
    Matrix.mulVec E₀ (Matrix.mulVec E₀' a + Matrix.mulVec K₀' b) -
      Matrix.mulVec E₀' (Matrix.mulVec E₀ a + Matrix.mulVec K₀ b) = b := by
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  calc
    Matrix.mulVec (E₀ * E₀') a + Matrix.mulVec (E₀ * K₀') b -
        (Matrix.mulVec (E₀' * E₀) a + Matrix.mulVec (E₀' * K₀) b) =
        Matrix.mulVec (E₀ * K₀') b - Matrix.mulVec (E₀' * K₀) b := by
          rw [hEE']
          abel
    _ = Matrix.mulVec (E₀ * K₀' - E₀' * K₀) b :=
      (Matrix.sub_mulVec _ _ _).symm
    _ = b := by rw [hW, Matrix.one_mulVec]
/-- Height-one value and derivative of the branch-normalized vector solution. -/
def normalizedHeightOneVectorInitialData (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (ab : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  (Matrix.mulVec (E β N ell 1) ab.1 +
      Matrix.mulVec (normalizedK k β N ell 1) ab.2,
    Matrix.mulVec (EDeriv β N ell 1) ab.1 +
      Matrix.mulVec (normalizedKDeriv k β N ell 1) ab.2)
/-- The second branch-normalized coefficient recovered from height-one Cauchy data. -/
def normalizedHeightOneSecondCoefficient (β : ℂ) (N : Block ι) (ell : ℕ)
    (uv : (ι → ℂ) × (ι → ℂ)) : ι → ℂ :=
  Matrix.mulVec (E β N ell 1) uv.2 - Matrix.mulVec (EDeriv β N ell 1) uv.1
/-- Recover both branch-normalized coefficients from height-one Cauchy data. -/
def normalizedHeightOneVectorCoefficients (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (uv : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  (Matrix.mulVec
      (NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N))
      (uv.1 - Matrix.mulVec (normalizedK k β N ell 1)
        (normalizedHeightOneSecondCoefficient β N ell uv)),
    normalizedHeightOneSecondCoefficient β N ell uv)

@[simp]
theorem JAtOne_one (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) :
    JAtOne k β N ell 1 = 0 := by
  ext i j
  simp [JAtOne, matrixIntervalIntegral]

@[simp]
theorem KAtOne_one (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) :
    KAtOne k β N ell 1 = 0 := by
  rw [KAtOne, JAtOne_one, mul_zero]
/-- At height one, the derivative of `KAtOne` is `E(1) * modeExp(4π)(1)`. -/
theorem hasMatrixDerivAt_KAtOne_one (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ) :
    HasMatrixDerivAt (KAtOne k β N ell)
      (E β N ell 1 * modeExp β N ell (4 * Real.pi) 1) 1 := by
  convert hasMatrixDerivAt_KAtOne k β N ell zero_lt_one using 1
  simp [KAtOneDeriv, kernel]
/-- Under the nilpotence bound, the height-one derivative of `KAtOne` is the exponential of `2π`
times the exponent block. -/
theorem hasMatrixDerivAt_KAtOne_one_eq_exp (k : ℝ) (β : ℂ) (N : Block ι) (ell : ℕ)
    (hN : N ^ ell = 0) :
    HasMatrixDerivAt (KAtOne k β N ell)
      (NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N)) 1 := by
  convert hasMatrixDerivAt_KAtOne_one k β N ell using 1
  rw [E, modeExp_mul β N ell _ _ 1 hN]
  have hrate : -2 * Real.pi + 4 * Real.pi = 2 * Real.pi := by ring
  rw [hrate, modeExp, blockExp_eq_exp β N ell _ hN]
  congr 2
  push_cast
  ring
/-- At height one, `E(1)` is a left inverse to the exponential of `2π` times the exponent block. -/
theorem E_one_mul_exp_two_pi (β : ℂ) (N : Block ι) (ell : ℕ)
    (hN : N ^ ell = 0) :
    E β N ell 1 * NormedSpace.exp
      (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N) = 1 := by
  rw [← blockExp_eq_exp β N ell _ hN]
  simpa [modeExp] using E_mul_modeExp_two_pi β N ell 1 hN
/-- The exponential of `2π` times the exponent block is a left inverse to `E(1)`. -/
theorem exp_two_pi_mul_E_one (β : ℂ) (N : Block ι) (ell : ℕ)
    (hN : N ^ ell = 0) :
    NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N) *
      E β N ell 1 = 1 := by
  rw [← blockExp_eq_exp β N ell _ hN]
  simpa [modeExp] using modeExp_two_pi_mul_E β N ell 1 hN
/-- Recovering branch-normalized coefficients is a left inverse to taking height-one data. -/
theorem normalizedHeightOneVectorCoefficients_leftInverse (k : ℝ) (β : ℂ)
    (N : Block ι) (ell : ℕ) (hN : N ^ ell = 0) :
    Function.LeftInverse (normalizedHeightOneVectorCoefficients k β N ell)
      (normalizedHeightOneVectorInitialData k β N ell) := by
  intro ab
  rcases ab with ⟨a, b⟩
  have hW :
      E β N ell 1 * normalizedKDeriv k β N ell 1 -
        EDeriv β N ell 1 * normalizedK k β N ell 1 = 1 := by
    simpa [matrixWronskian] using
      matrixWronskian_normalizedK_eq_smul_one k β N ell (y := 1) hN
  have hb :
      normalizedHeightOneSecondCoefficient β N ell
        (normalizedHeightOneVectorInitialData k β N ell (a, b)) = b := by
    exact recover_second_vector_coefficient _ _ _ _ a b
      (commute_E_EDeriv β N ell 1).eq hW
  apply Prod.ext
  · change Matrix.mulVec
      (NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N))
      ((normalizedHeightOneVectorInitialData k β N ell (a, b)).1 -
        Matrix.mulVec (normalizedK k β N ell 1)
          (normalizedHeightOneSecondCoefficient β N ell
            (normalizedHeightOneVectorInitialData k β N ell (a, b)))) = a
    rw [hb]
    simp only [normalizedHeightOneVectorInitialData]
    rw [add_sub_cancel_right, Matrix.mulVec_mulVec,
      exp_two_pi_mul_E_one β N ell hN, Matrix.one_mulVec]
  · exact hb
/-- Recovering branch-normalized coefficients is a right inverse to taking height-one data. -/
theorem normalizedHeightOneVectorCoefficients_rightInverse (k : ℝ) (β : ℂ)
    (N : Block ι) (ell : ℕ) (hN : N ^ ell = 0) :
    Function.RightInverse (normalizedHeightOneVectorCoefficients k β N ell)
      (normalizedHeightOneVectorInitialData k β N ell) := by
  intro uv
  rcases uv with ⟨u, v⟩
  let P := NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • exponentBlock β N)
  let b := normalizedHeightOneSecondCoefficient β N ell (u, v)
  have hEP : E β N ell 1 * P = 1 := E_one_mul_exp_two_pi β N ell hN
  have hPE : P * E β N ell 1 = 1 := exp_two_pi_mul_E_one β N ell hN
  have hW : E β N ell 1 * normalizedKDeriv k β N ell 1 -
      EDeriv β N ell 1 * normalizedK k β N ell 1 = 1 := by
    simpa [matrixWronskian] using
      matrixWronskian_normalizedK_eq_smul_one k β N ell (y := 1) hN
  have hb : b = Matrix.mulVec (E β N ell 1) v -
      Matrix.mulVec (EDeriv β N ell 1) u := by
    rfl
  have hEinj : Function.Injective (Matrix.mulVec (E β N ell 1)) := by
    intro x y hxy
    have := congrArg (Matrix.mulVec P) hxy
    simpa only [Matrix.mulVec_mulVec, hPE, Matrix.one_mulVec] using this
  have hEEP : E β N ell 1 * EDeriv β N ell 1 * P = EDeriv β N ell 1 := by
    calc
      E β N ell 1 * EDeriv β N ell 1 * P =
          EDeriv β N ell 1 * E β N ell 1 * P := by
            rw [(commute_E_EDeriv β N ell 1).eq]
      _ = EDeriv β N ell 1 * (E β N ell 1 * P) := mul_assoc _ _ _
      _ = EDeriv β N ell 1 := by rw [hEP, mul_one]
  apply Prod.ext
  · change Matrix.mulVec (E β N ell 1)
        (Matrix.mulVec P (u - Matrix.mulVec (normalizedK k β N ell 1) b)) +
      Matrix.mulVec (normalizedK k β N ell 1) b = u
    rw [Matrix.mulVec_mulVec, hEP, Matrix.one_mulVec]
    abel
  · apply hEinj
    change Matrix.mulVec (E β N ell 1)
        (Matrix.mulVec (EDeriv β N ell 1)
          (Matrix.mulVec P (u - Matrix.mulVec (normalizedK k β N ell 1) b)) +
        Matrix.mulVec (normalizedKDeriv k β N ell 1) b) =
      Matrix.mulVec (E β N ell 1) v
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [← mul_assoc, hEEP, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    calc
      Matrix.mulVec (EDeriv β N ell 1) u -
          Matrix.mulVec (EDeriv β N ell 1 * normalizedK k β N ell 1) b +
          Matrix.mulVec (E β N ell 1 * normalizedKDeriv k β N ell 1) b =
          Matrix.mulVec (EDeriv β N ell 1) u +
            Matrix.mulVec
              (E β N ell 1 * normalizedKDeriv k β N ell 1 -
                EDeriv β N ell 1 * normalizedK k β N ell 1) b := by
                  rw [Matrix.sub_mulVec]
                  abel
      _ = Matrix.mulVec (E β N ell 1) v := by
        rw [hW, Matrix.one_mulVec, hb]
        abel
/-- Branch-normalized coefficients and height-one Cauchy data are equivalent. -/
def normalizedHeightOneVectorInitialDataEquiv (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (hN : N ^ ell = 0) :
    ((ι → ℂ) × (ι → ℂ)) ≃ ((ι → ℂ) × (ι → ℂ)) where
  toFun := normalizedHeightOneVectorInitialData k β N ell
  invFun := normalizedHeightOneVectorCoefficients k β N ell
  left_inv := normalizedHeightOneVectorCoefficients_leftInverse k β N ell hN
  right_inv := normalizedHeightOneVectorCoefficients_rightInverse k β N ell hN
/-- A normalized vector solution has unique constant coefficients once its height-one value and
derivative are fixed. -/
theorem normalizedVectorSolution_coefficients_unique (k : ℝ) (β : ℂ) (N : Block ι)
    (ell : ℕ) (hN : N ^ ell = 0) (a b c d : ι → ℂ)
    (hvalue : normalizedVectorSolution k β N ell a b 1 =
      normalizedVectorSolution k β N ell c d 1)
    (hderiv : normalizedVectorSolutionDeriv k β N ell a b 1 =
      normalizedVectorSolutionDeriv k β N ell c d 1) : (a, b) = (c, d) := by
  apply (normalizedHeightOneVectorInitialDataEquiv k β N ell hN).injective
  exact Prod.ext hvalue hderiv

end ParabolicFundamentalModes
end TauCeti
