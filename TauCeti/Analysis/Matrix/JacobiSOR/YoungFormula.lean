/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.JacobiSOR.ConsistentlyOrdered
import Mathlib.Analysis.Matrix.Normed

/-!
# Young's formula for the spectral radius of SOR

Let `A` be a consistently ordered complex matrix with nonzero diagonal entries whose Jacobi matrix
has real spectrum and spectral radius `β < 1`, and put `ω_opt = 2 / (1 + √(1 - β ^ 2))`. For a
relaxation parameter `0 ≤ ω < 2`, D. M. Young's formula gives the spectral radius of the SOR
matrix `L_ω` exactly:
`ρ(L_ω) = 1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4)` if `ω ≤ ω_opt`, and
`ρ(L_ω) = ω - 1` otherwise. For `0 < ω < 2` this is less than one.

The proof solves the quadratic of Young's relation
(`Matrix.IsConsistentlyOrdered.mem_spectrum_sorMatrix_iff`),
`(λ + ω - 1) ^ 2 = λ * ω ^ 2 * μ ^ 2`, for each real eigenvalue `μ` of the Jacobi matrix. With
`m = 1 - ω + ω ^ 2 * μ ^ 2 / 2` and `q = 1 - ω + ω ^ 2 * μ ^ 2 / 4` it reads
`(λ - m) ^ 2 = (ω * μ) ^ 2 * q`. If `q ≥ 0` its roots are real and the larger one,
`m + ω * |μ| * √q`, increases with `|μ|`; if `q < 0` both roots have modulus `ω - 1`. For
`0 ≤ ω < 2` and `β < 1`, the sign of `q` at `μ = β` changes exactly at `ω_opt`, and `β` itself is
an eigenvalue of the Jacobi matrix, because its spectrum is real and symmetric about `0`.

## Main declarations

* `Matrix.IsConsistentlyOrdered.ofReal_toReal_spectralRadius_jacobiMatrix_mem_spectrum`: if the
  spectrum of the Jacobi matrix is real, its spectral radius is an eigenvalue.
* `Matrix.IsConsistentlyOrdered.spectralRadius_sorMatrix_eq`: **Young's formula** for the
  spectral radius of the SOR matrix.
* `Matrix.IsConsistentlyOrdered.spectralRadius_sorMatrix_lt_one`: under the same hypotheses the
  SOR matrix has spectral radius less than one for every `0 < ω < 2`.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Springer, 2016: Theorem 4.27 and (4.28a)–(4.28b), p. 81.
* Richard S. Varga, *Matrix Iterative Analysis*, second edition, Springer, 2000: (4.30), p. 123,
  and Theorem 4.7, p. 125.
* David M. Young, *Iterative methods for solving partial difference equations of elliptic type*,
  Trans. Amer. Math. Soc. 76 (1954), 92–111.
-/

public section

namespace Matrix

/-! ### The scalar quadratic of Young's relation -/

section Scalar

/-- Young's relation `(λ + ω - 1) ^ 2 = λ * ω ^ 2 * μ ^ 2`, completed to a square about
`m = 1 - ω + ω ^ 2 * μ ^ 2 / 2`. -/
private theorem young_rel_iff {ω μ : ℝ} {lam : ℂ} :
    (lam + ω - 1) ^ 2 = lam * ω ^ 2 * μ ^ 2 ↔
      (lam - ((1 - ω + ω ^ 2 * μ ^ 2 / 2 : ℝ) : ℂ)) ^ 2 =
        (((ω * μ) ^ 2 * (1 - ω + ω ^ 2 * μ ^ 2 / 4) : ℝ) : ℂ) := by
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- A complex `λ` with `(λ - m) ^ 2 = r` for real `m` and `r ≤ 0` has `‖λ‖ ^ 2 = m ^ 2 - r`. -/
private theorem sq_norm_eq_of_sq_sub_eq {m r : ℝ} {lam : ℂ} (hr : r ≤ 0)
    (h : (lam - m) ^ 2 = r) : ‖lam‖ ^ 2 = m ^ 2 - r := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hre him
  -- `λ - m` is purely imaginary, since its square is a nonpositive real number.
  have h0 : lam.re - m = 0 := by
    by_contra hne
    have : lam.im = 0 := by
      have : (lam.re - m) * lam.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    rw [this] at hre
    nlinarith [lt_of_le_of_ne (sq_nonneg (lam.re - m)) (pow_ne_zero 2 hne).symm]
  rw [Complex.sq_norm, Complex.normSq_apply]
  have : lam.re = m := by linarith
  rw [this] at hre ⊢
  nlinarith

/-- The equivalence `ω ≤ ω_opt ↔ 0 ≤ 1 - ω + ω ^ 2 * β ^ 2 / 4` for `0 ≤ ω < 2` and `|β| ≤ 1`,
where `ω_opt = 2 / (1 + √(1 - β ^ 2))`: the left side of the equivalence factors as
`(1 - ω * (1 + s) / 2) * (1 - ω * (1 - s) / 2)` with `s = √(1 - β ^ 2)`, and the second factor
is positive. -/
private theorem le_two_div_iff {ω β : ℝ} (h0 : 0 ≤ ω) (h2 : ω < 2) (hβ : β ^ 2 ≤ 1) :
    ω ≤ 2 / (1 + √(1 - β ^ 2)) ↔ 0 ≤ 1 - ω + ω ^ 2 * β ^ 2 / 4 := by
  set s := √(1 - β ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
  have hfac : 1 - ω + ω ^ 2 * β ^ 2 / 4 = (1 - ω * (1 + s) / 2) * (1 - ω * (1 - s) / 2) := by
    rw [show β ^ 2 = 1 - s ^ 2 by linarith]
    ring
  have hpos : 0 < 1 - ω * (1 - s) / 2 := by nlinarith
  rw [le_div_iff₀ (by positivity), hfac, mul_nonneg_iff_of_pos_right hpos]
  constructor <;> intro h <;> linarith

/-- Young's function: the value of `ρ(L_ω)` predicted for the Jacobi spectral radius `β`. -/
private noncomputable def youngRadius (ω β : ℝ) : ℝ :=
  if ω ≤ 2 / (1 + √(1 - β ^ 2)) then
    1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4) else ω - 1

/-- Every root of Young's quadratic for a real `μ` with `|μ| ≤ β < 1` has modulus at most
`youngRadius ω β`. -/
private theorem norm_le_youngRadius {ω β μ : ℝ} (h0 : 0 ≤ ω) (h2 : ω < 2) (hμ : |μ| ≤ β)
    (hβ : β < 1) {lam : ℂ} (h : (lam + ω - 1) ^ 2 = lam * ω ^ 2 * μ ^ 2) :
    ‖lam‖ ≤ youngRadius ω β := by
  have hβ0 : 0 ≤ β := (abs_nonneg μ).trans hμ
  have hμβ : μ ^ 2 ≤ β ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hβ0])
  have hβ1 : β ^ 2 ≤ 1 := by nlinarith
  rw [young_rel_iff] at h
  set q := 1 - ω + ω ^ 2 * μ ^ 2 / 4 with hq_def
  set qβ := 1 - ω + ω ^ 2 * β ^ 2 / 4 with hqβ_def
  have hqq : q ≤ qβ := by nlinarith
  unfold youngRadius
  by_cases hq : 0 ≤ q
  · -- Real roots: `λ = m ± ω * |μ| * √q`.
    simp only [(le_two_div_iff h0 h2 hβ1).mpr (hq.trans hqq), ↓reduceIte]
    have hm : 0 ≤ 1 - ω + ω ^ 2 * μ ^ 2 / 2 := by nlinarith [sq_nonneg (ω * μ)]
    have hsub : ‖lam - ((1 - ω + ω ^ 2 * μ ^ 2 / 2 : ℝ) : ℂ)‖ = ω * |μ| * √q := by
      refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [← norm_pow, h, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        mul_pow, mul_pow, sq_abs, Real.sq_sqrt hq]
    calc ‖lam‖ ≤ ‖((1 - ω + ω ^ 2 * μ ^ 2 / 2 : ℝ) : ℂ)‖ +
          ‖lam - ((1 - ω + ω ^ 2 * μ ^ 2 / 2 : ℝ) : ℂ)‖ := norm_le_norm_add_norm_sub' _ _
      _ = 1 - ω + ω ^ 2 * μ ^ 2 / 2 + ω * |μ| * √q := by
          rw [hsub, Complex.norm_real, Real.norm_of_nonneg hm]
      _ ≤ 1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √qβ := by
          gcongr
  · -- Complex roots: `|λ| = ω - 1`.
    push Not at hq
    have hω1 : 1 < ω := by nlinarith [sq_nonneg (ω * μ)]
    have hnorm : ‖lam‖ = ω - 1 := by
      refine (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).mp ?_
      rw [sq_norm_eq_of_sq_sub_eq (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq.le) h,
        hq_def]
      ring
    rw [hnorm]
    split_ifs with hω
    · have hqβ : 0 ≤ qβ := (le_two_div_iff h0 h2 hβ1).mp hω
      nlinarith [Real.sqrt_nonneg qβ, mul_nonneg (mul_nonneg h0 hβ0) (Real.sqrt_nonneg qβ)]
    · exact le_rfl

/-- Some root of Young's quadratic for `μ = β` has modulus `youngRadius ω β`. -/
private theorem exists_norm_eq_youngRadius {ω β : ℝ} (h0 : 0 ≤ ω) (h2 : ω < 2) (hβ0 : 0 ≤ β)
    (hβ : β < 1) :
    ∃ lam : ℂ, (lam + ω - 1) ^ 2 = lam * ω ^ 2 * β ^ 2 ∧ ‖lam‖ = youngRadius ω β := by
  have hβ1 : β ^ 2 ≤ 1 := by nlinarith
  simp_rw [young_rel_iff]
  set q := 1 - ω + ω ^ 2 * β ^ 2 / 4 with hq_def
  have hm : 1 - ω + ω ^ 2 * β ^ 2 / 2 = q + (ω * β) ^ 2 / 4 := by rw [hq_def]; ring
  unfold youngRadius
  split_ifs with hω
  · -- The larger real root `m + ω * β * √q`.
    have hq : 0 ≤ q := (le_two_div_iff h0 h2 hβ1).mp hω
    refine ⟨((1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √q : ℝ) : ℂ), ?_, ?_⟩
    · rw [← Complex.ofReal_sub, ← Complex.ofReal_pow]
      congr 1
      rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hq]
    · rw [Complex.norm_real, Real.norm_of_nonneg (by rw [hm]; positivity)]
  · -- A nonreal root `m + i * ω * β * √(-q)`, of modulus `ω - 1`.
    have hq : q < 0 := by
      rw [le_two_div_iff h0 h2 hβ1] at hω
      exact not_le.mp hω
    have hω1 : 1 < ω := by nlinarith [sq_nonneg (ω * β)]
    have ht : (ω * β * √(-q)) ^ 2 = -((ω * β) ^ 2 * q) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hlam : (((1 - ω + ω ^ 2 * β ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((ω * β * √(-q) : ℝ) : ℂ) -
        ((1 - ω + ω ^ 2 * β ^ 2 / 2 : ℝ) : ℂ)) ^ 2 = (((ω * β) ^ 2 * q : ℝ) : ℂ) := by
      rw [add_sub_cancel_left, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ht]
      push_cast
      ring
    refine ⟨_, hlam, ?_⟩
    refine (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).mp ?_
    rw [sq_norm_eq_of_sq_sub_eq (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq.le) hlam, hm]
    ring

/-- `youngRadius ω β < 1` for `0 < ω < 2` and `0 ≤ β < 1`. -/
private theorem youngRadius_lt_one {ω β : ℝ} (h0 : 0 < ω) (h2 : ω < 2) (hβ0 : 0 ≤ β)
    (hβ : β < 1) : youngRadius ω β < 1 := by
  have hβ1 : β ^ 2 ≤ 1 := by nlinarith
  unfold youngRadius
  split_ifs with hω
  · set q := 1 - ω + ω ^ 2 * β ^ 2 / 4 with hq_def
    have hq : 0 ≤ q := (le_two_div_iff h0.le h2 hβ1).mp hω
    -- `β * √q < 1 - ω * β ^ 2 / 2`, comparing squares: `β ^ 2 * q` and `(1 - ω * β ^ 2 / 2) ^ 2`
    -- differ by `1 - β ^ 2 > 0`.
    have hu : 0 < 1 - ω * β ^ 2 / 2 := by nlinarith
    have hsq : (β * √q) ^ 2 < (1 - ω * β ^ 2 / 2) ^ 2 := by
      have : β ^ 2 < 1 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hq, hq_def]
      nlinarith
    have hlt : β * √q < 1 - ω * β ^ 2 / 2 :=
      lt_of_pow_lt_pow_left₀ 2 hu.le hsq
    nlinarith
  · linarith

end Scalar

/-! ### Young's formula -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℂ}

/-- If `A` is consistently ordered with nonzero diagonal entries and its Jacobi matrix has real
spectrum, then the spectral radius `β` of the Jacobi matrix is one of its eigenvalues: some
eigenvalue has modulus `β`, so it is `β` or `-β`, and the spectrum is symmetric about `0`. -/
theorem IsConsistentlyOrdered.ofReal_toReal_spectralRadius_jacobiMatrix_mem_spectrum
    [Nonempty ι] (hA : A.IsConsistentlyOrdered) (hD : ∀ i, A i i ≠ 0)
    (hreal : ∀ μ ∈ spectrum ℂ (jacobiMatrix A), μ.im = 0) :
    ((spectralRadius ℂ (jacobiMatrix A)).toReal : ℂ) ∈ spectrum ℂ (jacobiMatrix A) := by
  -- The spectrum and the spectral radius do not depend on a norm on matrices; the operator norm
  -- only makes Mathlib's attainment lemma for Banach algebras applicable.
  obtain ⟨μ, hμ, hρ⟩ := open scoped Matrix.Norms.Operator in
    exists_eNorm_spectrum_eq_spectralRadius_of_nonempty
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (jacobiMatrix A))
  have hμre : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [hreal μ hμ])
  rw [← hρ, toReal_eNorm, ← Complex.abs_re_eq_norm.mpr (hreal μ hμ)]
  rcases abs_cases μ.re with ⟨h, -⟩ | ⟨h, -⟩
  · rwa [h, ← hμre]
  · rw [h, Complex.ofReal_neg, ← hμre]
    exact hA.neg_mem_spectrum_jacobiMatrix hD hμ

/-- **Young's formula.** Let `A` be a consistently ordered complex matrix of order at least one
with nonzero diagonal entries, whose Jacobi matrix has real spectrum and spectral radius `β < 1`,
and let `ω_opt = 2 / (1 + √(1 - β ^ 2))`. For `0 ≤ ω < 2` the SOR matrix has spectral radius
`1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4)` if `ω ≤ ω_opt`, and `ω - 1`
otherwise. -/
theorem IsConsistentlyOrdered.spectralRadius_sorMatrix_eq [Nonempty ι]
    (hA : A.IsConsistentlyOrdered) (hD : ∀ i, A i i ≠ 0)
    (hreal : ∀ μ ∈ spectrum ℂ (jacobiMatrix A), μ.im = 0)
    (hβ : spectralRadius ℂ (jacobiMatrix A) < 1) {ω : ℝ} (h0 : 0 ≤ ω) (h2 : ω < 2) :
    let β := (spectralRadius ℂ (jacobiMatrix A)).toReal
    spectralRadius ℂ (sorMatrix A (ω : ℂ)) =
      ENNReal.ofReal (if ω ≤ 2 / (1 + √(1 - β ^ 2)) then
        1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4) else ω - 1) := by
  intro β
  -- The right side is `youngRadius ω β` by definition; the statement spells the formula out.
  change _ = ENNReal.ofReal (youngRadius ω β)
  have hne : spectralRadius ℂ (jacobiMatrix A) ≠ ⊤ := hβ.ne_top
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  have hβ1 : β < 1 :=
    ((ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).mpr hβ).trans_eq ENNReal.toReal_one
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun lam hlam ↦ ?_) ?_
  · -- Every eigenvalue of the SOR matrix is a root of Young's quadratic for a real `μ`
    -- with `|μ| ≤ β`.
    obtain ⟨μ, hμ, hrel⟩ := (hA.mem_spectrum_sorMatrix_iff hD _ _).mp hlam
    have hμre : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [hreal μ hμ])
    have hμβ : |μ.re| ≤ β := by
      -- Unfold the local definition of `β` to compare it with `‖μ‖ₑ`.
      change |μ.re| ≤ (spectralRadius ℂ (jacobiMatrix A)).toReal
      rw [Complex.abs_re_eq_norm.mpr (hreal μ hμ), ← ENNReal.ofReal_le_iff_le_toReal hne,
        ofReal_norm, spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ ↦ ‖k‖ₑ) μ hμ
    rw [hμre] at hrel
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_youngRadius h0 h2 hμβ hβ1 hrel)
  · -- The root of Young's quadratic for `μ = β` of largest modulus is an eigenvalue.
    obtain ⟨lam, hrel, hnorm⟩ := exists_norm_eq_youngRadius h0 h2 hβ0 hβ1
    have hlam : lam ∈ spectrum ℂ (sorMatrix A (ω : ℂ)) :=
      (hA.mem_spectrum_sorMatrix_iff hD _ _).mpr
        ⟨_, hA.ofReal_toReal_spectralRadius_jacobiMatrix_mem_spectrum hD hreal, hrel⟩
    rw [← hnorm, ofReal_norm]
    exact le_iSup₂ (f := fun k _ ↦ ‖k‖ₑ) lam hlam

/-- **Convergence of SOR for consistently ordered matrices.** If `A` is a consistently ordered
complex matrix with nonzero diagonal entries whose Jacobi matrix has real spectrum and spectral
radius less than one, then the SOR matrix has spectral radius less than one for every
`0 < ω < 2`. -/
theorem IsConsistentlyOrdered.spectralRadius_sorMatrix_lt_one (hA : A.IsConsistentlyOrdered)
    (hD : ∀ i, A i i ≠ 0) (hreal : ∀ μ ∈ spectrum ℂ (jacobiMatrix A), μ.im = 0)
    (hβ : spectralRadius ℂ (jacobiMatrix A) < 1) {ω : ℝ} (h0 : 0 < ω) (h2 : ω < 2) :
    spectralRadius ℂ (sorMatrix A (ω : ℂ)) < 1 := by
  cases isEmpty_or_nonempty ι
  · simp
  rw [hA.spectralRadius_sorMatrix_eq hD hreal hβ h0.le h2, ENNReal.ofReal_lt_one]
  exact youngRadius_lt_one h0 h2 ENNReal.toReal_nonneg
    (((ENNReal.toReal_lt_toReal hβ.ne_top ENNReal.one_ne_top).mpr hβ).trans_eq ENNReal.toReal_one)

end Matrix
