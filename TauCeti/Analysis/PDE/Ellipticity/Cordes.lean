/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Cordes' condition on a real square matrix

A nonzero matrix `a ∈ ℝ^{d×d}` satisfies Cordes' condition with `ε ∈ (0, 1]` when
`(tr a)² ≥ (d - 1 + ε) |a|²`, where `|a|² = Σ_{i,j} a_{ij}²` is the squared Frobenius norm. With
`γ = tr a / |a|²`, the matrix `γ a - I` then has `|γ a - I|² = d - (tr a)² / |a|² ≤ 1 - ε`. This
algebraic fact makes the nondivergence operator `a : ∇²u` a small perturbation of a multiple of the
Laplacian, which is the base of Cordes' theory of strong solutions.

## Main definitions

* `Matrix.frobSq`: the squared Frobenius norm `Σ_{i,j} a_{ij}²` of a real square matrix.
* `Matrix.IsCordes`: Cordes' condition `a ≠ 0`, `0 < ε ≤ 1` and `(d - 1 + ε) |a|² ≤ (tr a)²`.

## Main statements

* `Matrix.frobSq_eq_trace_mul_transpose`: `|a|² = tr (a aᵀ)`.
* `Matrix.frobSq_eq_norm_sq`: `|a|² = ‖a‖ ^ 2` for the Frobenius norm of `a`.
* `Matrix.frobSq_smul_sub_one`: `|γ a - I|² = d - (tr a)² / |a|²` for `γ = tr a / |a|²`.
* `Matrix.frobenius_smul_sub_one_le`: under Cordes' condition with `ε`, `|γ a - I|² ≤ 1 - ε`.
* `Matrix.isCordes_one_add_proj_iff`: for `d ≥ 3`, `b > -1` and a unit vector `v`, the matrix
  `I + b v vᵀ` satisfies Cordes' condition with some `ε` if and only if `b < d / (d - 2)`.
* `Matrix.IsSymm.isCordes_fin_two_iff`: in the plane, a symmetric `a` satisfies Cordes' condition
  with `ε` exactly when `a ≠ 0`, `0 < ε ≤ 1` and `ε |a|² ≤ 2 det a`, since
  `(tr a)² - |a|² = 2 det a` (`Matrix.IsSymm.trace_sq_sub_frobSq_fin_two`).
* `Matrix.IsSymm.isCordes_fin_two`: in the plane, a symmetric `a` with
  `λ |ξ|² ≤ a ξ · ξ ≤ Λ |ξ|²`, `0 < λ`, satisfies Cordes' condition with
  `ε = 2 λ Λ / (λ² + Λ²)`; `Matrix.isCordes_diagonal_fin_two_iff` shows, at `diag(λ, Λ)`, that
  this `ε` is the largest possible.

In the plane, then, Cordes' condition is no restriction beyond uniform ellipticity: if the
eigenvalues of `a` lie in `[λ, Λ]`, then `2 det a / |a|² = 2 t / (1 + t²)` for the ratio
`t ∈ [λ / Λ, Λ / λ]` of the eigenvalues, which is least at the endpoints.

## References

* G. Talenti, *Sopra una classe di equazioni ellittiche a coefficienti misurabili*, Ann. Mat. Pura
  Appl. (4) 69 (1965), 285-304.
* A. Maugeri, D. K. Palagachev, L. G. Softova, *Elliptic and Parabolic Equations with
  Discontinuous Coefficients*, Mathematical Research 109, Wiley-VCH, 2000.
-/

public section

namespace Matrix

variable {d : ℕ}

/-- `|a|² = Σ_{i,j} a_{ij}²`, the squared Frobenius norm of a real square matrix. -/
def frobSq (a : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ j, a i j ^ 2

/-- Unfolding lemma for `Matrix.frobSq`. -/
theorem frobSq_def (a : Matrix (Fin d) (Fin d) ℝ) : frobSq a = ∑ i, ∑ j, a i j ^ 2 :=
  (rfl)

/-- Cordes' condition with `ε ∈ (0, 1]`: `a ≠ 0` and `(tr a)² ≥ (d - 1 + ε) |a|²`. -/
def IsCordes (a : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : Prop :=
  a ≠ 0 ∧ 0 < ε ∧ ε ≤ 1 ∧ ((d : ℝ) - 1 + ε) * frobSq a ≤ (Matrix.trace a) ^ 2

/-- Unfolding lemma for `Matrix.IsCordes`. -/
theorem isCordes_iff {a : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} :
    IsCordes a ε ↔
      a ≠ 0 ∧ 0 < ε ∧ ε ≤ 1 ∧ ((d : ℝ) - 1 + ε) * frobSq a ≤ (Matrix.trace a) ^ 2 :=
  Iff.rfl

/-- The squared Frobenius norm is the trace of `a aᵀ`. -/
theorem frobSq_eq_trace_mul_transpose (a : Matrix (Fin d) (Fin d) ℝ) :
    frobSq a = (a * aᵀ).trace := by
  rw [← sum_hadamard_eq]
  simp only [frobSq_def, hadamard_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- `frobSq a` is the square of the Frobenius norm `‖a‖` of `Matrix.Norms.Frobenius`. -/
theorem frobSq_eq_norm_sq (a : Matrix (Fin d) (Fin d) ℝ) : frobSq a = ‖a‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_norm_sq, frobSq_def, Real.norm_eq_abs, sq_abs]

/-- The squared Frobenius norm is nonnegative. -/
theorem frobSq_nonneg (a : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq a := by
  rw [frobSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Frobenius norm vanishes only at the zero matrix. -/
@[simp]
theorem frobSq_eq_zero_iff {a : Matrix (Fin d) (Fin d) ℝ} : frobSq a = 0 ↔ a = 0 := by
  rw [frobSq_eq_trace_mul_transpose, ← conjTranspose_eq_transpose_of_trivial,
    trace_mul_conjTranspose_self_eq_zero_iff]

/-- The squared Frobenius norm of the zero matrix is `0`. -/
@[simp]
theorem frobSq_zero : frobSq (0 : Matrix (Fin d) (Fin d) ℝ) = 0 :=
  frobSq_eq_zero_iff.2 rfl

/-- The squared Frobenius norm is positive exactly at a nonzero matrix. -/
theorem frobSq_pos {a : Matrix (Fin d) (Fin d) ℝ} : 0 < frobSq a ↔ a ≠ 0 :=
  (frobSq_nonneg a).lt_iff_ne'.trans frobSq_eq_zero_iff.not

/-- `|c a|² = c² |a|²`. -/
@[simp]
theorem frobSq_smul (c : ℝ) (a : Matrix (Fin d) (Fin d) ℝ) :
    frobSq (c • a) = c ^ 2 * frobSq a := by
  simp only [frobSq_def, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- The squared Frobenius norm of the identity matrix of size `d` is `d`. -/
@[simp]
theorem frobSq_one : frobSq (1 : Matrix (Fin d) (Fin d) ℝ) = d := by
  rw [frobSq_eq_trace_mul_transpose, transpose_one, mul_one, trace_one, Fintype.card_fin]

/-- `|a - I|² = |a|² - 2 tr a + d`. -/
theorem frobSq_sub_one (a : Matrix (Fin d) (Fin d) ℝ) :
    frobSq (a - 1) = frobSq a - 2 * a.trace + d := by
  simp only [frobSq_eq_trace_mul_transpose, transpose_sub, transpose_one, sub_mul, mul_sub,
    mul_one, one_mul, trace_sub, trace_transpose, trace_one, Fintype.card_fin]
  ring

/-- With `γ = tr a / |a|²`, `|γ a - I|² = d - (tr a)² / |a|²`. -/
theorem frobSq_smul_sub_one (a : Matrix (Fin d) (Fin d) ℝ) :
    frobSq ((Matrix.trace a / frobSq a) • a - 1) = (d : ℝ) - Matrix.trace a ^ 2 / frobSq a := by
  rw [frobSq_sub_one, frobSq_smul, trace_smul, smul_eq_mul]
  rcases eq_or_ne (frobSq a) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- Under Cordes' condition with `ε`, and with `γ = tr a / |a|²`, `|γ a - I|² ≤ 1 - ε`. -/
theorem frobenius_smul_sub_one_le {a : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (h : IsCordes a ε) :
    frobSq ((Matrix.trace a / frobSq a) • a - 1) ≤ 1 - ε := by
  obtain ⟨ha, -, -, hc⟩ := isCordes_iff.1 h
  rw [frobSq_smul_sub_one]
  have hle : (d : ℝ) - 1 + ε ≤ Matrix.trace a ^ 2 / frobSq a := (le_div_iff₀ (frobSq_pos.2 ha)).2 hc
  linarith

/-- `|I + b v vᵀ|² = d + 2 b |v|² + b² |v|⁴`. -/
theorem frobSq_one_add_smul_vecMulVec (b : ℝ) (v : Fin d → ℝ) :
    frobSq (1 + b • vecMulVec v v) = d + 2 * b * (v ⬝ᵥ v) + b ^ 2 * (v ⬝ᵥ v) ^ 2 := by
  rw [frobSq_eq_trace_mul_transpose]
  simp only [transpose_add, transpose_one, transpose_smul, transpose_vecMulVec, mul_add, add_mul,
    one_mul, mul_one, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, trace_add, trace_one,
    trace_smul, trace_vecMulVec, dotProduct_smul, Fintype.card_fin, smul_eq_mul]
  ring

/-- For `d ≥ 3`, `b > -1` and a unit vector `v`, the matrix `I + b v vᵀ` satisfies Cordes'
condition with some `ε` if and only if `b < d / (d - 2)`. -/
theorem isCordes_one_add_proj_iff (hd : 3 ≤ d) {b : ℝ} (hb : -1 < b) {v : Fin d → ℝ}
    (hv : ∑ i, v i ^ 2 = 1) :
    (∃ ε, IsCordes (1 + b • Matrix.vecMulVec v v) ε) ↔ b < (d : ℝ) / ((d : ℝ) - 2) := by
  have hvv : v ⬝ᵥ v = 1 := by simpa only [dotProduct, sq] using hv
  have hT : trace (1 + b • vecMulVec v v) = d + b := by
    rw [trace_add, trace_one, Fintype.card_fin, trace_smul, trace_vecMulVec, hvv, smul_eq_mul,
      mul_one]
  have hF : frobSq (1 + b • vecMulVec v v) = d + 2 * b + b ^ 2 := by
    rw [frobSq_one_add_smul_vecMulVec, hvv]
    ring
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hFpos : 0 < (d : ℝ) + 2 * b + b ^ 2 := by nlinarith
  simp only [isCordes_iff, hT, hF]
  constructor
  · rintro ⟨ε, -, hε, -, h⟩
    rw [lt_div_iff₀ (by linarith)]
    by_contra! hcon
    nlinarith [mul_nonneg (sub_nonneg.2 hcon) (by linarith : (0 : ℝ) ≤ b + 1), mul_pos hε hFpos]
  · intro hlt
    have hb' : b * (d - 2) < d := (lt_div_iff₀ (by linarith)).1 hlt
    have hq : ((d : ℝ) - 1) * (d + 2 * b + b ^ 2) < (d + b) ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hb') (by linarith : (0 : ℝ) < b + 1)]
    refine ⟨min 1 ((d + b) ^ 2 / (d + 2 * b + b ^ 2) - (d - 1)), ?_,
      lt_min one_pos (sub_pos.2 ((lt_div_iff₀ hFpos).2 hq)), min_le_left _ _, ?_⟩
    · exact frobSq_pos.1 (by rwa [hF])
    · rw [← le_div_iff₀ hFpos]
      linarith [min_le_right 1 ((d + b) ^ 2 / (d + 2 * b + b ^ 2) - (d - 1))]

/-! ### Cordes' condition in the plane -/

section FinTwo

variable {a : Matrix (Fin 2) (Fin 2) ℝ} {ε : ℝ}

/-- In the plane, `(tr a)² - |a|² = 2 det a` for a symmetric matrix `a`. -/
theorem IsSymm.trace_sq_sub_frobSq_fin_two (ha : a.IsSymm) :
    a.trace ^ 2 - frobSq a = 2 * a.det := by
  have hq : a 1 0 = a 0 1 := ha.apply 0 1
  simp only [frobSq_def, trace_fin_two, det_fin_two, Fin.sum_univ_two, hq]
  ring

/-- **Cordes' condition in the plane.** A symmetric `2 × 2` matrix `a` satisfies Cordes' condition
with `ε` exactly when `a ≠ 0`, `0 < ε ≤ 1` and `ε |a|² ≤ 2 det a`. -/
theorem IsSymm.isCordes_fin_two_iff (ha : a.IsSymm) :
    IsCordes a ε ↔ a ≠ 0 ∧ 0 < ε ∧ ε ≤ 1 ∧ ε * frobSq a ≤ 2 * a.det := by
  have h (F T : ℝ) : (((2 : ℕ) : ℝ) - 1 + ε) * F ≤ T ↔ ε * F ≤ T - F := by
    push_cast
    constructor <;> intro h <;> linarith
  rw [isCordes_iff, ← ha.trace_sq_sub_frobSq_fin_two, h]

/-- The scalar inequality behind `Matrix.IsSymm.isCordes_fin_two`, for the entries `p, q, r` of a
symmetric `2 × 2` matrix `a` with `λ ≤ a ≤ Λ`: then `λΛ (p + r)² ≤ (pr - q²)(λ + Λ)²`. -/
private theorem mul_mul_add_sq_le_of_fin_two {lam Lam p q r : ℝ} (hlam : 0 ≤ lam)
    (hp : lam ≤ p) (hp' : p ≤ Lam) (hr : lam ≤ r) (hr' : r ≤ Lam)
    (hdl : q ^ 2 ≤ (p - lam) * (r - lam)) (hdu : q ^ 2 ≤ (Lam - p) * (Lam - r)) :
    lam * Lam * (p + r) ^ 2 ≤ (p * r - q ^ 2) * (lam + Lam) ^ 2 := by
  have hLam : 0 ≤ Lam := by linarith
  -- `tr ((a - λ)(Λ - a)) ≥ 0`: by the AM-GM inequality, since the two determinant bounds give
  -- `q⁴ ≤ ((p - λ)(Λ - p)) ((r - λ)(Λ - r))`.
  have hA : 0 ≤ (p - lam) * (Lam - p) := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ (r - lam) * (Lam - r) := mul_nonneg (by linarith) (by linarith)
  have hq4 : q ^ 2 * q ^ 2 ≤ ((p - lam) * (Lam - p)) * ((r - lam) * (Lam - r)) := by
    calc q ^ 2 * q ^ 2 ≤ ((p - lam) * (r - lam)) * ((Lam - p) * (Lam - r)) :=
          mul_le_mul hdl hdu (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
      _ = ((p - lam) * (Lam - p)) * ((r - lam) * (Lam - r)) := by ring
  have hT : 2 * q ^ 2 ≤ (p - lam) * (Lam - p) + (r - lam) * (Lam - r) := by
    nlinarith [sq_nonneg ((p - lam) * (Lam - p) - (r - lam) * (Lam - r))]
  -- `(pr - q²)(λ + Λ)² - λΛ(p + r)²` is `Λ² det (a - λ) + λ² det (Λ - a) + λΛ tr ((a - λ)(Λ - a))`.
  nlinarith [mul_nonneg (sq_nonneg Lam) (sub_nonneg.2 hdl),
    mul_nonneg (sq_nonneg lam) (sub_nonneg.2 hdu),
    mul_nonneg (mul_nonneg hlam hLam) (sub_nonneg.2 hT)]

/-- **Cordes' condition in the plane from the ellipticity constants.** A symmetric `2 × 2` matrix
`a` with `λ |ξ|² ≤ a ξ · ξ ≤ Λ |ξ|²` for every `ξ`, where `0 < λ`, satisfies Cordes' condition with
`ε = 2 λ Λ / (λ² + Λ²)`. So in the plane every bounded, uniformly elliptic, symmetric coefficient
field satisfies Cordes' condition, with a constant depending only on `λ` and `Λ`. -/
theorem IsSymm.isCordes_fin_two (ha : a.IsSymm) {lam Lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ ξ : Fin 2 → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ a *ᵥ ξ)
    (hup : ∀ ξ : Fin 2 → ℝ, ξ ⬝ᵥ a *ᵥ ξ ≤ Lam * (ξ ⬝ᵥ ξ)) :
    IsCordes a (2 * lam * Lam / (lam ^ 2 + Lam ^ 2)) := by
  have hq : a 1 0 = a 0 1 := ha.apply 0 1
  -- The quadratic form of `a` and the squared norm at `(x, y)`.
  have hform (x y : ℝ) : ![x, y] ⬝ᵥ a *ᵥ ![x, y] =
      a 0 0 * (x * x) + 2 * a 0 1 * x * y + a 1 1 * (y * y) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hq]
    ring
  have hnorm (x y : ℝ) : ![x, y] ⬝ᵥ ![x, y] = x * x + y * y := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  -- The diagonal entries lie in `[λ, Λ]`.
  have hp := hlow ![1, 0]
  have hp' := hup ![1, 0]
  have hr := hlow ![0, 1]
  have hr' := hup ![0, 1]
  norm_num [hform, hnorm] at hp hp' hr hr'
  -- `a - λ` and `Λ - a` are positive semidefinite, so their determinants are nonnegative: the
  -- quadratic polynomials `x ↦ (a - λ)(x, 1)` and `x ↦ (Λ - a)(x, 1)` have no sign change.
  have hdl : discrim (a 0 0 - lam) (2 * a 0 1) (a 1 1 - lam) ≤ 0 := discrim_le_zero fun x ↦ by
    have := hlow ![x, 1]
    rw [hform, hnorm] at this
    linarith
  have hdu : discrim (Lam - a 0 0) (-(2 * a 0 1)) (Lam - a 1 1) ≤ 0 := discrim_le_zero fun x ↦ by
    have := hup ![x, 1]
    rw [hform, hnorm] at this
    linarith
  rw [discrim] at hdl hdu
  have hfrob : frobSq a = a 0 0 ^ 2 + 2 * a 0 1 ^ 2 + a 1 1 ^ 2 := by
    simp only [frobSq_def, Fin.sum_univ_two, hq]
    ring
  have hdet : a.det = a 0 0 * a 1 1 - a 0 1 ^ 2 := by
    rw [det_fin_two, hq]
    ring
  have hLam : 0 < Lam := by linarith
  have hS : 0 < lam ^ 2 + Lam ^ 2 := by positivity
  have hE := mul_mul_add_sq_le_of_fin_two (q := a 0 1) hlam.le hp hp' hr hr' (by linarith)
    (by linarith)
  refine ha.isCordes_fin_two_iff.2 ⟨fun h ↦ ?_, by positivity, ?_, ?_⟩
  · have h00 : a 0 0 = 0 := congrFun (congrFun h 0) 0
    linarith
  · rw [div_le_one hS]
    nlinarith [sq_nonneg (lam - Lam)]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hS, hfrob, hdet]
    nlinarith

/-- **The planar Cordes constant is optimal.** The diagonal matrix `diag(λ, Λ)` satisfies Cordes'
condition with `ε` exactly when `0 < ε ≤ 2 λ Λ / (λ² + Λ²)`. For `0 < λ ≤ Λ` its ellipticity
constants are `λ` and `Λ`, so the constant of `Matrix.IsSymm.isCordes_fin_two` cannot be
improved. -/
theorem isCordes_diagonal_fin_two_iff (lam Lam : ℝ) :
    IsCordes (diagonal ![lam, Lam]) ε ↔ 0 < ε ∧ ε ≤ 2 * lam * Lam / (lam ^ 2 + Lam ^ 2) := by
  have hF : frobSq (diagonal ![lam, Lam]) = lam ^ 2 + Lam ^ 2 := by
    simp [frobSq_def, Fin.sum_univ_two, diagonal_apply]
  have hD : (diagonal ![lam, Lam]).det = lam * Lam := by
    simp
  rw [(isSymm_diagonal _).isCordes_fin_two_iff, hF, hD]
  rcases (add_nonneg (sq_nonneg lam) (sq_nonneg Lam)).eq_or_lt with h | h
  · -- `λ = Λ = 0`: the matrix is zero, and the bound on `ε` reads `ε ≤ 0`.
    have hl : lam = 0 := by nlinarith [sq_nonneg lam, sq_nonneg Lam]
    have hL : Lam = 0 := by nlinarith [sq_nonneg lam, sq_nonneg Lam]
    subst hl hL
    refine iff_of_false (fun h' ↦ h'.1 ?_) fun h' ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp only [mul_zero, zero_div] at h'
      linarith [h'.1, h'.2]
  · have hne : diagonal ![lam, Lam] ≠ 0 := frobSq_pos.1 (hF ▸ h)
    rw [le_div_iff₀ h]
    constructor
    · rintro ⟨-, hε, -, h'⟩
      exact ⟨hε, by linarith⟩
    · rintro ⟨hε, h'⟩
      refine ⟨hne, hε, ?_, by linarith⟩
      by_contra! hc
      nlinarith [sq_nonneg (lam - Lam)]

end FinTwo

example {c : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) : IsCordes (c • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 := by
  refine isCordes_iff.2 ⟨frobSq_pos.1 ?_, one_pos, le_rfl, ?_⟩
  · rw [frobSq_smul, frobSq_one]
    exact mul_pos (sq_pos_iff.2 hc) (by exact_mod_cast Nat.pos_of_ne_zero hd)
  · rw [frobSq_smul, frobSq_one, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)

example : IsCordes (diagonal ![(1 : ℝ), 4]) (8 / 17) := by
  refine isCordes_iff.2 ⟨fun h ↦ ?_, by norm_num, by norm_num, ?_⟩
  · simpa using congrFun (congrFun h 0) 0
  · norm_num [frobSq_def, trace, Fin.sum_univ_two, diagonal_apply]

end Matrix
