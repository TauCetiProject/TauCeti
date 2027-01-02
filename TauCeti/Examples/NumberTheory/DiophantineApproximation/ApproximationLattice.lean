/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ApproximationLattice.Enumeration
public import TauCeti.NumberTheory.DiophantineApproximation.ApproximationLattice.Reduction
public import TauCeti.NumberTheory.Enclosure.Archimedean
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced

/-!
# Checks for approximation lattices of linear forms

* For the weight `1` and `φ = (3, 7)`, the lattice contains `(1, 3)` and not `(0, 1)`.
* For `φₙ = 0` the matrix of the lattice is singular, so its columns are not a basis.
* The integer matrix `Aᵀ * A` is the Gram matrix of the columns of `A` in Euclidean space.
* De Weger's Lemma 3.7 is the case of the homogeneous bound in which all weights are equal to `γ`,
  and all bounds and the margin are equal to `Y`. His Lemma 3.10 follows from the inhomogeneous
  bound with the same choices and `ε = 1` when `Y ≥ 1`.
* For the linear form `x₀ log 2 + x₁ log 3`, scaled by `10 ^ 8`, a shortest nonzero lattice vector
  is `(-1054, 4513)`. It follows that `|x₀ log 2 + x₁ log 3| ≥ 10 ^ (-5)` for all nonzero integer
  vectors with `|xᵢ| ≤ 1000`.
* The second reduction step in Tzanakis and de Weger's solution of a quartic Thue equation, for
  coefficients and a target rounded with errors at most `1` after scaling by `10 ^ 12`: if the
  absolute value of the inhomogeneous form is less than `63877.1 * exp (-3.303 * ‖x‖)`, then a lower
  bound `780` for the distance from the lattice reduces the bound `72` for the unknowns to `10`.
* For the linear form `x₀ + x₁ √2`, scaled by `100` and rounded to `φ = (100, 141)`, with the
  weight `1`, the bounds `X = (3, 3)` and `K = 6`: the lattice vectors of squared length at most
  `9 + 36 = 45` come only from `x = 0`, as a shortest nonzero lattice vector is
  `A (-7, 5) = (-7, 5)`, of squared length `74`. So every nonzero integer vector with
  `|x₀|, |x₁| ≤ 3` satisfies `100 |x₀ + x₁ √2| > 6 - |x₀| - |x₁| ≥ 0`.

## References

* B. M. M. de Weger, *Algorithms for Diophantine equations*, CWI Tract 65, 1989, §3.7, Lemmas 3.7
  and 3.8, and §3.8, Lemma 3.10.
* N. Tzanakis, B. M. M. de Weger, *On the practical solution of the Thue equation*, J. Number
  Theory 31 (1989), 99–132, §III.2.
-/

public section

open Matrix WithLp TauCeti

namespace TauCeti.Examples.NumberTheory.DiophantineApproximation

/-! ### The lattice -/

example : (approximationMatrix (fun _ : Fin 1 ↦ 1) ![3, 7]).det = 7 := by
  simp

example : ![1, 3] ∈ approximationLattice (fun _ : Fin 1 ↦ 1) ![3, 7] := by
  simp [mem_approximationLattice_iff_dvd]

example : ![0, 1] ∉ approximationLattice (fun _ : Fin 1 ↦ 1) ![3, 7] := by
  simp [mem_approximationLattice_iff_dvd]

/-- If the last coefficient vanishes, the matrix of the lattice is singular. -/
example (W : Fin 1 → ℤ) (a : ℤ) : (approximationMatrix W ![a, 0]).det = 0 := by
  simp

/-- The integer matrix `Aᵀ * A` is the Gram matrix of the columns of `A` in Euclidean space. -/
example {n : ℕ} (W : Fin n → ℤ) (φ : Fin (n + 1) → ℤ) :
    ((approximationMatrix W φ)ᵀ * approximationMatrix W φ).map (Int.cast : ℤ → ℝ) =
      gram ℝ fun j ↦ toLp 2 fun i ↦ (approximationMatrix W φ i j : ℝ) := by
  simpa [Matrix.map_mul_intCast, transpose_map] using
    conjTranspose_mul_self_eq_gram ((approximationMatrix W φ).map (Int.cast : ℤ → ℝ))

/-! ### De Weger's lemmas -/

variable {n : ℕ} {φ : Fin (n + 1) → ℤ} {θ : Fin (n + 1) → ℝ} {β ψ C Y : ℝ} {γ : ℤ}
  {x : Fin (n + 1) → ℤ}

/-- De Weger's Lemma 3.7, for `n + 1` variables. -/
example (hC : 0 ≤ C) (hγ : γ ≠ 0) (hφ₀ : φ (Fin.last n) ≠ 0)
    (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1)
    (hΓ : ∀ v ∈ approximationLattice (fun _ ↦ γ) φ, v ≠ 0 →
      ((n + 2) ^ 2 + n * γ ^ 2) * Y ^ 2 ≤ ‖toLp 2 (fun i ↦ (v i : ℝ))‖ ^ 2)
    (hx₀ : x ≠ 0) (hx : ∀ i, |(x i : ℝ)| ≤ Y) : Y ≤ C * |∑ i, (x i : ℝ) * θ i| := by
  refine le_mul_abs_sum_of_approximationLattice (X := fun _ ↦ Y) hC (fun _ ↦ hγ) hφ₀ hφ
    (le_of_eq ?_) hΓ hx₀ hx
  simp
  ring

/-- De Weger's Lemma 3.10, for `n + 1` variables. -/
example (hC : 0 ≤ C) (hY : 1 ≤ Y) (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1) (hψ : |ψ - C * β| ≤ 1)
    (hΓ : ∀ v ∈ approximationLattice (fun _ ↦ γ) φ,
      ((n + 3) ^ 2 + n * γ ^ 2) * Y ^ 2 ≤
        ‖toLp 2 (fun i ↦ (v i : ℝ)) - EuclideanSpace.single (Fin.last n) (-ψ)‖ ^ 2)
    (hx : ∀ i, |(x i : ℝ)| ≤ Y) : Y ≤ C * |β + ∑ i, (x i : ℝ) * θ i| := by
  refine le_mul_abs_add_sum_of_approximationLattice (X := fun _ ↦ Y) hC hφ hψ ?_ hΓ hx
  have h : (1 + (n + 1) * Y + Y) ^ 2 ≤ ((n + 3) * Y) ^ 2 := by
    gcongr
    linarith
  simp
  linarith

/-! ### The linear form `x₀ log 2 + x₁ log 3` -/

/-- A rational enclosure of `log 2` of width `5 / 10 ^ 10`. -/
noncomputable def logTwoEnclosure : RealEnclosure (Real.log 2) where
  interval := ⟨(0.6931471803, 0.6931471808), by norm_num⟩
  fst_le := by have := Real.log_two_gt_d9; push_cast; linarith
  le_snd := by have := Real.log_two_lt_d9; push_cast; linarith

/-- A rational enclosure of `log 3` of width `3 / 10 ^ 10`. -/
noncomputable def logThreeEnclosure : RealEnclosure (Real.log 3) where
  interval := ⟨(1.0986122885, 1.0986122888), by norm_num⟩
  fst_le := by have := Real.log_three_gt_d9; push_cast; linarith
  le_snd := by have := Real.log_three_lt_d9; push_cast; linarith

theorem scaledRound_logTwoEnclosure : logTwoEnclosure.scaledRound (10 ^ 8) = 69314718 := by
  rw [RealEnclosure.scaledRound_def, round_eq, Int.floor_eq_iff]
  norm_num [logTwoEnclosure]

theorem scaledRound_logThreeEnclosure : logThreeEnclosure.scaledRound (10 ^ 8) = 109861229 := by
  rw [RealEnclosure.scaledRound_def, round_eq, Int.floor_eq_iff]
  norm_num [logThreeEnclosure]

/-- The vector `(-1054, 4513)` lies in the approximation lattice of `(log 2, log 3)` for the scale
`10 ^ 8`. -/
example : ![-1054, 4513] ∈ approximationLattice (fun _ : Fin 1 ↦ 1) ![69314718, 109861229] := by
  simp [mem_approximationLattice_iff_dvd]

/-- Every nonzero vector of the approximation lattice of `(log 2, log 3)` for the scale `10 ^ 8` has
squared length at least `21478085`, the squared length of `(-1054, 4513)`. -/
theorem le_norm_sq_of_mem_approximationLattice_log {v : Fin 2 → ℤ}
    (hv : v ∈ approximationLattice (fun _ : Fin 1 ↦ 1) ![69314718, 109861229]) (hv₀ : v ≠ 0) :
    21478085 ≤ ‖toLp 2 (fun i ↦ (v i : ℝ))‖ ^ 2 := by
  obtain ⟨x, rfl⟩ := mem_approximationLattice.mp hv
  -- The coordinates `p`, `q` of `A x` in the reduced basis `(-1054, 4513)`, `(-22619, -7383)`.
  obtain ⟨p, hp⟩ : ∃ p, p = 14271 * x 0 + 22619 * x 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = -665 * x 0 - 1054 * x 1 := ⟨_, rfl⟩
  have h₀ : x 0 = -1054 * p - 22619 * q := by linarith
  have h₁ : x 1 = 665 * p + 14271 * q := by linarith
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! h
    refine hv₀ ?_
    have : x = 0 := by
      ext i
      fin_cases i <;> simp [h₀, h₁, h.1, h.2]
    rw [this, mulVec_zero]
  have key : 21478085 ≤ x 0 ^ 2 + (x 0 * 69314718 + x 1 * 109861229) ^ 2 := by
    have : x 0 ^ 2 + (x 0 * 69314718 + x 1 * 109861229) ^ 2 =
        21478085 * p ^ 2 - 18958106 * (p * q) + 566127850 * q ^ 2 := by
      rw [h₀, h₁]
      ring
    rw [this]
    by_cases hq₀ : q = 0
    · have : 0 < p ^ 2 := by have := hpq.resolve_right (not_not.mpr hq₀); positivity
      subst hq₀
      linarith
    · have hf : IsReducedForm ⟨21478085, -18958106, 566127850⟩ := by decide
      have := hf.c_le_eval p hq₀
      simp only [BinaryQuadraticForm.eval_mk] at this
      linarith
  rw [norm_sq_approximationMatrix_mulVec]
  simpa using (Int.cast_le (R := ℝ)).mpr key

/-- For every nonzero integer vector with `|x₀|, |x₁| ≤ 1000`, the value of
`|x₀ log 2 + x₁ log 3|` is at least `10 ^ (-5)`. -/
theorem le_abs_mul_log_two_add_mul_log_three {x : Fin 2 → ℤ} (hx₀ : x ≠ 0)
    (hx : ∀ i, |x i| ≤ 1000) : 1 / 10 ^ 5 ≤ |x 0 * Real.log 2 + x 1 * Real.log 3| := by
  have h₂ := logTwoEnclosure.abs_scaledRound_sub_mul_le_one (C := 10 ^ 8)
    (by norm_num [logTwoEnclosure, NonemptyInterval.length])
  have h₃ := logThreeEnclosure.abs_scaledRound_sub_mul_le_one (C := 10 ^ 8)
    (by norm_num [logThreeEnclosure, NonemptyInterval.length])
  rw [scaledRound_logTwoEnclosure] at h₂
  rw [scaledRound_logThreeEnclosure] at h₃
  have h : 1000 ≤ ((10 ^ 8 : ℚ) : ℝ) *
      |∑ i : Fin 2, (x i : ℝ) * ![Real.log 2, Real.log 3] i| :=
    le_mul_abs_sum_of_approximationLattice (X := fun _ ↦ 1000) (by positivity) (by simp) (by simp)
      (Fin.forall_fin_two.mpr ⟨h₂, h₃⟩) (by norm_num)
      (fun _ hv hv₀ ↦ le_norm_sq_of_mem_approximationLattice_log hv hv₀) hx₀
      (fun i ↦ by exact_mod_cast hx i)
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one] at h
  push_cast at h
  linarith

/-! ### A reduction step for a Thue equation -/

/-- The second reduction step of Tzanakis and de Weger, for the scale `10 ^ 12`: if the coefficients
and the target are rounded with errors at most `1`, three unknowns are bounded by `72`, the distance
from the lattice is at least `780`, and the absolute value of the inhomogeneous form is less than
`63877.1 * exp (-3.303 * ‖x‖)`, then the unknowns are bounded by `10`. -/
example {φ : Fin 3 → ℤ} {θ : Fin 3 → ℝ} {β ψ : ℝ} {x : Fin 3 → ℤ}
    (hφ : ∀ i, |(φ i : ℝ) - 10 ^ 12 * θ i| ≤ 1) (hψ : |ψ - 10 ^ 12 * β| ≤ 1)
    (hΓ : ∀ v ∈ approximationLattice (fun _ ↦ 1) φ,
      780 ^ 2 ≤ ‖toLp 2 (fun i ↦ (v i : ℝ)) - EuclideanSpace.single (Fin.last 2) (-ψ)‖ ^ 2)
    (hx : ∀ i, |(x i : ℝ)| ≤ 72)
    (hlt : |β + ∑ i, (x i : ℝ) * θ i| < 63877.1 * Real.exp (-(3.303 * ‖x‖))) :
    ∀ i, |x i| ≤ 10 := by
  have h := norm_lt_log_div_of_approximationLattice_sub_single (μ := 216) (X := fun _ ↦ 72)
    hφ hψ (by norm_num) (by norm_num) hΓ hx (by norm_num) hlt
  have hlog : Real.log (63877.1 * 10 ^ 12 / 216) ≤ 36 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc (63877.1 * 10 ^ 12 / 216 : ℝ) ≤ 2.7 ^ 36 := by norm_num
      _ ≤ Real.exp 1 ^ 36 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp 36 := by rw [← Real.exp_natCast_mul]; norm_num
  have h₁₁ : ‖x‖ < 11 := h.trans_le <| by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  intro i
  have : (|x i| : ℝ) < 11 := by
    simpa [Int.norm_eq_abs] using (norm_le_pi_norm x i).trans_lt h₁₁
  exact Int.lt_add_one_iff.mp (by exact_mod_cast this)

/-! ### Enumeration of the short vectors for `x₀ + x₁ √2` -/

/-- For the weight `1` and `φ = (100, 141)`, the only integer vector `x` with
`x₀² + (100 x₀ + 141 x₁)² ≤ 45` is `0`. -/
theorem ellipsoidPoints_approximationMatrix_sqrt_two :
    (((approximationMatrix (fun _ : Fin 1 ↦ 1) ![100, 141]).map (Int.cast : ℤ → ℝ))ᵀ *
      (approximationMatrix (fun _ : Fin 1 ↦ 1) ![100, 141]).map (Int.cast : ℤ → ℝ)).ellipsoidPoints
        0 45 = {0} := by
  ext x
  rw [mem_ellipsoidPoints_approximationMatrix (ψ := 0) (by simp), Set.mem_singleton_iff]
  constructor
  · intro h
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h
    have h' : x 0 ^ 2 + (x 0 * 100 + x 1 * 141) ^ 2 ≤ 45 := by
      have : ((x 0 ^ 2 + (x 0 * 100 + x 1 * 141) ^ 2 : ℤ) : ℝ) ≤ (45 : ℤ) := by
        push_cast
        simpa using h
      exact_mod_cast this
    have h₀ : x 0 ≤ 6 ∧ -6 ≤ x 0 := by constructor <;> nlinarith [sq_nonneg (x 0 * 100 + x 1 * 141)]
    have h₁ : x 0 * 100 + x 1 * 141 ≤ 6 ∧ -6 ≤ x 0 * 100 + x 1 * 141 := by
      constructor <;> nlinarith [sq_nonneg (x 0)]
    have hx : x 0 = 0 ∧ x 1 = 0 := by
      obtain ⟨a, ha⟩ : ∃ a, x 0 = a := ⟨_, rfl⟩
      rw [ha] at h₀ h₁ ⊢
      obtain ⟨h₀, h₀'⟩ := h₀
      interval_cases a <;> omega
    ext i
    fin_cases i <;> simp [hx]
  · rintro rfl
    norm_num

/-- As the only integer point is `0`, every nonzero lattice vector has squared length greater
than `45`. -/
example {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    45 < ‖toLp 2 (fun i ↦
      ((approximationMatrix (fun _ : Fin 1 ↦ 1) ![100, 141] *ᵥ x) i : ℝ))‖ ^ 2 := by
  have h := (mem_ellipsoidPoints_approximationMatrix (W := fun _ : Fin 1 ↦ 1) (φ := ![100, 141])
    (ψ := 0) (t := 0) (x := x) (R := 45) (by simp)).not.mp
    (by rw [ellipsoidPoints_approximationMatrix_sqrt_two]; exact hx)
  rw [norm_sq_approximationMatrix_mulVec]
  simpa using h

/-- Every nonzero integer vector with `|x₀|, |x₁| ≤ 3` satisfies
`0 ≤ 6 - |x₀| - |x₁| < 100 |x₀ + x₁ √2|`. -/
example {x : Fin 2 → ℤ} (hx₀ : x ≠ 0) (hx : ∀ i, |(x i : ℝ)| ≤ 3) :
    0 ≤ 6 - ∑ i, |(x i : ℝ)| ∧ 6 - ∑ i, |(x i : ℝ)| < 100 * |x 0 + x 1 * √2| := by
  have hsqrt : |(141 : ℝ) - 100 * √2| ≤ 1 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have := Real.sqrt_nonneg 2
    rw [abs_le]
    constructor <;> nlinarith
  have h := mem_ellipsoidPoints_or_sub_sum_abs_lt_mul_abs_add_sum (W := fun _ : Fin 1 ↦ 1)
    (φ := ![100, 141]) (θ := ![1, √2]) (X := fun _ ↦ 3) (K := 6) (β := 0) (ψ := 0) (ε := 0)
    (t := 0) (C := 100) (x := x) (by norm_num) (Fin.forall_fin_two.mpr ⟨by norm_num, hsqrt⟩)
    (by simp) (by simp) (fun i ↦ hx _)
  have hR : ∑ _ : Fin 1, ((1 : ℤ) : ℝ) ^ 2 * 3 ^ 2 + (6 : ℝ) ^ 2 = 45 := by norm_num
  rw [hR, ellipsoidPoints_approximationMatrix_sqrt_two] at h
  simp only [Fin.sum_univ_two] at h ⊢
  refine ⟨by linarith [hx 0, hx 1], ?_⟩
  simpa [hx₀] using h

end TauCeti.Examples.NumberTheory.DiophantineApproximation
