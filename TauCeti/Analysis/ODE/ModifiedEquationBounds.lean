/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ModifiedEquation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.Parameter.FDeriv
import TauCeti.Combinatorics.Enumerative.Composition.ExpSum

/-!
# Bounds of the coefficients of the modified equation

Let `Φ_h y = y + h d_1 y + h² d_2 y + ⋯` be a one-step method whose coefficients `d_j` are
holomorphic on the ball of radius `R` about `y₀` in a complex Banach space and satisfy there
`‖d_j y‖ ≤ μ M (2 κ M / R) ^ (j - 1)`. For a Runge–Kutta method applied to a holomorphic field
bounded by `M` these bounds are `TauCeti.ButcherTableau.exists_rk_taylorCoeff_bound`. The
coefficients `f_j` of the modified equation `z' = f_1 z + h f_2 z + h² f_3 z + ⋯` then satisfy, on
the ball of radius `R / 2`, the bounds of Benettin and Giorgilli

  `‖f_j y‖ ≤ log 2 η M (η M j / R) ^ (j - 1)`, with `η = 2 max (κ, μ / (2 log 2 - 1))`.

The factor `j ^ (j - 1)` reflects that the modified equation diverges in general. Truncation at an
optimal index gives exponentially small errors.

## Main definitions

* `TauCeti.bwdEta`: the constant `η`.

## Main results

* `TauCeti.differentiableOn_lieWord`, `TauCeti.norm_lieWord_le`: iterated Lie derivatives of
  holomorphic fields are holomorphic, with Cauchy estimates that lose the radius `δ` for each
  derivative.
* `TauCeti.norm_modifiedCoeff_le`: the Benettin–Giorgilli bounds.

## Implementation notes

Fix `J ≥ 2` and `δ = R / (2 (J - 1))`, and bound `f_j`, for `j ≤ J`, by `δ β_j` on the ball of
radius `R - (j - 1) δ`. Cauchy's estimate turns the recursion for `f_j` into the recursion
`β_j = a_j + ∑ β_{k₁} ⋯ β_{k_i} / i!` over the compositions of `j` with `i ≥ 2` parts. The partial
sums `∑ j ≤ J, β_j x ^ j` are bounded by `log 2`, by induction along the iterates `TauCeti.modAux`
of the recursion: if `∑ a_j x ^ j ≤ 2 log 2 - 1`, this holds because the map
`t ↦ (2 log 2 - 1) + (exp t - 1 - t)` is increasing on `t ≥ 0` and fixes `log 2`. Neither the
convergence of a series nor an inverse function is needed.

The field `f = d_1` of the differential equation does not occur in the statement, because the bound
for `j = 1` is all that is used of it.

## References

* G. Benettin and A. Giorgilli, *On the Hamiltonian interpolation of near-to-the-identity symplectic
  mappings with application to symplectic integration algorithms*, J. Statist. Phys. 74 (1994),
  1117–1143.
* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  Lemma IX.7.4, p. 362, and Theorem IX.7.5, (7.8), p. 363.
-/

public section

open Filter Metric Set Topology
open scoped Nat

namespace TauCeti

noncomputable section

/-- Weights that are multiplied by `x ^ i` contribute the power of the total size of a word. -/
private theorem prod_map_mul_pow (β : ℕ → ℝ) (x : ℝ) (l : List ℕ) :
    (l.map fun i ↦ β i * x ^ i).prod = (l.map β).prod * x ^ l.sum := by
  induction l with
  | nil => simp
  | cons k l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      List.sum_cons, pow_add, mul_mul_mul_comm]

/-- The real recursion that majorizes `TauCeti.modAux`: the Lie derivatives of words are replaced by
products and the sign of the sum is reversed. -/
private def modMajorant (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, j => a j + ∑ c : Composition j with 2 ≤ c.length,
      (c.length ! : ℝ)⁻¹ * (c.blocks.map (modMajorant a n)).prod

private theorem modMajorant_nonneg {a : ℕ → ℝ} {J : ℕ} (ha : ∀ j ∈ Finset.Icc 1 J, 0 ≤ a j)
    (n : ℕ) : ∀ j ∈ Finset.Icc 1 J, 0 ≤ modMajorant a n j := by
  induction n with
  | zero => exact fun _ _ ↦ le_rfl
  | succ n ih =>
    refine fun j hj ↦ add_nonneg (ha j hj) (Finset.sum_nonneg fun c _ ↦
      mul_nonneg (by positivity) (List.prod_nonneg fun t ht ↦ ?_))
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    exact ih i (Finset.mem_Icc.2 ⟨c.one_le_blocks hi, ((List.single_le_sum (by simp) i hi).trans_eq
      c.blocks_sum).trans (Finset.mem_Icc.1 hj).2⟩)

/-- If `∑ a j x ^ j ≤ 2 log 2 - 1` then the partial sums of the majorants stay at most `log 2`,
since `t = log 2` solves `t = (2 log 2 - 1) + (exp t - 1 - t)`. -/
private theorem sum_modMajorant_mul_pow_le {a : ℕ → ℝ} {J : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (ha : ∀ j ∈ Finset.Icc 1 J, 0 ≤ a j)
    (hsum : ∑ j ∈ Finset.Icc 1 J, a j * x ^ j ≤ 2 * Real.log 2 - 1) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, modMajorant a n j * x ^ j ≤ Real.log 2 := by
  induction n with
  | zero => simpa [modMajorant] using Real.log_nonneg one_le_two
  | succ n ih =>
    have hw : ∀ i ∈ Finset.Icc 1 J, 0 ≤ modMajorant a n i * x ^ i := fun i hi ↦
      mul_nonneg (modMajorant_nonneg ha n i hi) (pow_nonneg hx i)
    have hcomp := sum_composition_two_le_length_le_exp hw
    set S := ∑ j ∈ Finset.Icc 1 J, modMajorant a n j * x ^ j
    -- `exp t - 1 - t` is increasing for `t ≥ 0`.
    have hexp : Real.exp S - S ≤ 2 - Real.log 2 := by
      have h₁ := Real.add_one_le_exp (Real.log 2 - S)
      have h₂ : Real.exp S * Real.exp (Real.log 2 - S) = 2 := by
        rw [← Real.exp_add, add_sub_cancel, Real.exp_log two_pos]
      have h₃ := Real.one_le_exp (Finset.sum_nonneg hw)
      nlinarith
    have hstep : ∀ j ∈ Finset.Icc 1 J, modMajorant a (n + 1) j * x ^ j =
        a j * x ^ j + ∑ c : Composition j with 2 ≤ c.length, (c.length ! : ℝ)⁻¹ *
          (c.blocks.map fun i ↦ modMajorant a n i * x ^ i).prod := fun j _ ↦ by
      rw [modMajorant, add_mul, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
      rw [prod_map_mul_pow, c.blocks_sum, mul_assoc]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The iterated Lie derivative of a word is holomorphic on an open set on which the fields of its
letters are. -/
theorem differentiableOn_lieWord {F : ℕ → E → E} {U : Set E} (hU : IsOpen U) {l : List ℕ}
    (hF : ∀ k ∈ l, DifferentiableOn ℂ (F k) U) : DifferentiableOn ℂ (lieWord ℂ F l) U := by
  induction l with
  | nil => simp
  | cons k l ih =>
    cases l with
    | nil => simpa using hF k (by simp)
    | cons k' l =>
      rw [lieWord_cons_cons]
      exact (ih fun i hi ↦ hF i (List.mem_cons_of_mem k hi)).lieDeriv hU (hF k (by simp))

/-- **Cauchy estimates for iterated Lie derivatives.** Let the fields `F k` be holomorphic on the
ball of radius `R` about `y₀`, and let `F k` be bounded by `δ β k` on the ball of radius
`R - (k - 1) δ`. Then the iterated Lie derivative of a word of positive letters of sum `m` is
bounded by `δ` times the product of the `β k`, on the ball of radius `R - (m - 1) δ`. -/
theorem norm_lieWord_le {F : ℕ → E → E} {β : ℕ → ℝ} {y₀ : E} {R δ : ℝ} (hδ : 0 < δ) {l : List ℕ}
    (hpos : ∀ k ∈ l, 1 ≤ k) (hd : ∀ k ∈ l, DifferentiableOn ℂ (F k) (ball y₀ R))
    (hF : ∀ k ∈ l, ∀ y ∈ ball y₀ R ∩ closedBall y₀ (R - (k - 1) * δ), ‖F k y‖ ≤ δ * β k) :
    ∀ y ∈ ball y₀ R ∩ closedBall y₀ (R - (l.sum - 1) * δ),
      ‖lieWord ℂ F l y‖ ≤ δ * (l.map β).prod := by
  induction l with
  | nil => simp [hδ.le]
  | cons k l ih =>
    cases l with
    | nil => simpa using hF k (by simp)
    | cons k' l =>
      intro y ⟨hy, hyk⟩
      have hk : (1 : ℝ) ≤ k := mod_cast hpos k (by simp)
      have hk' : (1 : ℝ) ≤ (k' :: l).sum := mod_cast (hpos k' (by simp)).trans (by simp)
      rw [mem_closedBall, List.sum_cons, Nat.cast_add] at hyk
      -- The ball of radius `δ` about `y` lies in the domain where the tail is bounded.
      have hsub : ball y δ ⊆ ball y₀ R ∩ closedBall y₀ (R - ((k' :: l).sum - 1) * δ) := by
        intro z hz
        have := dist_triangle z y y₀
        have := mem_ball.1 hz
        exact ⟨mem_ball.2 (by nlinarith), mem_closedBall.2 (by nlinarith)⟩
      have hd' : ∀ i ∈ k' :: l, DifferentiableOn ℂ (F i) (ball y₀ R) :=
        fun i hi ↦ hd i (List.mem_cons_of_mem k hi)
      have h₁ := norm_fderiv_le_div_of_forall_mem_ball_norm_le hδ
        ((differentiableOn_lieWord isOpen_ball hd').mono fun z hz ↦ (hsub hz).1)
        fun z hz ↦ ih (fun i hi ↦ hpos i (List.mem_cons_of_mem k hi)) hd'
          (fun i hi ↦ hF i (List.mem_cons_of_mem k hi)) z (hsub hz)
      rw [mul_div_cancel_left₀ _ hδ.ne'] at h₁
      have h₂ := hF k (by simp) y ⟨hy, mem_closedBall.2 (by nlinarith)⟩
      rw [lieWord_cons_cons, lieDeriv_apply, List.map_cons, List.prod_cons, ← mul_assoc, mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

/-- The approximations of the coefficients of the modified equation are holomorphic where the
coefficients of the method are. -/
private theorem differentiableOn_modAux {d : ℕ → E → E} {U : Set E} (hU : IsOpen U)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) U) (n : ℕ) :
    ∀ j, 1 ≤ j → DifferentiableOn ℂ (modAux ℂ d n j) U := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro j hj
    rw [modAux_succ]
    exact (hd j hj).sub (DifferentiableOn.sum fun c _ ↦
      (differentiableOn_lieWord hU fun k hk ↦ ih k (c.one_le_blocks hk)).const_smul _)

/-- The approximation `modAux ℂ d n j` is bounded by `δ` times its majorant on the ball of radius
`R - (j - 1) δ`. -/
private theorem norm_modAux_le {d : ℕ → E → E} {a : ℕ → ℝ} {y₀ : E} {R δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball y₀ R))
    (ha : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ δ * a j) (n : ℕ) :
    ∀ j : ℕ, 1 ≤ j → ∀ y ∈ ball y₀ R ∩ closedBall y₀ (R - (j - 1) * δ),
      ‖modAux ℂ d n j y‖ ≤ δ * modMajorant a n j := by
  induction n with
  | zero => simp [modMajorant]
  | succ n ih =>
    intro j hj y hy
    rw [modAux_succ, modMajorant, mul_add, Finset.mul_sum, Pi.sub_apply, Finset.sum_apply]
    refine (norm_sub_le _ _).trans (add_le_add (ha j hj y hy.1) (norm_sum_le_of_le _ fun c _ ↦ ?_))
    have h := norm_lieWord_le hδ (fun k hk ↦ c.one_le_blocks hk)
      (fun k hk ↦ differentiableOn_modAux isOpen_ball hd n k (c.one_le_blocks hk))
      (fun k hk ↦ ih k (c.one_le_blocks hk)) y (by rwa [c.blocks_sum])
    rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_natCast, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The bounds of the coefficients of the method, at the radius `x = R / (2 τ J)` and in units of
`δ = R / (2 (J - 1))`, have sum at most `2 log 2 - 1`. -/
private theorem sum_bound_mul_pow_le {R A K τ : ℝ} {J : ℕ} (hR : 0 < R) (hτ : 0 < τ) (hA₀ : 0 ≤ A)
    (hK₀ : 0 ≤ K) (hK : K ≤ τ) (hA : A ≤ (2 * Real.log 2 - 1) * τ) (hJ : 2 ≤ J) :
    ∑ j ∈ Finset.Icc 1 J, A * (2 * K / R) ^ (j - 1) / (R / (2 * (J - 1))) *
      (R / (2 * τ * J)) ^ j ≤ 2 * Real.log 2 - 1 := by
  have hJ' : (2 : ℝ) ≤ J := mod_cast hJ
  have hJ₁ : (0 : ℝ) < J - 1 := by linarith
  have hJ₀ : (0 : ℝ) < J := by linarith
  have hterm : ∀ i ∈ Finset.range J, A * (2 * K / R) ^ (1 + i - 1) / (R / (2 * (J - 1))) *
      (R / (2 * τ * J)) ^ (1 + i) ≤ A / τ * ((J - 1) / J) * ((J : ℝ)⁻¹) ^ i := fun i _ ↦ by
    have h : A * (2 * K / R) ^ (1 + i - 1) / (R / (2 * (J - 1))) * (R / (2 * τ * J)) ^ (1 + i) =
        A / τ * ((J - 1) / J) * (K / τ * (J : ℝ)⁻¹) ^ i := by
      have hx : K / τ * (J : ℝ)⁻¹ = 2 * K / R * (R / (2 * τ * J)) := by field_simp
      rw [hx, mul_pow, Nat.add_sub_cancel_left, pow_add, pow_one]
      field_simp
    rw [h]
    gcongr
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hτ).2 hK)
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ i ∈ Finset.range J, ((J : ℝ)⁻¹) ^ i ≤ J / (J - 1) := by
    have h := mul_neg_geom_sum (J : ℝ)⁻¹ J
    have h' : (1 : ℝ) - (J : ℝ)⁻¹ = (J - 1) / J := by field_simp
    rw [h', div_mul_eq_mul_div, div_eq_iff hJ₀.ne'] at h
    rw [le_div_iff₀' hJ₁, h]
    exact mul_le_of_le_one_left hJ₀.le (sub_le_self _ (by positivity))
  calc _ ≤ A / τ * ((J - 1) / J) * (J / (J - 1)) := by gcongr
    _ = A / τ := by field_simp
    _ ≤ _ := (div_le_iff₀ hτ).2 hA

/-- The bound of the coefficients of the modified equation, for two nonnegative constants `A` and
`K` in the bounds of the method and a positive parameter `τ`. -/
private theorem norm_modifiedCoeff_le_of_pos {d : ℕ → E → E} {y₀ : E} {R A K τ : ℝ} (hR : 0 < R)
    (hτ : 0 < τ) (hA₀ : 0 ≤ A) (hK₀ : 0 ≤ K) (hK : K ≤ τ) (hA : A ≤ (2 * Real.log 2 - 1) * τ)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball y₀ R))
    (hdM : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ A * (2 * K / R) ^ (j - 1)) (j : ℕ)
    {y : E} (hy : y ∈ closedBall y₀ (R / 2)) :
    ‖modifiedCoeff ℂ d j y‖ ≤ Real.log 2 * (2 * τ) * (2 * τ * j / R) ^ (j - 1) := by
  have hyR : y ∈ ball y₀ R := closedBall_subset_ball (half_lt_self hR) hy
  rcases j.eq_zero_or_pos with rfl | (hj : 1 ≤ j)
  · have := Real.log_nonneg one_le_two
    simpa using by positivity
  rcases hj.eq_or_lt with rfl | hj₂
  · have := hdM 1 le_rfl y hyR
    simp only [modifiedCoeff_one, Nat.sub_self, pow_zero, mul_one] at this ⊢
    nlinarith
  have hJ : (2 : ℝ) ≤ j := mod_cast hj₂
  have hJ₁ : (0 : ℝ) < j - 1 := by linarith
  set δ : ℝ := R / (2 * (j - 1)) with hδ
  have hδ₀ : 0 < δ := by positivity
  set x : ℝ := R / (2 * τ * j) with hx
  have hx₀ : 0 < x := by positivity
  set a : ℕ → ℝ := fun i ↦ A * (2 * K / R) ^ (i - 1) / δ
  have ha : ∀ i ∈ Finset.Icc 1 j, 0 ≤ a i := fun i _ ↦ by positivity
  have h₁ := norm_modAux_le hδ₀ hd (a := a)
    (fun i hi z hz ↦ (hdM i hi z hz).trans_eq (mul_div_cancel₀ _ hδ₀.ne').symm) j j hj y
    ⟨hyR, by
      have : R - (j - 1) * δ = R / 2 := by rw [hδ]; field_simp; ring
      rwa [this]⟩
  have h₂ : modMajorant a j j * x ^ j ≤ Real.log 2 :=
    (Finset.single_le_sum (f := fun i ↦ modMajorant a j i * x ^ i)
      (fun i hi ↦ mul_nonneg (modMajorant_nonneg ha j i hi) (by positivity))
      (Finset.mem_Icc.2 ⟨hj, le_rfl⟩)).trans
      (sum_modMajorant_mul_pow_le hx₀.le ha
        (sum_bound_mul_pow_le hR hτ hA₀ hK₀ hK hA hj₂) j)
  rw [modifiedCoeff_def]
  refine h₁.trans ?_
  calc δ * modMajorant a j j ≤ δ * (Real.log 2 / x ^ j) := by
        gcongr
        exact (le_div_iff₀ (by positivity)).2 h₂
    _ = Real.log 2 * (j / (j - 1) * τ) * (2 * τ * j / R) ^ (j - 1) := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
        rw [hx, hδ, Nat.add_sub_cancel, pow_succ, div_pow, div_pow]
        field_simp
    _ ≤ _ := by
        gcongr
        rw [div_le_iff₀ hJ₁]
        linarith

/-- The constant `η = 2 max (κ, μ / (2 log 2 - 1))` of the Benettin–Giorgilli bounds. -/
def bwdEta (κ μ : ℝ) : ℝ := 2 * max κ (μ / (2 * Real.log 2 - 1))

/-- The constant `η`, unfolded. -/
theorem bwdEta_def (κ μ : ℝ) : bwdEta κ μ = 2 * max κ (μ / (2 * Real.log 2 - 1)) := (rfl)

/-- **Benettin–Giorgilli bounds of the coefficients of the modified equation.** Let the coefficients
`d j` of a one-step method be holomorphic on the ball of radius `R` about `y₀`, with
`‖d j y‖ ≤ μ M (2 κ M / R) ^ (j - 1)` there. Then the coefficients `f j` of the modified equation
satisfy `‖f j y‖ ≤ log 2 η M (η M j / R) ^ (j - 1)` on the closed ball of radius `R / 2`, where
`η = 2 max (κ, μ / (2 log 2 - 1))`. -/
theorem norm_modifiedCoeff_le {d : ℕ → E → E} {y₀ : E} {R M κ μ : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball y₀ R))
    (hdM : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1)) (j : ℕ)
    {y : E} (hy : y ∈ closedBall y₀ (R / 2)) :
    ‖modifiedCoeff ℂ d j y‖ ≤
      Real.log 2 * bwdEta κ μ * M * (bwdEta κ μ * M * j / R) ^ (j - 1) := by
  have hy₀ : y₀ ∈ ball y₀ R := mem_ball_self hR
  have hc : 0 < 2 * Real.log 2 - 1 := by linarith [Real.log_two_gt_d9]
  have hA₀ : 0 ≤ μ * M := by simpa using (norm_nonneg _).trans (hdM 1 le_rfl y₀ hy₀)
  -- The bound for `j = 2` shows that `κ M ≥ 0` unless `μ M = 0`.
  have hK : μ * M = 0 ∨ 0 ≤ κ * M := by
    refine hA₀.eq_or_lt.imp Eq.symm fun h ↦ ?_
    have h₂ := (norm_nonneg _).trans (hdM 2 one_le_two y₀ hy₀)
    rw [pow_one] at h₂
    have := (le_div_iff₀ hR).1 (nonneg_of_mul_nonneg_right h₂ h)
    linarith
  have hdM' : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R,
      ‖d j y‖ ≤ μ * M * (2 * max (κ * M) 0 / R) ^ (j - 1) := fun j hj y hy ↦ by
    refine (hdM j hj y hy).trans_eq ?_
    rcases hK with h | h
    · rw [h, zero_mul, zero_mul]
    · rw [max_eq_left h, mul_assoc 2]
  set τ₀ : ℝ := max κ (μ / (2 * Real.log 2 - 1)) * M with hτ₀
  have hAτ : μ * M / (2 * Real.log 2 - 1) ≤ τ₀ := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hM
  have hKτ : κ * M ≤ τ₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  have hτ₀' : 0 ≤ τ₀ := (div_nonneg hA₀ hc.le).trans hAτ
  -- The case `τ₀ = 0` is included by a limit `τ → τ₀` from above.
  have hlim : ContinuousWithinAt
      (fun τ : ℝ ↦ Real.log 2 * (2 * τ) * (2 * τ * j / R) ^ (j - 1)) (Ioi τ₀) τ₀ := by
    fun_prop
  have h := ge_of_tendsto hlim <| eventually_mem_nhdsWithin.mono fun τ (hτ : τ₀ < τ) ↦
    norm_modifiedCoeff_le_of_pos hR (hτ₀'.trans_lt hτ) hA₀ (le_max_right _ _)
      (max_le (hKτ.trans hτ.le) (hτ₀'.trans hτ.le))
      ((div_le_iff₀' hc).1 (hAτ.trans hτ.le)) hd hdM' j hy
  have hη : 2 * τ₀ = bwdEta κ μ * M := by rw [bwdEta_def, hτ₀, mul_assoc]
  simpa only [hη, ← mul_assoc] using h

end

end TauCeti
