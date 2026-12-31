/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.LinearMultistep.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Order conditions and the defect of linear multistep methods

A linear `k`-step method `m` with coefficients `α` and `β` satisfies the *order conditions up to
`p`* (`LinearMultistepMethod.OrderConditions`) when `∑ j, α j j^q = q ∑ j, β j j^(q-1)` for every
`q ≤ p`; equivalently, `∑ j, α j P(j) = ∑ j, β j P'(j)` for every real polynomial `P` of degree at
most `p` (`LinearMultistepMethod.orderConditions_iff_forall_natDegree_le`). The method is
*consistent* (`LinearMultistepMethod.IsConsistent`) when `ρ(1) = 0` and `ρ'(1) = σ(1)`, which is
the order conditions up to `1` (`LinearMultistepMethod.isConsistent_iff_orderConditions_one`).
If two methods satisfy the order conditions up to `p`, then `(X - 1)^(p+1)` divides the difference
of their `ρ` if and only if `(X - 1)^p` divides the difference of their `σ`
(`LinearMultistepMethod.OrderConditions.X_sub_one_pow_dvd_rho_sub_rho_iff`).
Prefixing a zero coefficient to `α` and to `β` (`LinearMultistepMethod.shift`) shifts the
generated sequences by one index and does not change the order conditions.

The *defect* `LinearMultistepMethod.defect f y t h` of a curve `y` is the residual of its values on
the mesh `t + j h`. The main result, `LinearMultistepMethod.norm_defect_le`, bounds it for a
solution of `y' = f(t, y)` of class `C^(p+1)` on `[t, t + k h]` whose `(p+1)`st derivative has norm
at most `M` there:

`‖m.defect f y t h‖ ≤ M h^(p+1) ∑ j, (|α j| j^(p+1) / (p+1)! + |β j| j^p / p!)`.

The proof expands `y (t + j h)` to order `p` and `y' (t + j h) = f (t + j h) (y (t + j h))` to
order `p - 1` about `t`. By the order conditions the polynomial parts cancel, and the remainders
are bounded by Taylor's theorem in the normed space, `TauCeti.norm_sub_taylorWithinEval_Icc_le`.
This defect bound is what combines with a discrete stability estimate to give the rate of
convergence of a method.

A method *has order at least `p`* (`LinearMultistepMethod.HasOrder`) when, along every smooth real
function `y`, the defect for the field `y'` is bounded by `C h^(p+1)` uniformly over the steps that
fit in any given bounded interval. This holds exactly when the order conditions hold up to `p`
(`LinearMultistepMethod.hasOrder_iff_orderConditions`): sufficiency is the defect bound, and
necessity comes from `y (t) = t^q`, whose defect at `0` is the single monomial `h^q c_q`
(`LinearMultistepMethod.defect_pow`), with `c_q = ∑ j, α j j^q - q ∑ j, β j j^(q-1)`. In terms of
the characteristic polynomials, the order conditions up to `p` give `ρ(e^h) - h σ(e^h) = O(h^(p+1))`
(`LinearMultistepMethod.OrderConditions.isBigO_rho_exp_sub_mul_sigma_exp`).

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 3.2, Definition 6, (46) and (47).
* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959, 2024, Theorem 6.3.
-/

public section

open Filter Polynomial Set Topology Asymptotics
open scoped Nat ContDiff

namespace TauCeti

namespace LinearMultistepMethod

variable {k : ℕ} (m : LinearMultistepMethod k)

/-! ### Order conditions and consistency -/

/-- The order conditions up to `p`: `∑ j, α j j^q = q ∑ j, β j j^(q-1)` for every `q ≤ p`. For
`q = 0` the condition reads `∑ j, α j = 0`, whatever the value of `0 - 1` in `ℕ`. -/
def OrderConditions (p : ℕ) : Prop :=
  ∀ q ≤ p, ∑ j : Fin (k + 1), m.α j * ((j : ℕ) : ℝ) ^ q =
    q * ∑ j : Fin (k + 1), m.β j * ((j : ℕ) : ℝ) ^ (q - 1)

/-- Unfolding the order conditions up to `p`. -/
theorem orderConditions_iff {p : ℕ} :
    m.OrderConditions p ↔ ∀ q ≤ p, ∑ j : Fin (k + 1), m.α j * ((j : ℕ) : ℝ) ^ q =
      q * ∑ j : Fin (k + 1), m.β j * ((j : ℕ) : ℝ) ^ (q - 1) :=
  Iff.rfl

/-- A method is consistent when `ρ(1) = 0` and `ρ'(1) = σ(1)`. -/
def IsConsistent : Prop :=
  m.rho.eval 1 = 0 ∧ (derivative m.rho).eval 1 = m.sigma.eval 1

/-- Unfolding consistency. -/
theorem isConsistent_iff :
    m.IsConsistent ↔ m.rho.eval 1 = 0 ∧ (derivative m.rho).eval 1 = m.sigma.eval 1 :=
  Iff.rfl

variable {m}

/-- The order conditions up to `p` contain those up to any `q ≤ p`. -/
theorem OrderConditions.mono {p q : ℕ} (h : m.OrderConditions p) (hqp : q ≤ p) :
    m.OrderConditions q :=
  fun r hr ↦ h r (hr.trans hqp)

/-- The order condition with `q = 0` says that `1` is a root of `ρ`. -/
theorem OrderConditions.rho_eval_one {p : ℕ} (h : m.OrderConditions p) : m.rho.eval 1 = 0 := by
  simpa [rho_eval_one] using h 0 (Nat.zero_le p)

/-- A method whose newest state coefficient `α k` is nonzero and which satisfies the order
conditions has at least one step: for `k = 0` the condition `∑ j, α j = 0` says `α 0 = 0`. -/
theorem OrderConditions.pos_of_ne_zero {p : ℕ} (h : m.OrderConditions p)
    (hα : m.α (Fin.last k) ≠ 0) : 0 < k := by
  refine Nat.pos_of_ne_zero fun hk ↦ hα ?_
  subst hk
  simpa using h.rho_eval_one

variable (m)

/-- **Exactness on polynomials.** The order conditions up to `p` hold if and only if
`∑ j, α j P(j) = ∑ j, β j P'(j)` for every real polynomial `P` of degree at most `p`. -/
theorem orderConditions_iff_forall_natDegree_le {p : ℕ} :
    m.OrderConditions p ↔ ∀ P : ℝ[X], P.natDegree ≤ p →
      ∑ j : Fin (k + 1), m.α j * P.eval ((j : ℕ) : ℝ) =
        ∑ j : Fin (k + 1), m.β j * (derivative P).eval ((j : ℕ) : ℝ) := by
  constructor
  · intro h P hP
    rw [P.as_sum_range' (p + 1) (Nat.lt_succ_of_le hP)]
    simp only [eval_finsetSum, derivative_sum, derivative_monomial, eval_monomial, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := h q (Nat.le_of_lt_succ (Finset.mem_range.1 hq))
    calc ∑ j : Fin (k + 1), m.α j * (P.coeff q * ((j : ℕ) : ℝ) ^ q)
        = P.coeff q * ∑ j : Fin (k + 1), m.α j * ((j : ℕ) : ℝ) ^ q := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = P.coeff q * (q * ∑ j : Fin (k + 1), m.β j * ((j : ℕ) : ℝ) ^ (q - 1)) := by rw [hq']
      _ = ∑ j : Fin (k + 1), m.β j * (P.coeff q * q * ((j : ℕ) : ℝ) ^ (q - 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  · intro h q hq
    have hq' := h (X ^ q) ((natDegree_X_pow_le q).trans hq)
    simp only [eval_pow, eval_X, derivative_X_pow, eval_mul, eval_C] at hq'
    rw [hq', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

variable {m} in
/-- Let two methods, possibly with different numbers of steps, satisfy the order conditions
up to `p`. Their first characteristic polynomials agree to order `p + 1` at `1`, that is
`(X - 1) ^ (p + 1)` divides the difference, if and only if their second characteristic polynomials
agree there to order `p`. -/
theorem OrderConditions.X_sub_one_pow_dvd_rho_sub_rho_iff {k' : ℕ}
    {m' : LinearMultistepMethod k'} {p : ℕ} (h : m.OrderConditions p) (h' : m'.OrderConditions p) :
    (X - 1) ^ (p + 1) ∣ m.rho - m'.rho ↔ (X - 1) ^ p ∣ m.sigma - m'.sigma := by
  -- the moments of the coefficients of `ρ` and `σ`, for a method with any number of steps
  have hdeg {n : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ n) : P.degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    (degree_le_of_natDegree_le hP).trans_lt (by exact_mod_cast n.lt_succ_self)
  have hρ {n : ℕ} (m : LinearMultistepMethod n) (q : ℕ) :
      m.rho.sum (fun j a ↦ a * (j : ℝ) ^ q) = ∑ j, m.α j * ((j : ℕ) : ℝ) ^ q := by
    rw [← sum_fin _ (by simp) (hdeg m.natDegree_rho_le)]
    simp only [coeff_rho]
  have hσ {n : ℕ} (m : LinearMultistepMethod n) (q : ℕ) :
      m.sigma.sum (fun j a ↦ a * (j : ℝ) ^ q) = ∑ j, m.β j * ((j : ℕ) : ℝ) ^ q := by
    rw [← sum_fin _ (by simp) (hdeg m.natDegree_sigma_le)]
    simp only [coeff_sigma]
  have hsub (P Q : ℝ[X]) (q : ℕ) : (P - Q).sum (fun j a ↦ a * (j : ℝ) ^ q) =
      P.sum (fun j a ↦ a * (j : ℝ) ^ q) - Q.sum (fun j a ↦ a * (j : ℝ) ^ q) := by
    simpa only [lsum_apply, LinearMap.mulRight_apply] using
      map_sub (lsum fun j ↦ LinearMap.mulRight ℝ ((j : ℝ) ^ q)) P Q
  -- divisibility by a power of `X - 1` means that moments of the coefficients vanish
  have hdvd (P : ℝ[X]) (n : ℕ) :
      (X - 1) ^ n ∣ P ↔ ∀ q < n, P.sum (fun j a ↦ a * (j : ℝ) ^ q) = 0 := by
    simpa only [C_1, one_pow, mul_one] using
      X_sub_C_pow_dvd_iff_forall_sum_mul_pow_mul_pow_eq_zero (p := P) (n := n)
        (isRegular_one (R := ℝ)).left fun i _ ↦
          (IsRegular.of_ne_zero (Nat.cast_ne_zero.2 i.factorial_ne_zero)).left
  simp only [hdvd, hsub, hρ, hσ]
  refine ⟨fun H q hq ↦ ?_, fun H q hq ↦ ?_⟩
  · have := H (q + 1) (by lia)
    rw [h (q + 1) hq, h' (q + 1) hq, ← mul_sub, Nat.add_sub_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · rw [h q (by lia), h' q (by lia), ← mul_sub]
    rcases q with _ | q
    · simp
    · rw [Nat.add_sub_cancel, H q (by lia), mul_zero]

/-- Consistency is the order conditions up to `1`. -/
theorem isConsistent_iff_orderConditions_one : m.IsConsistent ↔ m.OrderConditions 1 := by
  simp [isConsistent_iff, orderConditions_iff, rho_eval_one, derivative_rho_eval_one,
    sigma_eval_one, Nat.le_one_iff_eq_zero_or_eq_one, mul_comm]

/-! ### Shifting a method by one index -/

/-- The `(k + 1)`-step method with coefficients `(0, α 0, …, α k)` and `(0, β 0, …, β k)`. Its
residual at `n` is the residual of `m` at `n + 1` (`LinearMultistepMethod.residual_shift`). -/
def shift : LinearMultistepMethod (k + 1) :=
  ⟨Fin.cons 0 m.α, Fin.cons 0 m.β⟩

/-- The state coefficients of the shifted method. -/
@[simp] theorem shift_α : m.shift.α = Fin.cons 0 m.α := (rfl)

/-- The field coefficients of the shifted method. -/
@[simp] theorem shift_β : m.shift.β = Fin.cons 0 m.β := (rfl)

/-- The first characteristic polynomial of the shifted method is `X * ρ`. -/
@[simp] theorem rho_shift : m.shift.rho = X * m.rho := by
  rw [rho_eq_sum_monomial, rho_eq_sum_monomial, Fin.sum_univ_succ, Finset.mul_sum]
  simp [X_mul_monomial]

/-- The second characteristic polynomial of the shifted method is `X * σ`. -/
@[simp] theorem sigma_shift : m.shift.sigma = X * m.sigma := by
  rw [sigma_eq_sum_monomial, sigma_eq_sum_monomial, Fin.sum_univ_succ, Finset.mul_sum]
  simp [X_mul_monomial]

/-- The residual of the shifted method at `n` is the residual of `m` at `n + 1`. -/
theorem residual_shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ h : ℝ) (Y : ℕ → E) (n : ℕ) :
    m.shift.residual f t₀ h Y n = m.residual f t₀ h Y (n + 1) := by
  simp [residual_apply, Fin.sum_univ_succ, add_assoc, add_comm]

/-- Shifting a method does not change its order conditions. -/
theorem orderConditions_shift_iff {p : ℕ} : m.shift.OrderConditions p ↔ m.OrderConditions p := by
  -- the weights `(0, c 0, …, c k)` at `0, …, k + 1` are the weights `c` of the translate by `1`
  have hsum (c : Fin (k + 1) → ℝ) (P : ℝ[X]) :
      ∑ j : Fin (k + 2), (Fin.cons 0 c : Fin (k + 2) → ℝ) j * P.eval ((j : ℕ) : ℝ) =
        ∑ j : Fin (k + 1), c j * (taylor 1 P).eval ((j : ℕ) : ℝ) := by
    simp [Fin.sum_univ_succ, taylor_eval]
  simp only [orderConditions_iff_forall_natDegree_le, shift_α, shift_β, hsum, taylor_derivative]
  constructor
  · intro h Q hQ
    have hQQ : taylor 1 (taylor (-1) Q) = Q := by rw [taylor_taylor, add_neg_cancel, taylor_zero]
    simpa only [hQQ] using h _ ((natDegree_taylor Q (-1)).trans_le hQ)
  · intro h P hP
    exact h _ ((natDegree_taylor P 1).trans_le hP)

/-! ### The defect of a curve -/

/-- The defect of a curve `y` at `t` with step `h`: the residual of its values on the mesh
`t + j h`, without division by `h`. -/
noncomputable def defect {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (y : ℝ → E) (t h : ℝ) : E :=
  (∑ j : Fin (k + 1), m.α j • y (t + (j : ℕ) * h)) -
    h • ∑ j : Fin (k + 1), m.β j • f (t + (j : ℕ) * h) (y (t + (j : ℕ) * h))

/-- Unfolding the defect. -/
theorem defect_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (y : ℝ → E) (t h : ℝ) :
    m.defect f y t h = (∑ j : Fin (k + 1), m.α j • y (t + (j : ℕ) * h)) -
      h • ∑ j : Fin (k + 1), m.β j • f (t + (j : ℕ) * h) (y (t + (j : ℕ) * h)) :=
  (rfl)

/-- The residual at `n` of the values of a curve on the mesh `t₀ + i h` is the defect of the
curve at the node `t₀ + n h`. -/
theorem residual_eq_defect {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (y : ℝ → E) (t₀ h : ℝ) (n : ℕ) :
    m.residual f t₀ h (fun i ↦ y (t₀ + i * h)) n = m.defect f y (t₀ + n * h) h := by
  have hnode (j : ℕ) : t₀ + ((n + j : ℕ) : ℝ) * h = t₀ + n * h + j * h := by
    push_cast
    ring
  simp only [residual_apply, defect_def, hnode]

variable {m}

/-- The polynomial parts of the Taylor expansions in the defect cancel: if the order conditions
hold up to `p`, then for coefficients `D q` (the derivatives of a curve at `t`), the expansion of
the values of order `p` and the expansion of the derivatives of order `p - 1` at the nodes `j h`
contribute nothing to the defect. -/
private theorem OrderConditions.sum_taylor_sub_smul_sum_taylor_eq_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E] {p : ℕ} (hord : m.OrderConditions p) (h : ℝ)
    (D : ℕ → E) :
    (∑ j : Fin (k + 1), m.α j • ∑ q ∈ Finset.range (p + 1),
        ((q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q) • D q) -
      h • ∑ j : Fin (k + 1), m.β j • ∑ q ∈ Finset.range p,
        ((q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q) • D (q + 1) = 0 := by
  -- collect the coefficient of each `D q`
  have hα : (∑ j : Fin (k + 1), m.α j • ∑ q ∈ Finset.range (p + 1),
      ((q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q) • D q) =
      ∑ q ∈ Finset.range (p + 1), ((q ! : ℝ)⁻¹ * h ^ q *
        ∑ j : Fin (k + 1), m.α j * ((j : ℕ) : ℝ) ^ q) • D q := by
    simp only [Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      congr 1
      ring
  have hβ : h • ∑ j : Fin (k + 1), m.β j • ∑ q ∈ Finset.range p,
      ((q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q) • D (q + 1) =
      ∑ q ∈ Finset.range (p + 1), ((q ! : ℝ)⁻¹ * h ^ q *
        (q * ∑ j : Fin (k + 1), m.β j * ((j : ℕ) : ℝ) ^ (q - 1))) • D q := by
    rw [Finset.sum_range_succ']
    simp only [Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul, Nat.cast_zero,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_smul, add_zero, Nat.add_sub_cancel]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [hα, hβ, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  rw [← sub_smul, hord q (Nat.le_of_lt_succ (Finset.mem_range.1 hq)), sub_self, zero_smul]

/-- The final estimate of the defect bound: remainders `R j` and `S j` of the values and of the
derivatives at the nodes `j h`, bounded as in Taylor's theorem, give the stated bound on
`∑ j, α j • R j - h • ∑ j, β j • S j`. -/
private theorem norm_sum_smul_sub_smul_sum_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R S : Fin (k + 1) → E} {h M : ℝ} {p : ℕ} (hh : 0 ≤ h)
    (hR : ∀ j : Fin (k + 1), ‖R j‖ ≤ M * (((j : ℕ) : ℝ) * h) ^ (p + 1) / (p + 1)!)
    (hS : ∀ j : Fin (k + 1), ‖S j‖ ≤ M * (((j : ℕ) : ℝ) * h) ^ p / p !) :
    ‖(∑ j : Fin (k + 1), m.α j • R j) - h • ∑ j : Fin (k + 1), m.β j • S j‖ ≤
      M * h ^ (p + 1) * ∑ j : Fin (k + 1),
        (|m.α j| * ((j : ℕ) : ℝ) ^ (p + 1) / (p + 1)! +
          |m.β j| * ((j : ℕ) : ℝ) ^ p / p !) := by
  calc ‖(∑ j : Fin (k + 1), m.α j • R j) - h • ∑ j : Fin (k + 1), m.β j • S j‖
      ≤ (∑ j : Fin (k + 1), |m.α j| * (M * (((j : ℕ) : ℝ) * h) ^ (p + 1) / (p + 1)!)) +
          h * ∑ j : Fin (k + 1), |m.β j| * (M * (((j : ℕ) : ℝ) * h) ^ p / p !) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hR j) (abs_nonneg _)
        · rw [norm_smul, Real.norm_of_nonneg hh]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)) hh
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _)
    _ = M * h ^ (p + 1) * ∑ j : Fin (k + 1),
          (|m.α j| * ((j : ℕ) : ℝ) ^ (p + 1) / (p + 1)! +
            |m.β j| * ((j : ℕ) : ℝ) ^ p / p !) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

variable (m)

/-- **The defect bound.** Let `0 < k`, `0 ≤ h`, let the order conditions hold up to `p`, and let
`y` solve `y' = f(t, y)` and be of class `C^(p+1)` on `[t, t + k h]`, with the `(p+1)`st derivative
within that interval of norm at most `M`. Then
`‖m.defect f y t h‖ ≤ M h^(p+1) ∑ j, (|α j| j^(p+1) / (p+1)! + |β j| j^p / p!)`. -/
theorem norm_defect_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {y : ℝ → E} {t h M : ℝ} {p : ℕ} (hk : 0 < k) (hh : 0 ≤ h)
    (hord : m.OrderConditions p) (hy : IsIntegralCurveOn y f (Icc t (t + k * h)))
    (hC : ContDiffOn ℝ (p + 1) y (Icc t (t + k * h)))
    (hM : ∀ s ∈ Icc t (t + k * h),
      ‖iteratedDerivWithin (p + 1) y (Icc t (t + k * h)) s‖ ≤ M) :
    ‖m.defect f y t h‖ ≤
      M * h ^ (p + 1) * ∑ j : Fin (k + 1),
        (|m.α j| * ((j : ℕ) : ℝ) ^ (p + 1) / (p + 1)! +
          |m.β j| * ((j : ℕ) : ℝ) ^ p / p !) := by
  rcases hh.eq_or_lt with rfl | hpos
  · -- for `h = 0` the defect is `ρ(1) • y t = 0`
    have h0 : ∑ j : Fin (k + 1), m.α j = 0 := by simpa [rho_eval_one] using hord.rho_eval_one
    simp [defect_def, ← Finset.sum_smul, h0]
  set I := Icc t (t + k * h)
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by
    have : (0 : ℝ) < k * h := mul_pos (Nat.cast_pos.2 hk) hpos
    linarith)
  have hnode (j : Fin (k + 1)) : t + (j : ℕ) * h ∈ I := by
    have hj : ((j : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Nat.lt_succ_iff.1 j.isLt)
    exact ⟨le_add_of_nonneg_right (by positivity), by gcongr⟩
  have hsub (j : Fin (k + 1)) : t + (j : ℕ) * h - t = (j : ℕ) * h := add_sub_cancel_left _ _
  -- the derivative of `y` within `I`, which is the field along `y`
  set u := derivWithin y I
  have hfu (s : ℝ) (hs : s ∈ I) : f s (y s) = u s := ((hy s hs).derivWithin (hU s hs)).symm
  have hu : ContDiffOn ℝ p u I := hC.derivWithin hU le_rfl
  have hiter (q : ℕ) : iteratedDerivWithin q u I = iteratedDerivWithin (q + 1) y I :=
    iteratedDerivWithin_succ'.symm
  -- Taylor's theorem of order `n - 1` on `I`, as a sum over `q < n` to cover `n = 0`
  have htaylor {g : ℝ → E} {n : ℕ} (hg : ContDiffOn ℝ n g I)
      (hgM : ∀ s ∈ I, ‖iteratedDerivWithin n g I s‖ ≤ M) (j : Fin (k + 1)) :
      ‖g (t + (j : ℕ) * h) - ∑ q ∈ Finset.range n,
          ((q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q) • iteratedDerivWithin q g I t‖ ≤
        M * (((j : ℕ) : ℝ) * h) ^ n / n ! := by
    cases n with
    | zero => simpa using hgM _ (hnode j)
    | succ n =>
      have := norm_sub_taylorWithinEval_Icc_le (mod_cast hg) (hnode j) hgM
      rwa [taylor_within_apply, hsub] at this
  -- the Taylor remainders of `y` and of `u` at the nodes
  set D : ℕ → E := fun q ↦ iteratedDerivWithin q y I t
  set R : Fin (k + 1) → E := fun j ↦ y (t + (j : ℕ) * h) - ∑ q ∈ Finset.range (p + 1),
    ((q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q) • D q
  set S : Fin (k + 1) → E := fun j ↦ u (t + (j : ℕ) * h) - ∑ q ∈ Finset.range p,
    ((q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q) • D (q + 1)
  have hR (j : Fin (k + 1)) : ‖R j‖ ≤ M * (((j : ℕ) : ℝ) * h) ^ (p + 1) / (p + 1)! :=
    htaylor hC hM j
  have hS (j : Fin (k + 1)) : ‖S j‖ ≤ M * (((j : ℕ) : ℝ) * h) ^ p / p ! := by
    simpa only [hiter] using htaylor hu (fun s hs ↦ (hiter p).symm ▸ hM s hs) j
  -- by the order conditions only the remainders contribute to the defect
  have hdef : m.defect f y t h =
      (∑ j : Fin (k + 1), m.α j • R j) - h • ∑ j : Fin (k + 1), m.β j • S j := by
    have h0 := hord.sum_taylor_sub_smul_sum_taylor_eq_zero h D
    simp only [defect_def, hfu _ (hnode _), R, S, smul_sub, Finset.sum_sub_distrib]
    rw [← sub_eq_zero, ← h0]
    abel
  rw [hdef]
  exact norm_sum_smul_sub_smul_sum_smul_le hpos.le hR hS

/-! ### The defect of a consistent method -/

section

variable {m} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the field along a solution varies by at most `η` from its value at the start of
the step, the defect of a consistent method is bounded by `η h` times a coefficient sum.
This estimate only needs the first derivative. -/
theorem IsConsistent.norm_defect_le {f : ℝ → E → E} {y : ℝ → E} {t h η : ℝ}
    (hc : m.IsConsistent) (hh : 0 ≤ h) (hy : IsIntegralCurveOn y f (Icc t (t + k * h)))
    (hη : ∀ r ∈ Icc t (t + k * h), ‖f r (y r) - f t (y t)‖ ≤ η) :
    ‖m.defect f y t h‖ ≤ η * h * ∑ j : Fin (k + 1), (|m.α j| * (j : ℕ) + |m.β j|) := by
  obtain ⟨hρ, hd⟩ := m.isConsistent_iff.1 hc
  let v := f t (y t)
  let R := fun j : Fin (k + 1) ↦ y (t + j.val * h) - (y t + (j.val * h) • v)
  let S := fun j : Fin (k + 1) ↦ f (t + j.val * h) (y (t + j.val * h)) - v
  have heq : m.defect f y t h = (∑ j, m.α j • R j) - h • ∑ j, m.β j • S j := by
    simp only [defect_def, R, S, smul_sub, Finset.sum_sub_distrib,
      m.sum_smul_affine, hρ, zero_smul, zero_add, hd, ← Finset.sum_smul, ← sigma_eval_one,
      smul_smul]
    abel
  have hnode (j : Fin (k + 1)) : t + j.val * h ∈ Icc t (t + k * h) := by
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    gcongr
    exact Nat.le_of_lt_succ j.isLt
  have hR (j : Fin (k + 1)) : ‖R j‖ ≤ η * (j.val * h) := by
    have hmvt := (convex_Icc t (t + k * h)).norm_image_sub_le_of_norm_hasDerivWithin_le'
      hy hη (left_mem_Icc.2 (le_add_of_nonneg_right (by positivity))) (hnode j)
    simpa only [R, v, ← sub_sub, add_sub_cancel_left,
      Real.norm_of_nonneg (by positivity : 0 ≤ j.val * h)] using hmvt
  have hS (j : Fin (k + 1)) : ‖S j‖ ≤ η := hη _ (hnode j)
  rw [heq]
  simpa using norm_sum_smul_sub_smul_sum_smul_le (m := m) (R := R) (S := S)
    (p := 0) (M := η) hh (fun j ↦ by simpa using hR j) (fun j ↦ by simpa using hS j)

/-- For a consistent method the defect along a solution with continuous derivative
is uniformly `o(h)` on a compact interval. -/
theorem IsConsistent.exists_forall_norm_defect_le {f : ℝ → E → E} {y : ℝ → E} {a b τ : ℝ}
    (hc : m.IsConsistent) (hy : IsIntegralCurveOn y f (Icc a b))
    (hf : ContinuousOn (fun t ↦ f t (y t)) (Icc a b)) (hτ : 0 < τ) :
    ∃ δ > 0, ∀ t h : ℝ, a ≤ t → 0 ≤ h → h ≤ δ → t + k * h ≤ b →
      ‖m.defect f y t h‖ ≤ τ * h := by
  obtain ⟨η, hη, hητ⟩ := exists_pos_mul_lt hτ
    (∑ j : Fin (k + 1), (|m.α j| * (j : ℕ) + |m.β j|))
  obtain ⟨r, hr, hcont⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  obtain ⟨δ, hδ, hδr⟩ := exists_pos_mul_lt hr (k : ℝ)
  refine ⟨δ, hδ, fun t h ht hh hhδ hend ↦ ?_⟩
  have hsub : Icc t (t + k * h) ⊆ Icc a b := Icc_subset_Icc ht hend
  have hvar (s : ℝ) (hs : s ∈ Icc t (t + k * h)) : ‖f s (y s) - f t (y t)‖ ≤ η := by
    rw [← dist_eq_norm]
    apply hcont s (hsub hs) t (hsub (left_mem_Icc.2 (le_add_of_nonneg_right (by positivity))))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
    have : (k : ℝ) * h ≤ k * δ := by gcongr
    linarith [hs.2]
  refine (hc.norm_defect_le hh (hy.mono hsub) hvar).trans ?_
  rw [mul_comm (η * h), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hητ.le hh

end

/-! ### Order -/

/-- The defect of `s ↦ s^q` at `0`, for its derivative `s ↦ q s^(q-1)` as the field, is the
monomial `h^q (∑ j, α j j^q - q ∑ j, β j j^(q-1))`: it vanishes for every step exactly when the
order condition for `q` holds. -/
theorem defect_pow (q : ℕ) (h : ℝ) :
    m.defect (fun s _ ↦ (q : ℝ) * s ^ (q - 1)) (fun s ↦ s ^ q) 0 h =
      h ^ q * (∑ j : Fin (k + 1), m.α j * ((j : ℕ) : ℝ) ^ q -
        q * ∑ j : Fin (k + 1), m.β j * ((j : ℕ) : ℝ) ^ (q - 1)) := by
  rcases q with _ | q
  · simp [defect_def]
  · simp only [defect_def, zero_add, smul_eq_mul, mul_pow, Nat.add_sub_cancel, mul_sub,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> push_cast <;> ring

/-- A method has order at least `p` when, for every smooth `y : ℝ → ℝ` and every interval
`[a, b]`, there is `C` with `|∑ j, α j y (t + j h) - h ∑ j, β j y' (t + j h)| ≤ C h^(p+1)` whenever
`a ≤ t`, `0 ≤ h` and `t + k h ≤ b`. The expression is the defect of `y` for the field `y'`, of
which `y` is a solution (`LinearMultistepMethod.hasOrder_iff_norm_defect_le`). -/
def HasOrder (p : ℕ) : Prop :=
  ∀ y : ℝ → ℝ, ContDiff ℝ ∞ y → ∀ a b : ℝ, ∃ C : ℝ, ∀ t h : ℝ, a ≤ t → 0 ≤ h →
    t + k * h ≤ b →
      |∑ j : Fin (k + 1), m.α j * y (t + (j : ℕ) * h) -
          h * ∑ j : Fin (k + 1), m.β j * deriv y (t + (j : ℕ) * h)| ≤ C * h ^ (p + 1)

/-- Unfolding the order of a method. -/
theorem hasOrder_iff {p : ℕ} :
    m.HasOrder p ↔ ∀ y : ℝ → ℝ, ContDiff ℝ ∞ y → ∀ a b : ℝ, ∃ C : ℝ, ∀ t h : ℝ, a ≤ t → 0 ≤ h →
      t + k * h ≤ b →
        |∑ j : Fin (k + 1), m.α j * y (t + (j : ℕ) * h) -
            h * ∑ j : Fin (k + 1), m.β j * deriv y (t + (j : ℕ) * h)| ≤ C * h ^ (p + 1) :=
  Iff.rfl

/-- A method has order at least `p` exactly when, for every smooth `y : ℝ → ℝ` and every interval
`[a, b]`, the defect of `y` for the field `y'` is at most `C h^(p+1)` whenever `a ≤ t`, `0 ≤ h`
and `t + k h ≤ b`. -/
theorem hasOrder_iff_norm_defect_le {p : ℕ} :
    m.HasOrder p ↔ ∀ y : ℝ → ℝ, ContDiff ℝ ∞ y → ∀ a b : ℝ, ∃ C : ℝ, ∀ t h : ℝ, a ≤ t → 0 ≤ h →
      t + k * h ≤ b → ‖m.defect (fun s _ ↦ deriv y s) y t h‖ ≤ C * h ^ (p + 1) := by
  simp only [hasOrder_iff, defect_def, smul_eq_mul, Real.norm_eq_abs]

variable {m}

/-- A method of order at least `p` satisfies the order conditions up to `p`. -/
theorem HasOrder.orderConditions {p : ℕ} (h : m.HasOrder p) : m.OrderConditions p := by
  intro q hq
  obtain ⟨C, hC⟩ := (m.hasOrder_iff_norm_defect_le.1 h) (· ^ q) (contDiff_id.pow q) 0 1
  set c := ∑ j : Fin (k + 1), m.α j * ((j : ℕ) : ℝ) ^ q -
    q * ∑ j : Fin (k + 1), m.β j * ((j : ℕ) : ℝ) ^ (q - 1)
  -- the defect of `s ↦ s^q` at `0` is `h^q c`, so `h^q c = O(h^(p+1)) = o(h^q)` as `h → 0⁺`
  have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖h ^ q * c‖ ≤ C * ‖h ^ (p + 1)‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (k + 1) by positivity)] with h ⟨hpos, hh⟩
    have hk : (0 : ℝ) + k * h ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hh
      nlinarith
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ (p + 1)), ← m.defect_pow q h]
    simpa [deriv_pow_field] using hC 0 h le_rfl hpos.le hk
  have ho : (fun h : ℝ ↦ h ^ q * c) =o[𝓝[>] 0] fun h ↦ h ^ q :=
    (IsBigO.of_bound C hbound).trans_isLittleO
      ((isLittleO_pow_pow (by omega)).mono nhdsWithin_le_nhds)
  -- hence the constant `c` tends to `0`
  have hc : Tendsto (fun _ : ℝ ↦ c) (𝓝[>] 0) (𝓝 0) := by
    refine ((isLittleO_iff_tendsto fun h hh ↦ by simp [hh]).1 ho).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hpos : 0 < h)
    field_simp
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hc)

/-- A method satisfying the order conditions up to `p` has order at least `p`. -/
theorem OrderConditions.hasOrder {p : ℕ} (hord : m.OrderConditions p) : m.HasOrder p := by
  rw [hasOrder_iff_norm_defect_le]
  intro y hy a b
  have hα : ∑ j : Fin (k + 1), m.α j = 0 := by simpa using hord.rho_eval_one
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- a `0`-step method: `α 0 = 0`, and `β 0 = 0` unless `p = 0`
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hy.continuous_deriv (by simp)).continuousOn (s := Icc a b)
    refine ⟨|m.β 0| * M, fun t h hat hh htb ↦ ?_⟩
    have hα0 : m.α 0 = 0 := by simpa using hα
    have hyM : |deriv y t| ≤ M := by simpa using hM t ⟨hat, by simpa using htb⟩
    rcases p with _ | p
    · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyM (abs_nonneg (m.β 0))) hh
      simp [defect_def, hα0, abs_of_nonneg hh]
      linarith
    · have hβ0 : m.β 0 = 0 := by simpa using (hord 1 (by omega)).symm
      simp [defect_def, hα0, hβ0]
  -- a method with `0 < k`: the defect bound on `[t, t + k h] ⊆ [a, b]`
  have hyp : ContDiff ℝ (p + 1 : ℕ) y := contDiff_infty.1 hy (p + 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hyp.continuous_iteratedDeriv' (p + 1)).continuousOn (s := Icc a b)
  refine ⟨M * ∑ j : Fin (k + 1), (|m.α j| * ((j : ℕ) : ℝ) ^ (p + 1) / (p + 1)! +
    |m.β j| * ((j : ℕ) : ℝ) ^ p / p !), fun t h hat hh htb ↦ ?_⟩
  rcases hh.eq_or_lt with rfl | hpos
  · simp [defect_def, ← Finset.sum_mul, hα]
  have hI : Icc t (t + k * h) ⊆ Icc a b := Icc_subset_Icc hat htb
  have hlt : t < t + k * h := lt_add_of_pos_right t (mul_pos (Nat.cast_pos.2 hk) hpos)
  have hdef := m.norm_defect_le (f := fun s _ ↦ deriv y s) hk hpos.le hord
    (fun s _ ↦ (hy.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (by exact_mod_cast hyp.contDiffOn) (M := M) fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt) hyp.contDiffAt hs]
      exact hM s (hI hs)
  exact hdef.trans_eq (by ring)

variable (m)

/-- **Order and the order conditions.** A linear multistep method has order at least `p`, its
defect along every smooth curve being `O(h^(p+1))`, if and only if it satisfies the order
conditions up to `p`. -/
theorem hasOrder_iff_orderConditions {p : ℕ} : m.HasOrder p ↔ m.OrderConditions p :=
  ⟨HasOrder.orderConditions, OrderConditions.hasOrder⟩

variable {m}

/-- **The order conditions in terms of `ρ` and `σ`.** If `m` satisfies the order conditions up to
`p`, then `ρ(e ^ h) - h σ(e ^ h) = O(h ^ (p + 1))` as `h → 0`. -/
theorem OrderConditions.isBigO_rho_exp_sub_mul_sigma_exp {p : ℕ} (hord : m.OrderConditions p) :
    (fun h : ℝ ↦ m.rho.eval (Real.exp h) - h * m.sigma.eval (Real.exp h)) =O[𝓝 0]
      (fun h ↦ h ^ (p + 1)) := by
  -- the remainder of the exponential series of `e ^ (j h)` after `n` terms
  have hrem (n : ℕ) (j : Fin (k + 1)) :
      (fun h : ℝ ↦ Real.exp h ^ (j : ℕ) -
        ∑ q ∈ Finset.range n, (q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q) =O[𝓝 0] (fun h ↦ h ^ n) := by
    have h₀ : Tendsto (fun h : ℝ ↦ ((j : ℕ) : ℝ) * h) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (mul_zero _)
    have h₁ := (Real.exp_sub_sum_range_isBigO_pow n).comp_tendsto h₀
    simp only [Function.comp_def, Real.exp_natCast_mul, div_eq_inv_mul] at h₁
    refine h₁.trans (IsBigO.of_bound (((j : ℕ) : ℝ) ^ n) (.of_forall fun h ↦ ?_))
    rw [mul_pow, norm_mul, Real.norm_of_nonneg (by positivity)]
  have hα : (fun h : ℝ ↦ ∑ j, m.α j * (Real.exp h ^ (j : ℕ) -
      ∑ q ∈ Finset.range (p + 1), (q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q)) =O[𝓝 0]
        (fun h ↦ h ^ (p + 1)) :=
    IsBigO.fun_sum fun j _ ↦ (hrem (p + 1) j).const_mul_left _
  have hβ : (fun h : ℝ ↦ h * ∑ j, m.β j * (Real.exp h ^ (j : ℕ) -
      ∑ q ∈ Finset.range p, (q ! : ℝ)⁻¹ * (((j : ℕ) : ℝ) * h) ^ q)) =O[𝓝 0]
        (fun h ↦ h ^ (p + 1)) := by
    simp only [pow_succ']
    exact (isBigO_refl _ _).mul (IsBigO.fun_sum fun j _ ↦ (hrem p j).const_mul_left _)
  refine (hα.sub hβ).congr_left fun h ↦ ?_
  -- the partial sums cancel by the order conditions
  have hcancel := hord.sum_taylor_sub_smul_sum_taylor_eq_zero h fun _ ↦ (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at hcancel
  simp only [rho_eval, sigma_eval, mul_sub, Finset.sum_sub_distrib]
  linear_combination -hcancel

/-- A method of order at least `p` has order at least any `q ≤ p`. -/
theorem HasOrder.mono {p q : ℕ} (h : m.HasOrder p) (hqp : q ≤ p) : m.HasOrder q :=
  (h.orderConditions.mono hqp).hasOrder

-- The two-step Adams–Bashforth method satisfies the order conditions up to 2 but not up to 3.
example : ∃ m : LinearMultistepMethod 2,
    m.α = ![0, -1, 1] ∧ m.β = ![-1 / 2, 3 / 2, 0] ∧
      m.OrderConditions 2 ∧ ¬ m.OrderConditions 3 := by
  refine ⟨⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩, rfl, rfl, ?_, ?_⟩
  · intro q hq
    interval_cases q <;> norm_num [Fin.sum_univ_succ]
  · intro h
    have h3 := h 3 le_rfl
    norm_num [Fin.sum_univ_succ] at h3

-- For the two-step Adams–Bashforth method and `y = t³`, the defect at `0` is `5h³/2`, so its
-- order is exactly `2`.
example (h : ℝ) :
    (⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩ : LinearMultistepMethod 2).defect
      (fun s _ ↦ 3 * s ^ 2) (· ^ 3) 0 h = 5 / 2 * h ^ 3 := by
  norm_num [defect_def, Fin.sum_univ_succ]
  ring

example : (⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩ : LinearMultistepMethod 2).HasOrder 2 ∧
    ¬ (⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩ : LinearMultistepMethod 2).HasOrder 3 := by
  simp only [hasOrder_iff_orderConditions]
  refine ⟨fun q hq ↦ ?_, fun h ↦ ?_⟩
  · interval_cases q <;> norm_num [Fin.sum_univ_succ]
  · have h3 := h 3 le_rfl
    norm_num [Fin.sum_univ_succ] at h3

end LinearMultistepMethod

end TauCeti
