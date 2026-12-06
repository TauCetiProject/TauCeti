/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.LinearMultistep.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Order conditions and the defect of linear multistep methods

A linear `k`-step method `m` with coefficients `α` and `β` satisfies the *order conditions up to
`p`* (`LinearMultistepMethod.OrderConditions`) when `∑ j, α j j^q = q ∑ j, β j j^(q-1)` for every
`q ≤ p`; equivalently, `∑ j, α j P(j) = ∑ j, β j P'(j)` for every real polynomial `P` of degree at
most `p` (`LinearMultistepMethod.orderConditions_iff_forall_natDegree_le`). The method is
*consistent* (`LinearMultistepMethod.IsConsistent`) when `ρ(1) = 0` and `ρ'(1) = σ(1)`, which is
the order conditions up to `1` (`LinearMultistepMethod.isConsistent_iff_orderConditions_one`).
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

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 3.2, (46) and (47).
* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959, 2024, Theorem 6.3.
-/

public section

open Polynomial Set
open scoped Nat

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

/-- Consistency is the order conditions up to `1`. -/
theorem isConsistent_iff_orderConditions_one : m.IsConsistent ↔ m.OrderConditions 1 := by
  simp only [isConsistent_iff, orderConditions_iff, rho_eval_one, derivative_rho_eval_one,
    sigma_eval_one, Nat.le_one_iff_eq_zero_or_eq_one, forall_eq_or_imp, forall_eq, pow_zero,
    mul_one, Nat.cast_zero, zero_mul, pow_one, Nat.cast_one, one_mul, Nat.sub_self]
  exact and_congr Iff.rfl (by simp only [mul_comm])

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
  simp only [residual_apply, Fin.sum_univ_succ, shift_α, shift_β, Fin.cons_zero, Fin.cons_succ,
    zero_smul, zero_add, Fin.val_succ, Fin.val_zero, add_zero]
  simp only [← add_assoc, add_right_comm n 1]

/-- Shifting a method does not change its order conditions. -/
theorem orderConditions_shift_iff {p : ℕ} : m.shift.OrderConditions p ↔ m.OrderConditions p := by
  -- the weights `(0, c 0, …, c k)` at `0, …, k + 1` are the weights `c` of the translate by `1`
  have hsum (c : Fin (k + 1) → ℝ) (P : ℝ[X]) :
      ∑ j : Fin (k + 2), (Fin.cons 0 c : Fin (k + 2) → ℝ) j * P.eval ((j : ℕ) : ℝ) =
        ∑ j : Fin (k + 1), c j * (P.comp (X + C 1)).eval ((j : ℕ) : ℝ) := by
    simp [Fin.sum_univ_succ, eval_comp]
  have hcomp (P : ℝ[X]) : derivative (P.comp (X + C 1)) = (derivative P).comp (X + C 1) := by
    simp [derivative_comp]
  have hdeg (P : ℝ[X]) : (P.comp (X + C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  simp only [orderConditions_iff_forall_natDegree_le, shift_α, shift_β, hsum, ← hcomp]
  constructor
  · intro h Q hQ
    have hQ' : (Q.comp (X - C 1)).natDegree ≤ p := by
      rw [natDegree_comp, natDegree_X_sub_C, mul_one]
      exact hQ
    have hQQ : (Q.comp (X - C 1)).comp (X + C 1) = Q := by
      rw [comp_assoc]
      simp
    simpa only [hQQ] using h _ hQ'
  · intro h P hP
    exact h _ ((hdeg P).trans_le hP)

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

-- The two-step Adams–Bashforth method has order exactly two.
example : ∃ m : LinearMultistepMethod 2,
    m.α = ![0, -1, 1] ∧ m.β = ![-1 / 2, 3 / 2, 0] ∧
      m.OrderConditions 2 ∧ ¬ m.OrderConditions 3 := by
  refine ⟨⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩, rfl, rfl, ?_, ?_⟩
  · intro q hq
    interval_cases q <;> norm_num [Fin.sum_univ_succ]
  · intro h
    have h3 := h 3 le_rfl
    norm_num [Fin.sum_univ_succ] at h3

end LinearMultistepMethod

end TauCeti
