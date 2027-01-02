/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.ODE.LinearMultistep.FirstBarrier

/-!
# Checks for Dahlquist's equivalence theorem and the order of convergence

On a nontrivial real normed space, convergence of order `q` of the basic methods holds exactly for
the following `q`:

* the explicit Euler method `adamsBashforth 1` and the implicit Euler method `bdf 1`: `q ≤ 1`;
* the trapezoidal rule: `q ≤ 2`;
* Simpson's method: `q ≤ 4`.

The hypotheses of the theorems are needed:

* **The root condition.** The three-step method of Süli, Example 4 c), is consistent and satisfies
  the order conditions up to `6`, but it does not converge, with any positive order or without one.
* **`α_k ≠ 0`.** The method `α = (-1, 1, 0)`, `β = (1, 0, 0)` is consistent and satisfies the root
  condition, but it does not converge: its recurrence leaves the last value free.
* **A nontrivial space.** The method `α = (-1, 1)`, `β = (2, 0)` satisfies the root condition and is
  not consistent. It converges on the zero space and on no other.
* **A positive order.** The method `α = (1, 1)`, `β = 0` generates `Y n = (-1) ^ n Y 0`. It
  converges with order `0`, that is, its error stays bounded, but `ρ(1) = 2`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 3.2, Example 4, and Section 3.3, Theorems 7–10.
-/

public section

namespace TauCeti.Examples.LinearMultistepMethod

open Finset Polynomial TauCeti TauCeti.LinearMultistepMethod

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Orders of convergence -/

-- The explicit Euler method converges with order `1` and not more.
example [Nontrivial E] {q : ℕ} :
    (adamsBashforth 1).IsConvergentOfOrder E q ↔ q ≤ 1 :=
  adamsBashforth_isConvergentOfOrder_iff E

/-- **Check: the implicit Euler method** converges with order `1` and not more. -/
@[simp]
theorem isConvergentOfOrder_bdf_one_iff [Nontrivial E] {q : ℕ} :
    (bdf 1).IsConvergentOfOrder E q ↔ q ≤ 1 := by
  refine isConvergentOfOrder_iff_le (by simp [bdf_one]) (rootCondition_of_rho_eq_X_sub_one ?_)
    (bdf_orderConditions 1).1 (bdf_orderConditions 1).2
  simp [bdf_one, rho_eq_sum_monomial, Fin.sum_univ_succ, monomial_zero_left, monomial_one_one_eq_X]
  ring

/-- **Check: the trapezoidal rule** converges with order `2` and not more. -/
@[simp]
theorem isConvergentOfOrder_trapezoid_iff [Nontrivial E] {q : ℕ} :
    trapezoid.IsConvergentOfOrder E q ↔ q ≤ 2 :=
  isConvergentOfOrder_iff_le (by simp) rootCondition_trapezoid trapezoid_orderConditions_two
    ((not_orderConditions_of_rootCondition (by simp) rootCondition_trapezoid).2 odd_one)

/-- **Check: Simpson's method** converges with order `4` and not more. -/
@[simp]
theorem isConvergentOfOrder_simpson_iff [Nontrivial E] {q : ℕ} :
    simpson.IsConvergentOfOrder E q ↔ q ≤ 4 :=
  isConvergentOfOrder_iff_le (by simp) rootCondition_simpson simpson_orderConditions_four
    (not_orderConditions_of_rootCondition (by simp) rootCondition_simpson).1

/-! ### The root condition is needed -/

/-- **Check: the root condition is needed.** The method `threeStep` has `α₃ ≠ 0` and satisfies the
order conditions up to `6`, but it does not converge. -/
theorem not_isConvergent_threeStep [Nontrivial E] : ¬ threeStep.IsConvergent E := fun h ↦
  not_rootCondition_threeStep h.isZeroStable.rootCondition

-- So it does not converge with any positive order.
example [Nontrivial E] {p : ℕ} (hp : 0 < p) : ¬ threeStep.IsConvergentOfOrder E p := fun h ↦
  not_isConvergent_threeStep E (h.isConvergent hp)

/-! ### `α_k ≠ 0` is needed -/

/-- The explicit Euler method written with two steps and a vanishing last coefficient. -/
noncomputable def paddedEuler : TauCeti.LinearMultistepMethod 2 := ⟨![-1, 1, 0], ![1, 0, 0]⟩

/-- The coefficients `α` of `paddedEuler`. -/
@[simp]
theorem paddedEuler_α : paddedEuler.α = ![-1, 1, 0] := (rfl)

/-- The coefficients `β` of `paddedEuler`. -/
@[simp]
theorem paddedEuler_β : paddedEuler.β = ![1, 0, 0] := (rfl)

/-- The method `paddedEuler` is consistent. -/
theorem isConsistent_paddedEuler : paddedEuler.IsConsistent := by
  simp [isConsistent_iff, Fin.sum_univ_succ]

/-- The method `paddedEuler` satisfies the root condition. -/
theorem rootCondition_paddedEuler : paddedEuler.RootCondition := by
  refine rootCondition_of_rho_eq_X_sub_one ?_
  simp [rho_eq_sum_monomial, Fin.sum_univ_succ, monomial_zero_left,
    monomial_one_one_eq_X]
  ring

/-- **Check: `α_k ≠ 0` is needed.** The method `paddedEuler`, which is consistent and satisfies the
root condition, does not converge. -/
theorem not_isConvergent_paddedEuler [Nontrivial E] : ¬ paddedEuler.IsConvergent E :=
  fun h ↦ h.α_last_ne_zero (by simp)

/-! ### The space must be nontrivial -/

/-- The explicit Euler method with the field value counted twice. -/
noncomputable def doubledEuler : TauCeti.LinearMultistepMethod 1 := ⟨![-1, 1], ![2, 0]⟩

/-- The coefficients `α` of `doubledEuler`. -/
@[simp]
theorem doubledEuler_α : doubledEuler.α = ![-1, 1] := (rfl)

/-- The coefficients `β` of `doubledEuler`. -/
@[simp]
theorem doubledEuler_β : doubledEuler.β = ![2, 0] := (rfl)

/-- The method `doubledEuler` satisfies the root condition. -/
theorem rootCondition_doubledEuler : doubledEuler.RootCondition := by
  refine rootCondition_of_rho_eq_X_sub_one ?_
  simp [rho_eq_sum_monomial, Fin.sum_univ_succ, monomial_zero_left,
    monomial_one_one_eq_X]
  ring

/-- The method `doubledEuler` is not consistent: `ρ'(1) = 1` and `σ(1) = 2`. -/
theorem not_isConsistent_doubledEuler : ¬ doubledEuler.IsConsistent := by
  norm_num [isConsistent_iff, Fin.sum_univ_succ]

/-- **Check: consistency is needed, and the space must be nontrivial.** The method `doubledEuler`,
which has `α₁ ≠ 0` and satisfies the root condition but is not consistent, converges on a real
normed space if and only if the space is zero. -/
theorem isConvergent_doubledEuler_iff : doubledEuler.IsConvergent E ↔ Subsingleton E := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isConvergent_of_subsingleton⟩
  by_contra hE
  have := not_subsingleton_iff_nontrivial.1 hE
  exact not_isConsistent_doubledEuler h.isConsistent

/-! ### The order must be positive -/

/-- The method with the recurrence `Y (n + 1) = -Y n`. -/
noncomputable def alternating : TauCeti.LinearMultistepMethod 1 := ⟨![1, 1], 0⟩

/-- The coefficients `α` of `alternating`. -/
@[simp]
theorem alternating_α : alternating.α = ![1, 1] := (rfl)

/-- The coefficients `β` of `alternating`. -/
@[simp]
theorem alternating_β : alternating.β = 0 := (rfl)

/-- The method `alternating` does not satisfy the order conditions up to `0`, since `ρ(1) = 2`. -/
theorem not_orderConditions_zero_alternating : ¬ alternating.OrderConditions 0 := fun h ↦ by
  have := h.rho_eval_one
  norm_num [Fin.sum_univ_succ] at this

/-- **Check: a positive order is needed.** The method `alternating`, for which `ρ(1) ≠ 0`,
converges with order `0`. -/
theorem isConvergentOfOrder_zero_alternating : alternating.IsConvergentOfOrder E 0 := by
  refine alternating.isConvergentOfOrder_def.2 fun f L _ y a b hy _ ↦ ?_
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
  refine ⟨1, one_pos, 1 + 2 * M, fun h hh _ N hN Y hY n hn ↦ ?_⟩
  have hnode (i : ℕ) (hi : i ≤ N) : ‖y (a + i * h)‖ ≤ M := by
    refine hM _ ⟨le_add_of_nonneg_right (by positivity), le_trans ?_ hN⟩
    gcongr
  have hY₀ (i : ℕ) (hi : i ≤ N) : ‖Y i‖ = ‖Y 0‖ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi₁ : Y i + Y (i + 1) = 0 := by
        simpa [Fin.sum_univ_succ] using hY i hi
      rw [← ih (Nat.le_of_succ_le hi), eq_neg_of_add_eq_zero_right hi₁, norm_neg]
  have h₀ : ‖Y 0‖ ≤ ‖Y 0 - y (a + (0 : ℕ) * h)‖ + M :=
    (norm_le_norm_sub_add _ _).trans (by gcongr; exact hnode 0 N.zero_le)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hnode 0 N.zero_le)
  have hle := (norm_sub_le (Y n) (y (a + n * h))).trans (add_le_add (hY₀ n hn).le (hnode n hn))
  simp only [sum_range_one, pow_zero]
  nlinarith [mul_nonneg hM₀ (norm_nonneg (Y 0 - y (a + (0 : ℕ) * h)))]

end TauCeti.Examples.LinearMultistepMethod
