/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The averaged iterate of stochastic approximation

Stochastic approximation produces random vectors `x t` through the recursion
`x (t + 1) = x t - γ t • (R (x t) + ξ t)`. Polyak and Juditsky, and independently Ruppert,
average the iterates: the *averaged iterate* is `xbar t = t⁻¹ • ∑_{i < t} x (i + 1)`, in which the
start `x 0` is not averaged and `xbar 0 = 0` (`TauCeti.averagedIterate`). This file gives its
algebra and measurability, and the two estimates of its asymptotic linear representation that
involve deterministic gains only.

Unrolling the recursion writes `t (xbar t - x⋆)` as `B_t (x 0 - x⋆)` minus
`∑_{i < t} B^t_i (ξ i + R (x i) - A (x i - x⋆))` for deterministic gain matrices `B_t` and
`B^t_i`. After the scaling `√t (xbar t - x⋆) = t^(-1/2) ∑_{i < t} (x (i + 1) - x⋆)`
(`TauCeti.sqrt_smul_averagedIterate_sub`), two of the resulting terms tend to `0` in
probability as soon as the gains are bounded:

* the initial-error term `t^(-1/2) B_t (x 0 - x⋆)`, for a measurable start, since it tends to
  `0` pointwise (`TauCeti.tendstoInMeasure_inv_sqrt_smul_toEuclideanLin`);
* the linearization term `t^(-1/2) ∑_{i < t} B^t_i r i`, whenever
  `t^(-1/2) ∑_{i < t} ‖r i‖ → 0` in probability, since it is dominated pointwise by a constant
  times that quantity
  (`TauCeti.tendstoInMeasure_inv_sqrt_smul_sum_range_toEuclideanLin_of_norm_le`).
  No measurability of the `r i` is needed: convergence in measure is defined through outer
  measures, and domination passes it on.

Both are stated first for uniformly bounded continuous linear maps between normed spaces and then
for matrices acting on `EuclideanSpace ℝ n` with the `L²` operator norm. The measurability of
the start cannot be dropped from the first: on `ℕ` with the trivial σ-algebra and the point mass
at `0`, the start `x 0 n = n` makes every set `{n | ε ≤ n / √t}` nonempty and of outer measure
`1`.

When `R` and the noise are measurable, so are the iterates
(`TauCeti.measurable_of_stochasticApproximation_recursion`) and the averaged iterate
(`TauCeti.measurable_averagedIterate`); this is the measurability that transfers a limit law to
`√t (xbar t - x⋆)` by Slutsky's lemma.

## Main definitions

* `TauCeti.averagedIterate`: the averaged iterate `t⁻¹ • ∑_{i < t} x (i + 1)`.

## Main results

* `TauCeti.sqrt_smul_averagedIterate_sub`: `√t (xbar t - c) = t^(-1/2) ∑_{i < t} (x (i + 1) - c)`.
* `TauCeti.averagedIterate_succ`: the running-average update
  `xbar (t + 1) = xbar t + (t + 1)⁻¹ (x (t + 1) - xbar t)`.
* `TauCeti.tendstoInMeasure_inv_sqrt_smul_toEuclideanLin`: the initial-error term tends to `0`
  in probability.
* `TauCeti.tendstoInMeasure_inv_sqrt_smul_sum_range_toEuclideanLin_of_norm_le`: the
  linearization term tends to `0` in probability.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855.
* D. Ruppert, *Efficient estimations from a slowly convergent Robbins–Monro process*, technical
  report, Cornell University, 1988.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, proof of
  Theorem B.1.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

namespace TauCeti

variable {Ω E : Type*}

section Algebra

variable [AddCommGroup E] [Module ℝ E] {x : ℕ → Ω → E} {t : ℕ} {ω : Ω}

/-- The averaged iterate `xbar t = t⁻¹ • ∑_{i < t} x (i + 1)` of a sequence of random vectors
`x t : Ω → E`. The start `x 0` is not averaged, and `xbar 0 = 0`. -/
noncomputable def averagedIterate (x : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  (t : ℝ)⁻¹ • ∑ i ∈ range t, x (i + 1) ω

theorem averagedIterate_def (x : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    averagedIterate x t ω = (t : ℝ)⁻¹ • ∑ i ∈ range t, x (i + 1) ω :=
  (rfl)

@[simp]
theorem averagedIterate_zero (x : ℕ → Ω → E) (ω : Ω) : averagedIterate x 0 ω = 0 := by
  simp [averagedIterate_def]

@[simp]
theorem averagedIterate_one (x : ℕ → Ω → E) (ω : Ω) : averagedIterate x 1 ω = x 1 ω := by
  simp [averagedIterate_def]

/-- For `t ≠ 0`, `t` times the averaged iterate is the sum of the iterates it averages. -/
theorem natCast_smul_averagedIterate (ht : t ≠ 0) :
    (t : ℝ) • averagedIterate x t ω = ∑ i ∈ range t, x (i + 1) ω := by
  rw [averagedIterate_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 ht), one_smul]

/-- For `t ≠ 0`, `t` times the averaged error `xbar t - c` is the sum of the errors
`x (i + 1) - c`. -/
theorem natCast_smul_averagedIterate_sub (ht : t ≠ 0) (c : E) :
    (t : ℝ) • (averagedIterate x t ω - c) = ∑ i ∈ range t, (x (i + 1) ω - c) := by
  rw [smul_sub, natCast_smul_averagedIterate ht, sum_sub_distrib, sum_const, card_range,
    Nat.cast_smul_eq_nsmul]

/-- The averaged error at scale `√t` is the sum of the errors at scale `t^(-1/2)`:
`√t (xbar t - c) = t^(-1/2) ∑_{i < t} (x (i + 1) - c)`. This holds for `t = 0` too, both sides being
`0`. -/
theorem sqrt_smul_averagedIterate_sub (c : E) (t : ℕ) (ω : Ω) :
    √(t : ℝ) • (averagedIterate x t ω - c) = (√(t : ℝ))⁻¹ • ∑ i ∈ range t, (x (i + 1) ω - c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hs : √(t : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero ht))
  rw [← natCast_smul_averagedIterate_sub ht, smul_smul]
  congr 1
  rw [eq_inv_mul_iff_mul_eq₀ hs, Real.mul_self_sqrt (Nat.cast_nonneg t)]

/-- The running-average update: `xbar (t + 1) = xbar t + (t + 1)⁻¹ • (x (t + 1) - xbar t)`. -/
theorem averagedIterate_succ (x : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    averagedIterate x (t + 1) ω =
      averagedIterate x t ω + ((t : ℝ) + 1)⁻¹ • (x (t + 1) ω - averagedIterate x t ω) := by
  have h1 : ((t : ℝ) + 1) ≠ 0 := by positivity
  apply smul_right_injective E h1
  simp only [smul_add, smul_smul, mul_inv_cancel₀ h1, one_smul]
  rw [← Nat.cast_succ, natCast_smul_averagedIterate t.succ_ne_zero, sum_range_succ,
    Nat.cast_succ, add_smul, one_smul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [natCast_smul_averagedIterate ht]
  abel

/-- For `t ≠ 0`, the average of iterates that all equal `c` is `c`. -/
theorem averagedIterate_const (ht : t ≠ 0) (c : E) :
    averagedIterate (fun _ _ ↦ c) t ω = c := by
  rw [averagedIterate_def, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 ht), one_smul]

/-- Averaging commutes with linear maps. -/
theorem map_averagedIterate {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (x : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    L (averagedIterate x t ω) = averagedIterate (fun i ω ↦ L (x i ω)) t ω := by
  simp [averagedIterate_def, map_sum]

/-- For `t ≠ 0`, the average of the errors `x i - c` is the averaged error `xbar t - c`. -/
theorem averagedIterate_sub_const (ht : t ≠ 0) (c : E) :
    averagedIterate (fun i ω ↦ x i ω - c) t ω = averagedIterate x t ω - c := by
  apply smul_right_injective E (Nat.cast_ne_zero.2 ht : (t : ℝ) ≠ 0)
  dsimp only
  rw [natCast_smul_averagedIterate ht, natCast_smul_averagedIterate_sub ht]

end Algebra

section Measurability

variable [AddCommGroup E] [Module ℝ E] {m : MeasurableSpace Ω} {x : ℕ → Ω → E}

/-- If the iterates `x (i + 1)` are measurable, so is the averaged iterate. -/
theorem measurable_averagedIterate [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableConstSMul ℝ E] (hx : ∀ i, Measurable (x (i + 1))) (t : ℕ) :
    Measurable (averagedIterate x t) := by
  have h : Measurable fun ω ↦ ∑ i ∈ range t, x (i + 1) ω :=
    Finset.measurable_sum _ fun i _ ↦ hx i
  exact h.const_smul _

/-- If the iterates `x (i + 1)` are almost everywhere strongly measurable, so is the averaged
iterate. -/
theorem aestronglyMeasurable_averagedIterate [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul ℝ E] {P : Measure Ω} (hx : ∀ i, AEStronglyMeasurable (x (i + 1)) P)
    (t : ℕ) : AEStronglyMeasurable (averagedIterate x t) P := by
  have h : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ range t, x (i + 1) ω) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hx i
  exact h.const_smul _

/-- The iterates of the stochastic approximation recursion
`x (t + 1) = x t - γ t • (R (x t) + ξ t)` are measurable when the start, the vector field `R` and
the noise are. -/
theorem measurable_of_stochasticApproximation_recursion [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E] {ξ : ℕ → Ω → E} {R : E → E} {γ : ℕ → ℝ}
    (hx₀ : Measurable (x 0)) (hR : Measurable R) (hξ : ∀ t, Measurable (ξ t))
    (hrec : ∀ t ω, x (t + 1) ω = x t ω - γ t • (R (x t ω) + ξ t ω)) (t : ℕ) :
    Measurable (x t) := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    rw [show x (t + 1) = fun ω ↦ x t ω - γ t • (R (x t ω) + ξ t ω) from funext (hrec t)]
    exact ih.sub (((hR.comp ih).add (hξ t)).const_smul _)

end Measurability

section Estimates

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Let `L t` be uniformly bounded continuous linear maps and `X` an almost everywhere strongly
measurable random vector. Then `t^(-1/2) L t X` tends to `0` in probability. -/
theorem tendstoInMeasure_inv_sqrt_smul_apply [IsFiniteMeasure P] {L : ℕ → F →L[ℝ] G}
    (hL : ∃ C, ∀ t, ‖L t‖ ≤ C) {X : Ω → F} (hX : AEStronglyMeasurable X P) :
    TendstoInMeasure P (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ • L t (X ω)) atTop 0 := by
  obtain ⟨C, hC⟩ := hL
  refine tendstoInMeasure_of_tendsto_ae
    (fun t ↦ ((L t).continuous.comp_aestronglyMeasurable hX).const_smul _)
    (ae_of_all _ fun ω ↦ ?_)
  have hs : Tendsto (fun t : ℕ ↦ (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm (fun t ↦ ?_) (by simpa using hs.mul_const (C * ‖X ω‖))
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((L t).le_of_opNorm_le (hC t) _) (by positivity)

/-- Let `L t i` be continuous linear maps, bounded uniformly for `i < t`, and let `r i` be random
vectors with `t^(-1/2) ∑_{i < t} ‖r i‖ → 0` in probability. Then
`t^(-1/2) ∑_{i < t} L t i (r i)` tends to `0` in probability. No measurability of the `r i` and no
finiteness of `P` is needed. -/
theorem tendstoInMeasure_inv_sqrt_smul_sum_range_apply_of_norm_le {L : ℕ → ℕ → F →L[ℝ] G}
    (hL : ∃ C, ∀ t, ∀ i < t, ‖L t i‖ ≤ C) {r : ℕ → Ω → F}
    (hr : TendstoInMeasure P
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ * ∑ i ∈ range t, ‖r i ω‖) atTop 0) :
    TendstoInMeasure P
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ • ∑ i ∈ range t, L t i (r i ω)) atTop 0 := by
  obtain ⟨C, hC⟩ := hL
  have hK : 0 < max C 0 + 1 := by positivity
  rw [tendstoInMeasure_iff_norm] at hr ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hr (ε / (max C 0 + 1)) (div_pos hε hK)) (fun _ ↦ zero_le)
    fun t ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  have hnn : 0 ≤ (√(t : ℝ))⁻¹ * ∑ i ∈ range t, ‖r i ω‖ := by positivity
  rw [Real.norm_of_nonneg hnn, div_le_iff₀ hK]
  -- The linearization term is dominated by `max C 0 + 1` times the hypothesis' quantity.
  refine hω.trans ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm _ (max C 0 + 1),
    mul_left_comm, mul_sum]
  gcongr
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
  exact (L t i).le_of_opNorm_le ((hC t i (mem_range.1 hi)).trans
    ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one))) _

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Let `M t` be matrices, uniformly bounded in the `L²` operator norm, and `X` an almost
everywhere strongly measurable random vector in `EuclideanSpace ℝ n`. Then `t^(-1/2) M t X` tends
to `0` in probability. -/
theorem tendstoInMeasure_inv_sqrt_smul_toEuclideanLin [IsFiniteMeasure P]
    {M : ℕ → Matrix n n ℝ} (hM : ∃ C, ∀ t, ‖M t‖ ≤ C) {X : Ω → EuclideanSpace ℝ n}
    (hX : AEStronglyMeasurable X P) :
    TendstoInMeasure P
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ • Matrix.toEuclideanLin (M t) (X ω)) atTop 0 := by
  have h := tendstoInMeasure_inv_sqrt_smul_apply
    (L := fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M t))
    (by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hM) hX
  simp only [Matrix.toEuclideanCLM_apply] at h
  exact h

/-- Let `M t i` be matrices, uniformly bounded in the `L²` operator norm for `i < t`, and let
`r i` be random vectors in `EuclideanSpace ℝ n` with `t^(-1/2) ∑_{i < t} ‖r i‖ → 0` in
probability. Then `t^(-1/2) ∑_{i < t} M t i (r i)` tends to `0` in probability. -/
theorem tendstoInMeasure_inv_sqrt_smul_sum_range_toEuclideanLin_of_norm_le
    {M : ℕ → ℕ → Matrix n n ℝ} (hM : ∃ C, ∀ t, ∀ i < t, ‖M t i‖ ≤ C)
    {r : ℕ → Ω → EuclideanSpace ℝ n}
    (hr : TendstoInMeasure P
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ * ∑ i ∈ range t, ‖r i ω‖) atTop 0) :
    TendstoInMeasure P
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ • ∑ i ∈ range t, Matrix.toEuclideanLin (M t i) (r i ω))
      atTop 0 := by
  have h := tendstoInMeasure_inv_sqrt_smul_sum_range_apply_of_norm_le
    (L := fun t i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M t i))
    (by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hM) hr
  simp only [Matrix.toEuclideanCLM_apply] at h
  exact h

end Estimates

end TauCeti
