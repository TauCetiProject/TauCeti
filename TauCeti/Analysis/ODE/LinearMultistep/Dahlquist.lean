/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.Convergence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.ODE.LinearMultistep.Generated
import TauCeti.Analysis.ODE.LinearMultistep.RootCondition

/-!
# Dahlquist's equivalence theorem for linear multistep methods

A method with nonzero last state coefficient converges on a nontrivial real normed space
exactly when it is consistent and satisfies the root condition
(`LinearMultistepMethod.isConvergent_iff`). Convergence here is uniform over all mesh points
in a fixed interval and allows perturbations of all the starting values about the initial value.

The quantitative form of the theorem concerns the rate. A method *converges with order `p`*
(`LinearMultistepMethod.IsConvergentOfOrder`) when, for every field that is Lipschitz in the state
and along every smooth solution, its error is at most a multiple of the sum of the starting errors
plus `h ^ p` for all small enough steps `h`. For `0 < p` this holds on a nontrivial space exactly
when the last state coefficient is nonzero and the method satisfies the root condition and the order
conditions up to `p` (`LinearMultistepMethod.isConvergentOfOrder_iff`). For `p = 0` the first two
conditions are enough (`LinearMultistepMethod.isConvergentOfOrder_zero_iff`). So
if, on a nontrivial space, a method with nonzero last state coefficient satisfies the root condition
and the order conditions up to `p` but not up to `p + 1`, then it converges with order `q` exactly
when `q ≤ p` (`LinearMultistepMethod.isConvergentOfOrder_iff_le`): for this `p` the exponent in
`LinearMultistepMethod.exists_norm_sub_le_of_orderConditions` cannot be improved. On every real
normed space, convergence is the same as convergence of order `1`
(`LinearMultistepMethod.isConvergent_iff_isConvergentOfOrder_one`).

For necessity, the zero field tests stability directly. Any finite stretch of a homogeneous
solution fits into the unit time interval by shrinking the step, and scaling that solution
turns an absolute tolerance into a zero-stability constant. Constant fields test consistency.
For sufficiency, uniform continuity of the derivative along the solution makes the defect
uniformly `o(h)`. Discrete stability then controls the accumulated error without requiring a
second derivative of the solution or completeness of the space.

For the rate, convergence of a positive order gives the root condition and `ρ(1) = 0`, by the
argument with the zero field, so `1` is a simple root of `ρ` and `ρ'(1) ≠ 0`. Suppose that the order
conditions hold up to `q`, and let `c` be the difference of the two sides of the next one. For the
solution `t ^ (q + 1)` of `y' = (q + 1) t ^ q` the method generates the sequence
`(n h) ^ (q + 1) - (c / ρ'(1)) n h ^ (q + 1)`, whose starting errors are `O(h ^ (q + 1))` and whose
error at `n h = 1` is `(c / ρ'(1)) h ^ q`. So convergence of an order greater than `q` forces
`c = 0`.

## References

* G. Dahlquist, *Convergence and stability in the numerical integration of ordinary
  differential equations*, Math. Scand. 4 (1956), 33–53.
* E. Süli, *Numerical Solution of Ordinary Differential Equations*, University of Oxford,
  2022, Definition 7 and Theorems 7–10, for the scalar problem.
-/

public section

open Finset Set NNReal Polynomial
open scoped ContDiff Topology

namespace TauCeti.LinearMultistepMethod

variable {k : ℕ} (m : LinearMultistepMethod k)

/-- Uniform convergence on bounded intervals for continuous fields Lipschitz in the state.
The same threshold controls the step size and the distance of each starting value from
the initial value of the solution. Only the recurrence through node `N` is required. -/
def IsConvergent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (f : ℝ → E → E) (L : ℝ≥0), Continuous (Function.uncurry f) → (∀ t, LipschitzWith L (f t)) →
    ∀ (y : ℝ → E) (a b : ℝ), IsIntegralCurveOn y f (Icc a b) →
      ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h ≤ δ → ∀ N : ℕ, a + N * h ≤ b →
        ∀ Y : ℕ → E, (∀ s < k, ‖Y s - y a‖ ≤ δ) →
          (∀ n, n + k ≤ N → m.residual f a h Y n = 0) →
            ∀ n ≤ N, ‖Y n - y (a + n * h)‖ ≤ ε

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The uniform error criterion for convergence. -/
theorem isConvergent_def :
    m.IsConvergent E ↔
      ∀ (f : ℝ → E → E) (L : ℝ≥0), Continuous (Function.uncurry f) → (∀ t, LipschitzWith L (f t)) →
        ∀ (y : ℝ → E) (a b : ℝ), IsIntegralCurveOn y f (Icc a b) →
          ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h ≤ δ → ∀ N : ℕ, a + N * h ≤ b →
            ∀ Y : ℕ → E, (∀ s < k, ‖Y s - y a‖ ≤ δ) →
              (∀ n, n + k ≤ N → m.residual f a h Y n = 0) →
                ∀ n ≤ N, ‖Y n - y (a + n * h)‖ ≤ ε :=
  Iff.rfl

variable {m}

/-! ### Necessary conditions -/

variable (m E) in
/-- Solutions of the homogeneous recurrence stay close to a constant `v` at every index when their
starting values are close to `v`. This is what convergence says about the zero field, where the
recurrence does not depend on the step size. -/
private def IsStableAtConstants : Prop :=
  ∀ (v : E) {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ (N : ℕ) (Y : ℕ → E), (∀ s < k, ‖Y s - v‖ ≤ δ) →
    (∀ i, i + k ≤ N → ∑ j : Fin (k + 1), m.α j • Y (i + j) = 0) → ‖Y N - v‖ ≤ ε

variable (m E) in
/-- Solutions of the homogeneous recurrence with small starting values are bounded. This weak form
of zero-stability also follows from convergence of order `0`. -/
private def IsBoundedNearZero : Prop :=
  ∃ δ > 0, ∃ R : ℝ, ∀ (N : ℕ) (Y : ℕ → E), (∀ s < k, ‖Y s‖ ≤ δ) →
    (∀ i, i + k ≤ N → ∑ j : Fin (k + 1), m.α j • Y (i + j) = 0) → ‖Y N‖ ≤ R

/-- A method that is stable at constants is bounded near zero. -/
private theorem IsStableAtConstants.isBoundedNearZero (hc : m.IsStableAtConstants E) :
    m.IsBoundedNearZero E := by
  obtain ⟨δ, hδ, h⟩ := hc 0 one_pos
  exact ⟨δ, hδ, 1, by simpa only [sub_zero] using h⟩

/-- A convergent method is stable at constants. -/
private theorem IsConvergent.isStableAtConstants (hc : m.IsConvergent E) :
    m.IsStableAtConstants E := by
  -- for the zero field the recurrence is independent of the step size, so the convergence
  -- tolerance applies at any index, with no restriction on the number of steps
  intro v ε hε
  obtain ⟨δ, hδ, h⟩ := hc (fun _ _ ↦ 0) 0 continuous_const (fun _ ↦ LipschitzWith.const 0)
    (fun _ ↦ v) 0 1 (fun t _ ↦ (hasDerivAt_const t v).hasDerivWithinAt) ε hε
  refine ⟨δ, hδ, fun N Y hY hrec ↦ ?_⟩
  obtain ⟨s, hs, hsN⟩ := exists_pos_mul_lt (one_pos : (0 : ℝ) < 1) (N : ℝ)
  have hN : (N : ℝ) * min δ s ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans hsN.le
  exact h _ (lt_min hδ hs) (min_le_left _ _) N (by rwa [zero_add]) Y hY
    (fun i hi ↦ by simp [hrec i hi]) N le_rfl

/-- A method that is stable at constants reproduces constant starting data exactly at
the first new node, even if the step relation is not assumed to be uniquely solvable. -/
private theorem IsStableAtConstants.eq_of_sum_smul_eq_zero (hc : m.IsStableAtConstants E) {v : E}
    {Y : ℕ → E} (hinit : ∀ s < k, Y s = v)
    (hrec : ∑ j : Fin (k + 1), m.α j • Y j = 0) : Y k = v := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hc v hε
  rw [dist_eq_norm]
  refine h k Y (fun s hs ↦ by simpa [hinit s hs] using hδ.le) fun i hi ↦ ?_
  have : i = 0 := by omega
  simpa only [this, zero_add] using hrec

section Necessity

variable [Nontrivial E]

/-- A method that is bounded near zero has a nonzero last state coefficient. -/
private theorem IsBoundedNearZero.α_last_ne_zero (hc : m.IsBoundedNearZero E) :
    m.α (Fin.last k) ≠ 0 := by
  intro hα
  obtain ⟨δ, hδ, R, h⟩ := hc
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E R
  -- the recurrence does not restrict the first new value, which can be `v`
  let Y := fun n : ℕ ↦ if n = k then v else 0
  have hle : ‖Y k‖ ≤ R := h k Y (fun s hs ↦ ?_) fun i hi ↦ ?_
  · exact hv.not_ge (by simpa [Y] using hle)
  · simpa [Y, hs.ne] using hδ.le
  · obtain rfl : i = 0 := by omega
    rw [Fin.sum_univ_castSucc]
    simp [Y, hα, fun i : Fin k ↦ i.isLt.ne]

/-- A method that is bounded near zero is zero-stable. -/
private theorem IsBoundedNearZero.isZeroStable (hc : m.IsBoundedNearZero E) :
    m.IsZeroStable := by
  obtain ⟨δ, hδ, R, h⟩ := hc
  obtain ⟨v, hv⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hR : 0 ≤ R := by simpa using h 0 0 (by simp [hδ.le]) (by simp)
  refine m.isZeroStable_iff.2 ⟨(R + 1) / δ, m.isZeroStableWith_iff.2 fun y hy n ↦ ?_⟩
  by_contra! hbad
  have hS : 0 ≤ ∑ s ∈ range k, |y s| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn : 0 < |y n| := lt_of_le_of_lt (by positivity) hbad
  rw [div_mul_eq_mul_div, div_lt_iff₀ hδ] at hbad
  -- scale the solution so that its value at `n` has norm `R + 1`
  let Y := fun i ↦ ((R + 1) * y i / y n) • v
  have hnorm (i : ℕ) : ‖Y i‖ = (R + 1) * |y i| / |y n| := by
    simp [Y, norm_smul, hv, abs_of_pos (show 0 < R + 1 by linarith)]
  have hinit (s : ℕ) (hs : s < k) : ‖Y s‖ ≤ δ := by
    rw [hnorm, div_le_iff₀ hn, mul_comm δ]
    refine le_trans ?_ hbad.le
    gcongr
    exact single_le_sum (f := fun i ↦ |y i|) (fun _ _ ↦ abs_nonneg _) (mem_range.2 hs)
  have hrec (i : ℕ) : ∑ j : Fin (k + 1), m.α j • Y (i + j) = 0 := by
    simp only [Y, smul_smul, ← sum_smul, ← mul_div_assoc, ← Finset.sum_div, mul_left_comm _ (R + 1),
      ← mul_sum, hy, mul_zero, zero_div, zero_smul]
  have hle := h n Y hinit fun i _ ↦ hrec i
  rw [hnorm, mul_div_cancel_right₀ _ hn.ne'] at hle
  linarith

/-- A method that is stable at constants reproduces them, so its first characteristic polynomial
vanishes at one. -/
private theorem IsStableAtConstants.rho_eval_one (hc : m.IsStableAtConstants E) :
    m.rho.eval 1 = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨Y, hY, hinit⟩ := exists_sum_smul_eq_zero hc.isBoundedNearZero.α_last_ne_zero (fun _ ↦ v)
  have hsum := hY 0
  simp only [zero_add] at hsum
  have heq := hc.eq_of_sum_smul_eq_zero hinit hsum
  have hconst (j : Fin (k + 1)) : Y j = v := by
    rcases (Nat.le_of_lt_succ j.isLt).eq_or_lt with hj | hj
    · rw [hj, heq]
    · exact hinit j hj
  simp only [hconst, ← sum_smul, ← LinearMultistepMethod.rho_eval_one] at hsum
  exact (smul_eq_zero.mp hsum).resolve_right hv

/-- A method that converges on a nontrivial real normed space has a nonzero last state
coefficient. -/
theorem IsConvergent.α_last_ne_zero (hc : m.IsConvergent E) : m.α (Fin.last k) ≠ 0 :=
  hc.isStableAtConstants.isBoundedNearZero.α_last_ne_zero

/-- A method that converges on a nontrivial real normed space is zero-stable. -/
theorem IsConvergent.isZeroStable (hc : m.IsConvergent E) : m.IsZeroStable :=
  hc.isStableAtConstants.isBoundedNearZero.isZeroStable

/-- A method that converges on a nontrivial real normed space is consistent. -/
theorem IsConvergent.isConsistent (hc : m.IsConvergent E) : m.IsConsistent := by
  refine m.isConsistent_iff.2 ⟨hc.isStableAtConstants.rho_eval_one, ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u := (derivative m.rho).eval 1 • v
  let w := m.sigma.eval 1 • v
  suffices w = u from smul_left_injective ℝ hv this.symm
  apply eq_of_forall_dist_le
  intro ε hε
  have hy : IsIntegralCurveOn (fun t : ℝ ↦ t • u) (fun _ _ ↦ u) (Icc 0 1) := by
    intro t _
    simpa using ((hasDerivAt_id' t).smul_const u).hasDerivWithinAt (s := Icc 0 1)
  obtain ⟨δ, hδ, hbound⟩ := hc _ 0 continuous_const (fun _ ↦ LipschitzWith.const u)
    _ _ _ hy ε hε
  obtain ⟨r, hr, hrδ⟩ := exists_pos_mul_lt hδ ((k : ℝ) * ‖w‖)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ hr)
  set h := 1 / ((N : ℝ) + 1)
  have hh : 0 < h := by positivity
  have hend : (↑(N + 1 : ℕ) : ℝ) * h = 1 := by
    push_cast
    exact mul_one_div_cancel (by positivity)
  let Y := fun n : ℕ ↦ ((n : ℝ) * h) • w
  have hinit (s : ℕ) (hs : s < k) : ‖Y s - (0 : ℝ) • u‖ ≤ δ := by
    simp only [Y, zero_smul, sub_zero, norm_smul_of_nonneg (by positivity : 0 ≤ (s : ℝ) * h)]
    rw [mul_right_comm]
    exact le_trans (by gcongr; exact hN.le.trans (min_le_right _ _)) hrδ.le
  have hrec (i : ℕ) : m.residual (fun _ _ ↦ u) 0 h Y i = 0 := by
    simp only [residual_apply, Y, Nat.cast_add, add_mul, add_smul, m.sum_smul_affine,
      hc.isStableAtConstants.rho_eval_one, zero_smul, zero_add, ← sum_smul, ← sigma_eval_one]
    simp only [u, w, smul_smul, sub_eq_zero]
    congr 1
    ring
  have hle := hbound h hh (hN.le.trans (min_le_left _ _)) (N + 1) (by rw [zero_add, hend])
    Y hinit (fun i _ ↦ hrec i) (N + 1) le_rfl
  simpa only [Y, hend, zero_add, one_smul, dist_eq_norm] using hle

end Necessity

/-! ### Sufficiency -/

/-- A consistent method satisfying the root condition converges whenever its last state
coefficient is nonzero. This direction holds even on the zero space. -/
theorem IsConsistent.isConvergent (hc : m.IsConsistent) (hroot : m.RootCondition)
    (hα : m.α (Fin.last k) ≠ 0) : m.IsConvergent E := by
  have hk := (m.isConsistent_iff_orderConditions_one.1 hc).pos_of_ne_zero hα
  obtain ⟨K, hK⟩ := m.isZeroStable_iff.1 hroot.isZeroStable
  have hK0 := zero_le_one.trans (hK.one_le hk hα)
  intro f L hf hlip y a b hy ε hε
  -- Choose a common tolerance for starting errors and defects per unit step.
  let C := (2 * K * k + 2 * K * (b - a) / |m.α (Fin.last k)|) *
    Real.exp (2 * K * L * (∑ j, |m.β j|) * (b - a) / |m.α (Fin.last k)|)
  obtain ⟨τ, hτ, hτε⟩ := exists_pos_mul_lt hε C
  have hcont : ContinuousOn (fun t ↦ f t (y t)) (Icc a b) :=
    hf.comp_continuousOn' (continuousOn_id.prodMk hy.continuousOn)
  obtain ⟨d, hd, hdef⟩ := hc.exists_forall_norm_defect_le hy hcont hτ
  obtain ⟨r, hr, hvar⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hy.continuousOn)
    _ (half_pos (lt_min hτ hε))
  obtain ⟨s, hs, hsr⟩ := exists_pos_mul_lt hr (k : ℝ)
  obtain ⟨u, hu, huα⟩ := exists_pos_mul_lt (abs_pos.2 hα) (2 * L * |m.β (Fin.last k)| * K)
  refine ⟨min (min τ ε / 2) (min s (min u d)), by positivity, fun h hh hδ N hN Y hinit hY n hn ↦ ?_⟩
  simp only [le_min_iff] at hδ
  obtain ⟨_, hhs, hhu, hhd⟩ := hδ
  have hT : (N : ℝ) * h ≤ b - a := by linarith
  have hab : a ≤ b := le_trans (le_add_of_nonneg_right (by positivity)) hN
  have hstart (i : ℕ) (hi : i < k) (hiN : i ≤ N) : ‖Y i - y (a + i * h)‖ ≤ min τ ε := by
    have hmem : a + i * h ∈ Icc a b :=
      ⟨le_add_of_nonneg_right (by positivity), le_trans (by gcongr) hN⟩
    have hdist : dist a (a + i * h) ≤ r := by
      rw [dist_comm, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      exact le_trans (by gcongr) hsr.le
    rw [← dist_eq_norm]
    refine (dist_triangle _ (y a) _).trans ?_
    rw [dist_eq_norm (Y i)]
    exact add_halves (min τ ε) ▸ add_le_add ((hinit i hi).trans (min_le_left _ _))
      (hvar a (left_mem_Icc.2 hab) _ hmem hdist)
  -- Before the first full step, the mesh need not even contain all k starting nodes.
  rcases lt_or_ge n k with hnk | hkn
  · exact (hstart n hnk hn).trans (min_le_right _ _)
  have hsmall : 2 * h * L * |m.β (Fin.last k)| * K ≤ |m.α (Fin.last k)| := by
    rw [show 2 * h * L * |m.β (Fin.last k)| * K = 2 * L * |m.β (Fin.last k)| * K * h by ring]
    exact le_trans (by gcongr) huα.le
  have hsum : ∑ i ∈ range k, ‖Y i - y (a + i * h)‖ ≤ (k : ℝ) * τ := by
    simpa using sum_le_card_nsmul (range k) (fun i ↦ ‖Y i - y (a + i * h)‖) τ
      (fun i hi ↦ (hstart i (mem_range.1 hi) (by grind)).trans (min_le_left _ _))
  refine (norm_sub_le_of_norm_defect_le hk hα hK hlip hh.le hsmall hT hτ.le hY ?_ hn).trans ?_
  · intro i hi
    apply hdef _ _ (le_add_of_nonneg_right (by positivity)) hh.le hhd
    have : ((i : ℝ) + k) * h ≤ N * h := by gcongr; exact_mod_cast hi
    linarith
  grw [hsum]
  exact le_trans (by unfold C; exact le_of_eq (by ring)) hτε.le

/-- **Dahlquist's equivalence theorem.** On a nontrivial real normed space, a method with
nonzero last state coefficient converges if and only if it is consistent and satisfies the
root condition. -/
theorem isConvergent_iff [Nontrivial E] (hα : m.α (Fin.last k) ≠ 0) :
    m.IsConvergent E ↔ m.IsConsistent ∧ m.RootCondition :=
  ⟨fun hc ↦ ⟨hc.isConsistent, hc.isZeroStable.rootCondition⟩,
    fun ⟨hc, hr⟩ ↦ hc.isConvergent hr hα⟩

/-! ### Convergence of a given order -/

/-- If a method converges with order `p`, its error for the zero field and a constant solution `v`
is at most `C (∑ s < k, ‖Y s - v‖ + 0 ^ p)` at every index. -/
private theorem IsConvergentOfOrder.exists_norm_sub_le {p : ℕ} (hc : m.IsConvergentOfOrder E p)
    (v : E) : ∃ C, 0 ≤ C ∧ ∀ (N : ℕ) (Y : ℕ → E),
      (∀ i, i + k ≤ N → ∑ j : Fin (k + 1), m.α j • Y (i + j) = 0) →
        ‖Y N - v‖ ≤ C * (∑ s ∈ range k, ‖Y s - v‖ + 0 ^ p) := by
  obtain ⟨h₀, hh₀, C, h⟩ := m.isConvergentOfOrder_def.1 hc (fun _ _ ↦ 0) 0
    (fun _ ↦ LipschitzWith.const 0) (fun _ ↦ v) 0 1
    (fun t _ ↦ (hasDerivAt_const t v).hasDerivWithinAt) contDiffOn_const
  refine ⟨|C|, abs_nonneg C, fun N Y hrec ↦ ?_⟩
  -- the sequence does not depend on the step size `r`, which can tend to `0`
  have hlim : Filter.Tendsto (fun r : ℝ ↦ |C| * (∑ s ∈ range k, ‖Y s - v‖ + r ^ p)) (𝓝[>] 0)
      (𝓝 (|C| * (∑ s ∈ range k, ‖Y s - v‖ + 0 ^ p))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hsN⟩ := exists_pos_mul_lt (one_pos : (0 : ℝ) < 1) (N : ℝ)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (lt_min hh₀ hs)] with r ⟨hr, hrs⟩
  have hN : (N : ℝ) * r ≤ 1 := le_trans (by gcongr; exact hrs.trans (min_le_right _ _)) hsN.le
  refine (h r hr (hrs.trans (min_le_left _ _)) N (by rwa [zero_add]) Y
    (fun i hi ↦ by simp [hrec i hi]) N le_rfl).trans ?_
  gcongr
  exact le_abs_self C

/-- A method that converges with a positive order is stable at constants. -/
private theorem IsConvergentOfOrder.isStableAtConstants {p : ℕ} (hp : 0 < p)
    (hc : m.IsConvergentOfOrder E p) : m.IsStableAtConstants E := by
  intro v ε hε
  obtain ⟨C, hC, h⟩ := hc.exists_norm_sub_le v
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (C * k)
  refine ⟨δ, hδ, fun N Y hY hrec ↦ (h N Y hrec).trans ?_⟩
  have hsum : ∑ i ∈ range k, ‖Y i - v‖ ≤ k * δ := by
    simpa using sum_le_card_nsmul (range k) _ δ fun i hi ↦ hY i (mem_range.1 hi)
  rw [zero_pow hp.ne', add_zero]
  exact (mul_le_mul_of_nonneg_left hsum hC).trans (by linarith)

/-- A method that converges with some order, possibly `0`, is bounded near zero. -/
private theorem IsConvergentOfOrder.isBoundedNearZero {p : ℕ} (hc : m.IsConvergentOfOrder E p) :
    m.IsBoundedNearZero E := by
  obtain ⟨C, hC, h⟩ := (hc.mono p.zero_le).exists_norm_sub_le 0
  refine ⟨1, one_pos, C * (k + 1), fun N Y hY hrec ↦ ?_⟩
  have hsum : ∑ i ∈ range k, ‖Y i‖ ≤ k := by
    simpa using sum_le_card_nsmul (range k) _ 1 fun i hi ↦ hY i (mem_range.1 hi)
  calc ‖Y N‖ ≤ C * (∑ i ∈ range k, ‖Y i‖ + 1) := by simpa using h N Y hrec
    _ ≤ C * (k + 1) := by gcongr

/-- If the order conditions hold up to `q` and `c` is the difference of the two sides of the next
one, a method with `d ρ'(1) = c` generates the values of `t ^ (q + 1) • v` minus
`n d h ^ (q + 1) • v` for the field `(q + 1) t ^ q • v`. -/
private theorem OrderConditions.residual_pow_sub_eq_zero {E : Type*} [AddCommGroup E]
    [Module ℝ E] {q : ℕ} (hord : m.OrderConditions q)
    {d : ℝ} (hd : d * (derivative m.rho).eval 1 =
      ∑ j : Fin (k + 1), m.α j * ((j : ℕ) : ℝ) ^ (q + 1) -
        ((q + 1 : ℕ) : ℝ) * ∑ j : Fin (k + 1), m.β j * ((j : ℕ) : ℝ) ^ q)
    (v : E) (h : ℝ) (n : ℕ) :
    m.residual (fun t _ ↦ (((q + 1 : ℕ) : ℝ) * t ^ q) • v) 0 h
      (fun i ↦ ((i * h) ^ (q + 1) - i * (d * h ^ (q + 1))) • v) n = 0 := by
  have hdef := hord.defect_pow_succ (n * h) h
  have hlin : ∑ j : Fin (k + 1), m.α j * (((n + j : ℕ) : ℝ) * (d * h ^ (q + 1))) =
      (derivative m.rho).eval 1 * (d * h ^ (q + 1)) := by
    simpa only [hord.rho_eval_one, smul_eq_mul, mul_one, one_mul, zero_mul, zero_add, Nat.cast_add,
      add_mul] using m.sum_smul_affine ((n : ℝ) * (d * h ^ (q + 1))) (d * h ^ (q + 1)) 1
  simp only [defect_def, smul_eq_mul, ← add_mul, ← Nat.cast_add] at hdef
  simp only [residual_apply, zero_add, smul_smul, ← sum_smul, ← sub_smul, mul_sub,
    sum_sub_distrib, hlin]
  convert zero_smul ℝ v using 2
  simp only [mul_sub] at hdef
  linear_combination hdef - h ^ (q + 1) * hd

section Necessity

variable [Nontrivial E]

/-- A method that converges with some order, possibly `0`, on a nontrivial real normed space has a
nonzero last state coefficient. -/
theorem IsConvergentOfOrder.α_last_ne_zero {p : ℕ} (hc : m.IsConvergentOfOrder E p) :
    m.α (Fin.last k) ≠ 0 :=
  hc.isBoundedNearZero.α_last_ne_zero

/-- A method that converges with some order, possibly `0`, on a nontrivial real normed space is
zero-stable. -/
theorem IsConvergentOfOrder.isZeroStable {p : ℕ} (hc : m.IsConvergentOfOrder E p) :
    m.IsZeroStable :=
  hc.isBoundedNearZero.isZeroStable

/-- On a nontrivial real normed space, a method converges with order `0` if and only if its last
state coefficient is nonzero and it satisfies the root condition. For a positive order the order
conditions are needed as well, see `LinearMultistepMethod.isConvergentOfOrder_iff`. -/
theorem isConvergentOfOrder_zero_iff :
    m.IsConvergentOfOrder E 0 ↔ m.α (Fin.last k) ≠ 0 ∧ m.RootCondition :=
  ⟨fun hc ↦ ⟨hc.α_last_ne_zero, hc.isZeroStable.rootCondition⟩,
    fun ⟨hα, hroot⟩ ↦ hroot.isConvergentOfOrder_zero hα⟩

/-- If a method converges with an order greater than `q`, and for the field `(q + 1) t ^ q • v` it
generates the values of the solution `t ^ (q + 1) • v` minus `n d h ^ (q + 1) • v`, then `d = 0`.
The errors of the starting values are `O(h ^ (q + 1))`, and the error at `t = 1` has norm
`|d| h ^ q ‖v‖`. -/
private theorem IsConvergentOfOrder.eq_zero_of_residual_pow_sub_eq_zero {p q : ℕ} {d : ℝ}
    (hc : m.IsConvergentOfOrder E p) (hqp : q < p)
    (hgen : ∀ (v : E) (h : ℝ) (n : ℕ), m.residual (fun t _ ↦ (((q + 1 : ℕ) : ℝ) * t ^ q) • v) 0 h
      (fun i ↦ ((i * h) ^ (q + 1) - i * (d * h ^ (q + 1))) • v) n = 0) : d = 0 := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨h₀, hh₀, C, h⟩ := m.isConvergentOfOrder_def.1 hc
    (fun t _ ↦ (((q + 1 : ℕ) : ℝ) * t ^ q) • v) 0 (fun _ ↦ LipschitzWith.const _)
    (fun t ↦ t ^ (q + 1) • v) 0 1
    (fun t _ ↦ ((hasDerivAt_pow (q + 1) t).smul_const v).hasDerivWithinAt)
    ((contDiff_id.pow (q + 1)).smul contDiff_const).contDiffOn
  -- the error of the generated sequence at the node `i s`
  have herr (s : ℝ) (i : ℕ) :
      ‖((i * s) ^ (q + 1) - i * (d * s ^ (q + 1))) • v - (0 + i * s) ^ (q + 1) • v‖ =
        i * (|d| * |s| ^ (q + 1)) := by
    rw [zero_add, ← sub_smul, sub_sub_cancel_left]
    simp [norm_smul, hv]
  set S := ∑ i ∈ range k, (i : ℝ)
  -- with `N` steps of size `1 / N` the error at `t = 1` is `|d| / N ^ q`
  have hbound : ∀ᶠ N : ℕ in Filter.atTop, |d| ≤ |C| * (S * |d| + 1) / N := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hh₀] with N hN hNh
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    set s := 1 / (N : ℝ)
    have hs : 0 < s := by positivity
    have hNs : (N : ℝ) * s = 1 := mul_one_div_cancel hN0.ne'
    have hs1 : s ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hN0.le
    have hle := h s hs hNh N (by rw [zero_add, hNs]) _
      (fun n _ ↦ hgen v s n) N le_rfl
    simp only [herr, abs_of_pos hs, ← sum_mul] at hle
    refine le_of_mul_le_mul_right ?_ (pow_pos hs q)
    calc |d| * s ^ q = N * (|d| * s ^ (q + 1)) := by linear_combination -|d| * s ^ q * hNs
      _ ≤ C * (S * (|d| * s ^ (q + 1)) + s ^ p) := hle
      _ ≤ |C| * (S * (|d| * s ^ (q + 1)) + s ^ (q + 1)) := by
        gcongr ?_ * (_ + ?_)
        · exact le_abs_self C
        · exact pow_le_pow_of_le_one hs.le hs1 hqp
      _ = |C| * (S * |d| + 1) / N * s ^ q := by rw [div_eq_mul_one_div]; ring
  exact abs_nonpos_iff.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _) hbound)

/-- **Dahlquist's equivalence theorem with orders.** On a nontrivial real normed space, a method
converges with order `p`, where `0 < p`, if and only if its last state coefficient is nonzero, it
satisfies the root condition, and it satisfies the order conditions up to `p`. -/
theorem isConvergentOfOrder_iff {p : ℕ} (hp : 0 < p) :
    m.IsConvergentOfOrder E p ↔
      m.α (Fin.last k) ≠ 0 ∧ m.RootCondition ∧ m.OrderConditions p := by
  refine ⟨fun hc ↦ ?_, fun ⟨hα, hroot, hord⟩ ↦ hord.isConvergentOfOrder hroot hα⟩
  have hρ₁ := (hc.isStableAtConstants hp).rho_eval_one
  have hroot := hc.isZeroStable.rootCondition
  have hρ := hroot.derivative_rho_eval_one_ne_zero hρ₁
  refine ⟨hc.α_last_ne_zero, hroot, ?_⟩
  have hind (q : ℕ) (hq : q ≤ p) : m.OrderConditions q := by
    induction q with
    | zero => simpa [orderConditions_iff] using hρ₁
    | succ q ih =>
      have hord := ih (Nat.le_of_succ_le hq)
      -- the two sides of the next condition differ by `d ρ'(1)` with `d = 0`
      have hd := hc.eq_zero_of_residual_pow_sub_eq_zero hq
        (hord.residual_pow_sub_eq_zero (div_mul_cancel₀ _ hρ))
      refine m.orderConditions_iff.2 fun r hr ↦ ?_
      rcases hr.eq_or_lt with rfl | hr
      · exact sub_eq_zero.1 ((div_eq_zero_iff.1 hd).resolve_right hρ)
      · exact m.orderConditions_iff.1 hord r (Nat.le_of_lt_succ hr)
  exact hind p le_rfl

/-- On a nontrivial real normed space, a method with nonzero last state coefficient that satisfies
the root condition and the order conditions up to `p`, but not up to `p + 1`, converges with order
`q` if and only if `q ≤ p`. -/
theorem isConvergentOfOrder_iff_le {p q : ℕ} (hα : m.α (Fin.last k) ≠ 0)
    (hroot : m.RootCondition) (hord : m.OrderConditions p) (hord' : ¬ m.OrderConditions (p + 1)) :
    m.IsConvergentOfOrder E q ↔ q ≤ p := by
  refine ⟨fun hc ↦ ?_, (hord.isConvergentOfOrder hroot hα).mono⟩
  by_contra! hpq
  exact hord' (((isConvergentOfOrder_iff (Nat.zero_lt_of_lt hpq)).1 hc).2.2.mono hpq)

end Necessity

/-! ### Convergence and convergence of order one -/

/-- Every method converges on the zero space. -/
theorem isConvergent_of_subsingleton [Subsingleton E] : m.IsConvergent E :=
  fun _ _ _ _ _ _ _ _ _ hε ↦ ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ ↦ by
    simpa [Subsingleton.elim _ (0 : E)] using hε.le⟩

/-- **Convergence is convergence of order one.** A method is convergent if and only if it
converges with order `1`: for every field that is Lipschitz in the state and along every smooth
solution, its error is at most `C (∑ s < k, ‖Y s - y (a + s h)‖ + h)` for all small enough steps
`h`. -/
theorem isConvergent_iff_isConvergentOfOrder_one :
    m.IsConvergent E ↔ m.IsConvergentOfOrder E 1 := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact iff_of_true isConvergent_of_subsingleton (isConvergentOfOrder_of_subsingleton 1)
  rw [isConvergentOfOrder_iff one_pos, ← isConsistent_iff_orderConditions_one]
  exact ⟨fun hc ↦ ⟨hc.α_last_ne_zero, hc.isZeroStable.rootCondition, hc.isConsistent⟩,
    fun ⟨hα, hroot, hcons⟩ ↦ hcons.isConvergent hroot hα⟩

/-- A method that converges with a positive order converges. -/
theorem IsConvergentOfOrder.isConvergent {p : ℕ} (hc : m.IsConvergentOfOrder E p) (hp : 0 < p) :
    m.IsConvergent E :=
  isConvergent_iff_isConvergentOfOrder_one.2 (hc.mono hp)

end TauCeti.LinearMultistepMethod
