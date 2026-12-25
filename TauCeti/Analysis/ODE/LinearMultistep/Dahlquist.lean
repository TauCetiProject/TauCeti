/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.Stability
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.LinearMultistep.Generated
import TauCeti.Analysis.ODE.LinearMultistep.RootCondition

/-!
# Dahlquist's equivalence theorem for linear multistep methods

A method with nonzero last state coefficient converges on a nontrivial real normed space
exactly when it is consistent and satisfies the root condition
(`LinearMultistepMethod.isConvergent_iff`). Convergence here is uniform over all mesh points
in a fixed interval and allows perturbations of all the starting values about the initial value.

For necessity, the zero field tests stability directly. Any finite stretch of a homogeneous
solution fits into the unit time interval by shrinking the step, and scaling that solution
turns an absolute tolerance into a zero-stability constant. Constant fields test consistency.
For sufficiency, uniform continuity of the derivative along the solution makes the defect
uniformly `o(h)`. Discrete stability then controls the accumulated error without requiring a
second derivative of the solution or completeness of the space.

## References

* G. Dahlquist, *Convergence and stability in the numerical integration of ordinary
  differential equations*, Math. Scand. 4 (1956), 33–53.
* E. Süli, *Numerical Solution of Ordinary Differential Equations*, University of Oxford,
  2022, Definition 7 and Theorems 7–10, for the scalar problem.
-/

public section

open Finset Set NNReal Polynomial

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

/-- For the zero field the recurrence is independent of the step size, so the convergence
tolerance applies at any index, with no restriction on the number of steps. -/
private theorem IsConvergent.zero_field (hc : m.IsConvergent E) (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (N : ℕ) (Y : ℕ → E), (∀ s < k, ‖Y s - v‖ ≤ δ) →
      (∀ i, i + k ≤ N → ∑ j : Fin (k + 1), m.α j • Y (i + j) = 0) → ‖Y N - v‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := hc (fun _ _ ↦ 0) 0 continuous_const (fun _ ↦ LipschitzWith.const 0)
    (fun _ ↦ v) 0 1 (fun t _ ↦ (hasDerivAt_const t v).hasDerivWithinAt) ε hε
  refine ⟨δ, hδ, fun N Y hY hrec ↦ ?_⟩
  obtain ⟨s, hs, hsN⟩ := exists_pos_mul_lt (one_pos : (0 : ℝ) < 1) (N : ℝ)
  have hN : (N : ℝ) * min δ s ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans hsN.le
  exact h _ (lt_min hδ hs) (min_le_left _ _) N (by rwa [zero_add]) Y hY
    (fun i hi ↦ by simp [hrec i hi]) N le_rfl

/-- On the zero field a convergent method reproduces constant starting data exactly at
the first new node, even if the step relation is not assumed to be uniquely solvable. -/
private theorem IsConvergent.eq_of_sum_smul_eq_zero (hc : m.IsConvergent E) {v : E}
    {Y : ℕ → E} (hinit : ∀ s < k, Y s = v)
    (hrec : ∑ j : Fin (k + 1), m.α j • Y j = 0) : Y k = v := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hc.zero_field v hε
  rw [dist_eq_norm]
  refine h k Y (fun s hs ↦ by simpa [hinit s hs] using hδ.le) fun i hi ↦ ?_
  have : i = 0 := by omega
  simpa only [this, zero_add] using hrec

section Necessity

variable [Nontrivial E]

/-- Convergence forces the last state coefficient to be nonzero. Otherwise the zero field
would leave the final value completely free. -/
theorem IsConvergent.α_last_ne_zero (hc : m.IsConvergent E) : m.α (Fin.last k) ≠ 0 := by
  intro hα
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let Y := fun n : ℕ ↦ if n = k then v else 0
  have heq : Y k = 0 := by
    apply hc.eq_of_sum_smul_eq_zero (fun s hs ↦ ite_eq_right hs.ne)
    rw [Fin.sum_univ_castSucc]
    simp [hα, fun i : Fin k ↦ i.isLt.ne]
  exact hv (by simpa [Y] using heq)

/-- A convergent method is zero-stable. Scaling a scalar solution of the homogeneous
recurrence to have unit norm at node `n` forces a lower bound on its starting size. -/
theorem IsConvergent.isZeroStable (hc : m.IsConvergent E) : m.IsZeroStable := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 from zero_le_one)
  obtain ⟨δ, hδ, h⟩ := hc.zero_field 0 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine m.isZeroStable_iff.2 ⟨δ⁻¹, m.isZeroStableWith_iff.2 fun y hy n ↦ ?_⟩
  rw [le_inv_mul_iff₀ hδ]
  by_contra! hbad
  have hS : 0 ≤ ∑ s ∈ range k, |y s| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hn := pos_of_mul_pos_right (hS.trans_lt hbad) hδ.le
  let Y := fun i ↦ (y i / y n) • v
  have hinit (s : ℕ) (hs : s < k) : ‖Y s - 0‖ ≤ δ := by
    simp only [Y, sub_zero, norm_smul, Real.norm_eq_abs, hv, mul_one, abs_div]
    exact (div_le_iff₀ hn).2 ((single_le_sum (f := fun i ↦ |y i|)
      (fun _ _ ↦ abs_nonneg _) (mem_range.2 hs)).trans hbad.le)
  have hrec (i : ℕ) : ∑ j : Fin (k + 1), m.α j • Y (i + j) = 0 := by
    simp only [Y, smul_smul, ← sum_smul, ← mul_div_assoc, ← Finset.sum_div, hy, zero_div, zero_smul]
  have hle := h n Y hinit (fun i _ ↦ hrec i)
  norm_num [Y, div_self (abs_pos.1 hn), hv] at hle

/-- A convergent method reproduces constants, so its first characteristic polynomial
vanishes at one. -/
private theorem IsConvergent.rho_eval_one (hc : m.IsConvergent E) : m.rho.eval 1 = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨Y, hY, hinit⟩ := exists_sum_smul_eq_zero hc.α_last_ne_zero (fun _ ↦ v)
  have hsum := hY 0
  simp only [zero_add] at hsum
  have heq := hc.eq_of_sum_smul_eq_zero hinit hsum
  have hconst (j : Fin (k + 1)) : Y j = v := by
    rcases (Nat.le_of_lt_succ j.isLt).eq_or_lt with hj | hj
    · rw [hj, heq]
    · exact hinit j hj
  simp only [hconst, ← sum_smul, ← LinearMultistepMethod.rho_eval_one] at hsum
  exact (smul_eq_zero.mp hsum).resolve_right hv

/-- Convergence implies consistency. For a constant field `ρ'(1) • v`, the sequence of
slope `σ(1) • v` solves the recurrence. At time one the two slopes must agree. -/
theorem IsConvergent.isConsistent (hc : m.IsConvergent E) : m.IsConsistent := by
  refine m.isConsistent_iff.2 ⟨hc.rho_eval_one, ?_⟩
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
    simp only [residual_apply, Y, Nat.cast_add, add_mul, add_smul,
      m.sum_smul_affine_of_rho_eval_one_eq_zero hc.rho_eval_one, ← sum_smul, ← sigma_eval_one]
    simp only [u, w, smul_smul, sub_eq_zero]
    congr 1
    ring
  have hle := hbound h hh (hN.le.trans (min_le_left _ _)) (N + 1) (by rw [zero_add, hend])
    Y hinit (fun i _ ↦ hrec i) (N + 1) le_rfl
  simpa only [Y, hend, zero_add, one_smul, dist_eq_norm] using hle

end Necessity

/-! ### The defect of a consistent method -/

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
    simp only [defect_def, R, S, smul_sub, sum_sub_distrib,
      m.sum_smul_affine_of_rho_eval_one_eq_zero hρ, hd, ← sum_smul, ← sigma_eval_one, smul_smul]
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

/-! ### Sufficiency -/

/-- On a mesh of duration at most `T`, starting errors at most `τ` and defects at most
`τ h` give an error bounded by a fixed multiple of `τ`, independently of the node count. -/
theorem norm_sub_le_of_norm_defect_le {f : ℝ → E → E} {y : ℝ → E} {L : ℝ≥0}
    {K a h T τ : ℝ} {N : ℕ} {Y : ℕ → E}
    (hk : 0 < k) (hα : m.α (Fin.last k) ≠ 0) (hK : m.IsZeroStableWith K)
    (hf : ∀ t, LipschitzWith L (f t)) (hh : 0 ≤ h)
    (hsmall : 2 * h * L * |m.β (Fin.last k)| * K ≤ |m.α (Fin.last k)|)
    (hT : N * h ≤ T) (hinit : ∀ s < k, ‖Y s - y (a + s * h)‖ ≤ τ)
    (hY : ∀ i, i + k ≤ N → m.residual f a h Y i = 0)
    (hdef : ∀ i, i + k ≤ N → ‖m.defect f y (a + i * h) h‖ ≤ τ * h)
    {n : ℕ} (hn : n ≤ N) :
    ‖Y n - y (a + n * h)‖ ≤
      ((2 * K * k + 2 * K * T / |m.α (Fin.last k)|) *
        Real.exp (2 * K * L * (∑ j, |m.β j|) * T / |m.α (Fin.last k)|)) * τ := by
  have hK0 := zero_le_one.trans (hK.one_le hk hα)
  have hτ := (norm_nonneg _).trans (hinit 0 hk)
  have hT0 := (by positivity : 0 ≤ (N : ℝ) * h).trans hT
  have hnh : (n : ℝ) * h ≤ T := le_trans (by gcongr) hT
  have hsum : ∑ s ∈ range k, ‖Y s - y (a + s * h)‖ ≤ (k : ℝ) * τ := by
    simpa using sum_le_card_nsmul (range k) (fun s ↦ ‖Y s - y (a + s * h)‖) τ
      (fun s hs ↦ hinit s (mem_range.1 hs))
  have hres (i : ℕ) (hi : i + k ≤ N) :
      ‖m.residual f a h Y i - m.residual f a h (fun s ↦ y (a + s * h)) i‖ ≤ τ * h := by
    rw [hY i hi, zero_sub, norm_neg, residual_eq_defect]
    exact hdef i hi
  refine (norm_sub_le_of_isZeroStable hk hα hK hf hh hsmall (mul_nonneg hτ hh) hres hn).trans ?_
  rw [mul_assoc _ (n : ℝ) h,
    show 2 * K * n * (τ * h) = 2 * K * (n * h) * τ by ring]
  calc
    _ ≤ (2 * K * (k * τ) + 2 * K * T * τ / |m.α (Fin.last k)|) *
        Real.exp (2 * K * L * (∑ j, |m.β j|) * T / |m.α (Fin.last k)|) := by
      gcongr
    _ = _ := by ring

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
  refine le_trans (norm_sub_le_of_norm_defect_le hk hα hK hlip hh.le hsmall hT
    (fun i hi ↦ (hstart i hi (by omega)).trans (min_le_left _ _)) hY ?_ hn) hτε.le
  intro i hi
  apply hdef _ _ (le_add_of_nonneg_right (by positivity)) hh.le hhd
  have : ((i : ℝ) + k) * h ≤ N * h := by gcongr; exact_mod_cast hi
  linarith

/-- **Dahlquist's equivalence theorem.** On a nontrivial real normed space, a method with
nonzero last state coefficient converges if and only if it is consistent and satisfies the
root condition. -/
theorem isConvergent_iff [Nontrivial E] (hα : m.α (Fin.last k) ≠ 0) :
    m.IsConvergent E ↔ m.IsConsistent ∧ m.RootCondition :=
  ⟨fun hc ↦ ⟨hc.isConsistent, hc.isZeroStable.rootCondition⟩,
    fun ⟨hc, hr⟩ ↦ hc.isConvergent hr hα⟩

end TauCeti.LinearMultistepMethod
