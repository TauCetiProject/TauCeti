/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Real.Sqrt
-- Private: the derivative of a function along a line is used only inside a proof.
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Wolfe conditions for line searches

`TauCeti.IsWolfeStep` and `TauCeti.IsStrongWolfeStep` use Mathlib’s `gradient` to
express sufficient decrease and curvature along a search direction.
`TauCeti.IsStrongWolfeStep.isWolfeStep` compares the two curvature conditions.

These conditions give global convergence of line searches whose directions stay bounded away
from orthogonality to the gradient:

* `TauCeti.exists_Ioo_isStrongWolfeStep`: along a descent direction on which a `C¹` function is
  bounded below, a whole open interval of steps satisfies the strong Wolfe conditions, so a line
  search can always find one.
* `TauCeti.IsWolfeStep.mul_neg_inner_le_inner_smul_sub`: a lower bound for the pairing of a Wolfe
  step with the change of the gradient along it.
* `TauCeti.antitone_apply_of_isWolfeStep`: the values of `f` do not increase along a run of Wolfe
  steps whose directions satisfy `⟪∇ f (x k), p k⟫ ≤ 0`.
* `TauCeti.IsWolfeStep.mul_sq_inner_div_sq_norm_le`: the decrease achieved by a single Wolfe step
  when the gradient is Lipschitz.
* `TauCeti.summable_zoutendijk`: Zoutendijk's theorem, the summability of
  `⟪∇ f (x k), p k⟫² / ‖p k‖²` along a run of Wolfe steps.
* `TauCeti.tendsto_gradient_of_angle`: if the directions stay bounded away from orthogonality
  to the gradient, the gradients tend to zero.
* `TauCeti.div_opNorm_mul_le_neg_inner`: the angle bound for quasi-Newton directions
  `p = -B⁻¹ g`, which feeds the previous result.

See Nocedal and Wright, *Numerical Optimization*, 2nd ed., §§3.1–3.2.
-/

public section

open Filter Topology
open scoped Gradient InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Wolfe conditions for the step `α` from `x` along `p`: positivity,
sufficient decrease with constant `c₁`, and the lower curvature bound with constant `c₂`
(Nocedal–Wright, (3.6)). -/
def IsWolfeStep (f : E → ℝ) (c₁ c₂ : ℝ) (x p : E) (α : ℝ) : Prop :=
  0 < α ∧ f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ ∧
    c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ

/-- The strong Wolfe conditions for the step `α` from `x` along `p`: positivity,
sufficient decrease with constant `c₁`, and the absolute curvature bound with constant `c₂`
(Nocedal–Wright, (3.7)). -/
def IsStrongWolfeStep (f : E → ℝ) (c₁ c₂ : ℝ) (x p : E) (α : ℝ) : Prop :=
  0 < α ∧ f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ ∧
    |⟪∇ f (x + α • p), p⟫_ℝ| ≤ c₂ * |⟪∇ f x, p⟫_ℝ|

/-- The Wolfe predicate is equivalent to step positivity, sufficient decrease and
the lower curvature bound. This characterization is not a simp lemma so that `simp`
keeps `IsWolfeStep` intact in downstream statements. -/
theorem isWolfeStep_iff {f : E → ℝ} {c₁ c₂ : ℝ} {x p : E} {α : ℝ} :
    IsWolfeStep f c₁ c₂ x p α ↔
      0 < α ∧ f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ ∧
        c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ := Iff.rfl

/-- The strong Wolfe predicate is equivalent to step positivity, sufficient decrease and
the absolute curvature bound. This characterization is not a simp lemma so that `simp`
keeps `IsStrongWolfeStep` intact in downstream statements. -/
theorem isStrongWolfeStep_iff {f : E → ℝ} {c₁ c₂ : ℝ} {x p : E} {α : ℝ} :
    IsStrongWolfeStep f c₁ c₂ x p α ↔
      0 < α ∧ f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ ∧
        |⟪∇ f (x + α • p), p⟫_ℝ| ≤ c₂ * |⟪∇ f x, p⟫_ℝ| := Iff.rfl

/-- A strong Wolfe step is a Wolfe step when the pairing of the gradient at `x` with `p`
is nonpositive. -/
theorem IsStrongWolfeStep.isWolfeStep {f : E → ℝ} {c₁ c₂ : ℝ} {x p : E} {α : ℝ}
    (h : IsStrongWolfeStep f c₁ c₂ x p α) (hp : ⟪∇ f x, p⟫_ℝ ≤ 0) :
    IsWolfeStep f c₁ c₂ x p α := by
  obtain ⟨hα, hDecrease, hCurvature⟩ := isStrongWolfeStep_iff.mp h
  have hLower : c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ := by
    simpa only [abs_of_nonpos hp, mul_neg, neg_neg] using (abs_le.mp hCurvature).1
  exact isWolfeStep_iff.mpr ⟨hα, hDecrease, hLower⟩

/-! ### Existence of strong Wolfe steps -/

/-- Along a descent direction `p` on which a differentiable `f` is bounded below, with
`0 < c₁ < 1`, some step `α > 0` satisfies sufficient decrease strictly and has
`⟪∇ f (x + α • p), p⟫ = c₁ ⟪∇ f x, p⟫`. -/
private theorem exists_lt_and_inner_gradient_eq {f : E → ℝ} {c₁ : ℝ} {x p : E}
    (hf : Differentiable ℝ f) (hp : ⟪∇ f x, p⟫_ℝ < 0)
    (hbdd : BddBelow ((fun α : ℝ ↦ f (x + α • p)) '' Set.Ioi 0)) (hc₁ : 0 < c₁)
    (hc₁1 : c₁ < 1) :
    ∃ α, 0 < α ∧ f (x + α • p) < f x + c₁ * α * ⟪∇ f x, p⟫_ℝ ∧
      ⟪∇ f (x + α • p), p⟫_ℝ = c₁ * ⟪∇ f x, p⟫_ℝ := by
  set d := ⟪∇ f x, p⟫_ℝ
  -- `g α` is the excess of `f` along the ray over the sufficient-decrease line. The step we
  -- want is a minimizer of `g` on an interval `[0, T]` at whose right end `g` is positive.
  set g : ℝ → ℝ := fun α ↦ f (x + α • p) - (f x + c₁ * α * d)
  have hg : ∀ α, HasDerivAt g (⟪∇ f (x + α • p), p⟫_ℝ - c₁ * d) α := fun α ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ f x + c₁ * t * d) (c₁ * d) α := by
      simpa using (((hasDerivAt_id α).const_mul c₁).mul_const d).const_add (f x)
    have hray : HasDerivAt (fun t : ℝ ↦ f (x + t • p)) ⟪∇ f (x + α • p), p⟫_ℝ α := by
      simpa only [inner_gradient_left] using
        ((hf _).hasFDerivAt.hasLineDerivAt p).hasDerivAt_add_smul
    exact hray.sub hlin
  have hg0 : g 0 = 0 := by simp [g]
  -- Since `g' 0 = (1 - c₁) d < 0`, `g` is negative just to the right of `0`.
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    have hg'0 : ⟪∇ f (x + (0 : ℝ) • p), p⟫_ℝ - c₁ * d < 0 := by
      simp only [zero_smul, add_zero]
      nlinarith
    filter_upwards [(hg 0).tendsto_slope_zero_right.eventually (eventually_lt_nhds hg'0),
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    by_contra h
    exact (mul_nonneg (inv_nonneg.mpr ht0.le) (not_lt.mp h)).not_gt ht
  -- Far along the ray the line drops below the lower bound of `f`, so `g` becomes positive.
  obtain ⟨m, hm⟩ := hbdd
  set T := max 1 ((f x - m + 1) / (c₁ * -d))
  have hT : 0 < T := lt_max_of_lt_left one_pos
  have hgT : 0 < g T := by
    have hfT : m ≤ f (x + T • p) := hm ⟨T, hT, rfl⟩
    have hTd : f x - m + 1 ≤ T * (c₁ * -d) :=
      (div_le_iff₀ (mul_pos hc₁ (neg_pos.mpr hp))).mp (le_max_right _ _)
    simp only [g]
    linarith
  -- A minimizer of `g` on `[0, T]` is negative, hence interior, hence a critical point.
  obtain ⟨α₀, hα₀, hα₀T⟩ := (hneg.and (Ioo_mem_nhdsGT hT)).exists
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun α ↦ (hg α).continuousAt
  obtain ⟨α, hαmem, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le) hcont.continuousOn
  have hgα : g α < 0 := (hmin (Set.Ioo_subset_Icc_self hα₀T)).trans_lt hα₀
  have hα0 : 0 < α := hαmem.1.lt_of_ne fun h ↦ by rw [← h, hg0] at hgα; exact hgα.false
  have hαT : α < T := hαmem.2.lt_of_ne fun h ↦ by rw [h] at hgα; exact (hgα.trans hgT).false
  refine ⟨α, hα0, sub_neg.mp hgα, sub_eq_zero.mp ?_⟩
  exact (hmin.isLocalMin (Icc_mem_nhds hα0 hαT)).hasDerivAt_eq_zero (hg α)

/-- **Existence of strong Wolfe steps.** For a `C¹` function `f`, a descent direction `p` at `x`
along which `f` is bounded below, and constants `0 < c₁ < c₂` with `c₁ < 1`, the strong Wolfe
conditions hold on a whole open interval of steps.
See Nocedal and Wright, *Numerical Optimization*, 2nd ed., Lemma 3.1; its hypothesis `c₂ < 1` is
used there only through `c₁ < 1`. -/
theorem exists_Ioo_isStrongWolfeStep {f : E → ℝ} {c₁ c₂ : ℝ} {x p : E}
    (hf : ContDiff ℝ 1 f) (hp : ⟪∇ f x, p⟫_ℝ < 0)
    (hbdd : BddBelow ((fun α : ℝ ↦ f (x + α • p)) '' Set.Ioi 0))
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₁1 : c₁ < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ α ∈ Set.Ioo a b, IsStrongWolfeStep f c₁ c₂ x p α := by
  obtain ⟨α, hα, hdec, hderiv⟩ :=
    exists_lt_and_inner_gradient_eq (hf.differentiable one_ne_zero) hp hbdd hc₁ hc₁1
  -- Both strict inequalities hold at `α` and are open conditions, since `f` is `C¹`.
  have hray : Continuous fun t : ℝ ↦ x + t • p :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : Continuous fun t : ℝ ↦ ⟪∇ f (x + t • p), p⟫_ℝ := by
    simp_rw [inner_gradient_left]
    exact ((hf.continuous_fderiv one_ne_zero).comp hray).clm_apply continuous_const
  set U := {t : ℝ | 0 < t ∧ f (x + t • p) < f x + c₁ * t * ⟪∇ f x, p⟫_ℝ ∧
    |⟪∇ f (x + t • p), p⟫_ℝ| < c₂ * |⟪∇ f x, p⟫_ℝ|}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt (hf.continuous.comp hray) (by fun_prop)).inter
        (isOpen_lt (continuous_abs.comp hcont) continuous_const))
  have hαU : α ∈ U := by
    refine ⟨hα, hdec, ?_⟩
    rw [hderiv, abs_mul, abs_of_pos hc₁]
    exact mul_lt_mul_of_pos_right hc₁₂ (abs_pos.mpr hp.ne)
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hαU)
  refine ⟨max l (α / 2), u, lt_max_of_lt_right (half_pos hα),
    (max_lt hl (half_lt_self hα)).trans hu, fun t ht ↦ ?_⟩
  obtain ⟨ht0, hdect, hcurv⟩ := hsub ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  exact ⟨ht0, hdect.le, hcurv.le⟩

/-! ### The curvature along a Wolfe step -/

/-- Along a Wolfe step from `x` to `x + α • p`, the pairing of the step with the change of the
gradient is at least `(1 - c₂) α (-⟪∇ f x, p⟫)`. In particular it is positive when `c₂ < 1` and `p`
is a descent direction. See Nocedal and Wright, *Numerical Optimization*, 2nd ed., (6.8). -/
theorem IsWolfeStep.mul_neg_inner_le_inner_smul_sub {f : E → ℝ} {c₁ c₂ : ℝ} {x p : E} {α : ℝ}
    (h : IsWolfeStep f c₁ c₂ x p α) :
    (1 - c₂) * α * -⟪∇ f x, p⟫_ℝ ≤ ⟪α • p, ∇ f (x + α • p) - ∇ f x⟫_ℝ := by
  obtain ⟨hα, -, hcurv⟩ := isWolfeStep_iff.mp h
  rw [real_inner_smul_left, inner_sub_right, real_inner_comm (∇ f (x + α • p)) p,
    real_inner_comm (∇ f x) p]
  linarith [mul_le_mul_of_nonneg_left hcurv hα.le]

/-! ### Zoutendijk's theorem -/

/-- **Monotone decrease along a run of Wolfe steps.** If `x (k + 1) = x k + α k • p k` is a run of
Wolfe steps with constant `0 ≤ c₁` along directions with `⟪∇ f (x k), p k⟫ ≤ 0`, then `f (x k)` is
nonincreasing in `k`. In particular the run stays in the initial sublevel set
`{y | f y ≤ f (x 0)}`. -/
theorem antitone_apply_of_isWolfeStep {f : E → ℝ} {c₁ c₂ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ}
    (hc₁ : 0 ≤ c₁) (hp : ∀ k, ⟪∇ f (x k), p k⟫_ℝ ≤ 0)
    (hα : ∀ k, IsWolfeStep f c₁ c₂ (x k) (p k) (α k)) (hx : ∀ k, x (k + 1) = x k + α k • p k) :
    Antitone fun k ↦ f (x k) := antitone_nat_of_succ_le fun k ↦ by
  obtain ⟨hαk, hdec, -⟩ := isWolfeStep_iff.mp (hα k)
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁ hαk.le) (hp k)
  rw [hx k]
  linarith

/-- **One-step decrease of a Wolfe step.** If `∇ f` is `L`-Lipschitz on a set containing `x`
and `x + α • p`, then along a Wolfe step with `0 ≤ c₁` and `⟪∇ f x, p⟫ ≤ 0` the quantity
`c₁ (1 - c₂) ⟪∇ f x, p⟫² / ‖p‖²` is at most `L` times the decrease `f x - f (x + α • p)`.
See the proof of Nocedal and Wright, *Numerical Optimization*, 2nd ed., Theorem 3.2. -/
theorem IsWolfeStep.mul_sq_inner_div_sq_norm_le {f : E → ℝ} {c₁ c₂ : ℝ} {x p : E} {α : ℝ}
    {s : Set E} {L : ℝ≥0} (h : IsWolfeStep f c₁ c₂ x p α) (hc₁ : 0 ≤ c₁)
    (hd : ⟪∇ f x, p⟫_ℝ ≤ 0) (hlip : LipschitzOnWith L (∇ f) s) (hx : x ∈ s)
    (hxα : x + α • p ∈ s) :
    c₁ * (1 - c₂) * (⟪∇ f x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2) ≤ L * (f x - f (x + α • p)) := by
  obtain ⟨hα, hdec, hcurv⟩ := isWolfeStep_iff.mp h
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  set d := ⟪∇ f x, p⟫_ℝ
  have hp2 : 0 < ‖p‖ ^ 2 := by positivity
  -- The curvature condition and the Lipschitz bound give `(1 - c₂) (-d) ≤ L α ‖p‖²`.
  have hgrad : ‖∇ f (x + α • p) - ∇ f x‖ ≤ L * (α * ‖p‖) := by
    simpa [norm_smul, abs_of_pos hα] using hlip.norm_sub_le hxα hx
  have hcs := real_inner_le_norm (∇ f (x + α • p) - ∇ f x) p
  rw [inner_sub_left] at hcs
  have hkey : (1 - c₂) * -d ≤ L * α * ‖p‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hgrad (norm_nonneg p)
    nlinarith
  -- Multiplying by `c₁ (-d) ≥ 0` and using sufficient decrease gives the claim.
  rw [mul_div_assoc', div_le_iff₀ hp2]
  have hneg : 0 ≤ c₁ * -d := mul_nonneg hc₁ (neg_nonneg.mpr hd)
  calc c₁ * (1 - c₂) * d ^ 2 = c₁ * -d * ((1 - c₂) * -d) := by ring
    _ ≤ c₁ * -d * (L * α * ‖p‖ ^ 2) := mul_le_mul_of_nonneg_left hkey hneg
    _ = L * ‖p‖ ^ 2 * (c₁ * α * -d) := by ring
    _ ≤ L * ‖p‖ ^ 2 * (f x - f (x + α • p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = L * (f x - f (x + α • p)) * ‖p‖ ^ 2 := by ring

/-- **Zoutendijk's theorem.** Let `x (k + 1) = x k + α k • p k` be a run of Wolfe steps with
constants `0 < c₁` and `c₂ < 1` along directions with `⟪∇ f (x k), p k⟫ ≤ 0`. If `f` is bounded
below on the initial sublevel set `{y | f y ≤ f (x 0)}` and `∇ f` is Lipschitz there, then
`∑ ⟪∇ f (x k), p k⟫² / ‖p k‖² < ∞`.

See Nocedal and Wright, *Numerical Optimization*, 2nd ed., Theorem 3.2. The source asks for `∇ f`
to be Lipschitz on an open neighbourhood of the sublevel set, for `f` to be differentiable there
and for `c₁ < c₂`; none of these is needed here. -/
theorem summable_zoutendijk {f : E → ℝ} {c₁ c₂ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ} {L : ℝ≥0}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)}))
    (hlip : LipschitzOnWith L (∇ f) {y | f y ≤ f (x 0)})
    (hp : ∀ k, ⟪∇ f (x k), p k⟫_ℝ ≤ 0) (hα : ∀ k, IsWolfeStep f c₁ c₂ (x k) (p k) (α k))
    (hx : ∀ k, x (k + 1) = x k + α k • p k) :
    Summable fun k ↦ ⟪∇ f (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 := by
  -- Sufficient decrease makes `f ∘ x` antitone, so the iterates stay in the sublevel set.
  have hmem : ∀ k, x k ∈ {y | f y ≤ f (x 0)} := fun k ↦
    antitone_apply_of_isWolfeStep hc₁.le hp hα hx (Nat.zero_le k)
  obtain ⟨m, hm⟩ := hbdd
  have hcc : 0 < c₁ * (1 - c₂) := mul_pos hc₁ (sub_pos.mpr hc₂)
  -- Each term is bounded by a multiple of the decrease of `f` at that step.
  have hstep : ∀ k, ⟪∇ f (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 ≤
      L / (c₁ * (1 - c₂)) * (f (x k) - f (x (k + 1))) := fun k ↦ by
    have := (hα k).mul_sq_inner_div_sq_norm_le hc₁.le (hp k) hlip (hmem k)
      (hx k ▸ hmem (k + 1))
    rw [← hx k] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hcc]
    linarith
  refine summable_of_sum_range_le (c := L / (c₁ * (1 - c₂)) * (f (x 0) - m))
    (fun k ↦ by positivity) fun n ↦ ?_
  calc ∑ k ∈ Finset.range n, ⟪∇ f (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2
      ≤ ∑ k ∈ Finset.range n, L / (c₁ * (1 - c₂)) * (f (x k) - f (x (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = L / (c₁ * (1 - c₂)) * (f (x 0) - f (x n)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ f (x k))]
    _ ≤ L / (c₁ * (1 - c₂)) * (f (x 0) - m) :=
        mul_le_mul_of_nonneg_left (by linarith [hm ⟨x n, hmem n, rfl⟩]) (by positivity)

/-- **Directions bounded away from orthogonality.** Under the hypotheses of Zoutendijk's theorem
`TauCeti.summable_zoutendijk`, if the nonzero directions satisfy the angle condition
`δ ‖∇ f (x k)‖ ‖p k‖ ≤ -⟪∇ f (x k), p k⟫` for some `δ > 0`, then `∇ f (x k) → 0`.
See Nocedal and Wright, *Numerical Optimization*, 2nd ed., (3.17)–(3.18). -/
theorem tendsto_gradient_of_angle {f : E → ℝ} {c₁ c₂ δ : ℝ} {x p : ℕ → E} {α : ℕ → ℝ}
    {L : ℝ≥0} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)}))
    (hlip : LipschitzOnWith L (∇ f) {y | f y ≤ f (x 0)}) (hp : ∀ k, p k ≠ 0)
    (hα : ∀ k, IsWolfeStep f c₁ c₂ (x k) (p k) (α k)) (hx : ∀ k, x (k + 1) = x k + α k • p k)
    (hδ : 0 < δ) (hangle : ∀ k, δ * ‖∇ f (x k)‖ * ‖p k‖ ≤ -⟪∇ f (x k), p k⟫_ℝ) :
    Tendsto (fun k ↦ ∇ f (x k)) atTop (𝓝 0) := by
  have hnonneg : ∀ k, 0 ≤ δ * ‖∇ f (x k)‖ * ‖p k‖ := fun k ↦ by positivity
  have hsum := summable_zoutendijk hc₁ hc₂ hbdd hlip
    (fun k ↦ neg_nonneg.mp ((hnonneg k).trans (hangle k))) hα hx
  -- Each term of the Zoutendijk series is at least `δ² ‖∇ f (x k)‖²`.
  have hle : ∀ k, ‖∇ f (x k)‖ ^ 2 ≤ ⟪∇ f (x k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2 / δ ^ 2 := fun k ↦ by
    have hp2 : 0 < ‖p k‖ ^ 2 := by have := norm_pos_iff.mpr (hp k); positivity
    rw [le_div_iff₀ (by positivity), le_div_iff₀ hp2, ← neg_sq ⟪∇ f (x k), p k⟫_ℝ]
    calc ‖∇ f (x k)‖ ^ 2 * δ ^ 2 * ‖p k‖ ^ 2 = (δ * ‖∇ f (x k)‖ * ‖p k‖) ^ 2 := by ring
      _ ≤ (-⟪∇ f (x k), p k⟫_ℝ) ^ 2 := pow_le_pow_left₀ (hnonneg k) (hangle k) 2
  have hsq : Tendsto (fun k ↦ ‖∇ f (x k)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ by positivity) hle (by simpa using hsum.tendsto_atTop_zero.div_const _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

section QuasiNewton

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The angle of a quasi-Newton direction.** If `B p = -g` and `m ‖p‖² ≤ ⟪B p, p⟫` with
`m ≥ 0`, then `(m / ‖B‖) ‖g‖ ‖p‖ ≤ -⟪g, p⟫`. For `B` symmetric positive definite with a
bounded inverse, `m = ‖B⁻¹‖⁻¹` is admissible, and for `p ≠ 0` this bounds the cosine of the
angle between `p` and `-g` below by `1 / (‖B‖ ‖B⁻¹‖)`.
See Nocedal and Wright, *Numerical Optimization*, 2nd ed., (3.19). -/
theorem div_opNorm_mul_le_neg_inner {B : F →L[ℝ] F} {g p : F} {m : ℝ} (hm : 0 ≤ m)
    (hBm : m * ‖p‖ ^ 2 ≤ ⟪B p, p⟫_ℝ) (hBp : B p = -g) :
    m / ‖B‖ * ‖g‖ * ‖p‖ ≤ -⟪g, p⟫_ℝ := by
  have hg : -⟪g, p⟫_ℝ = ⟪B p, p⟫_ℝ := by rw [hBp, inner_neg_left]
  rw [hg]
  refine le_trans ?_ hBm
  rcases eq_or_ne ‖B‖ 0 with hB | hB
  · simp only [hB, div_zero, zero_mul]
    positivity
  have hgB : ‖g‖ ≤ ‖B‖ * ‖p‖ := by simpa [hBp] using B.le_opNorm p
  calc m / ‖B‖ * ‖g‖ * ‖p‖ ≤ m / ‖B‖ * (‖B‖ * ‖p‖) * ‖p‖ := by gcongr
    _ = m * ‖p‖ ^ 2 := by field_simp

end QuasiNewton

end TauCeti
