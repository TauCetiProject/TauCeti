/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Group.UniformContinuity

/-!
# Trapezoidal residuals with a small-oscillation second derivative

For a real function `f`, the trapezoidal value of its derivative on a step from `x` to `y` is
`(f' x + f' y) / 2 * (y - x)`, and its trapezoidal residual is the difference with the
increment `f y - f x`. If `f''` stays within `ε` of `f'' x` between `x` and `y`, the residual
is at most `ε / 2 * (y - x) ^ 2`. No continuity of `f''` is needed for this bound. Hence, for
`f` of class C² near a compact set, the residual is `o((y - x) ^ 2)` uniformly over steps
starting in the set.

Summed along finite grids, the residuals have a vanishing total whenever the largest increment
tends to zero and the quadratic sums stay bounded, with no bound on the number of grid points.
Along a continuous path sampled at grids of vanishing mesh, this says that the symmetric-endpoint
sums `Σ (f' x_i + f' x_{i+1}) / 2 * (x_{i+1} - x_i)` converge to `f x_n - f x_0` whenever the
quadratic sums stay bounded. These are the deterministic estimates behind the convergence of
Stratonovich symmetric sums along Brownian partitions to the ordinary chain rule.

The accumulated estimates parallel the second-order Taylor sums
`TauCeti.tendsto_sub_sum_taylor_two` and `TauCeti.tendsto_sub_sum_taylor_two_of_continuousOn`.
The trapezoidal-rule bound under a bounded second derivative of the integrand is Mathlib's
`trapezoidal_error_le`, and the sharp bound under a Lipschitz second derivative of `f` is
`TauCeti.norm_sub_sub_smul_add_le_of_lipschitzOnWith`. Here the integrand `f'` is only `C¹`.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

/-- **The trapezoidal residual under small oscillation of the second derivative.** If `f` has
derivative `f'` and `f'` has derivative `f''` within `[[x, y]]` at every point of `[[x, y]]`,
and `f''` stays within `ε` of `f'' x` there, then
`|(f' x + f' y) / 2 * (y - x) - (f y - f x)| ≤ ε / 2 * (y - x) ^ 2`. -/
theorem abs_trapezoidal_sub_le_of_abs_sub_le {f f' f'' : ℝ → ℝ} {x y ε : ℝ}
    (hf : ∀ z ∈ uIcc x y, HasDerivWithinAt f (f' z) (uIcc x y) z)
    (hf' : ∀ z ∈ uIcc x y, HasDerivWithinAt f' (f'' z) (uIcc x y) z)
    (hosc : ∀ z ∈ uIcc x y, |f'' z - f'' x| ≤ ε) :
    |(f' x + f' y) / 2 * (y - x) - (f y - f x)| ≤ ε / 2 * (y - x) ^ 2 := by
  have hx : x ∈ uIcc x y := left_mem_uIcc
  -- The first-order Taylor residual of `f'` is at most `ε |z - x|`.
  have hfirst (z : ℝ) (hz : z ∈ uIcc x y) : |f' z - f' x - f'' x * (z - x)| ≤ ε * |z - x| := by
    have key := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun ρ ↦ f' ρ - f'' x * ρ) (f' := fun ρ ↦ f'' ρ - f'' x)
      (fun w hw ↦ by
        simpa using (hf' w hw).fun_sub ((hasDerivAt_id' w).const_mul (f'' x)).hasDerivWithinAt)
      (fun w hw ↦ hosc w hw) hx hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
    convert key using 2
    ring
  -- The residual along the step has derivative `(f'' z - f'' x) (z - x) / 2` minus half the
  -- first-order residual of `f'`, of size at most `ε |z - x|`.
  have hd (z : ℝ) (hz : z ∈ Icc (x ⊓ y) (x ⊔ y)) :
      HasDerivWithinAt (fun ρ ↦ (f' x + f' ρ) / 2 * (ρ - x) - (f ρ - f x))
        ((f'' z - f'' x) * (z - x) / 2 - (f' z - f' x - f'' x * (z - x)) / 2)
        (Icc (x ⊓ y) (x ⊔ y)) z := by
    convert ((((hf' z hz).const_add (f' x)).div_const 2).mul
      ((hasDerivAt_id' z).sub_const x).hasDerivWithinAt).sub ((hf z hz).sub_const (f x))
      using 1
    · ring
    -- Unfold `uIcc` by its equation lemma, `uIcc x y = Icc (x ⊓ y) (x ⊔ y)`.
    · rw [uIcc]
  have key := norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow (n := 1) (C := ε) hd
    (fun z hz ↦ by
      rw [Real.norm_eq_abs, pow_one]
      calc
        _ ≤ |(f'' z - f'' x) * (z - x) / 2| + |(f' z - f' x - f'' x * (z - x)) / 2| :=
          abs_sub _ _
        _ ≤ ε * |z - x| / 2 + ε * |z - x| / 2 := by
          rw [abs_div, abs_div, abs_mul, abs_two]
          gcongr
          exacts [hosc z hz, hfirst z hz]
        _ = ε * |z - x| := by ring) hx right_mem_uIcc
  simpa [sq_abs, mul_div_right_comm, one_add_one_eq_two] using key

/-- **The uniform trapezoidal residual.** For `f` of class C² near a compact set `s`, the
trapezoidal residual of a step from a point of `s` is at most `ε (y - x) ^ 2` once the step is
short enough, uniformly over starting points in `s`. The endpoint `y` need not lie in `s`. -/
theorem exists_pos_forall_abs_trapezoidal_sub_le_of_isCompact {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z) (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y, |y - x| < δ →
      |(deriv f x + deriv f y) / 2 * (y - x) - (f y - f x)| ≤ ε * (y - x) ^ 2 := by
  -- `f` is C² on a closed thickening of `s`, where `f''` is uniformly continuous.
  obtain ⟨r, hr, hsub⟩ := hs.exists_cthickening_subset_open isOpen_interior fun z hz ↦
    mem_interior_iff_mem_nhds.2 ((hf z hz).eventually (by simp))
  have hK : ∀ z ∈ Metric.cthickening r s, ContDiffAt ℝ 2 f z := fun z hz ↦
    interior_subset (hsub hz)
  have hcont : ContinuousOn (deriv (deriv f)) (Metric.cthickening r s) := fun z hz ↦
    ((hK z hz).derivWithin (m := 1) (by norm_num)).continuousAt_deriv one_ne_zero
      |>.continuousWithinAt
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.1
    ((hs.cthickening (r := r)).uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨min r η, lt_min hr hη, fun x hx y hxy ↦ ?_⟩
  have hseg (z : ℝ) (hz : z ∈ uIcc x y) : z ∈ Metric.cthickening r s ∧ dist z x < η := by
    have hzx : dist z x < min r η := by
      rw [Real.dist_eq]
      exact (abs_sub_left_of_mem_uIcc hz).trans_lt hxy
    exact ⟨Metric.mem_cthickening_of_dist_le z x r s hx (hzx.le.trans (min_le_left _ _)),
      hzx.trans_le (min_le_right _ _)⟩
  have hbound := abs_trapezoidal_sub_le_of_abs_sub_le (f'' := deriv (deriv f)) (ε := ε)
    (fun z hz ↦ ((hK z (hseg z hz).1).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
    (fun z hz ↦ (hK z (hseg z hz).1).differentiableAt_deriv_two.hasDerivAt.hasDerivWithinAt)
    (fun z hz ↦ by
      simpa only [Real.dist_eq] using
        (hosc z (hseg z hz).1 x (Metric.self_subset_cthickening s hx) (hseg z hz).2).le)
  exact hbound.trans (by nlinarith [sq_nonneg (y - x)])

/-- The symmetric-endpoint sums of the derivative approximate the endpoint increment for
functions C² near a fixed compact set and grids whose left endpoints are eventually confined to
it, with vanishing increments and eventually bounded quadratic sums. The grid family may be
indexed by any filter. No nesting, ordering, or bound on the number of grid points is
required. -/
theorem tendsto_sum_trapezoidal_sub {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ}
    (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z) (hs : IsCompact s)
    {ι : Type*} {l : Filter ι} {x : ι → ℕ → ℝ} {n : ι → ℕ} {δ : ι → ℝ}
    (hx : ∀ᶠ k in l, ∀ i < n k, x k i ∈ s)
    (hδ : ∀ᶠ k in l, ∀ i < n k, |x k (i + 1) - x k i| ≤ δ k)
    (hδ0 : Tendsto δ l (𝓝 0))
    (hQ : ∀ᶠ k in l, ∑ i ∈ Finset.range (n k), (x k (i + 1) - x k i) ^ 2 ≤ K) :
    Tendsto (fun k ↦ (∑ i ∈ Finset.range (n k),
        (deriv f (x k i) + deriv f (x k (i + 1))) / 2 * (x k (i + 1) - x k i)) -
      (f (x k (n k)) - f (x k 0))) l (𝓝 0) := by
  -- Telescope the endpoint increment into the sum of the trapezoidal residuals of the steps.
  have heq (k : ι) : (∑ i ∈ Finset.range (n k),
        (deriv f (x k i) + deriv f (x k (i + 1))) / 2 * (x k (i + 1) - x k i)) -
      (f (x k (n k)) - f (x k 0)) = ∑ i ∈ Finset.range (n k),
        ((deriv f (x k i) + deriv f (x k (i + 1))) / 2 * (x k (i + 1) - x k i) -
          (f (x k (i + 1)) - f (x k i))) := by
    rw [← Finset.sum_range_sub (fun i ↦ f (x k i)), ← Finset.sum_sub_distrib]
  simp_rw [heq]
  have hQnonneg (k : ι) : 0 ≤ ∑ i ∈ Finset.range (n k), (x k (i + 1) - x k i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (Asymptotics.isLittleO_one_iff ℝ).1 <|
    Asymptotics.IsLittleO.trans_isBigO
      (g := fun k ↦ ∑ i ∈ Finset.range (n k), (x k (i + 1) - x k i) ^ 2)
      (.of_bound ?_) (.of_bound K ?_)
  · intro ε hε
    obtain ⟨η, hη, hstep⟩ := exists_pos_forall_abs_trapezoidal_sub_le_of_isCompact hf hs hε
    filter_upwards [(tendsto_order.1 hδ0).2 η hη, hx, hδ] with k hk hxk hδk
    have hstep' (i : ℕ) (hi : i ∈ Finset.range (n k)) :
        ‖(deriv f (x k i) + deriv f (x k (i + 1))) / 2 * (x k (i + 1) - x k i) -
          (f (x k (i + 1)) - f (x k i))‖ ≤ ε * (x k (i + 1) - x k i) ^ 2 := by
      have hi' := Finset.mem_range.1 hi
      simpa only [Real.norm_eq_abs] using hstep _ (hxk i hi') _ ((hδk i hi').trans_lt hk)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hQnonneg k), ← Finset.mul_sum] using
      norm_sum_le_of_le (Finset.range (n k)) hstep'
  · filter_upwards [hQ] with k hk
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hQnonneg k), norm_one, mul_one] using hk

/-- Along grids eventually in a compact metric set with eventually controlled vanishing mesh
and bounded quadratic sums, the symmetric-endpoint sums of the derivative along a continuous
real path converge to the endpoint increment. The function need only be C² near the path
values on that set. No variation bound on the path is assumed. -/
theorem tendsto_sum_trapezoidal_sub_of_continuousOn {f : ℝ → ℝ}
    {α : Type*} [PseudoMetricSpace α] {g : α → ℝ} {s : Set α}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f (g x)) (hs : IsCompact s) (hg : ContinuousOn g s)
    {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {t : ι → ℕ → α} {δ : ι → ℝ} {K : ℝ}
    (ht : ∀ᶠ k in l, ∀ i ≤ n k, t k i ∈ s)
    (hmesh : ∀ᶠ k in l, ∀ i < n k, dist (t k (i + 1)) (t k i) ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hQ : ∀ᶠ k in l, ∑ i ∈ Finset.range (n k), (g (t k (i + 1)) - g (t k i)) ^ 2 ≤ K) :
    Tendsto (fun k ↦ (∑ i ∈ Finset.range (n k),
        (deriv f (g (t k i)) + deriv f (g (t k (i + 1)))) / 2 *
          (g (t k (i + 1)) - g (t k i))) -
      (f (g (t k (n k))) - f (g (t k 0)))) l (𝓝 0) := by
  let D (k : ι) := ‖fun i : Fin (n k) ↦ g (t k (i + 1)) - g (t k i)‖
  have hD : Tendsto D l (𝓝 0) :=
    (hs.uniformContinuousOn_of_continuous hg).tendsto_norm_sub_of_dist_le
      (x := fun k (i : Fin (n k)) ↦ t k i)
      (y := fun k i ↦ t k (i + 1))
      (ht.mono fun k htk i ↦ htk i i.isLt.le)
      (ht.mono fun k htk i ↦ htk (i + 1) i.isLt)
      (hmesh.mono fun k hk i ↦ hk i i.isLt) hδ
  apply tendsto_sum_trapezoidal_sub
    (fun z hz ↦ by obtain ⟨x, hx, rfl⟩ := hz; exact hf x hx)
    (hs.image_of_continuousOn hg) (K := K) (δ := D)
    (ht.mono fun k htk i hi ↦ mem_image_of_mem g (htk i hi.le))
    (Eventually.of_forall fun k i hi ↦ ?_) hD hQ
  simpa only [Real.norm_eq_abs] using
    norm_le_pi_norm (fun i : Fin (n k) ↦ g (t k (i + 1)) - g (t k i)) ⟨i, hi⟩

end TauCeti
