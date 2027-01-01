/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import TauCeti.Analysis.Calculus.Deriv.Second
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Iterated derivatives along a line and multivariate Taylor remainders

Mathlib's `DifferentiableAt.deriv_comp_add_smul` computes the derivative of the restriction
`s ↦ f (x + s • y)` of a function to a line, and `map_add_eq_sum_add_integral_iteratedFDeriv`
expresses the Taylor remainder in integral form when the target space is complete.

This file records the higher derivatives of `s ↦ f (x + s • y)` for functions over any
nontrivially normed field, and deduces a norm bound on the multivariate Taylor remainder of any
order over `ℝ` without assuming completeness of the target space, by pairing the remainder with a
unit continuous linear functional via Hahn–Banach and applying the one-dimensional Lagrange
remainder bound `TauCeti.abs_sub_taylorWithinEval_le` along the segment `[0, 1]`.

## Main results

* `DifferentiableAt.hasDerivAt_deriv_comp_add_smul`: if `f` is differentiable near `x + t • y`
  and `fderiv 𝕜 f` is differentiable at `x + t • y`, then the derivative of
  `s ↦ f (x + s • y)` has derivative `fderiv 𝕜 (fderiv 𝕜 f) (x + t • y) y y` at `t`.
* `ContDiffAt.deriv_deriv_comp_add_smul` and `ContDiffAt.deriv_deriv_deriv_comp_add_smul`: the
  second and third derivatives of `s ↦ f (x + s • y)` at `t` in curried `fderiv` form.
* `TauCeti.hasDerivAt_deriv_quadratic_add_line`, `TauCeti.deriv_deriv_quadratic_add_line`:
  adding `c / 2 * t ^ 2` to an affine-line restriction adds `c` to its second derivative, at any
  parameter and at zero respectively.
* `ContDiffAt.iteratedDeriv_comp_add_smul`: the `n`-th derivative of `s ↦ f (x + s • y)` at `t`
  is `iteratedFDeriv 𝕜 n f (x + t • y) (fun _ ↦ y)`.
* `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_apply_le`: the order-`n` Taylor remainder
  along `[x, x + y]` is at most `B / (n + 1)!` when `f` is `C^(n + 1)` at every point of the
  closed segment and the derivative of order `n + 1` applied to
  `(y, …, y)` is bounded by `B` on the open segment, for an arbitrary target space.
* `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le`: Taylor's remainder bound of order `n` along a
  segment `[x, x + y]` between arbitrary real normed spaces.
* `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le`: the order-`n` Taylor remainder
  along `[x, x + y]` is at most `B / n!` when the top derivative applied to `y` stays within `B` of
  its value at `x`, by the integral form of the remainder, for an arbitrary target space.
* `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_holderWith`: for a `C^n` map whose `n`-th
  derivative is `α`-Hölder with constant `C`, the order-`n` Taylor remainder is at most
  `C ‖y‖ ^ (n + α) / n!`.
* `ContDiffAt.isBigO_sub_sum_iteratedFDeriv` and `ContDiffAt.isBigO_sub_taylor_three`: asymptotic
  `O(‖x' - x‖ ^ (n + 1))` and third-order `O(‖x' - x‖ ^ 4)` Taylor expansions at a point.
* `ContDiffAt.isBigO_sub_sum_iteratedDeriv`: the expansion of a `C^n` curve at a point, with
  remainder `O((t - x) ^ n)`.
* `ContDiffAt.isBigO_sub_sub_sum_iteratedDeriv_of_hasDerivAt`: the expansion of a primitive of a
  `C^n` curve, in terms of the derivatives of that curve.
* `ContDiffAt.isBigO_quadrature`: the expansion in `h` of the error of a quadrature formula
  `u 0 + h • ∑ j, β j • v (c j * h)` with finitely many nodes, for the primitive
  `u` of a `C^p` curve `v`.
-/

public section

open scoped ContDiff Nat NNReal Topology

section LineDerivatives

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → F} {x y : E} {t : 𝕜}

/-- If `f` is differentiable near `x + t • y` and `fderiv 𝕜 f` is differentiable at
`x + t • y`, then the derivative of the restriction `s ↦ f (x + s • y)` of `f` to a line has
derivative the diagonal Hessian entry `fderiv 𝕜 (fderiv 𝕜 f) (x + t • y) y y` at `t`. -/
theorem DifferentiableAt.hasDerivAt_deriv_comp_add_smul
    (hf' : DifferentiableAt 𝕜 (fderiv 𝕜 f) (x + t • y))
    (hf : ∀ᶠ z in 𝓝 (x + t • y), DifferentiableAt 𝕜 f z) :
    HasDerivAt (deriv fun s : 𝕜 => f (x + s • y)) (fderiv 𝕜 (fderiv 𝕜 f) (x + t • y) y y) t := by
  have hline : HasDerivAt (fun s : 𝕜 => x + s • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x
  have hev : (fun s => fderiv 𝕜 f (x + s • y) y) =ᶠ[𝓝 t] deriv fun s : 𝕜 => f (x + s • y) := by
    filter_upwards [hline.continuousAt.tendsto.eventually hf] with s hs
    exact hs.deriv_comp_add_smul.symm
  simpa using ((hf'.hasFDerivAt.comp_hasDerivAt t hline).clm_apply
    (hasDerivAt_const t y)).congr_of_eventuallyEq hev.symm

/-- The second derivative of the restriction `s ↦ f (x + s • y)` of a `C²` function to a line is
the diagonal Hessian entry `fderiv 𝕜 (fderiv 𝕜 f) (x + t • y) y y`. -/
theorem ContDiffAt.deriv_deriv_comp_add_smul (hf : ContDiffAt 𝕜 2 f (x + t • y)) :
    deriv (deriv fun s : 𝕜 => f (x + s • y)) t = fderiv 𝕜 (fderiv 𝕜 f) (x + t • y) y y :=
  ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt_deriv_comp_add_smul
    (hf.eventually (by simp) |>.mono fun _ hz => hz.differentiableAt two_ne_zero) |>.deriv

/-- The `n`-th derivative of the restriction `s ↦ f (x + s • y)` of a `C^n` function to a line is
the `n`-th iterated derivative evaluated on the constant tuple `y`. -/
theorem ContDiffAt.iteratedDeriv_comp_add_smul {n : ℕ} (hf : ContDiffAt 𝕜 n f (x + t • y)) :
    iteratedDeriv n (fun s : 𝕜 => f (x + s • y)) t =
      iteratedFDeriv 𝕜 n f (x + t • y) (fun _ => y) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hline : ContinuousAt (fun s : 𝕜 => x + s • y) t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hev : (iteratedDeriv n fun s : 𝕜 => f (x + s • y)) =ᶠ[𝓝 t]
        fun s => iteratedFDeriv 𝕜 n f (x + s • y) (fun _ => y) :=
      (hline.eventually (hf.eventually (by simp))).mono fun s hs =>
        ih (hs.of_le (mod_cast n.le_succ))
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact ContDiffAt.deriv_fderiv_add_smul (by simpa [Nat.cast_succ] using hf)

/-- The third derivative of the restriction `s ↦ f (x + s • y)` of a `C³` function to a line is
`fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) (x + t • y) y y y`. -/
theorem ContDiffAt.deriv_deriv_deriv_comp_add_smul (hf : ContDiffAt 𝕜 3 f (x + t • y)) :
    deriv (deriv (deriv fun s : 𝕜 => f (x + s • y))) t =
      fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) (x + t • y) y y y := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, TauCeti.iteratedFDeriv_three_apply] using
    hf.iteratedDeriv_comp_add_smul (n := 3)

end LineDerivatives

section QuadraticLine

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Adding `c / 2 * s ^ 2` to the restriction of `f` to the line through `x` in direction `v`
adds `c` to its second derivative at every parameter `t`. Differentiability of `f` is needed only
near `x + t • v`, and differentiability of its Fréchet derivative only at `x + t • v`. -/
theorem TauCeti.hasDerivAt_deriv_quadratic_add_line {f : E → ℝ} {x v : E} {t : ℝ}
    (hf : ∀ᶠ y in 𝓝 (x + t • v), DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) (x + t • v)) (c : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ f (x + s • v) + c / 2 * s ^ 2)
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v v + c) t := by
  have hpoly (s : ℝ) : HasDerivAt (fun s : ℝ ↦ c / 2 * s ^ 2) (c * s) s := by
    convert (hasDerivAt_pow 2 s).const_mul (c / 2) using 1; ring
  have htend : Tendsto (fun s : ℝ ↦ x + s • v) (𝓝 t) (𝓝 (x + t • v)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto t
  have heq : deriv (fun s : ℝ ↦ f (x + s • v) + c / 2 * s ^ 2) =ᶠ[𝓝 t]
      fun s ↦ deriv (fun r : ℝ ↦ f (x + r • v)) s + c * s := by
    filter_upwards [htend.eventually hf] with s hs
    have hd : DifferentiableAt ℝ (fun r : ℝ ↦ f (x + r • v)) s :=
      hs.comp s (by fun_prop)
    simpa only [Pi.add_apply, (hpoly s).deriv] using deriv_fun_add hd (hpoly s).differentiableAt
  exact ((hf'.hasDerivAt_deriv_comp_add_smul hf).add
    (by simpa using (hasDerivAt_id t).const_mul c)).congr_of_eventuallyEq heq

/-- Adding `c / 2 * t ^ 2` to the restriction of `f` to the line through `x` in direction `v`
adds `c` to its second derivative at zero. Differentiability of `f` is needed only near `x`,
and differentiability of its Fréchet derivative only at `x`. -/
theorem TauCeti.deriv_deriv_quadratic_add_line {f : E → ℝ} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) x) (v : E) (c : ℝ) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v) + c / 2 * t ^ 2)) 0 =
      fderiv ℝ (fderiv ℝ f) x v v + c := by
  simpa only [zero_smul, add_zero] using
    (TauCeti.hasDerivAt_deriv_quadratic_add_line (f := f) (x := x) (v := v) (t := 0)
      (by simpa only [zero_smul, add_zero] using hf)
      (by simpa only [zero_smul, add_zero] using hf') c).deriv

end QuadraticLine

section RemainderBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Multivariate Taylor remainder bound from the directional derivative.** If `f` is `C^(n + 1)`
at each point of the segment from `x` to `x + y` and `‖D^(n + 1) f (y, …, y)‖ ≤ B` on the open
segment, then the order-`n` Taylor polynomial of `f` at `x` approximates `f (x + y)` with error at
most `B / (n + 1)!`, without any completeness assumption on the target space. -/
theorem TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_apply_le {f : E → F} {x y : E} {n : ℕ}
    {B : ℝ} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) f (x + t • y))
    (hB : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ => y)‖ ≤ B) :
    ‖f (x + y) - ∑ k ∈ Finset.range (n + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y)‖ ≤ B / (n + 1)! := by
  set rem := f (x + y) - ∑ k ∈ Finset.range (n + 1),
      (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y)
  obtain ⟨g, hg_norm, hg_rem⟩ := exists_dual_vector'' ℝ rem
  replace hg_rem : g rem = ‖rem‖ := by simpa using hg_rem
  let line : ℝ → F := fun s => f (x + s • y)
  have hline {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ (n + 1) line t :=
    (hf t ht).comp t (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hφ_deriv {k : ℕ} (hk : k ≤ n + 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDeriv k (g ∘ line) t = g (iteratedFDeriv ℝ k f (x + t • y) (fun _ => y)) := by
    have hk' : (k : ℕ∞ω) ≤ (n + 1 : ℕ) := mod_cast hk
    rw [g.iteratedDeriv_comp_left (hline ht) (by simpa [Nat.cast_succ] using hk'),
      ((hf t ht).of_le (by simpa [Nat.cast_succ] using hk')).iteratedDeriv_comp_add_smul]
  have htaylor : (g ∘ line) 1 - taylorWithinEval (g ∘ line) n Set.univ 0 1 = ‖rem‖ := by
    rw [← hg_rem]
    simp only [rem, Function.comp_apply, line, one_smul, map_sub, map_sum, map_smul,
      taylor_within_apply, sub_zero, one_pow, mul_one, iteratedDerivWithin_univ]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hφ_deriv (Finset.mem_range.mp hk).le (Set.left_mem_Icc.mpr zero_le_one)]
    simp [smul_eq_mul]
  have hbound := TauCeti.abs_sub_taylorWithinEval_le (f := g ∘ line) (n := n)
    (M := B) (x₀ := 0) (x := 1)
    (fun t ht => g.contDiff.contDiffAt.comp t
      (hline (by rwa [Set.uIcc_of_le zero_le_one] at ht)))
    fun t ht => by
      rw [Set.uIoo_of_lt zero_lt_one] at ht
      rw [hφ_deriv le_rfl (Set.Ioo_subset_Icc_self ht), ← Real.norm_eq_abs]
      exact (g.le_of_opNorm_le hg_norm _).trans (by simpa using hB t ht)
  rw [htaylor, abs_of_nonneg (norm_nonneg rem)] at hbound
  simpa using hbound

/-- **Multivariate Taylor remainder bound without completeness.** If `f` is `C^(n + 1)` at each
point of the segment from `x` to `x + y` and `‖D^(n + 1) f‖ ≤ M` on the open segment, then the
order-`n` Taylor polynomial of `f` at `x` approximates `f (x + y)` with error at most
`M * ‖y‖ ^ (n + 1) / (n + 1)!`. -/
theorem TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le {f : E → F} {x y : E} {n : ℕ} {M : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) f (x + t • y))
    (hM : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (x + t • y)‖ ≤ M) :
    ‖f (x + y) - ∑ k ∈ Finset.range (n + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y)‖ ≤
      M * ‖y‖ ^ (n + 1) / (n + 1)! :=
  TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_apply_le hf fun t ht => by
    simpa using (iteratedFDeriv ℝ (n + 1) f (x + t • y)).le_of_opNorm_le (hM t ht) fun _ => y

/-- The bound `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le` for a complete target
and a positive order, from the integral form of the remainder. -/
private theorem norm_map_add_sub_sum_iteratedFDeriv_succ_le_of_norm_sub_le [CompleteSpace F]
    {f : E → F} {x y : E} {m : ℕ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) f (x + t • y)) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (m + 1) f (x + t • y) (fun _ => y) -
      iteratedFDeriv ℝ (m + 1) f x (fun _ => y)‖ ≤ B) :
    ‖f (x + y) - ∑ k ∈ Finset.range (m + 1 + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y)‖ ≤ B / (m + 1)! := by
  set D : ℝ → F := fun t => iteratedFDeriv ℝ (m + 1) f (x + t • y) (fun _ => y)
  have hD : ContinuousOn D (Set.Icc 0 1) := fun t ht =>
    ContinuousAt.continuousWithinAt <| (continuous_eval_const _).continuousAt.comp
      (((hf t ht).continuousAt_iteratedFDeriv (by norm_cast)).comp (f := fun s : ℝ => x + s • y)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt)
  have hpow : Continuous fun t : ℝ => (1 - t) ^ m := (continuous_const.sub continuous_id).pow m
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m : ℝ) + 1)⁻¹ := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => t ^ m), integral_pow]
    simp
  -- The integral form of the remainder, with the top derivative at `x` subtracted.
  have hrem : f (x + y) - ∑ k ∈ Finset.range (m + 1 + 1),
      (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y) =
      (m ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ m • (D t - D 0) := by
    simp_rw [smul_sub]
    have hI : IntervalIntegrable (fun t : ℝ => (1 - t) ^ m • D t) MeasureTheory.volume 0 1 :=
      (hpow.continuousOn.smul hD).intervalIntegrable_of_Icc zero_le_one
    have hI' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ m • D 0) MeasureTheory.volume 0 1 :=
      (hpow.smul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hI hI',
      intervalIntegral.integral_smul_const, hint,
      map_add_eq_sum_add_integral_iteratedFDeriv hf,
      Finset.sum_range_succ _ (m + 1)]
    simp only [D, zero_smul, add_zero, smul_sub, smul_smul, Nat.factorial_succ]
    push_cast
    rw [mul_inv, mul_comm ((m : ℝ) + 1)⁻¹]
    abel
  rw [hrem, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hle : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ m • (D t - D 0)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ m * B := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun t ht => ?_) ((hpow.mul continuous_const).intervalIntegrable _ _)
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1t m)]
    exact mul_le_mul_of_nonneg_left (by simpa [D] using hB t (Set.Ioc_subset_Icc_self ht))
      (pow_nonneg h1t m)
  rw [intervalIntegral.integral_mul_const, hint] at hle
  calc (m ! : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ m • (D t - D 0)‖
      ≤ (m ! : ℝ)⁻¹ * (((m : ℝ) + 1)⁻¹ * B) := by gcongr
    _ = B / (m + 1)! := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp

/-- **Taylor remainder bound from the oscillation of the top derivative.** If `f` is `C^n` at each
point of the segment from `x` to `x + y`, and along that segment the top derivative
`D^n f (x + t • y) (y, …, y)` stays within `B` of its value at `x`, then the order-`n` Taylor
polynomial of `f` at `x` approximates `f (x + y)` with error at most `B / n!`, without any
completeness assumption on the target space. -/
theorem TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le {f : E → F} {x y : E} {n : ℕ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ n f (x + t • y)) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n f (x + t • y) (fun _ => y) -
      iteratedFDeriv ℝ n f x (fun _ => y)‖ ≤ B) :
    ‖f (x + y) - ∑ k ∈ Finset.range (n + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y)‖ ≤ B / n ! := by
  rcases n with _ | m
  · simpa using hB 1 ⟨zero_le_one, le_rfl⟩
  -- Pair the remainder with a unit functional `g`; the real-valued `g ∘ f` has a complete target.
  set rem := f (x + y) - ∑ k ∈ Finset.range (m + 1 + 1),
    (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y)
  obtain ⟨g, hg_norm, hg_rem⟩ := exists_dual_vector'' ℝ rem
  replace hg_rem : g rem = ‖rem‖ := by simpa using hg_rem
  have hgf {k : ℕ} (hk : k ≤ m + 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      iteratedFDeriv ℝ k (g ∘ f) (x + t • y) (fun _ => y) =
        g (iteratedFDeriv ℝ k f (x + t • y) (fun _ => y)) := by
    rw [g.iteratedFDeriv_comp_left (hf t ht) (by exact_mod_cast hk),
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  have hgf₀ {k : ℕ} (hk : k ≤ m + 1) :
      iteratedFDeriv ℝ k (g ∘ f) x (fun _ => y) = g (iteratedFDeriv ℝ k f x (fun _ => y)) := by
    simpa using hgf hk (Set.left_mem_Icc.2 zero_le_one)
  have h := norm_map_add_sub_sum_iteratedFDeriv_succ_le_of_norm_sub_le (f := g ∘ f) (B := B)
    (fun t ht => g.contDiff.contDiffAt.comp _ (hf t ht)) fun t ht => by
      rw [hgf le_rfl ht, hgf₀ le_rfl, ← map_sub]
      exact (g.le_opNorm _).trans
        ((mul_le_mul hg_norm (hB t ht) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hg : g rem = (g ∘ f) (x + y) - ∑ k ∈ Finset.range (m + 1 + 1),
      (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (g ∘ f) x (fun _ => y) := by
    rw [map_sub, map_sum, Function.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_smul, hgf₀ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  rw [← hg_rem, hg]
  exact (Real.le_norm_self _).trans h

/-- **Multivariate Taylor remainder bound for a Hölder top derivative.** If `f` is `C^n` and its
`n`-th derivative is `α`-Hölder with constant `C`, then the order-`n` Taylor polynomial of `f` at
`x` approximates `f (x + y)` with error at most `C * ‖y‖ ^ (n + α) / n!`, without any completeness
assumption on the target space. -/
theorem TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_holderWith {f : E → F} {n : ℕ}
    (hf : ContDiff ℝ n f) {C α : ℝ≥0} (hH : HolderWith C α (iteratedFDeriv ℝ n f)) (x y : E) :
    ‖f (x + y) - ∑ k ∈ Finset.range (n + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => y)‖ ≤
      C * ‖y‖ ^ ((n : ℝ) + α) / n ! := by
  -- Along the segment the `n`-th derivative, applied to `y`, moves by at most `C ‖y‖ ^ (n + α)`.
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ n f (x + t • y) (fun _ => y) - iteratedFDeriv ℝ n f x (fun _ => y)‖ ≤
        C * ‖y‖ ^ ((n : ℝ) + α) := by
    rw [← sub_apply]
    refine ((iteratedFDeriv ℝ n f (x + t • y) - iteratedFDeriv ℝ n f x).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← dist_eq_norm]
    have hdist : dist (x + t • y) x ≤ ‖y‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg y) ht.2
    calc dist (iteratedFDeriv ℝ n f (x + t • y)) (iteratedFDeriv ℝ n f x) * ‖y‖ ^ n
        ≤ C * dist (x + t • y) x ^ (α : ℝ) * ‖y‖ ^ n := by gcongr; exact hH.dist_le _ _
      _ ≤ C * ‖y‖ ^ (α : ℝ) * ‖y‖ ^ n := by gcongr
      _ = C * ‖y‖ ^ ((n : ℝ) + α) := by
          rw [Real.rpow_add_of_nonneg (norm_nonneg y) n.cast_nonneg α.coe_nonneg,
            Real.rpow_natCast]
          ring
  exact TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le (fun _ _ => hf.contDiffAt) hD

/-- **Taylor's theorem of order `n` with `O(‖x' - x‖ ^ (n + 1))` remainder.** If `f` is `C^(n + 1)`
at `x`, then `f x' - ∑ k ≤ n, (k!)⁻¹ • D^k f(x)(x' - x, …, x' - x) = O(‖x' - x‖ ^ (n + 1))` as
`x' → x`, without any completeness assumption on the target space. -/
theorem ContDiffAt.isBigO_sub_sum_iteratedFDeriv {f : E → F} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f x) :
    (fun x' => f x' - ∑ k ∈ Finset.range (n + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => x' - x))
      =O[𝓝 x] fun x' => ‖x' - x‖ ^ (n + 1) := by
  let M := ‖iteratedFDeriv ℝ (n + 1) f x‖ + 1
  have hcont : ContinuousAt (iteratedFDeriv ℝ (n + 1) f) x :=
    (hf.iteratedFDeriv_right (i := n + 1) (m := 0) (by simp)).continuousAt
  have hnear : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ (n + 1) f z ∧ ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ M := by
    filter_upwards [hf.eventually (by simp),
      hcont.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with z hz hznorm
    refine ⟨hz, ?_⟩
    have hdist : ‖iteratedFDeriv ℝ (n + 1) f z - iteratedFDeriv ℝ (n + 1) f x‖ < 1 := by
      simpa [dist_eq_norm] using hznorm
    linarith [norm_sub_norm_le (iteratedFDeriv ℝ (n + 1) f z) (iteratedFDeriv ℝ (n + 1) f x)]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine Asymptotics.isBigO_iff.mpr ⟨M / (n + 1)!, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with x' hx'
  have hseg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • (x' - x) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa [dist_eq_norm] using hx')
  have hb := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le (f := f) (x := x) (y := x' - x)
    (n := n) (M := M) (fun t ht => (hball _ (hseg ht)).1)
    (fun t ht => (hball _ (hseg (Set.Ioo_subset_Icc_self ht))).2)
  rw [add_sub_cancel] at hb
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact hb.trans_eq (div_mul_eq_mul_div _ _ _).symm

/-- **The third-order Taylor expansion of a `C⁴` map.** If `f` is `C⁴` at `x`, then
`f x' = f x + Df(x)(x' - x) + ½ D²f(x)(x' - x)² + ⅙ D³f(x)(x' - x)³ + O(‖x' - x‖ ^ 4)`,
without any completeness assumption on the target space. -/
theorem ContDiffAt.isBigO_sub_taylor_three {f : E → F} {x : E} (hf : ContDiffAt ℝ 4 f x) :
    (fun x' => f x' - f x - fderiv ℝ f x (x' - x) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) x (x' - x) (x' - x) -
        (6⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (x' - x) (x' - x) (x' - x))
      =O[𝓝 x] fun x' => ‖x' - x‖ ^ 4 := by
  refine (hf.isBigO_sub_sum_iteratedFDeriv (n := 3)).congr_left fun x' => ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply,
    TauCeti.iteratedFDeriv_three_apply]
  module

/-- **Taylor's theorem for a curve, with remainder `O((t - x) ^ n)`.** If `f : ℝ → F` is `C^n` at
`x`, then `f t - ∑ k < n, (t - x) ^ k • (k!)⁻¹ • f⁽ᵏ⁾(x) = O((t - x) ^ n)` as `t → x`. -/
theorem ContDiffAt.isBigO_sub_sum_iteratedDeriv {f : ℝ → F} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    (fun t ↦ f t - ∑ k ∈ Finset.range n, (t - x) ^ k • (k ! : ℝ)⁻¹ • iteratedDeriv k f x)
      =O[𝓝 x] fun t ↦ (t - x) ^ n := by
  cases n with
  | zero => simpa using hf.continuousAt.tendsto.isBigO_one ℝ
  | succ n =>
    refine Asymptotics.IsBigO.of_norm_right
      ((hf.isBigO_sub_sum_iteratedFDeriv (n := n)).congr (fun t ↦ ?_) fun t ↦ ?_)
    · simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, smul_comm ((t - x) ^ _)]
    · rw [norm_pow]

/-- **Taylor's theorem for a primitive.** If `u' = v` near `x` and `v` is `C^n` at `x`, then
`u t - u x - ∑ k < n, (t - x) ^ (k + 1) • ((k + 1)!)⁻¹ • v⁽ᵏ⁾(x) = O((t - x) ^ (n + 1))` as
`t → x`. -/
theorem ContDiffAt.isBigO_sub_sub_sum_iteratedDeriv_of_hasDerivAt {u v : ℝ → F} {x : ℝ} {n : ℕ}
    (hv : ContDiffAt ℝ n v x) (hu : ∀ᶠ t in 𝓝 x, HasDerivAt u (v t) t) :
    (fun t ↦ u t - u x - ∑ k ∈ Finset.range n,
      (t - x) ^ (k + 1) • ((k + 1)! : ℝ)⁻¹ • iteratedDeriv k v x)
      =O[𝓝 x] fun t ↦ (t - x) ^ (n + 1) := by
  have hu' : ContDiffAt ℝ (n + 1 : ℕ) u x := by
    rw [Nat.cast_add, Nat.cast_one]
    exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨fun t ↦ .toSpanSingleton ℝ (v t),
      ⟨_, hu, fun t ht ↦ HasDerivAt.hasFDerivAt ht⟩,
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).contDiff.contDiffAt.comp x hv⟩
  have hd (k : ℕ) : iteratedDeriv (k + 1) u x = iteratedDeriv k v x := by
    rw [iteratedDeriv_succ']
    exact Filter.EventuallyEq.iteratedDeriv_eq k (hu.mono fun t ht ↦ ht.deriv)
  refine hu'.isBigO_sub_sum_iteratedDeriv.congr_left fun t ↦ ?_
  simp only [Finset.sum_range_succ', hd, iteratedDeriv_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul]
  abel

open Finset Asymptotics Filter in
/-- **The error of a quadrature formula.** For a curve `u` with `u' = v` near `0` and `v` of
class `C^p` at `0`, the error of the formula `u 0 + h • ∑ j, β j • v (c j * h)`, with weights `β`
and nodes `c` indexed by a finite type, as an approximation of `u (θ * h)` has the Taylor
coefficients `θ ^ (m + 1) / (m + 1)! - ∑ j, β j * c j ^ m / m!`. -/
theorem ContDiffAt.isBigO_quadrature {ι : Type*} [Fintype ι] {u v : ℝ → F} {p : ℕ}
    (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (v t) t) (hv : ContDiffAt ℝ p v 0) (β c : ι → ℝ) (θ : ℝ) :
    (fun h ↦ u (θ * h) - (u 0 + h • ∑ j, β j • v (c j * h)) - ∑ m ∈ range p,
      h ^ (m + 1) • (θ ^ (m + 1) / (m + 1)! - (∑ j, β j * c j ^ m) / (m ! : ℝ)) •
        iteratedDeriv m v 0)
      =O[𝓝 0] fun h ↦ h ^ (p + 1) := by
  have hmul (r : ℝ) : Tendsto (fun h : ℝ ↦ r * h) (𝓝 0) (𝓝 0) :=
    (continuous_const_mul r).tendsto' 0 0 (mul_zero r)
  have hpow (r : ℝ) (n : ℕ) : (fun h : ℝ ↦ (r * h) ^ n) =O[𝓝 0] fun h ↦ h ^ n := by
    simpa only [mul_pow] using isBigO_const_mul_self (r ^ n) _ _
  have hT := hv.isBigO_sub_sum_iteratedDeriv
  have hT' := hv.isBigO_sub_sub_sum_iteratedDeriv_of_hasDerivAt hu
  simp only [sub_zero] at hT hT'
  have h1 := (hT'.comp_tendsto (hmul θ)).trans (hpow θ _)
  have h2 (j : ι) := (hT.comp_tendsto (hmul (c j))).trans (hpow (c j) _)
  refine (h1.sub (isBigO_smul_sum β h2)).congr_left fun h ↦ ?_
  have hswap : h • ∑ j, β j • ∑ m ∈ range p, (c j * h) ^ m • (m ! : ℝ)⁻¹ • iteratedDeriv m v 0 =
      ∑ m ∈ range p, h ^ (m + 1) • ((∑ j, β j * c j ^ m) / (m ! : ℝ)) • iteratedDeriv m v 0 := by
    simp only [smul_sum, sum_div, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [smul_smul]
    congr 1
    ring
  have hθ : ∑ m ∈ range p, (θ * h) ^ (m + 1) • ((m + 1)! : ℝ)⁻¹ • iteratedDeriv m v 0 =
      ∑ m ∈ range p, h ^ (m + 1) • (θ ^ (m + 1) / (m + 1)!) • iteratedDeriv m v 0 := by
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [smul_smul]
    congr 1
    ring
  simp only [Function.comp_apply, smul_sub, sum_sub_distrib, sub_smul, hswap, hθ]
  abel

end RemainderBound

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Along `s ↦ x + s • v`, subtracting `K * ‖·‖² / 2` lowers the second derivative
by `K * ‖v‖²`. -/
theorem deriv_deriv_comp_add_smul_sub_norm_sq {f : E → ℝ} (x v : E) {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (x + t • v)) (K : ℝ) :
    deriv (deriv (fun s : ℝ ↦ f (x + s • v) - K * ‖x + s • v‖ ^ 2 / 2)) t =
      fderiv ℝ (fderiv ℝ f) (x + t • v) v v - K * ‖v‖ ^ 2 := by
  have hnorm (s : ℝ) : K * ‖x + s • v‖ ^ 2 / 2 =
      K * ‖x‖ ^ 2 / 2 + (K * inner ℝ x v) * s + (K * ‖v‖ ^ 2 / 2) * s ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  simp_rw [hnorm]
  have hline : ContDiffAt ℝ 2 (fun s : ℝ ↦ f (x + s • v)) t :=
    hf.comp t (by fun_prop)
  rw [hline.deriv_deriv_sub_quadratic, hf.deriv_deriv_comp_add_smul]
  ring

end TauCeti
