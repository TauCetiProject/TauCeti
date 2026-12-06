/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.AmplitudeForm
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.PDE.Regularity.PlanarGradientEstimate
import TauCeti.Analysis.PDE.Vortex.ModulusBound

/-!
# Uniform first-order bounds for plane vortices

Let `x` be a smooth plane vortex with the degree-`m` end framing, and write `α` for its section, so
that `|α|² = 4 (p² + q²)` in the coordinates `x = (b₁, b₂, p, q)`. This file proves that the first
derivatives of `x` are bounded on the whole plane by constants depending only on `m`, uniformly over
all vortices of degree `m`, that is over the whole noncompact space of divisors of degree `m`,
collisions and clusters of zeros included:

* `|∇ |α|²| ≤ K |α|`, so in particular `|∇ |α|²| ≤ K`
  (`TauCeti.Vortex.exists_norm_fderiv_normSq_le_mul_norm_sectionValue`,
  `TauCeti.Vortex.exists_norm_fderiv_normSq_le`);
* `|d_a α (v)| ≤ K |v|` (`TauCeti.Vortex.exists_norm_covariantDerivative_le`);
* the energy density `|F_a|² + |d_a α|² + (1 - |α|²)²` is at most `K`
  (`TauCeti.Vortex.exists_energyDensity_le`).

Away from the zeros these bounds also follow from the exponential decay of
`TauCeti.Analysis.PDE.Vortex.UniformDerivativeDecay`, which holds at a fixed distance from the
zeros; the point here is the region near the zeros, where `log |α|²` is singular and two zeros may
be arbitrarily close.

**The argument.** By `TauCeti.Vortex.exists_framedGaugeGroup_smul_amplitudeField_eq`, up to a framed
gauge `α = exp u · f` with `f(w) = ∏_{a ∈ D} (w - a)` and `Δ u = (exp (2 u) |f|² - 1) / 8`, so that
`|α|² = exp (2 u) |f|² ≤ 1` and `|Δ u| ≤ 1 / 8`. Fix a point `z₀`. Of the `m + 1` disjoint annuli
`4ᵏ ≤ |w - z₀| < 4ᵏ⁺¹`, `k ≤ m`, one contains no zero; let `R = 4ᵏ` be its inner radius. Split the
zeros into those `N` with `|a - z₀| < R` and those `F` with `|a - z₀| ≥ 4 R`, and absorb the far
factor into the amplitude: on the disc of radius `4 R` about `z₀`,

`U = u + log |∏_{a ∈ F} (w - a)|`

is smooth, has the Laplacian of `u`, and `|α|² = exp (2 U) |f_N|²` with
`f_N(w) = ∏_{a ∈ N} (w - a)`.
On the circle of radius `3 R` the near zeros are at distance between `2 R` and `4 R`, and the far
ones at distance at least `R`. There `exp (2 U) ≤ |α|² ≤ 1` since `|f_N| ≥ 1`, and the lower
bound of `TauCeti.Vortex.prod_div_le_exp_two_mul_mul_norm_prod_sq` gives
`exp (2 U) ≥ (16 R² + 16 m + 1)⁻ᵐ`. The maximum principle carries these bounds into the disc, for
the subharmonic `U + |w - z₀|² / 32` and the superharmonic `U`, and the interior gradient estimate
for Poisson's equation (`TauCeti.norm_fderiv_le_of_abs_le_of_abs_laplacian_le`) bounds `∇U (z₀)`.
With Cauchy's estimate for `f_N'`, the product rule for `exp (2 U) |f_N|²` gives
`|∇ |α|²| (z₀) ≤ K(m, R) |α(z₀)|`. Since `R` takes only the values `4ᵏ`, `k ≤ m`, the constant
depends only on `m`. Where `α ≠ 0`, `|∇ |α|²|² = 4 |α|² |d_a α (1)|²`
(`TauCeti.Vortex.fderiv_normSq_apply_one_sq_add_apply_I_sq`), so `|d_a α|` is bounded there, and at
the finitely many zeros by continuity.

## Main results

All in the namespace `TauCeti.Vortex`, for a degree `m`, with a constant `K` depending only on `m`,
for every smooth plane vortex `x` with the degree-`m` end framing and every point `z`:

* `exists_norm_fderiv_normSq_le_mul_norm_sectionValue`: `|∇ |α|²| (z) ≤ K |α(z)|`.
* `exists_norm_fderiv_normSq_le`: `|∇ |α|²| (z) ≤ K`.
* `exists_norm_covariantDerivative_le`: `|d_a α (v)| ≤ K |v|` at `z`.
* `exists_energyDensity_le`: the energy density at `z` is at most `K`.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 3.1 and Section 3.4.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex Filter Metric Topology InnerProductSpace Laplacian
open scoped ContDiff

/-! ### Products over the zeros -/

/-- The polynomial `w ↦ ∏_{a ∈ s} (w - a)` is complex differentiable. -/
private theorem differentiable_prod_sub (s : Multiset ℂ) :
    Differentiable ℂ fun w ↦ (s.map fun a ↦ w - a).prod :=
  funext (Polynomial.eval_multiset_prod_X_sub_C s) ▸ Polynomial.differentiable _

/-- `‖∏_{a ∈ s} (w - a)‖ ≤ c ^ card s` when every factor has norm at most `c`. -/
private theorem norm_prod_sub_le_pow {s : Multiset ℂ} {w : ℂ} {c : ℝ}
    (h : ∀ a ∈ s, ‖w - a‖ ≤ c) : ‖(s.map fun a ↦ w - a).prod‖ ≤ c ^ Multiset.card s := by
  rw [Multiset.norm_prod, Multiset.map_map]
  calc _ ≤ (s.map fun _ ↦ c).prod :=
        Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) h
    _ = c ^ Multiset.card s := by simp

/-- `1 ≤ ‖∏_{a ∈ s} (w - a)‖` when every factor has norm at least one. -/
private theorem one_le_norm_prod_sub {s : Multiset ℂ} {w : ℂ} (h : ∀ a ∈ s, 1 ≤ ‖w - a‖) :
    1 ≤ ‖(s.map fun a ↦ w - a).prod‖ := by
  rw [Multiset.norm_prod, Multiset.map_map]
  exact Multiset.one_le_prod fun t ht ↦ by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 ht
    exact h a ha

/-- A product of nonnegative factors `g a ≤ c q a` is at most `c ^ card s ∏ q a`. -/
private theorem prod_map_le_pow_mul_prod_map {s : Multiset ℂ} {g q : ℂ → ℝ} {c : ℝ}
    (hg : ∀ a ∈ s, 0 ≤ g a) (h : ∀ a ∈ s, g a ≤ c * q a) :
    (s.map g).prod ≤ c ^ Multiset.card s * (s.map q).prod := by
  calc (s.map g).prod ≤ (s.map fun a ↦ c * q a).prod := Multiset.prod_map_le_prod_map₀ _ _ hg h
    _ = _ := by rw [Multiset.prod_map_mul]; simp

/-- Comparison with the product of `TauCeti.Vortex.prod_div_le_exp_two_mul_mul_norm_prod_sq`.
Let `C > 0` and `M ≥ 1`. If the points of `N` are at distance at most `√M` from `w` and those of
`F` at distance at least one, then
`|∏_{a ∈ N} (w - a)|² ≤ (M + C) ^ card (N + F) ∏_{a ∈ N + F} |w - a|² / (|w - a|² + C)`. -/
private theorem sq_norm_prod_sub_le_pow_mul_prod {N F : Multiset ℂ} {w : ℂ} {C M : ℝ}
    (hC : 0 < C) (hM : 1 ≤ M) (hN : ∀ a ∈ N, ‖w - a‖ ^ 2 ≤ M) (hF : ∀ a ∈ F, 1 ≤ ‖w - a‖) :
    ‖(N.map fun a ↦ w - a).prod‖ ^ 2 ≤ (M + C) ^ Multiset.card (N + F) *
      ((N + F).map fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)).prod := by
  have hpos (a : ℂ) : 0 < ‖w - a‖ ^ 2 + C := by positivity
  -- Near factors: `|w - a|² ≤ (M + C) |w - a|² / (|w - a|² + C)`.
  have hNle := prod_map_le_pow_mul_prod_map (s := N) (g := fun a ↦ ‖w - a‖ ^ 2) (c := M + C)
    (q := fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)) (fun _ _ ↦ by positivity) fun a ha ↦ by
      rw [mul_div_assoc', le_div_iff₀ (hpos a)]
      nlinarith [hN a ha, sq_nonneg ‖w - a‖]
  -- Far factors: `1 ≤ (M + C) |w - a|² / (|w - a|² + C)`.
  have hFle := prod_map_le_pow_mul_prod_map (s := F) (g := fun _ ↦ (1 : ℝ)) (c := M + C)
    (q := fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)) (fun _ _ ↦ zero_le_one) fun a ha ↦ by
      rw [mul_div_assoc', le_div_iff₀ (hpos a), one_mul]
      have h1 : 1 ≤ ‖w - a‖ ^ 2 := one_le_pow₀ (hF a ha)
      nlinarith
  rw [Multiset.map_const', Multiset.prod_replicate, one_pow] at hFle
  rw [Multiset.norm_prod, Multiset.map_map, ← Multiset.prod_map_pow]
  rw [Multiset.map_add, Multiset.prod_add, Multiset.card_add, pow_add]
  have hq : 0 ≤ (N.map fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)).prod :=
    Multiset.prod_nonneg fun t ht ↦ by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 ht
      positivity
  calc _ = (N.map fun a ↦ ‖w - a‖ ^ 2).prod := by simp
    _ ≤ (M + C) ^ Multiset.card N * (N.map fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)).prod * 1 := by
        rw [mul_one]; exact hNle
    _ ≤ _ := by
        rw [mul_mul_mul_comm]
        exact mul_le_mul_of_nonneg_left hFle (mul_nonneg (by positivity) hq)

/-! ### An annulus free of zeros -/

/-- A number lying in the annuli `4ʲ ≤ t` and `t < 4ᵏ⁺¹` has `j ≤ k`. -/
private theorem le_of_pow_le_of_lt_pow {t : ℝ} {j k : ℕ} (hj : (4 : ℝ) ^ j ≤ t)
    (hk : t < 4 ^ (k + 1)) : j ≤ k := by
  by_contra h
  have : (4 : ℝ) ^ (k + 1) ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- **An annulus free of points.** For every point `z` and every multiset `s` of points, one of the
`card s + 1` disjoint annuli `4ᵏ ≤ ‖z - a‖ < 4ᵏ⁺¹`, `k ≤ card s`, contains no point of `s`. -/
private theorem exists_le_card_forall_not_mem_annulus (s : Multiset ℂ) (z : ℂ) :
    ∃ k ≤ Multiset.card s, ∀ a ∈ s, ¬((4 : ℝ) ^ k ≤ ‖z - a‖ ∧ ‖z - a‖ < 4 ^ (k + 1)) := by
  by_contra! h
  -- Each point lies in at most one annulus, but each of the `card s + 1` annuli contains one.
  set A : ℂ → Finset ℕ := fun a ↦ (Finset.range (Multiset.card s + 1)).filter
    fun k ↦ (4 : ℝ) ^ k ≤ ‖z - a‖ ∧ ‖z - a‖ < 4 ^ (k + 1)
  have hsub : Finset.range (Multiset.card s + 1) ⊆ s.toFinset.biUnion A := by
    intro k hk
    obtain ⟨a, ha, hka⟩ := h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    exact Finset.mem_biUnion.2 ⟨a, Multiset.mem_toFinset.2 ha, Finset.mem_filter.2 ⟨hk, hka⟩⟩
  have hA (a : ℂ) : (A a).card ≤ 1 := Finset.card_le_one.2 fun j hj k hk ↦ by
    simp only [A, Finset.mem_filter] at hj hk
    exact le_antisymm (le_of_pow_le_of_lt_pow hj.2.1 hk.2.2) (le_of_pow_le_of_lt_pow hk.2.1 hj.2.2)
  have hcard : (Finset.range (Multiset.card s + 1)).card ≤ s.toFinset.card :=
    calc _ ≤ (s.toFinset.biUnion A).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ s.toFinset, (A a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ s.toFinset, 1 := Finset.sum_le_sum fun a _ ↦ hA a
      _ = s.toFinset.card := by simp
  rw [Finset.card_range] at hcard
  have := Multiset.toFinset_card_le s
  omega


/-! ### Analytic ingredients -/

/-- **A one-sided bound from the maximum principle.** If `v` is `C²` near the closed disc of radius
`r` about `z₀`, with `Δ v ≥ -1 / 8` in the open disc and `v ≤ M` on the boundary circle, then
`v ≤ M + r² / 32` on the closed disc. -/
private theorem le_add_of_neg_le_laplacian {v : ℂ → ℝ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hv : ∀ w ∈ closedBall z₀ r, ContDiffAt ℝ 2 v w)
    (hΔ : ∀ w ∈ ball z₀ r, -(1 / 8) ≤ Δ v w) (hM : ∀ w ∈ sphere z₀ r, v w ≤ M) :
    ∀ w ∈ closedBall z₀ r, v w ≤ M + r ^ 2 / 32 := by
  -- `v + |w - z₀|² / 32` is subharmonic on the disc.
  set p : ℂ → ℝ := fun w ↦ ‖w - z₀‖ ^ 2 with hp_def
  have hp : ContDiff ℝ 2 p := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hq : ContDiff ℝ 2 ((32 : ℝ)⁻¹ • p) := hp.const_smul ((32 : ℝ)⁻¹)
  have hpΔ (w : ℂ) : Δ ((32 : ℝ)⁻¹ • p) w = 1 / 8 := by
    rw [laplacian_smul _ hp.contDiffAt, hp_def, laplacian_norm_sub_sq,
      Complex.finrank_real_complex, smul_eq_mul]
    norm_num
  have hcont : ContinuousOn (v + (32 : ℝ)⁻¹ • p) (closedBall z₀ r) := fun w hw ↦
    ((hv w hw).continuousAt.add hq.continuous.continuousAt).continuousWithinAt
  have hcd : ∀ ⦃w⦄, w ∈ interior (closedBall z₀ r) →
      ContDiffAt ℝ 2 (v + (32 : ℝ)⁻¹ • p) w := fun w hw ↦ by
    rw [interior_closedBall z₀ hr.ne'] at hw
    exact (hv w (ball_subset_closedBall hw)).add hq.contDiffAt
  have hlap : ∀ ⦃w⦄, w ∈ interior (closedBall z₀ r) → 0 ≤ Δ (v + (32 : ℝ)⁻¹ • p) w := by
    intro w hw
    rw [interior_closedBall z₀ hr.ne'] at hw
    rw [(hv w (ball_subset_closedBall hw)).laplacian_add hq.contDiffAt, hpΔ]
    linarith [hΔ w hw]
  have hbd : ∀ ⦃w⦄, w ∈ frontier (closedBall z₀ r) →
      (v + (32 : ℝ)⁻¹ • p) w ≤ M + r ^ 2 / 32 := by
    intro w hw
    rw [frontier_closedBall z₀ hr.ne'] at hw
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp_def, mem_sphere_iff_norm.1 hw]
    linarith [hM w hw]
  intro w hw
  have h := le_of_laplacian_nonneg_le_frontier (isCompact_closedBall z₀ r) hcont hcd hlap hbd hw
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp_def] at h
  nlinarith [sq_nonneg ‖w - z₀‖]

/-- The derivative of `exp (2 v) |g|²`, for a real function `v` and a complex differentiable `g`, is
at most `2 exp v |g| (exp v |g'| + exp v |g| |Dv|)`. -/
private theorem norm_fderiv_exp_two_mul_mul_sq_norm_le {v : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hv : DifferentiableAt ℝ v z) (hg : DifferentiableAt ℂ g z) :
    ‖fderiv ℝ (fun w ↦ Real.exp (2 * v w) * ‖g w‖ ^ 2) z‖ ≤
      2 * (Real.exp (v z) * ‖g z‖) *
        (Real.exp (v z) * ‖deriv g z‖ + Real.exp (v z) * ‖g z‖ * ‖fderiv ℝ v z‖) := by
  have h1 := (hv.hasFDerivAt.const_mul (2 : ℝ)).exp
  have h2 := (hg.hasFDerivAt.restrictScalars ℝ).norm_sq
  rw [fderiv_fun_mul h1.differentiableAt h2.differentiableAt, h1.fderiv, h2.fderiv]
  have hg' : ‖(fderiv ℂ g z).restrictScalars ℝ‖ = ‖deriv g z‖ := by
    rw [ContinuousLinearMap.norm_restrictScalars, norm_deriv_eq_norm_fderiv]
  have hA : ‖2 • (innerSL ℝ (g z)).comp ((fderiv ℂ g z).restrictScalars ℝ)‖ ≤
      2 * (‖g z‖ * ‖deriv g z‖) := by
    refine norm_nsmul_le.trans ?_
    push_cast
    gcongr
    exact ((innerSL ℝ (g z)).opNorm_comp_le _).trans (by rw [innerSL_apply_norm, hg'])
  have hB : ‖(2 : ℝ) • fderiv ℝ v z‖ = 2 * ‖fderiv ℝ v z‖ := by
    rw [norm_smul, Real.norm_two]
  have hexp : Real.exp (2 * v z) = Real.exp (v z) * Real.exp (v z) := by
    rw [two_mul, Real.exp_add]
  calc _ ≤ Real.exp (2 * v z) * (2 * (‖g z‖ * ‖deriv g z‖)) +
        ‖g z‖ ^ 2 * (Real.exp (2 * v z) * (2 * ‖fderiv ℝ v z‖)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
        · rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (Real.exp_pos _).le, hB]
    _ = _ := by rw [hexp]; ring

/-- **Cauchy's estimate for `∏ (w - a)`.** If every point of `s` is within `R` of `z₀`, the
derivative of `w ↦ ∏_{a ∈ s} (w - a)` at `z₀` is at most `(2 R) ^ card s / R`. -/
private theorem norm_deriv_prod_sub_le {s : Multiset ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hs : ∀ a ∈ s, ‖z₀ - a‖ < R) :
    ‖deriv (fun w ↦ (s.map fun a ↦ w - a).prod) z₀‖ ≤ (2 * R) ^ Multiset.card s / R :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (differentiable_prod_sub s).diffContOnCl
    fun w hw ↦ norm_prod_sub_le_pow fun a ha ↦ by
      have := norm_sub_le_norm_sub_add_norm_sub w z₀ a
      rw [mem_sphere_iff_norm.1 hw] at this
      linarith [hs a ha]

/-! ### Absorbing the far zeros into the amplitude -/

/-- Off the points of `F`, `log |∏_{a ∈ F} (w - a)|` is smooth and harmonic. -/
private theorem contDiffAt_log_norm_prod_sub_and_laplacian_eq_zero {F : Multiset ℂ} {w : ℂ}
    (hw : (F.map fun a ↦ w - a).prod ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖) w ∧
      Δ (fun w : ℂ ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖) w = 0 := by
  have hd := differentiable_prod_sub F
  exact ⟨(((hd.contDiff (n := ∞)).restrict_scalars ℝ).contDiffAt.norm ℝ hw).log
    (norm_ne_zero_iff.2 hw), ((hd.analyticAt w).harmonicAt_log_norm hw).2.self_of_nhds⟩

/-- `∏_{a ∈ F} (w - a)` does not vanish at distance less than `ρ` from `z₀` when the points of `F`
are at distance at least `ρ`. -/
private theorem prod_sub_ne_zero_of_mem_ball {F : Multiset ℂ} {z₀ w : ℂ} {ρ : ℝ}
    (hF : ∀ a ∈ F, ρ ≤ ‖z₀ - a‖) (hw : w ∈ ball z₀ ρ) : (F.map fun a ↦ w - a).prod ≠ 0 := by
  rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  rintro ⟨a, ha, hwa⟩
  rw [sub_eq_zero] at hwa
  rw [mem_ball_iff_norm', hwa] at hw
  linarith [hF a ha]

/-- `exp (2 u) |f_N f_F|² = exp (2 (u + log |f_F|)) |f_N|²` where `f_F ≠ 0`. -/
private theorem exp_two_mul_mul_sq_norm_prod_add {N F : Multiset ℂ} {u : ℝ} {w : ℂ}
    (hw : (F.map fun a ↦ w - a).prod ≠ 0) :
    Real.exp (2 * u) * ‖((N + F).map fun a ↦ w - a).prod‖ ^ 2 =
      Real.exp (2 * (u + Real.log ‖(F.map fun a ↦ w - a).prod‖)) *
        ‖(N.map fun a ↦ w - a).prod‖ ^ 2 := by
  rw [Multiset.map_add, Multiset.prod_add, norm_mul, mul_add, Real.exp_add,
    two_mul (Real.log _), Real.exp_add, Real.exp_log (norm_pos_iff.2 hw)]
  ring

/-- **The lower bound on the boundary circle.** Let `u` solve the regularized scalar equation for
the divisor `N + F`, of degree `m`, and let `M ≥ 1`. At a point `w` where `∏_{a ∈ N} (w - a) ≠ 0`,
the points of `N` are at distance at most `√M` and those of `F` at distance at least one, the
absorbed amplitude is at least `-(m / 2) log (M + 16 m + 1)`. -/
private theorem neg_le_add_log_norm_prod_sub {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card (N + F) * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    {w : ℂ} {M : ℝ} (hM : 1 ≤ M) (hN₀ : (N.map fun a ↦ w - a).prod ≠ 0)
    (hN : ∀ a ∈ N, ‖w - a‖ ^ 2 ≤ M) (hF : ∀ a ∈ F, 1 ≤ ‖w - a‖) :
    -(Multiset.card (N + F) / 2 * Real.log (M + (16 * Multiset.card (N + F) + 1))) ≤
      u w + Real.log ‖(F.map fun a ↦ w - a).prod‖ := by
  set m := Multiset.card (N + F)
  set v := u w + Real.log ‖(F.map fun a ↦ w - a).prod‖
  set A := M + (16 * m + 1)
  have hF₀ : (F.map fun a ↦ w - a).prod ≠ 0 :=
    norm_ne_zero_iff.1 (zero_lt_one.trans_le (one_le_norm_prod_sub hF)).ne'
  have hNpos : 0 < ‖(N.map fun a ↦ w - a).prod‖ ^ 2 := by positivity
  -- `|f_N|² ≤ A ^ m ∏ |w - a|² / (|w - a|² + C) ≤ A ^ m exp (2 v) |f_N|²`.
  have h1 := sq_norm_prod_sub_le_pow_mul_prod (C := 16 * m + 1) (by positivity) hM hN hF
  have h2 := prod_div_le_exp_two_mul_mul_norm_prod_sq hu hΔ hbc
    (C := 16 * m + 1) (by linarith) w
  rw [exp_two_mul_mul_sq_norm_prod_add hF₀] at h2
  have h3 : 1 * ‖(N.map fun a ↦ w - a).prod‖ ^ 2 ≤
      (A ^ m * Real.exp (2 * v)) * ‖(N.map fun a ↦ w - a).prod‖ ^ 2 := by
    rw [one_mul, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 := le_of_mul_le_mul_right h3 hNpos
  have h5 : Real.exp (-(2 * v)) ≤ A ^ m :=
    calc Real.exp (-(2 * v)) = Real.exp (-(2 * v)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-(2 * v)) * (A ^ m * Real.exp (2 * v)) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = A ^ m := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h6 := (Real.le_log_iff_exp_le (by positivity)).2 h5
  rw [Real.log_pow] at h6
  linarith

/-- The bound of `abs_add_log_norm_prod_sub_le` on the absorbed amplitude, for a divisor of degree
`m` and the radius `R`. -/
private def amplitudeBound (m : ℕ) (R : ℝ) : ℝ :=
  m / 2 * Real.log (16 * R ^ 2 + (16 * m + 1)) + 9 * R ^ 2 / 32

private theorem amplitudeBound_nonneg (m : ℕ) {R : ℝ} (hR : 1 ≤ R) : 0 ≤ amplitudeBound m R :=
  add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))) (by positivity)

/-- The absorbed amplitude `u + log |∏_{a ∈ F} (w - a)|` has the Laplacian of `u` off the points of
`F`, which lies in `[-1 / 8, 0]` when `u` solves the regularized scalar equation for `N + F` with
`exp (2 u) |f|² ≤ 1`. -/
private theorem laplacian_add_log_norm_prod_sub_mem_Icc {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hle : ∀ z, Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 ≤ 1) {w : ℂ}
    (hw : (F.map fun a ↦ w - a).prod ≠ 0) :
    -(1 / 8) ≤ Δ (u + fun w : ℂ ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖) w ∧
      Δ (u + fun w : ℂ ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖) w ≤ 0 := by
  have h := contDiffAt_log_norm_prod_sub_and_laplacian_eq_zero hw
  rw [(hu.contDiffAt.of_le (by simp)).laplacian_add (h.1.of_le (by simp)), h.2, hΔ]
  constructor <;> nlinarith [hle w, Real.exp_pos (2 * u w),
    sq_nonneg ‖((N + F).map fun a ↦ w - a).prod‖]

/-- On the circle of radius `3 R` about `z₀`, the points within `R` of `z₀` are at distance between
`1` and `4 R`, and the points at distance at least `4 R` from `z₀` are at distance at least one. -/
private theorem dist_bounds_of_mem_sphere {N F : Multiset ℂ} {z₀ w : ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hN : ∀ a ∈ N, ‖z₀ - a‖ < R) (hF : ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖) (hw : w ∈ sphere z₀ (3 * R)) :
    (∀ a ∈ N, 1 ≤ ‖w - a‖ ∧ ‖w - a‖ ^ 2 ≤ 16 * R ^ 2) ∧ ∀ a ∈ F, 1 ≤ ‖w - a‖ := by
  have hw' := mem_sphere_iff_norm.1 hw
  refine ⟨fun a ha ↦ ⟨?_, ?_⟩, fun a ha ↦ ?_⟩
  · have := norm_sub_le_norm_sub_add_norm_sub w a z₀
    rw [norm_sub_rev a z₀] at this
    linarith [hN a ha]
  · have := norm_sub_le_norm_sub_add_norm_sub w z₀ a
    nlinarith [hN a ha, norm_nonneg (w - a)]
  · have := norm_sub_le_norm_sub_add_norm_sub z₀ w a
    rw [norm_sub_rev z₀ w] at this
    linarith [hF a ha]

/-- **Two-sided bound for the absorbed amplitude.** Let `u` solve the regularized scalar equation
for the divisor `N + F`, of degree `m`, with `exp (2 u) |f|² ≤ 1`. Let `R ≥ 1`, let the points of
`N` be within `R` of `z₀` and those of `F` at distance at least `4 R`. Then on the closed disc of
radius `3 R` about `z₀` the absorbed amplitude `U = u + log |∏_{a ∈ F} (w - a)|` satisfies
`|U| ≤ (m / 2) log (16 R² + 16 m + 1) + 9 R² / 32`. -/
private theorem abs_add_log_norm_prod_sub_le {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card (N + F) * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    (hle : ∀ z, Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 ≤ 1)
    {z₀ : ℂ} {R : ℝ} (hR : 1 ≤ R) (hN : ∀ a ∈ N, ‖z₀ - a‖ < R)
    (hF : ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖) {w : ℂ} (hw : w ∈ closedBall z₀ (3 * R)) :
    |u w + Real.log ‖(F.map fun a ↦ w - a).prod‖| ≤ amplitudeBound (Multiset.card (N + F)) R := by
  set U : ℂ → ℝ := u + fun w ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖ with hU_def
  have hF₀ (w : ℂ) (hw : w ∈ closedBall z₀ (3 * R)) :=
    prod_sub_ne_zero_of_mem_ball hF (closedBall_subset_ball (by linarith) hw)
  have hcd (w : ℂ) (hw : w ∈ closedBall z₀ (3 * R)) : ContDiffAt ℝ 2 U w :=
    hu.contDiffAt.of_le (by simp) |>.add <|
      (contDiffAt_log_norm_prod_sub_and_laplacian_eq_zero (hF₀ w hw)).1.of_le (by simp)
  have hΔU (w : ℂ) (hw : w ∈ ball z₀ (3 * R)) :=
    laplacian_add_log_norm_prod_sub_mem_Icc hu hΔ hle (hF₀ w (ball_subset_closedBall hw))
  have hsph (w : ℂ) (hw : w ∈ sphere z₀ (3 * R)) := dist_bounds_of_mem_sphere hR hN hF hw
  have hR₀ : 0 < 3 * R := by linarith
  -- The upper bound: `U ≤ 0` on the circle, since `exp (2 U) ≤ exp (2 U) |f_N|² ≤ 1`.
  have hup := le_add_of_neg_le_laplacian hR₀ hcd (fun w hw ↦ (hΔU w hw).1) (M := 0) fun w hw ↦ by
    have h1 := one_le_norm_prod_sub fun a ha ↦ ((hsph w hw).1 a ha).1
    have h2 := hle w
    rw [exp_two_mul_mul_sq_norm_prod_add (hF₀ w (sphere_subset_closedBall hw))] at h2
    have h3 : Real.exp (2 * U w) ≤ 1 := by
      simp only [hU_def, Pi.add_apply]
      nlinarith [Real.exp_pos (2 * (u w + Real.log ‖(F.map fun a ↦ w - a).prod‖)),
        one_le_pow₀ (n := 2) h1]
    linarith [Real.exp_le_one_iff.1 h3]
  -- The lower bound, from `TauCeti.Vortex.prod_div_le_exp_two_mul_mul_norm_prod_sq`.
  have hlow := ge_of_laplacian_nonpos_ge_frontier (isCompact_closedBall z₀ (3 * R))
    (fun w hw ↦ (hcd w hw).continuousAt.continuousWithinAt) (fun w hw ↦ hcd w (interior_subset hw))
    (fun w hw ↦ (hΔU w (by rwa [interior_closedBall z₀ hR₀.ne'] at hw)).2) fun w hw ↦ by
      rw [frontier_closedBall z₀ hR₀.ne'] at hw
      exact neg_le_add_log_norm_prod_sub (hu.of_le (by simp)) hΔ hbc
        (by nlinarith : (1 : ℝ) ≤ 16 * R ^ 2)
        (norm_ne_zero_iff.1 (zero_lt_one.trans_le
          (one_le_norm_prod_sub fun a ha ↦ ((hsph w hw).1 a ha).1)).ne')
        (fun a ha ↦ ((hsph w hw).1 a ha).2) (hsph w hw).2
  have hlog : 0 ≤ Real.log (16 * R ^ 2 + (16 * Multiset.card (N + F) + 1)) :=
    Real.log_nonneg (by nlinarith)
  have h1 := hup w hw
  have h2 := hlow hw
  simp only [hU_def, Pi.add_apply] at h1 h2
  rw [abs_le, amplitudeBound]
  constructor <;>
    nlinarith [mul_nonneg (Nat.cast_nonneg (Multiset.card (N + F)) : (0 : ℝ) ≤ _) hlog]

/-- **The gradient of the absorbed amplitude.** Under the hypotheses of
`abs_add_log_norm_prod_sub_le`, the gradient of `U = u + log |∏_{a ∈ F} (w - a)|` at `z₀` is at
most `8 ε / R + 340 R / 8`, `ε = amplitudeBound m R`, by the interior gradient estimate for
Poisson's equation. -/
private theorem norm_fderiv_add_log_norm_prod_sub_le {N F : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z =
      (Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card (N + F) * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    (hle : ∀ z, Real.exp (2 * u z) * ‖((N + F).map fun a ↦ z - a).prod‖ ^ 2 ≤ 1)
    {z₀ : ℂ} {R : ℝ} (hR : 1 ≤ R) (hN : ∀ a ∈ N, ‖z₀ - a‖ < R)
    (hF : ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖) :
    ‖fderiv ℝ (u + fun w ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖) z₀‖ ≤
      8 * amplitudeBound (Multiset.card (N + F)) R / R + 340 * (1 / 8) * R := by
  refine norm_fderiv_le_of_abs_le_of_abs_laplacian_le (fun w hw ↦ ?_) (by linarith)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · exact (hu.contDiffAt.of_le (by simp)).add
      ((contDiffAt_log_norm_prod_sub_and_laplacian_eq_zero (prod_sub_ne_zero_of_mem_ball hF
        (closedBall_subset_ball (by linarith) hw))).1.of_le (by simp))
  · exact abs_add_log_norm_prod_sub_le hu hΔ hbc hle hR hN hF
      (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw))
  · have h := laplacian_add_log_norm_prod_sub_mem_Icc hu hΔ hle
      (prod_sub_ne_zero_of_mem_ball hF (ball_subset_ball (by linarith) hw))
    exact abs_le.2 ⟨h.1, h.2.trans (by norm_num)⟩

/-! ### The local estimate -/

/-- The constant of the local estimate at a point whose annulus of radii `R` and `4 R` contains no
zero of a divisor of degree `m`. -/
private def localBound (m : ℕ) (R : ℝ) : ℝ :=
  2 * (Real.exp (amplitudeBound m R) * ((2 * R) ^ m / R) + 8 * amplitudeBound m R / R +
    340 * (1 / 8) * R)

private theorem localBound_nonneg (m : ℕ) {R : ℝ} (hR : 1 ≤ R) : 0 ≤ localBound m R := by
  have := amplitudeBound_nonneg m hR
  have : 0 ≤ R := by linarith
  unfold localBound
  positivity

/-- **The local estimate.** Let `u` solve the regularized scalar equation
`Δ u = (exp (2 u) |f|² - 1) / 8`, `f(w) = ∏_{a ∈ D} (w - a)`, with `u + m log |z| → 0` at infinity
and `exp (2 u) |f|² ≤ 1`. If no point of `D` lies in the annulus `R ≤ |z₀ - a| < 4 R`, `R ≥ 1`, then
`|∇ (exp (2 u) |f|²)| (z₀) ≤ localBound m R · exp (u (z₀)) |f(z₀)|`, `m = card D`. -/
private theorem norm_fderiv_le_localBound_mul {D : Multiset ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hΔ : ∀ z, Δ u z = (Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 - 1) / 8)
    (hbc : Tendsto (fun z ↦ u z + Multiset.card D * Real.log ‖z‖) (cocompact ℂ) (𝓝 0))
    (hle : ∀ z, Real.exp (2 * u z) * ‖(D.map fun a ↦ z - a).prod‖ ^ 2 ≤ 1)
    {z₀ : ℂ} {R : ℝ} (hR : 1 ≤ R) (hann : ∀ a ∈ D, ¬(R ≤ ‖z₀ - a‖ ∧ ‖z₀ - a‖ < 4 * R)) :
    ‖fderiv ℝ (fun w ↦ Real.exp (2 * u w) * ‖(D.map fun a ↦ w - a).prod‖ ^ 2) z₀‖ ≤
      localBound (Multiset.card D) R * (Real.exp (u z₀) * ‖(D.map fun a ↦ z₀ - a).prod‖) := by
  -- Split the zeros into the near ones, within `R` of `z₀`, and the far ones, beyond `4 R`.
  obtain ⟨N, F, rfl, hN, hF⟩ : ∃ N F : Multiset ℂ, D = N + F ∧ (∀ a ∈ N, ‖z₀ - a‖ < R) ∧
      ∀ a ∈ F, 4 * R ≤ ‖z₀ - a‖ :=
    ⟨D.filter (‖z₀ - ·‖ < R), D.filter (¬‖z₀ - ·‖ < R), (Multiset.filter_add_not _ D).symm,
      fun a ha ↦ (Multiset.mem_filter.1 ha).2, fun a ha ↦ by
        obtain ⟨haD, ha⟩ := Multiset.mem_filter.1 ha
        by_contra h
        exact hann a haD ⟨not_lt.1 ha, not_le.1 h⟩⟩
  set m := Multiset.card (N + F)
  set ε := amplitudeBound m R
  set U : ℂ → ℝ := u + fun w ↦ Real.log ‖(F.map fun a ↦ w - a).prod‖ with hU_def
  have hR₀ : 0 < R := by linarith
  have hz₀ : z₀ ∈ ball z₀ (4 * R) := mem_ball_self (by linarith)
  have hF₀ (w : ℂ) (hw : w ∈ ball z₀ (4 * R)) := prod_sub_ne_zero_of_mem_ball hF hw
  -- Near `z₀`, `exp (2 u) |f|² = exp (2 U) |f_N|²`, and `U` is smooth.
  have heq : (fun w ↦ Real.exp (2 * u w) * ‖((N + F).map fun a ↦ w - a).prod‖ ^ 2) =ᶠ[𝓝 z₀]
      fun w ↦ Real.exp (2 * U w) * ‖(N.map fun a ↦ w - a).prod‖ ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with w hw
    exact exp_two_mul_mul_sq_norm_prod_add (hF₀ w hw)
  have hUz : ContDiffAt ℝ ∞ U z₀ :=
    hu.contDiffAt.add (contDiffAt_log_norm_prod_sub_and_laplacian_eq_zero (hF₀ z₀ hz₀)).1
  rw [heq.fderiv_eq]
  refine (norm_fderiv_exp_two_mul_mul_sq_norm_le (hUz.differentiableAt (by simp))
    (differentiable_prod_sub N z₀)).trans ?_
  -- `exp U |f_N| = exp u |f| = |α| ≤ 1` at `z₀`, `U (z₀) ≤ ε`, and Cauchy's estimate for `f_N'`.
  have hS : Real.exp (U z₀) * ‖(N.map fun a ↦ z₀ - a).prod‖ =
      Real.exp (u z₀) * ‖((N + F).map fun a ↦ z₀ - a).prod‖ := by
    rw [Multiset.map_add, Multiset.prod_add, norm_mul, hU_def, Pi.add_apply, Real.exp_add,
      Real.exp_log (norm_pos_iff.2 (hF₀ z₀ hz₀))]
    ring
  rw [hS]
  set S := Real.exp (u z₀) * ‖((N + F).map fun a ↦ z₀ - a).prod‖
  have hS₁ : S ≤ 1 := by
    have h := hle z₀
    nlinarith [Real.exp_pos (u z₀), show Real.exp (2 * u z₀) = Real.exp (u z₀) ^ 2 by
      rw [sq, ← Real.exp_add, two_mul]]
  have hup : U z₀ ≤ ε := (le_abs_self _).trans
    (abs_add_log_norm_prod_sub_le hu hΔ hbc hle hR hN hF (mem_closedBall_self (by linarith)))
  have hder : ‖deriv (fun w ↦ (N.map fun a ↦ w - a).prod) z₀‖ ≤ (2 * R) ^ m / R :=
    (norm_deriv_prod_sub_le hR₀ hN).trans (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (Multiset.card_le_card (Multiset.le_add_right N F)))
      hR₀.le)
  have hA : Real.exp (U z₀) * ‖deriv (fun w ↦ (N.map fun a ↦ w - a).prod) z₀‖ ≤
      Real.exp ε * ((2 * R) ^ m / R) :=
    mul_le_mul (Real.exp_le_exp.2 hup) hder (norm_nonneg _) (Real.exp_pos _).le
  have hB : S * ‖fderiv ℝ U z₀‖ ≤ 8 * ε / R + 340 * (1 / 8) * R :=
    (mul_le_of_le_one_left (norm_nonneg _) hS₁).trans
      (norm_fderiv_add_log_norm_prod_sub_le hu hΔ hbc hle hR hN hF)
  calc _ ≤ 2 * S * (Real.exp ε * ((2 * R) ^ m / R) + (8 * ε / R + 340 * (1 / 8) * R)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
    _ = localBound m R * S := by rw [localBound]; ring

/-! ### Uniform bounds for plane vortices -/

/-- A smooth framed plane vortex has a zero divisor. -/
private theorem exists_isZeroMultiplicity_sectionValue {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    ∃ D : Multiset ℂ, IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z := by
  have hxi (i : Fin 4) : ContDiff ℝ ∞ fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  refine exists_multiset_isZeroMultiplicity_sectionValue ((hxi 0).of_le (by simp))
    ((hxi 1).of_le (by simp)) ((hxi 2).differentiable (by simp)) ((hxi 3).differentiable (by simp))
    (fun w ↦ ⟨by simp [hsol w], by simp [hsol w]⟩) ?_
  filter_upwards [hframe.eventually_ne one_ne_zero] with w hw h0
  simp [h0] at hw

/-- **Uniform bound on the gradient of `|α|²` relative to `|α|`.** For every degree `m` there is a
constant `K ≥ 0` such that every smooth plane vortex with the degree-`m` end framing satisfies
`|∇ |α|²| ≤ K |α|` on the whole plane. -/
theorem exists_norm_fderiv_normSq_le_mul_norm_sectionValue (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ z, ‖fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z‖ ≤ K * ‖sectionValue x z‖ := by
  refine ⟨∑ k ∈ Finset.range (m + 1), localBound m (4 ^ k),
    Finset.sum_nonneg fun k _ ↦ localBound_nonneg m (one_le_pow₀ (by norm_num)),
    fun x hx hsol hframe z ↦ ?_⟩
  obtain ⟨D, hD⟩ := exists_isZeroMultiplicity_sectionValue hx hsol hframe
  obtain ⟨u, hu, hΔ, hbc, g, hg⟩ := exists_framedGaugeGroup_smul_amplitudeField_eq hx hsol hframe hD
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  subst hm
  -- `|α|² = exp (2 u) |f|²` for the amplitude form `α = g · exp u · f`.
  have hs (w : ℂ) : 4 * (x w 2 ^ 2 + x w 3 ^ 2) =
      Real.exp (2 * u w) * ‖(D.map fun a ↦ w - a).prod‖ ^ 2 := by
    rw [← sq_norm_sectionValue, ← exp_mul_norm_eq_norm_sectionValue hg w, mul_pow, sq (Real.exp _),
      ← Real.exp_add, ← two_mul]
  have hle (w : ℂ) : Real.exp (2 * u w) * ‖(D.map fun a ↦ w - a).prod‖ ^ 2 ≤ 1 := by
    rw [← hs]
    exact normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hsol hframe w
  -- Choose a radius `R = 4ᵏ`, `k ≤ m`, whose annulus `R ≤ |z - a| < 4 R` is free of zeros.
  obtain ⟨k, hk, hann⟩ := exists_le_card_forall_not_mem_annulus D z
  have h := norm_fderiv_le_localBound_mul hu hΔ hbc hle (z₀ := z) (R := 4 ^ k)
    (one_le_pow₀ (by norm_num)) fun a ha h ↦ hann a ha ⟨h.1, by rw [pow_succ, mul_comm]; exact h.2⟩
  rw [funext hs, ← exp_mul_norm_eq_norm_sectionValue hg z]
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun j ↦ localBound (Multiset.card D) (4 ^ j))
    (fun j _ ↦ localBound_nonneg _ (one_le_pow₀ (by norm_num)))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) (by positivity))

/-- **Uniform bound on the gradient of `|α|²`.** For every degree `m` there is a constant `K ≥ 0`
such that every smooth plane vortex with the degree-`m` end framing satisfies `|∇ |α|²| ≤ K` on
the whole plane. -/
theorem exists_norm_fderiv_normSq_le (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ z, ‖fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) z‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_norm_fderiv_normSq_le_mul_norm_sectionValue m
  refine ⟨K, hK, fun x hx hsol hframe z ↦ (h x hx hsol hframe z).trans ?_⟩
  have hs := normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hsol hframe z
  rw [← sq_norm_sectionValue] at hs
  exact mul_le_of_le_one_right hK ((sq_le_one_iff₀ (norm_nonneg _)).1 hs)

/-- **Uniform bound on the covariant derivative.** For every degree `m` there is a constant
`K ≥ 0` such that every smooth plane vortex with the degree-`m` end framing satisfies
`|d_a α (v)| ≤ K |v|` on the whole plane. -/
theorem exists_norm_covariantDerivative_le (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ z v, ‖covariantDerivative x z v‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_fderiv_normSq_le_mul_norm_sectionValue m
  refine ⟨K, hK, fun x hx hsol hframe z v ↦ ?_⟩
  have hxi (i : Fin 4) : ContDiff ℝ ∞ fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hp (w : ℂ) : DifferentiableAt ℝ (fun w ↦ x w 2) w := (hxi 2).differentiable (by simp) w
  have hq (w : ℂ) : DifferentiableAt ℝ (fun w ↦ x w 3) w := (hxi 3).differentiable (by simp) w
  -- Where `α ≠ 0`, `4 |α|² |d_a α (1)|² = |∇ |α|²|² ≤ 2 K² |α|²`.
  have hne (w : ℂ) (hw : sectionValue x w ≠ 0) : ‖covariantDerivative x w 1‖ ≤ K := by
    have hid := fderiv_normSq_apply_one_sq_add_apply_I_sq (hp w) (hq w) (by simp [hsol w])
      (by simp [hsol w])
    set L := fderiv ℝ (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) w
    have h1 : |L 1| ≤ ‖L‖ := by simpa using L.le_opNorm 1
    have hI : |L I| ≤ ‖L‖ := by simpa using L.le_opNorm I
    have hL := h x hx hsol hframe w
    rw [← sq_norm_sectionValue] at hid
    have hc : ‖covariantDerivative x w 1‖ ^ 2 ≤ K ^ 2 := by
      have hL2 : L 1 ^ 2 + L I ^ 2 ≤ 2 * (K * ‖sectionValue x w‖) ^ 2 := by
        have := sq_le_sq' (neg_le_of_abs_le (h1.trans hL)) (le_of_abs_le (h1.trans hL))
        have := sq_le_sq' (neg_le_of_abs_le (hI.trans hL)) (le_of_abs_le (hI.trans hL))
        linarith
      have h4 : ‖covariantDerivative x w 1‖ ^ 2 * (4 * ‖sectionValue x w‖ ^ 2) ≤
          K ^ 2 * (4 * ‖sectionValue x w‖ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_right h4 (by positivity)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 hc
  -- The zeros of `α` are finite, and `d_a α` is continuous, so the bound extends to them.
  have hcl : IsClosed {w | ‖covariantDerivative x w 1‖ ≤ K} :=
    isClosed_le (continuous_covariantDerivative (hx.of_le (by simp)) 1).norm continuous_const
  obtain ⟨D, hD⟩ := exists_isZeroMultiplicity_sectionValue hx hsol hframe
  obtain ⟨u, -, -, -, g, hg⟩ := exists_framedGaugeGroup_smul_amplitudeField_eq hx hsol hframe hD
  have hzero : {w | sectionValue x w = 0} ⊆ (D.toFinset : Set ℂ) := fun w hw ↦ by
    have hw' : sectionValue x w = 0 := hw
    have := exp_mul_norm_eq_norm_sectionValue hg w
    rw [hw', norm_zero, mul_eq_zero, norm_eq_zero, Multiset.prod_eq_zero_iff,
      Multiset.mem_map] at this
    obtain ⟨a, ha, hwa⟩ := this.resolve_left (Real.exp_pos _).ne'
    rw [sub_eq_zero] at hwa
    simpa [hwa] using ha
  have hdense : Dense {w | sectionValue x w ≠ 0} :=
    (((D.toFinset.finite_toSet.subset hzero).countable).dense_compl ℝ).mono fun w hw ↦ hw
  have hK₁ : ‖covariantDerivative x z 1‖ ≤ K :=
    closure_minimal (fun w hw ↦ hne w hw) hcl (hdense.closure_eq ▸ Set.mem_univ z)
  rw [norm_covariantDerivative_eq_mul_of_equation_eq_zero (hp z) (hq z) (by simp [hsol z])
    (by simp [hsol z]) v, mul_comm K]
  exact mul_le_mul_of_nonneg_left hK₁ (norm_nonneg v)

/-- **Uniform bound on the energy density.** For every degree `m` there is a constant `K ≥ 0` such
that every smooth plane vortex with the degree-`m` end framing has energy density
`|F_a|² + |d_a α|² + (1 - |α|²)²` at most `K` on the whole plane. -/
theorem exists_energyDensity_le (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ z, energyDensity x z ≤ K := by
  obtain ⟨K, -, h⟩ := exists_norm_covariantDerivative_le m
  refine ⟨65 / 64 + 2 * K ^ 2, by positivity, fun x hx hsol hframe z ↦ ?_⟩
  have hxi (i : Fin 4) : ContDiff ℝ ∞ fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hs₁ := normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hsol hframe z
  have hs₀ : 0 ≤ 4 * (x z 2 ^ 2 + x z 3 ^ 2) := by positivity
  refine (energyDensity_le_of_equation_eq_zero (A := 1) (((hxi 2).differentiable (by simp)) z)
    (((hxi 3).differentiable (by simp)) z) (hsol z) (by linarith) (by linarith)
    (by simpa using h x hx hsol hframe z 1)).trans_eq ?_
  ring

end TauCeti.Vortex
