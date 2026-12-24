/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HamiltonJacobi.Viscosity
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.PDE.Viscosity.Doubling

/-!
# Comparison for `-∂ₜu + H(x, Dₓu) = 0` with bounded continuous solutions

Let `E` be a finite-dimensional real inner product space and `H : E → (E →L[ℝ] ℝ) → ℝ` a
Hamiltonian with the structure conditions
`|H(x, p) - H(y, p)| ≤ ω(‖x - y‖ (1 + ‖p‖))` and `|H(x, p) - H(x, q)| ≤ ω₁(‖p - q‖)`
for functions `ω`, `ω₁` tending to `0` at `0⁺`. If `u` is a viscosity subsolution and `w` a
viscosity supersolution of `-∂ₜu + H(x, Dₓu) = 0` on `(0, T) × E`, both continuous on
`[0, T] × E`, with `u` bounded above and `w` bounded below there, and `u(T, ·) ≤ w(T, ·)`, then
`u ≤ w` on `[0, T] × E`. Two bounded continuous viscosity solutions with the same final values
therefore agree on `[0, T] × E`.

This is the comparison principle behind the uniqueness of the value function of a finite-horizon
optimal control problem as a viscosity solution of its Hamilton–Jacobi–Bellman equation, whose
Hamiltonian satisfies both conditions with linear `ω` and `ω₁`. No uniform continuity of `u` or
`w` is assumed, and the data are given at the final time; nothing is assumed at the initial time.

## Main statements

* `TauCeti.IsHamiltonJacobiViscositySubsolution.le_of_isHamiltonJacobiViscositySupersolution`:
  the comparison principle.
* `TauCeti.IsHamiltonJacobiViscositySolution.eqOn_of_isHamiltonJacobiViscositySolution`:
  uniqueness for the final value problem among bounded continuous viscosity solutions.

## Proof

Suppose `u(t₀, x₀) > w(t₀, x₀)` with `0 < t₀ < T`. For `z = (t, x)` and `z' = (s, y)` with
`t, s ∈ (0, T]`, maximize
`u(t, x) - w(s, y) - (a/2)((t - s)² + ‖x - y‖²) - ε/t - ε/s - λ(‖x‖² + ‖y‖²)`.
The barriers `ε/t` and `ε/s` push the maximizing pair away from the free end `t = 0`, where no
data are given, and the localization `λ‖x‖²` keeps it in a compact set that does not depend on `a`.
On that compact set `u` and `w` are uniformly continuous, which gives
`a ((t - s)² + ‖x - y‖²) → 0` as `a → ∞`, and with the final ordering it keeps the pair away from
`t = T`. Doubling the variables (`TauCeti.IsViscositySubsolution.le_zero_and_zero_le_of_isLocalMax`)
at the pair then gives
`ε/t² + ε/s² ≤ H(y, p - 2λy) - H(x, p + 2λx)` with `p = a⟪x - y, ·⟫`. The left side is at least
`2ε/T²`. The condition on `ω₁` makes the shifts by `2λx` and `2λy` small once `λ` is small, since
`λ‖x‖²` is bounded; the condition on `ω` makes `H(y, p) - H(x, p)` small once `a` is large, since
`‖x - y‖ (1 + ‖p‖) = ‖x - y‖ + a‖x - y‖²`. This is a contradiction, so `u ≤ w` on `(0, T] × E`,
and continuity extends it to `t = 0`.

The localization `λ‖x‖²` replaces the logarithmic penalty `λ log(1 + ‖x‖²)` of Calder: its
gradient `2λx` is not bounded, but it is small where `λ‖x‖²` is bounded, which is all the
estimate on `ω₁` needs.

## Provenance

The organization of the proof (a private doubling penalty with its explicit derivative, and the
contact inequality obtained from `TauCeti.IsViscositySubsolution.le_zero_and_zero_le_of_isLocalMax`)
follows `TauCeti.Analysis.PDE.HamiltonJacobi.Comparison.Autonomous`, which is adapted from PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/FiniteHorizon/Autonomous.lean`, Apache-2.0.

## References

* J. Calder, *Lecture notes on viscosity solutions*, University of Minnesota, version of
  30 July 2024, Theorem 6.4, Theorem 6.6 and Corollary 6.7 (for `uₜ + H(Du, x) = 0` with an
  initial condition, which is this statement after the change of time `t ↦ T - t`).
* M. G. Crandall and P.-L. Lions, *Viscosity solutions of Hamilton–Jacobi equations*, Trans.
  Amer. Math. Soc. 277 (1983), 1–42.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.2, Theorem 1.
-/

public section

namespace TauCeti

open Set Filter Metric ContinuousLinearMap
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The doubling penalty -/

/-- The doubling penalty: for `z = (t, x)` and `z' = (s, y)`, the separation
`(a/2)((t - s)² + ‖x - y‖²)`, the barriers `ε/t + ε/s` at the initial time and the localization
`λ(‖x‖² + ‖y‖²)`. -/
private noncomputable def penalty (a ε l : ℝ) (z z' : ℝ × E) : ℝ :=
  a / 2 * ((z.1 - z'.1) ^ 2 + ‖z.2 - z'.2‖ ^ 2) + ε / z.1 + ε / z'.1 +
    l * (‖z.2‖ ^ 2 + ‖z'.2‖ ^ 2)

private theorem penalty_comm (a ε l : ℝ) (z z' : ℝ × E) :
    penalty a ε l z z' = penalty a ε l z' z := by
  simp only [penalty, norm_sub_rev z.2]
  ring

/-! ### Estimates at a maximizing pair -/

private theorem penalty_nonneg {a ε l : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hl : 0 ≤ l) {z z' : ℝ × E}
    (ht : 0 < z.1) (hs : 0 < z'.1) : 0 ≤ penalty a ε l z z' := by
  unfold penalty
  positivity

/-- Where the penalized difference is positive, each term of the penalty is below a bound `M` on
`u z - w z'`. -/
private theorem penalty_terms_lt {u w : ℝ × E → ℝ} {a ε l M : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hl : 0 ≤ l) {z z' : ℝ × E} (ht : 0 < z.1) (hs : 0 < z'.1) (hM : u z - w z' < M)
    (hpos : 0 < u z - w z' - penalty a ε l z z') :
    a / 2 * ((z.1 - z'.1) ^ 2 + ‖z.2 - z'.2‖ ^ 2) < M ∧ ε / z.1 < M ∧ ε / z'.1 < M ∧
      l * ‖z.2‖ ^ 2 < M ∧ l * ‖z'.2‖ ^ 2 < M := by
  unfold penalty at hpos
  have h₁ : 0 ≤ a / 2 * ((z.1 - z'.1) ^ 2 + ‖z.2 - z'.2‖ ^ 2) := by positivity
  have h₂ : 0 ≤ ε / z.1 := by positivity
  have h₃ : 0 ≤ ε / z'.1 := by positivity
  have h₄ : 0 ≤ l * ‖z.2‖ ^ 2 := by positivity
  have h₅ : 0 ≤ l * ‖z'.2‖ ^ 2 := by positivity
  rw [mul_add] at hpos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The compact set `[ε/M, T] × closedBall 0 (M/λ + 1)` in which the penalized difference is
positive. -/
private theorem mem_Icc_prod_closedBall {ε l M T : ℝ} (hl : 0 < l) (hM : 0 < M) {z : ℝ × E}
    (ht : 0 < z.1) (htT : z.1 ≤ T) (hε : ε / z.1 < M) (hx : l * ‖z.2‖ ^ 2 < M) :
    z ∈ Icc (ε / M) T ×ˢ closedBall (0 : E) (M / l + 1) := by
  refine ⟨⟨?_, htT⟩, ?_⟩
  · rw [div_le_iff₀ hM]
    rw [div_lt_iff₀ ht] at hε
    linarith
  · rw [mem_closedBall_zero_iff, ← sub_le_iff_le_add, le_div_iff₀ hl]
    nlinarith [mul_nonneg hl.le (sq_nonneg (‖z.2‖ - 1 / 2))]

/-! ### Maximizing pairs -/

/-- The penalized difference has a maximum over pairs of points of `(0, T] × E`, attained in a
compact set that depends on `ε`, `λ` and the bound `M` but not on `a`, as soon as it is positive
somewhere. -/
private theorem exists_forall_le_penalized [ProperSpace E] {u w : ℝ × E → ℝ} {T M a ε l : ℝ}
    (huc : ContinuousOn u (Icc 0 T ×ˢ univ)) (hwc : ContinuousOn w (Icc 0 T ×ˢ univ))
    (hM : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ z' ∈ Icc 0 T ×ˢ (univ : Set E), u z - w z' < M)
    (ha : 0 ≤ a) (hε : 0 < ε) (hl : 0 < l) {z₀ : ℝ × E} (hz₀ : z₀ ∈ Ioc 0 T ×ˢ (univ : Set E))
    (hpos : 0 < u z₀ - w z₀ - penalty a ε l z₀ z₀) :
    ∃ z ∈ Icc (ε / M) T ×ˢ closedBall (0 : E) (M / l + 1),
      ∃ z' ∈ Icc (ε / M) T ×ˢ closedBall (0 : E) (M / l + 1),
        ∀ q ∈ (Ioc 0 T ×ˢ (univ : Set E)) ×ˢ (Ioc 0 T ×ˢ (univ : Set E)),
          u q.1 - w q.2 - penalty a ε l q.1 q.2 ≤ u z - w z' - penalty a ε l z z' := by
  set K := Icc (ε / M) T ×ˢ closedBall (0 : E) (M / l + 1)
  set Φ : (ℝ × E) × (ℝ × E) → ℝ := fun q ↦ u q.1 - w q.2 - penalty a ε l q.1 q.2
  have hS (z : ℝ × E) (hz : z ∈ Ioc 0 T ×ˢ (univ : Set E)) : z ∈ Icc 0 T ×ˢ (univ : Set E) :=
    ⟨Ioc_subset_Icc_self hz.1, trivial⟩
  have hMpos : 0 < M := lt_of_le_of_lt (by linarith [penalty_nonneg ha hε.le hl.le hz₀.1.1 hz₀.1.1])
    (hM z₀ (hS z₀ hz₀) z₀ (hS z₀ hz₀))
  have hKS {z : ℝ × E} (hz : z ∈ K) : z ∈ Icc 0 T ×ˢ (univ : Set E) :=
    ⟨⟨(div_pos hε hMpos).le.trans hz.1.1, hz.1.2⟩, trivial⟩
  have hDK (q) (hq : q ∈ (Ioc 0 T ×ˢ (univ : Set E)) ×ˢ (Ioc 0 T ×ˢ (univ : Set E)))
      (h : 0 < Φ q) : q ∈ K ×ˢ K := by
    obtain ⟨-, h₁, h₂, h₃, h₄⟩ :=
      penalty_terms_lt ha hε.le hl.le hq.1.1.1 hq.2.1.1 (hM _ (hS _ hq.1) _ (hS _ hq.2)) h
    exact ⟨mem_Icc_prod_closedBall hl hMpos hq.1.1.1 hq.1.1.2 h₁ h₃,
      mem_Icc_prod_closedBall hl hMpos hq.2.1.1 hq.2.1.2 h₂ h₄⟩
  have hK : IsCompact (K ×ˢ K) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod
      (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hcont : ContinuousOn Φ (K ×ˢ K) := by
    refine ((huc.comp continuousOn_fst fun q (hq : q ∈ K ×ˢ K) ↦ hKS hq.1).sub
      (hwc.comp continuousOn_snd fun q (hq : q ∈ K ×ˢ K) ↦ hKS hq.2)).sub fun q hq ↦ ?_
    have h₁ : q.1.1 ≠ 0 := ((div_pos hε hMpos).trans_le hq.1.1.1).ne'
    have h₂ : q.2.1 ≠ 0 := ((div_pos hε hMpos).trans_le hq.2.1.1).ne'
    refine ContinuousAt.continuousWithinAt ?_
    unfold penalty
    fun_prop (disch := assumption)
  have hq₀ : (z₀, z₀) ∈ K ×ˢ K := hDK _ ⟨hz₀, hz₀⟩ hpos
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨_, hq₀⟩ hcont
  refine ⟨q.1, hq.1, q.2, hq.2, fun q' hq' ↦ ?_⟩
  by_cases h : 0 < Φ q'
  · exact hmax (hDK q' hq' h)
  · exact (not_lt.1 h).trans (hpos.le.trans (hmax hq₀))

/-- At a maximizing pair `(z, z')` of the penalized difference over a set `D × D`, the separation
`a ((t - s)² + ‖x - y‖²)` is bounded by the oscillations of `u` and `w` between `z` and `z'`. -/
private theorem mul_sq_add_sq_le {u w : ℝ × E → ℝ} {a ε l : ℝ} {D : Set (ℝ × E)} {z z' : ℝ × E}
    (hz : z ∈ D) (hz' : z' ∈ D)
    (hmax : ∀ q ∈ D ×ˢ D, u q.1 - w q.2 - penalty a ε l q.1 q.2 ≤ u z - w z' - penalty a ε l z z') :
    a * ((z.1 - z'.1) ^ 2 + ‖z.2 - z'.2‖ ^ 2) ≤ u z - u z' + (w z - w z') := by
  have h₁ := hmax (z, z) ⟨hz, hz⟩
  have h₂ := hmax (z', z') ⟨hz', hz'⟩
  simp only [penalty, sub_self, norm_zero] at h₁ h₂ ⊢
  linarith

private theorem dist_lt_of_sq_add_sq_lt {z z' : ℝ × E} {c : ℝ} (hc : 0 < c)
    (h : (z.1 - z'.1) ^ 2 + ‖z.2 - z'.2‖ ^ 2 < c ^ 2) : dist z z' < c := by
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  refine max_lt (abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ‖z.2 - z'.2‖]) hc.le)
    (lt_of_pow_lt_pow_left₀ 2 hc.le (by nlinarith [sq_nonneg (z.1 - z'.1)]))

/-- **The final time.** A maximizing pair `(z, z')` over `((0, T] × E)²` of the penalized
difference, at which `u(z) - w(z')` exceeds the oscillations of `u` and `w` between `z` and `z'`,
lies in `((0, T) × E)²` when `u(T, ·) ≤ w(T, ·)`, so it is a local maximum there. -/
private theorem isLocalMax_penalized_of_forall_le {u w : ℝ × E → ℝ} {T a ε l γ : ℝ}
    (hT : ∀ x, u (T, x) ≤ w (T, x)) {z z' : ℝ × E} (hz : z ∈ Ioc 0 T ×ˢ (univ : Set E))
    (hz' : z' ∈ Ioc 0 T ×ˢ (univ : Set E))
    (hmax : ∀ q ∈ (Ioc 0 T ×ˢ (univ : Set E)) ×ˢ (Ioc 0 T ×ˢ (univ : Set E)),
      u q.1 - w q.2 - penalty a ε l q.1 q.2 ≤ u z - w z' - penalty a ε l z z')
    (hγ : γ ≤ u z - w z') (hu : |u z - u z'| < γ) (hw : |w z - w z'| < γ) :
    z ∈ Ioo 0 T ×ˢ (univ : Set E) ∧ z' ∈ Ioo 0 T ×ˢ (univ : Set E) ∧
      IsLocalMax (fun q : (ℝ × E) × (ℝ × E) ↦ u q.1 - w q.2 - penalty a ε l q.1 q.2) (z, z') := by
  have hzT : z.1 < T := hz.1.2.lt_of_ne fun h ↦ by
    linarith [(Prod.ext h.symm rfl : (T, z.2) = z) ▸ hT z.2, abs_lt.1 hw]
  have hz'T : z'.1 < T := hz'.1.2.lt_of_ne fun h ↦ by
    linarith [(Prod.ext h.symm rfl : (T, z'.2) = z') ▸ hT z'.2, abs_lt.1 hu]
  have hΩ : IsOpen (Ioo 0 T ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have hzΩ : z ∈ Ioo 0 T ×ˢ (univ : Set E) := ⟨⟨hz.1.1, hzT⟩, trivial⟩
  have hz'Ω : z' ∈ Ioo 0 T ×ˢ (univ : Set E) := ⟨⟨hz'.1.1, hz'T⟩, trivial⟩
  exact ⟨hzΩ, hz'Ω, eventually_of_mem (prod_mem_nhds (hΩ.mem_nhds hzΩ) (hΩ.mem_nhds hz'Ω))
    fun q hq ↦ hmax q
      ⟨⟨Ioo_subset_Ioc_self hq.1.1, trivial⟩, ⟨Ioo_subset_Ioc_self hq.2.1, trivial⟩⟩⟩

/-- **Localization.** Suppose `u(z₀) - w(z₀)` exceeds the penalty at `(z₀, z₀)` by `γ > 0`. Then
for every `r > 0` there are a doubling parameter `a` and a local maximum `(z, z')` of the
penalized difference in `((0, T) × E)²`, away from `t = T` by the final ordering, at which
`λ‖x‖²` and `λ‖y‖²` are below the bound `M` and `‖x - y‖ + a‖x - y‖² < r`. -/
private theorem exists_isLocalMax_penalized [ProperSpace E] {u w : ℝ × E → ℝ} {T M ε l γ r : ℝ}
    (huc : ContinuousOn u (Icc 0 T ×ˢ univ)) (hwc : ContinuousOn w (Icc 0 T ×ˢ univ))
    (hM : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ z' ∈ Icc 0 T ×ˢ (univ : Set E), u z - w z' < M)
    (hT : ∀ x, u (T, x) ≤ w (T, x)) (hε : 0 < ε) (hl : 0 < l) (hγ : 0 < γ) (hr : 0 < r)
    {z₀ : ℝ × E} (hz₀ : z₀ ∈ Ioc 0 T ×ˢ (univ : Set E))
    (hgap : γ + 2 * (ε / z₀.1) + 2 * (l * ‖z₀.2‖ ^ 2) ≤ u z₀ - w z₀) :
    ∃ a > 0, ∃ z z' : ℝ × E, z ∈ Ioo 0 T ×ˢ (univ : Set E) ∧ z' ∈ Ioo 0 T ×ˢ (univ : Set E) ∧
      l * ‖z.2‖ ^ 2 < M ∧ l * ‖z'.2‖ ^ 2 < M ∧ ‖z.2 - z'.2‖ + a * ‖z.2 - z'.2‖ ^ 2 < r ∧
      IsLocalMax (fun q : (ℝ × E) × (ℝ × E) ↦ u q.1 - w q.2 - penalty a ε l q.1 q.2) (z, z') := by
  have hz₀S : z₀ ∈ Icc 0 T ×ˢ (univ : Set E) := ⟨Ioc_subset_Icc_self hz₀.1, trivial⟩
  have hMpos : 0 < M := by
    linarith [hM z₀ hz₀S z₀ hz₀S, div_nonneg hε.le hz₀.1.1.le,
      mul_nonneg hl.le (sq_nonneg ‖z₀.2‖)]
  -- Uniform continuity of `u` and `w` on the compact set where maximizing pairs lie.
  set K := Icc (ε / M) T ×ˢ closedBall (0 : E) (M / l + 1)
  have hD {z : ℝ × E} (hz : z ∈ K) : z ∈ Ioc 0 T ×ˢ (univ : Set E) :=
    ⟨⟨(div_pos hε hMpos).trans_le hz.1.1, hz.1.2⟩, trivial⟩
  have hKS : K ⊆ Icc 0 T ×ˢ univ := fun z hz ↦ ⟨Ioc_subset_Icc_self (hD hz).1, trivial⟩
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  set η := min (γ / 2) (r / 4)
  obtain ⟨ρu, hρu, hu'⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (huc.mono hKS)) η (by positivity)
  obtain ⟨ρw, hρw, hw'⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hwc.mono hKS)) η (by positivity)
  -- The doubling parameter `a`, large enough that the maximizing pair is `c`-close.
  set c := min (min ρu ρw) (r / 2)
  have hc : 0 < c := by positivity
  set a := 2 * M / c ^ 2 + 1
  have ha : 0 < a := by positivity
  have hac : 2 * M < a * c ^ 2 := by
    rw [add_mul, div_mul_cancel₀ _ (pow_pos hc 2).ne']; linarith [pow_pos hc 2]
  have hpen₀ : penalty a ε l z₀ z₀ = 2 * (ε / z₀.1) + 2 * (l * ‖z₀.2‖ ^ 2) := by
    simp only [penalty, sub_self, norm_zero]
    ring
  obtain ⟨z, hzK, z', hz'K, hmax⟩ := exists_forall_le_penalized huc hwc hM ha.le hε hl hz₀
    (by linarith)
  have hΦ := hmax (z₀, z₀) ⟨hz₀, hz₀⟩
  have hpen := penalty_nonneg ha.le hε.le hl.le (hD hzK).1.1 (hD hz'K).1.1
  obtain ⟨hsep, -, -, hlx, hly⟩ := penalty_terms_lt ha.le hε.le hl.le (hD hzK).1.1 (hD hz'K).1.1
    (hM z (hKS hzK) z' (hKS hz'K)) (by linarith)
  have hQ : (z.1 - z'.1) ^ 2 + ‖z.2 - z'.2‖ ^ 2 < c ^ 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  have hdist := dist_lt_of_sq_add_sq_lt hc hQ
  have hu'' := hu' z hzK z' hz'K (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hw'' := hw' z hzK z' hz'K (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq] at hu'' hw''
  have hsep' := mul_sq_add_sq_le (hD hzK) (hD hz'K) hmax
  have hxy : ‖z.2 - z'.2‖ < r / 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    ((by nlinarith [sq_nonneg (z.1 - z'.1)] : ‖z.2 - z'.2‖ ^ 2 < c ^ 2).trans_le
      (pow_le_pow_left₀ hc.le (min_le_right _ _) 2))
  have hηγ : η < γ := (min_le_left _ _).trans_lt (half_lt_self hγ)
  obtain ⟨hzΩ, hz'Ω, hloc⟩ := isLocalMax_penalized_of_forall_le hT (hD hzK) (hD hz'K) hmax
    (by linarith) (hu''.trans hηγ) (hw''.trans hηγ)
  exact ⟨a, ha, z, z', hzΩ, hz'Ω, hlx, hly,
    by nlinarith [sq_nonneg (z.1 - z'.1), abs_lt.1 hu'', abs_lt.1 hw'',
      min_le_right (γ / 2) (r / 4)],
    hloc⟩

/-! ### The structure conditions as uniform estimates -/

/-- A bound `|f i| ≤ ω(d i)` by a function `ω` tending to `0` at `0⁺`, with `f i = 0` where
`d i = 0`, makes `|f i|` uniformly small where `d i` is small. -/
private theorem exists_pos_forall_abs_lt {ι : Type*} {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    {f d : ι → ℝ} (hf : ∀ i, |f i| ≤ ω (d i)) (hd : ∀ i, 0 ≤ d i) (hd₀ : ∀ i, d i = 0 → f i = 0)
    {θ : ℝ} (hθ : 0 < θ) : ∃ r > 0, ∀ i, d i < r → |f i| < θ := by
  obtain ⟨r, hr, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hω θ hθ
  refine ⟨r, hr, fun i hi ↦ ?_⟩
  rcases (hd i).eq_or_lt with h₀ | hpos
  · simpa [hd₀ i h₀.symm] using hθ
  have := h hpos (by rwa [Real.dist_eq, sub_zero, abs_of_pos hpos])
  rw [Real.dist_eq, sub_zero] at this
  exact (hf i).trans_lt ((le_abs_self _).trans_lt this)

variable [InnerProductSpace ℝ E]

/-! ### Derivatives of the penalty -/

/-- The derivative of the doubling penalty in its first argument. -/
private noncomputable def penaltyDeriv (a ε l : ℝ) (z z' : ℝ × E) : ℝ × E →L[ℝ] ℝ :=
  (a * (z.1 - z'.1) - ε / z.1 ^ 2) • fst ℝ ℝ E +
    (innerSL ℝ (a • (z.2 - z'.2) + (2 * l) • z.2)).comp (snd ℝ ℝ E)

private theorem hasFDerivAt_penalty (a ε l : ℝ) {z : ℝ × E} (z' : ℝ × E) (hz : z.1 ≠ 0) :
    HasFDerivAt (fun q ↦ penalty a ε l q z') (penaltyDeriv a ε l z z') z := by
  have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const z'.1).pow 2
  have h₂ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const z'.2).norm_sq
  have h₃ := ((hasDerivAt_inv hz).const_mul ε).comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h₄ := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq
  have h := ((((h₁.add h₂).const_mul (a / 2)).add h₃).add_const (ε / z'.1)).add
    ((h₄.add_const (‖z'.2‖ ^ 2)).const_mul l)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  · ext v
    · simp [penaltyDeriv]
      ring
    · simp [penaltyDeriv, real_inner_comm]
      ring
  · simp only [penalty, Pi.add_apply, Function.comp_apply, div_eq_mul_inv]

private theorem contDiffAt_penalty (a ε l : ℝ) {z : ℝ × E} (z' : ℝ × E) (hz : z.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun q ↦ penalty a ε l q z') z := by
  unfold penalty
  have : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ε / q.1) z := contDiffAt_const.div (by fun_prop) hz
  have h₂ : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ‖q.2 - z'.2‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z (by fun_prop)
  have h₄ : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ‖q.2‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z (by fun_prop)
  fun_prop

private theorem penaltyDeriv_apply_one_zero (a ε l : ℝ) (z z' : ℝ × E) :
    penaltyDeriv a ε l z z' (1, 0) = a * (z.1 - z'.1) - ε / z.1 ^ 2 := by
  simp [penaltyDeriv]

private theorem penaltyDeriv_comp_inr (a ε l : ℝ) (z z' : ℝ × E) :
    (penaltyDeriv a ε l z z').comp (inr ℝ ℝ E) = innerSL ℝ (a • (z.2 - z'.2) + (2 * l) • z.2) := by
  ext v
  simp [penaltyDeriv]

/-- At a local maximum of `u(z) - w(z') - penalty(z, z')` with `z, z'` in the open set `Ω` of
positive times, the viscosity inequalities of a subsolution `u` and a supersolution `w` combine
into a bound on the barrier terms by a difference of values of `H`. -/
private theorem doubling_contact {H : E → (E →L[ℝ] ℝ) → ℝ} {Ω : Set (ℝ × E)} {u w : ℝ × E → ℝ}
    (hu : IsViscositySubsolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (inr ℝ ℝ E))) Ω u)
    (hw : IsViscositySupersolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (inr ℝ ℝ E))) Ω w)
    {a ε l : ℝ} {z z' : ℝ × E} (hz : z ∈ Ω) (hz' : z' ∈ Ω) (ht : z.1 ≠ 0) (hs : z'.1 ≠ 0)
    (hmax : IsLocalMax (fun q : (ℝ × E) × (ℝ × E) ↦ u q.1 - w q.2 - penalty a ε l q.1 q.2)
      (z, z')) :
    ε / z.1 ^ 2 + ε / z'.1 ^ 2 ≤
      H z'.2 (innerSL ℝ (a • (z.2 - z'.2) - (2 * l) • z'.2)) -
        H z.2 (innerSL ℝ (a • (z.2 - z'.2) + (2 * l) • z.2)) := by
  have hswap : penalty a ε l z = fun q ↦ penalty a ε l q z :=
    funext fun q ↦ penalty_comm a ε l z q
  have hΨ : ContDiffAt ℝ 1 (penalty a ε l z) z' := by
    rw [hswap]; exact contDiffAt_penalty a ε l z hs
  obtain ⟨hsub, hsup⟩ :=
    hu.le_zero_and_zero_le_of_isLocalMax hw hz hz' (contDiffAt_penalty a ε l z' ht) hΨ hmax
  rw [(hasFDerivAt_penalty a ε l z' ht).fderiv, penaltyDeriv_apply_one_zero,
    penaltyDeriv_comp_inr] at hsub
  rw [hswap, (hasFDerivAt_penalty a ε l z hs).fderiv, neg_apply, penaltyDeriv_apply_one_zero,
    neg_comp, penaltyDeriv_comp_inr, ← map_neg,
    show -(a • (z'.2 - z.2) + (2 * l) • z'.2) = a • (z.2 - z'.2) - (2 * l) • z'.2 by
      module] at hsup
  linarith

/-- A localization `λ` small with respect to `r` moves a momentum by less than `r` at points
where `λ‖x‖²` is below `M`. -/
private theorem norm_two_mul_smul_lt {l M r : ℝ} {x : E} (hl : 0 < l) (hr : 0 < r)
    (hlM : l ≤ r ^ 2 / (16 * M)) (hx : l * ‖x‖ ^ 2 < M) : ‖(2 * l) • x‖ < r := by
  have hM : 0 < M := lt_of_le_of_lt (by positivity) hx
  rw [le_div_iff₀ (by positivity)] at hlM
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 hr.le
  nlinarith [mul_lt_mul_of_pos_left hx (show 0 < 4 * l by positivity)]

/-- At a maximizing pair the difference of the two values of `H` in the doubling inequality is
small: the shifts of the momentum by the localization are controlled by `ω₁`, and the change of
the state by `ω`. -/
private theorem hamiltonian_sub_hamiltonian_lt {H : E → (E →L[ℝ] ℝ) → ℝ} {θ r₀ r₁ a l M : ℝ}
    (hH₀ : ∀ x y p, ‖x - y‖ * (1 + ‖p‖) < r₀ → |H x p - H y p| < θ)
    (hH₁ : ∀ x p q, ‖p - q‖ < r₁ → |H x p - H x q| < θ) (ha : 0 ≤ a) (hl : 0 < l)
    (hr₁ : 0 < r₁) (hlM : l ≤ r₁ ^ 2 / (16 * M)) {x y : E} (hx : l * ‖x‖ ^ 2 < M)
    (hy : l * ‖y‖ ^ 2 < M) (hxy : ‖x - y‖ + a * ‖x - y‖ ^ 2 < r₀) :
    H y (innerSL ℝ (a • (x - y) - (2 * l) • y)) - H x (innerSL ℝ (a • (x - y) + (2 * l) • x)) <
      3 * θ := by
  set p := innerSL ℝ (a • (x - y))
  have h₁ := hH₁ x (innerSL ℝ (a • (x - y) + (2 * l) • x)) p (by
    rw [← map_sub, add_sub_cancel_left, innerSL_apply_norm]
    exact norm_two_mul_smul_lt hl hr₁ hlM hx)
  have h₂ := hH₁ y (innerSL ℝ (a • (x - y) - (2 * l) • y)) p (by
    rw [← map_sub, sub_sub_cancel_left, innerSL_apply_norm, norm_neg]
    exact norm_two_mul_smul_lt hl hr₁ hlM hy)
  have h₀ := hH₀ x y p (by
    rw [innerSL_apply_norm, norm_smul, Real.norm_of_nonneg ha]
    linarith)
  linarith [abs_lt.1 h₀, abs_lt.1 h₁, abs_lt.1 h₂]

/-! ### The comparison principle -/

/-- The comparison principle on `(0, T] × E`, for the general viscosity predicates. -/
private theorem le_of_mem_Ioc [FiniteDimensional ℝ E] {H : E → (E →L[ℝ] ℝ) → ℝ} {ω ω₁ : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) (hω₁ : Tendsto ω₁ (𝓝[>] 0) (𝓝 0))
    (hHx : ∀ x y p, |H x p - H y p| ≤ ω (‖x - y‖ * (1 + ‖p‖)))
    (hHp : ∀ x p q, |H x p - H x q| ≤ ω₁ ‖p - q‖) {T M : ℝ} {u w : ℝ × E → ℝ}
    (hu : IsViscositySubsolution (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (inr ℝ ℝ E)))
      (Ioo 0 T ×ˢ univ) u)
    (hw : IsViscositySupersolution (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (inr ℝ ℝ E)))
      (Ioo 0 T ×ˢ univ) w)
    (huc : ContinuousOn u (Icc 0 T ×ˢ univ)) (hwc : ContinuousOn w (Icc 0 T ×ˢ univ))
    (hM : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ z' ∈ Icc 0 T ×ˢ (univ : Set E), u z - w z' < M)
    (hT : ∀ x, u (T, x) ≤ w (T, x)) {z₀ : ℝ × E} (hz₀ : z₀ ∈ Ioc 0 T ×ˢ (univ : Set E)) :
    u z₀ ≤ w z₀ := by
  by_contra! hlt
  -- The gap `δ`, the barrier `ε` and the resulting strictness `θ = ε / T²`.
  set δ := u z₀ - w z₀
  have hδ : 0 < δ := sub_pos.2 hlt
  have ht₀ : 0 < z₀.1 := hz₀.1.1
  have hMpos : 0 < M := hδ.trans (hM z₀ ⟨Ioc_subset_Icc_self hz₀.1, trivial⟩ z₀
    ⟨Ioc_subset_Icc_self hz₀.1, trivial⟩)
  set ε := δ * z₀.1 / 8
  have hε : 0 < ε := by positivity
  have hε₀ : ε / z₀.1 = δ / 8 := by simp only [ε]; field_simp
  set θ := ε / T ^ 2
  have hθ : 0 < θ := div_pos hε (pow_pos (ht₀.trans_le hz₀.1.2) 2)
  -- Moduli for `ω` and `ω₁` at the scale `θ / 3`.
  obtain ⟨r₀, hr₀, hH₀⟩ := exists_pos_forall_abs_lt hω
    (f := fun i : E × E × (E →L[ℝ] ℝ) ↦ H i.1 i.2.2 - H i.2.1 i.2.2)
    (fun i ↦ hHx i.1 i.2.1 i.2.2) (fun _ ↦ by positivity)
    (fun i h ↦ by
      rw [mul_eq_zero, norm_eq_zero, sub_eq_zero] at h
      rcases h with h | h
      · simp [h]
      · linarith [norm_nonneg i.2.2]) (div_pos hθ three_pos)
  obtain ⟨r₁, hr₁, hH₁⟩ := exists_pos_forall_abs_lt hω₁
    (f := fun i : E × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) ↦ H i.1 i.2.1 - H i.1 i.2.2)
    (fun i ↦ hHp i.1 i.2.1 i.2.2) (fun _ ↦ norm_nonneg _)
    (fun i h ↦ by simp [sub_eq_zero.1 (norm_eq_zero.1 h)]) (div_pos hθ three_pos)
  -- The localization `λ`, small for `ω₁` and for the penalty at `z₀`.
  set l := min (r₁ ^ 2 / (16 * M)) (δ / (8 * (‖z₀.2‖ ^ 2 + 1)))
  have hl : 0 < l := by positivity
  have hlz₀ : l * ‖z₀.2‖ ^ 2 ≤ δ / 8 := by
    have h := (le_div_iff₀ (by positivity)).1 (min_le_right (r₁ ^ 2 / (16 * M))
      (δ / (8 * (‖z₀.2‖ ^ 2 + 1))))
    nlinarith
  -- A maximizing pair, and the doubling inequality there.
  obtain ⟨a, ha, z, z', hz, hz', hlx, hly, hxy, hmax⟩ := exists_isLocalMax_penalized huc hwc hM hT
    hε hl (half_pos hδ) hr₀ hz₀ (by linarith)
  have hcontact := doubling_contact hu hw hz hz' hz.1.1.ne' hz'.1.1.ne' hmax
  have hHsub := hamiltonian_sub_hamiltonian_lt (fun x y p ↦ hH₀ (x, y, p))
    (fun x p q ↦ hH₁ (x, p, q)) ha.le hl hr₁ (min_le_left _ _) hlx hly hxy
  have htime (t : ℝ) (ht : 0 < t) (htT : t ≤ T) : θ ≤ ε / t ^ 2 :=
    div_le_div_of_nonneg_left hε.le (by positivity) (pow_le_pow_left₀ ht.le htT 2)
  linarith [htime _ hz.1.1 hz.1.2.le, htime _ hz'.1.1 hz'.1.2.le]

namespace IsHamiltonJacobiViscositySubsolution

/-- **Comparison for `-∂ₜu + H(x, Dₓu) = 0`** with a final condition. Let `E` be a
finite-dimensional real inner product space and `H : E → (E →L[ℝ] ℝ) → ℝ` with
`|H(x, p) - H(y, p)| ≤ ω(‖x - y‖ (1 + ‖p‖))` and `|H(x, p) - H(x, q)| ≤ ω₁(‖p - q‖)` for functions
`ω`, `ω₁` tending to `0` at `0⁺`. If `u` is a viscosity subsolution and `w` a viscosity
supersolution of `-∂ₜu + H(x, Dₓu) = 0` on `(0, T) × E`, both continuous on `[0, T] × E`, with `u`
bounded above and `w` bounded below there, and `u(T, x) ≤ w(T, x)` for every `x`, then `u ≤ w` on
`[0, T] × E`. -/
theorem le_of_isHamiltonJacobiViscositySupersolution [FiniteDimensional ℝ E]
    {H : E → (E →L[ℝ] ℝ) → ℝ} {ω ω₁ : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hω₁ : Tendsto ω₁ (𝓝[>] 0) (𝓝 0)) (hHx : ∀ x y p, |H x p - H y p| ≤ ω (‖x - y‖ * (1 + ‖p‖)))
    (hHp : ∀ x p q, |H x p - H x q| ≤ ω₁ ‖p - q‖) {T : ℝ} {u w : ℝ × E → ℝ}
    (hu : IsHamiltonJacobiViscositySubsolution H (Ioo 0 T ×ˢ univ) u)
    (hw : IsHamiltonJacobiViscositySupersolution H (Ioo 0 T ×ˢ univ) w)
    (huc : ContinuousOn u (Icc 0 T ×ˢ univ)) (hwc : ContinuousOn w (Icc 0 T ×ˢ univ))
    (hub : BddAbove (u '' (Icc 0 T ×ˢ univ))) (hwb : BddBelow (w '' (Icc 0 T ×ˢ univ)))
    (hT : ∀ x, u (T, x) ≤ w (T, x)) {z : ℝ × E} (hz : z ∈ Icc 0 T ×ˢ (univ : Set E)) :
    u z ≤ w z := by
  obtain ⟨Cu, hCu⟩ := hub
  obtain ⟨Cw, hCw⟩ := hwb
  have hM : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ z' ∈ Icc 0 T ×ˢ (univ : Set E),
      u z - w z' < Cu - Cw + 1 := fun z hz z' hz' ↦ by
    linarith [hCu (mem_image_of_mem u hz), hCw (mem_image_of_mem w hz')]
  have hIoc : ∀ z ∈ Ioc 0 T ×ˢ (univ : Set E), u z ≤ w z := fun _ ↦
    le_of_mem_Ioc hω hω₁ hHx hHp hu.isViscositySubsolution hw.isViscositySupersolution huc hwc
      hM hT
  rcases hz.1.2.eq_or_lt with h | hzT
  · rw [show z = (T, z.2) from Prod.ext h rfl]
    exact hT z.2
  have hcl : closure (Ioc 0 T ×ˢ (univ : Set E)) = Icc 0 T ×ˢ univ := by
    rw [closure_prod_eq, closure_Ioc (hz.1.1.trans_lt hzT).ne, closure_univ]
  exact le_on_closure hIoc (hcl ▸ huc) (hcl ▸ hwc) (hcl ▸ hz)

end IsHamiltonJacobiViscositySubsolution

namespace IsHamiltonJacobiViscositySolution

/-- **Uniqueness for `-∂ₜu + H(x, Dₓu) = 0`** with a final condition, among viscosity solutions
that are bounded and continuous on `[0, T] × E`, for a Hamiltonian satisfying the structure
conditions of
`TauCeti.IsHamiltonJacobiViscositySubsolution.le_of_isHamiltonJacobiViscositySupersolution`. -/
theorem eqOn_of_isHamiltonJacobiViscositySolution [FiniteDimensional ℝ E]
    {H : E → (E →L[ℝ] ℝ) → ℝ} {ω ω₁ : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hω₁ : Tendsto ω₁ (𝓝[>] 0) (𝓝 0)) (hHx : ∀ x y p, |H x p - H y p| ≤ ω (‖x - y‖ * (1 + ‖p‖)))
    (hHp : ∀ x p q, |H x p - H x q| ≤ ω₁ ‖p - q‖) {T : ℝ} {u w : ℝ × E → ℝ}
    (hu : IsHamiltonJacobiViscositySolution H (Ioo 0 T ×ˢ univ) u)
    (hw : IsHamiltonJacobiViscositySolution H (Ioo 0 T ×ˢ univ) w)
    (huc : ContinuousOn u (Icc 0 T ×ˢ univ)) (hwc : ContinuousOn w (Icc 0 T ×ˢ univ))
    (hub : Bornology.IsBounded (u '' (Icc 0 T ×ˢ univ)))
    (hwb : Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)))
    (hT : ∀ x, u (T, x) = w (T, x)) : EqOn u w (Icc 0 T ×ˢ univ) := fun _ hz ↦
  le_antisymm
    (hu.toIsHamiltonJacobiViscositySubsolution.le_of_isHamiltonJacobiViscositySupersolution hω
      hω₁ hHx hHp hw.toIsHamiltonJacobiViscositySupersolution huc hwc hub.bddAbove hwb.bddBelow
      (fun x ↦ (hT x).le) hz)
    (hw.toIsHamiltonJacobiViscositySubsolution.le_of_isHamiltonJacobiViscositySupersolution hω
      hω₁ hHx hHp hu.toIsHamiltonJacobiViscositySupersolution hwc huc hwb.bddAbove hub.bddBelow
      (fun x ↦ (hT x).ge) hz)

end IsHamiltonJacobiViscositySolution

end TauCeti
