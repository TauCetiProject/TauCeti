/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.ImplicitFunction.FixedPoint

/-!
# The smooth branch of Runge–Kutta stages

For a Butcher tableau `T` with `s` stages, a field `f : ℝ → E → E` on a real Banach space `E`,
a time `t` and a point `y`, the stage equations
`k i = f (t + c i * h) (y + h • ∑ j, A i j • k j)` have at `h = 0` the unique solution
`k i = f t y`. If `f` is `C^n` at `(t, y)` (for some `n ≥ 1`, finite or analytic), the implicit
function theorem continues this solution to a branch `h ↦ k h` of class `C^n` on an interval
`(-δ, δ)`, and every branch of solutions that is continuous at `0` agrees with it near `0`.

Continuity at `0` cannot be dropped from the uniqueness: for implicit Euler on `f(y) = y²` at
`y = 1`, the stage equation `k = (1 + h k)²` has a second root of size about `1 / h²`.

## Main results

* `TauCeti.ButcherTableau.exists_stageBranch_of_contDiffAt`: existence of a `C^n` branch of
  stage vectors on a ball around `h = 0`, and its uniqueness among the branches continuous at
  `0`, for `f` of class `C^n` at `(t, y)`.
* `TauCeti.ButcherTableau.exists_stageBranch`: the same for `f` of class `C^r` on `ℝ × E`,
  `1 ≤ r`.

## References

* E. Hairer, S. P. Nørsett, G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Theorem II.7.2, p. 206.
-/

public section

open Filter Function Topology
open scoped ContDiff

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {t : ℝ} {y : E}

/-- The stage map `(h, K) ↦ Φ(h, K)` is `C^n` at `(0, K)` when `f` is `C^n` at `(t, y)`. -/
private theorem contDiffAt_stageMap {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n (uncurry f) (t, y))
    (K : Fin s → E) :
    ContDiffAt ℝ n (fun p : ℝ × (Fin s → E) => T.stageMap f t y p.1 p.2) (0, K) := by
  refine contDiffAt_pi.2 fun i => ?_
  have hg : ContDiff ℝ n fun p : ℝ × (Fin s → E) =>
      (t + T.c i * p.1, y + p.1 • ∑ j, T.A i j • p.2 j) := by
    fun_prop
  have hf' : ContDiffAt ℝ n (uncurry f)
      (t + T.c i * ((0 : ℝ), K).1, y + ((0 : ℝ), K).1 • ∑ j, T.A i j • ((0 : ℝ), K).2 j) := by
    simpa using hf
  simp only [stageMap_apply]
  -- `uncurry f ∘ g` unfolds to the stage component `p ↦ f (g p).1 (g p).2`.
  exact hf'.comp (0, K) hg.contDiffAt

/-- **The stage branch.** Let `E` be complete and let `f` be `C^n` at `(t, y)` for some
`n ≠ 0, ∞` (finite order, or analytic). Then there are `δ > 0` and a map `k`, of class `C^n` on
`(-δ, δ)`, whose values solve the stage equations there; every branch `k'` of solutions near `0`
that is continuous at `0` agrees with `k` near `0`. -/
theorem exists_stageBranch_of_contDiffAt [CompleteSpace E] {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hn' : n ≠ ∞) (hf : ContDiffAt ℝ n (uncurry f) (t, y)) :
    ∃ δ > 0, ∃ k : ℝ → Fin s → E, ContDiffOn ℝ n k (Metric.ball 0 δ) ∧
      (∀ h ∈ Metric.ball (0 : ℝ) δ, T.IsStage f t y h (k h)) ∧
      ∀ k' : ℝ → Fin s → E, ContinuousAt k' 0 → (∀ᶠ h in 𝓝 0, T.IsStage f t y h (k' h)) →
        k' =ᶠ[𝓝 0] k := by
  set K₀ : Fin s → E := fun _ => f t y
  set Φ : ℝ × (Fin s → E) → Fin s → E := fun p => T.stageMap f t y p.1 p.2
  have cdΦ : ContDiffAt ℝ n Φ (0, K₀) := T.contDiffAt_stageMap hf K₀
  -- `Φ (0, ·)` is constant, so its partial derivative in `K` vanishes.
  have hinr : fderiv ℝ Φ (0, K₀) ∘L .inr ℝ ℝ (Fin s → E) = 0 := by
    have hconst : Φ ∘ Prod.mk (0 : ℝ) = fun _ => K₀ := by
      ext K i
      simp [Φ, K₀, stageMap_apply]
    have h2 := (cdΦ.differentiableAt hn).hasFDerivAt.comp K₀ (hasFDerivAt_prodMk_right (0 : ℝ) K₀)
    rw [hconst] at h2
    exact h2.unique (hasFDerivAt_const K₀ K₀)
  have hinv : (ContinuousLinearMap.id ℝ (Fin s → E) -
      fderiv ℝ Φ (0, K₀) ∘L .inr ℝ ℝ (Fin s → E)).IsInvertible := by
    rw [hinr, sub_zero]
    exact ⟨.refl ℝ _, ContinuousLinearEquiv.coe_refl⟩
  have hu : Φ (0, K₀) = K₀ := isStage_iff_isFixedPt.1 (isStage_zero_right_iff.2 rfl)
  obtain ⟨ψ, hψ0, hψ, hψeq⟩ := cdΦ.exists_contDiffAt_and_eventually_apply_eq_iff hn hu hinv
  have hψt : Tendsto (fun h => (h, ψ h)) (𝓝 0) (𝓝 ((0 : ℝ), K₀)) := by
    simpa [hψ0] using (continuousAt_id.prodMk (hψ.continuousAt (n := n))).tendsto
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), ContDiffAt ℝ n ψ h ∧ T.IsStage f t y h (ψ h) :=
    (hψ.eventually hn').and
      ((hψt.eventually hψeq).mono fun h hh => isStage_iff_isFixedPt.2 (hh.2 rfl))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨δ, hδ, ψ, fun h hh => (hball h hh).1.contDiffWithinAt,
    fun h hh => (hball h hh).2, fun k' hk' hst => ?_⟩
  have hk'0 : k' 0 = K₀ := isStage_zero_right_iff.1 hst.self_of_nhds
  have htend : Tendsto (fun h => (h, k' h)) (𝓝 0) (𝓝 ((0 : ℝ), K₀)) := by
    rw [← hk'0]
    exact tendsto_id.prodMk_nhds hk'
  filter_upwards [htend.eventually hψeq, hst] with h h1 h2
  exact (h1.1 (isStage_iff_isFixedPt.1 h2)).symm

/-- **The stage branch** for a field `f` of class `C^r` on `ℝ × E`, `1 ≤ r`: for every `t` and
`y` there are `δ > 0` and a `C^r` branch of stage vectors on `(-δ, δ)`, and every branch of
solutions near `0` that is continuous at `0` agrees with it near `0`. -/
theorem exists_stageBranch [CompleteSpace E] {r : ℕ} (hr : 1 ≤ r)
    (hf : ContDiff ℝ r (uncurry f)) (t : ℝ) (y : E) :
    ∃ δ > 0, ∃ k : ℝ → Fin s → E, ContDiffOn ℝ r k (Metric.ball 0 δ) ∧
      (∀ h ∈ Metric.ball (0 : ℝ) δ, T.IsStage f t y h (k h)) ∧
      ∀ k' : ℝ → Fin s → E, ContinuousAt k' 0 → (∀ᶠ h in 𝓝 0, T.IsStage f t y h (k' h)) →
        k' =ᶠ[𝓝 0] k :=
  T.exists_stageBranch_of_contDiffAt (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hr)) (by simp)
    hf.contDiffAt

end ButcherTableau

end TauCeti
