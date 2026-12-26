/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Exponential convergence to a stationary cylinder along an end

Let `ω` be a symplectic form on a finite-dimensional real vector space `V`, `G` a time-dependent
Hamiltonian on `V` and `x` an orbit of `G`, that is, a solution of `x' = X_{G(t)}(x)`. This file
defines what it means for a map `u : ℝ × ℝ → V`, read in a chart `ψ` of an end, to converge to the
stationary cylinder `(s, t) ↦ x(t)` in `C¹` at an exponential rate
(`TauCeti.SymplecticForm.ConvergesExpAlong`). Floer cylinders converge in this way at nondegenerate
orbits (`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay`); here the convergence is a
hypothesis on `u`, which need not solve any equation.

* The loops of the map converge uniformly, with slice defects tending to zero
  (`TauCeti.SymplecticForm.ConvergesExpAlong.tendstoUniformlyOn_and_sliceDefect`).
* The map and the stationary cylinder satisfy the decay bounds of the gluing theorems with one
  constant (`TauCeti.SymplecticForm.ConvergesExpAlong.exists_norm_sub_le_and_stationary`).
* Convergence only depends on the map far out on the end
  (`TauCeti.SymplecticForm.ConvergesExpAlong.congr`), and an end that is an orbit beyond some height
  converges (`TauCeti.SymplecticForm.convergesExpAlong_of_eq_orbit`). So once the stationary
  cylinder is glued into one end, the glued map still converges on every end.
-/

public section

noncomputable section

open Function Filter Set
open scoped Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A map `u` converges along the chart `ψ` of an end, to `x` in `C¹` at an exponential rate, for
the end Hamiltonian `G` and the symplectic form `ω`: `‖u(ψ(s, t)) - x(t)‖` and the distance from
`d(u ∘ ψ)(s, t)` to the linear map `(σ, τ) ↦ τ X_{G(t)}(x(t))` are at most `C e^{-κ s}` for
`t ∈ [0, 1]` and all large `s`.

The predicate is meant for an orbit `x` of `G`, that is, a solution of `x' = X_{G(t)}(x)`: then
`(σ, τ) ↦ τ X_{G(t)}(x(t))` is the derivative of the stationary cylinder `(s, t) ↦ x(t)`. The
definition itself does not require `x` to be an orbit, nor to be periodic. -/
def ConvergesExpAlong (ω : SymplecticForm V) (ψ : ℝ × ℝ → ℝ × ℝ) (G : ℝ → V → ℝ)
    (x : ℝ → V) (u : ℝ × ℝ → V) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧
    (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ ψ) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s))) ∧
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ ψ) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * Real.exp (-(κ * s))

/-- The defining bounds of `ConvergesExpAlong`. -/
theorem convergesExpAlong_iff {ω : SymplecticForm V} {ψ : ℝ × ℝ → ℝ × ℝ} {G : ℝ → V → ℝ}
    {x : ℝ → V} {u : ℝ × ℝ → V} :
    ω.ConvergesExpAlong ψ G x u ↔ ∃ C κ : ℝ, 0 < κ ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ ψ) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s))) ∧
      ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (u ∘ ψ) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * Real.exp (-(κ * s)) :=
  .rfl

/-- The constant `C` in the bounds of `ConvergesExpAlong` can be taken nonnegative. -/
theorem ConvergesExpAlong.exists_nonneg {ω : SymplecticForm V} {ψ : ℝ × ℝ → ℝ × ℝ}
    {G : ℝ → V → ℝ} {x : ℝ → V} {u : ℝ × ℝ → V} (hu : ω.ConvergesExpAlong ψ G x u) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ ψ) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s))) ∧
      ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (u ∘ ψ) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * Real.exp (-(κ * s)) := by
  obtain ⟨C, κ, hκ, h₁, h₂⟩ := convergesExpAlong_iff.1 hu
  have hC (s : ℝ) : C * Real.exp (-(κ * s)) ≤ max C 0 * Real.exp (-(κ * s)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  exact ⟨max C 0, κ, le_max_right _ _, hκ, h₁.mono fun s hs t ht ↦ (hs t ht).trans (hC s),
    h₂.mono fun s hs t ht ↦ (hs t ht).trans (hC s)⟩

/-- **The decay bounds for gluing the stationary cylinder.** If `u` converges exponentially along
`ψ` to an orbit `x` of `G`, then for one constant `C` and one rate `κ > 0`, the map `u ∘ ψ` is
`C e^{-κ s}`-close in `C¹` to the stationary cylinder `(s, t) ↦ x(t)` for large `s`, and the
stationary cylinder is `C e^{κ s}`-close in `C¹` to itself: the decay hypotheses of the gluing
theorems for `u` and the stationary cylinder over `x`. -/
theorem ConvergesExpAlong.exists_norm_sub_le_and_stationary {ω : SymplecticForm V}
    {ψ : ℝ × ℝ → ℝ × ℝ} {G : ℝ → V → ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}
    (hu : ω.ConvergesExpAlong ψ G x u)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t) :
    ∃ C κ : ℝ, 0 < κ ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ ψ) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (u ∘ ψ) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * Real.exp (-(κ * s))) ∧
      (∀ s t : ℝ, ‖(fun ζ : ℝ × ℝ ↦ x ζ.2) (s, t) - x t‖ ≤ C * Real.exp (κ * s)) ∧
      ∀ s t : ℝ, ‖fderiv ℝ (fun ζ : ℝ × ℝ ↦ x ζ.2) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤
          C * Real.exp (κ * s) := by
  obtain ⟨C, κ, hC, hκ, h₁, h₂⟩ := hu.exists_nonneg
  refine ⟨C, κ, hκ, h₁, h₂, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · rw [sub_self, norm_zero]
    positivity
  · rw [((hx t).hasFDerivAt_comp_snd (z := (s, t))).fderiv, sub_self, norm_zero]
    positivity

/-- **Exponential convergence gives uniform convergence of the loops.** If `u` converges
exponentially along `ψ` to an orbit `x` of `G`, whose Hamiltonian vector field is jointly
continuous, then the loops `u(ψ(s, ·))` converge uniformly to `x` on `[0, 1]` as `s → ∞`, and their
slice defects tend uniformly to zero. -/
theorem ConvergesExpAlong.tendstoUniformlyOn_and_sliceDefect {ω : SymplecticForm V}
    {ψ : ℝ × ℝ → ℝ × ℝ} {G : ℝ → V → ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}
    (hu : ω.ConvergesExpAlong ψ G x u)
    (hG : Continuous (uncurry fun t ↦ ω.hamiltonianVectorField (G t)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t) :
    TendstoUniformlyOn (fun s t ↦ (u ∘ ψ) (s, t)) x atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (G t)) (u ∘ ψ)
      (s, t)) 0 atTop (Icc 0 1) := by
  obtain ⟨C, κ, hκ, h₁, h₂⟩ := convergesExpAlong_iff.1 hu
  exact tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le hG hx
    (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) h₁ h₂

/-- **Convergence only depends on the map far out on the end.** If `w' ∘ ψ` agrees with `w ∘ ψ`
near every point `(s, t)` with `s > S`, and `w` converges exponentially along `ψ`, so does `w'`. -/
theorem ConvergesExpAlong.congr {ω : SymplecticForm V} {ψ : ℝ × ℝ → ℝ × ℝ} {G : ℝ → V → ℝ}
    {x : ℝ → V} {w w' : ℝ × ℝ → V} (hw : ω.ConvergesExpAlong ψ G x w) {S : ℝ}
    (heq : ∀ ζ : ℝ × ℝ, S < ζ.1 → w' ∘ ψ =ᶠ[𝓝 ζ] w ∘ ψ) : ω.ConvergesExpAlong ψ G x w' := by
  obtain ⟨C, κ, hκ, h₁, h₂⟩ := hw
  refine ⟨C, κ, hκ, ?_, ?_⟩
  · filter_upwards [h₁, eventually_gt_atTop S] with s hs hsS t ht
    rw [(heq (s, t) hsS).eq_of_nhds]
    exact hs t ht
  · filter_upwards [h₂, eventually_gt_atTop S] with s hs hsS t ht
    rw [(heq (s, t) hsS).fderiv_eq]
    exact hs t ht

/-- **An end that is an orbit converges.** If `w ∘ ψ` is the stationary cylinder over an orbit `x`
of `G` beyond the height `S`, then `w` converges exponentially to `x` along `ψ`. -/
theorem convergesExpAlong_of_eq_orbit {ω : SymplecticForm V} {ψ : ℝ × ℝ → ℝ × ℝ}
    {G : ℝ → V → ℝ} {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    {w : ℝ × ℝ → V} {S : ℝ} (hw : ∀ ζ : ℝ × ℝ, S < ζ.1 → w (ψ ζ) = x ζ.2) :
    ω.ConvergesExpAlong ψ G x w := by
  refine ⟨0, 1, one_pos, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop S] with s hs t _
    rw [Function.comp_apply, hw (s, t) hs]
    simp
  · filter_upwards [eventually_gt_atTop S] with s hs t _
    have heq : w ∘ ψ =ᶠ[𝓝 (s, t)] fun ζ : ℝ × ℝ ↦ x ζ.2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (s, t) ∈ {ζ : ℝ × ℝ | S < ζ.1} from hs)] with ζ hζ using hw ζ hζ
    rw [heq.fderiv_eq, ((hx t).hasFDerivAt_comp_snd (z := (s, t))).fderiv]
    simp

end TauCeti.SymplecticForm
