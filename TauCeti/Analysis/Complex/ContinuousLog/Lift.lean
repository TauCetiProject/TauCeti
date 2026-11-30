/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous logarithms on a topological space: local form, uniqueness and existence

A continuous logarithm of `g : X → ℂ` is a continuous `L : X → ℂ` with `exp ∘ L = g`. This file
records facts about such lifts along `Complex.exp` which need no analytic structure on `X`: the
first two hold on an arbitrary topological space, and the third on a simply connected, locally
path connected one.

## Main statements

* `TauCeti.eventuallyEq_add_log_div_exp`: along a filter on which `L` tends to `c`, `L` is
  eventually `c` plus the principal logarithm of `g / exp c`. For the neighbourhood filter of a
  point of continuity, this says that a continuous logarithm is locally a translate of the
  principal logarithm.
* `ContinuousOn.eqOn_of_eqOn_exp_comp`: on a preconnected set, a continuous lift along
  `Complex.exp` is determined by its value at one point.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **A continuous logarithm is locally a translate of the principal logarithm.** If `L` tends to
`c` along `l` and `exp ∘ L` is eventually `g` there, then `L` is eventually `c` plus the principal
logarithm of `g / exp c`: `L x - c` eventually lies in the strip of height `2 π` on which that
branch inverts `Complex.exp`. For `l = 𝓝 x₀` and `c = L x₀` the hypothesis on `L` is continuity
at `x₀`. -/
theorem eventuallyEq_add_log_div_exp {X : Type*} {l : Filter X} {L g : X → ℂ} {c : ℂ}
    (hL : Tendsto L l (𝓝 c)) (hEq : ∀ᶠ x in l, Complex.exp (L x) = g x) :
    L =ᶠ[l] fun x => c + Complex.log (g x / Complex.exp c) := by
  -- `L x - c` eventually lies in the strip where the branch based at `c` inverts `exp`.
  have hstrip : ∀ᶠ x in l, |(L x - c).im| < Real.pi :=
    (((continuous_abs.comp Complex.continuous_im).comp (continuous_sub_right c)).tendsto c).comp hL
      |>.eventually (Iio_mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [hstrip, hEq] with x hx hgx
  rw [← hgx, ← Complex.exp_sub,
    Complex.log_exp (by linarith [(abs_lt.mp hx).1]) (abs_lt.mp hx).2.le]
  ring

/-- **Uniqueness of continuous branches of the logarithm.** On a preconnected set `s`, two
continuous maps `L₁, L₂ : X → ℂ` whose compositions with `Complex.exp` agree on `s` and that agree
at one point `x₀ ∈ s` agree throughout `s`. -/
theorem _root_.ContinuousOn.eqOn_of_eqOn_exp_comp {X : Type*} [TopologicalSpace X] {s : Set X}
    {L₁ L₂ : X → ℂ} (hL₁ : ContinuousOn L₁ s) (hL₂ : ContinuousOn L₂ s) (hs : IsPreconnected s)
    (heq : EqOn (Complex.exp ∘ L₁) (Complex.exp ∘ L₂) s) {x₀ : X} (hx₀ : x₀ ∈ s)
    (hx₀_eq : L₁ x₀ = L₂ x₀) : EqOn L₁ L₂ s :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hs hL₁ hL₂ (fun _ hx ↦ Subtype.ext (heq hx))
    hx₀ hx₀_eq

/-- **Continuous logarithms on simply connected spaces.** A nowhere-vanishing continuous function
on a simply connected, locally path connected space has a unique continuous logarithm with
principal value at `x₀`, since `Complex.exp` is a covering map of `{0}ᶜ`. -/
theorem _root_.Continuous.existsUnique_continuousMap_exp_comp_eq {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {f : X → ℂ} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) (x₀ : X) :
    ∃! w : C(X, ℂ), w x₀ = Complex.log (f x₀) ∧ Complex.exp ∘ w = f :=
  Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ (Complex.exp_log (h0 x₀))
    fun x ↦ h0 x

end TauCeti
