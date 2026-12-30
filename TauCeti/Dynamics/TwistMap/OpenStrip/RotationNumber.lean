/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Circle.RotationNumber.Displacement
public import TauCeti.Dynamics.TwistMap.OpenStrip.InvariantGraph

/-!
# Rotation numbers of invariant graphs of twist lifts

Let `F` be a twist lift with period `ℓ` on the open strip `ℝ × J` (`TauCeti.IsOpenStripTwistLift`)
and let `{y = ψ(x)}` be an invariant graph of `F` (`TauCeti.IsOpenStripInvariantGraph`). On the
graph `F` acts through the first coordinate `g(x) = F₁(x, ψ(x))`, which is continuous, strictly
increasing and commutes with `x ↦ x + ℓ`. So `x ↦ g(ℓ x) / ℓ` is a lift of a circle homeomorphism
(`TauCeti.IsOpenStripInvariantGraph.circleLift`), and the *rotation number* of the graph is its
translation number (`TauCeti.IsOpenStripInvariantGraph.rotationNumber`). It is the average
displacement along every orbit on the graph, measured in periods: the first coordinates `xₙ` of
`Fⁿ(x, ψ(x))` satisfy `(xₙ - x) / (n ℓ) → ρ`
(`TauCeti.IsOpenStripInvariantGraph.tendsto_rotationNumber`).

The rotation number depends on the lift `F`, not only on the annulus map. It lies strictly between
the integers `m` and `n` exactly when `F` moves every point of the graph to the right by more than
`m` and less than `n` periods (`TauCeti.IsOpenStripInvariantGraph.rotationNumber_mem_Ioo_iff`).

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1,
  Astérisque 103–104, 1983, Chapitre I, 2.4.
-/

public section

noncomputable section

open Filter Function Set Topology

namespace TauCeti.IsOpenStripInvariantGraph

variable {ℓ : ℝ} {J : Set ℝ} {ψ : ℝ → ℝ}

/-- The orbit of a point of an invariant graph stays on the graph, and its first coordinates are
the iterates of `x ↦ (F (x, ψ x)).1`. -/
theorem iterate_apply {F : ℝ × ℝ → ℝ × ℝ} (h : IsOpenStripInvariantGraph ℓ J F ψ) (n : ℕ) (x : ℝ) :
    F^[n] (x, ψ x) =
      ((fun x ↦ (F (x, ψ x)).1)^[n] x, ψ ((fun x ↦ (F (x, ψ x)).1)^[n] x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    exact Prod.ext rfl (h.snd_apply _)

variable {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (h : IsOpenStripInvariantGraph ℓ J F ψ)
  (hF : IsOpenStripTwistLift ℓ J F)

/-- The **circle lift** of an invariant graph of a twist lift: `x ↦ g(ℓ x) / ℓ`, where
`g(x) = F₁(x, ψ(x))` is the map induced on the abscissas of the graph. -/
def circleLift : CircleDeg1Lift :=
  CircleDeg1Lift.ofInjectivePeriod (fun x ↦ (F (x, ψ x)).1) hF.period_pos.ne'
    (h.continuous_fst_apply hF) (h.strictMono_fst_apply hF).injective (h.fst_apply_add_period hF)

@[simp]
theorem circleLift_apply (x : ℝ) : h.circleLift hF x = (F (ℓ * x, ψ (ℓ * x))).1 / ℓ :=
  CircleDeg1Lift.ofInjectivePeriod_apply ..

theorem continuous_circleLift : Continuous (h.circleLift hF) :=
  CircleDeg1Lift.continuous_ofInjectivePeriod ..

/-- The **rotation number** of an invariant graph of a twist lift: the translation number of its
circle lift, the average displacement along the graph measured in periods. -/
def rotationNumber : ℝ :=
  (h.circleLift hF).translationNumber

theorem rotationNumber_def : h.rotationNumber hF = (h.circleLift hF).translationNumber :=
  (rfl)

/-- Along every orbit on an invariant graph, the first coordinates `xₙ` of the iterates
`Fⁿ(x, ψ(x))` satisfy `(xₙ - x) / (n ℓ) → ρ`. -/
theorem tendsto_rotationNumber (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ((F^[n] (x, ψ x)).1 - x) / (n * ℓ)) atTop (𝓝 (h.rotationNumber hF)) := by
  simp only [h.iterate_apply]
  exact CircleDeg1Lift.tendsto_translationNumber_ofInjectivePeriod hF.period_pos.ne'
    (h.continuous_fst_apply hF) (h.strictMono_fst_apply hF).injective (h.fst_apply_add_period hF) x

/-- The rotation number of an invariant graph lies strictly between the integers `m` and `n` exactly
when the twist lift moves every point of the graph by more than `m` and less than `n` periods. -/
theorem rotationNumber_mem_Ioo_iff {m n : ℤ} :
    h.rotationNumber hF ∈ Ioo (m : ℝ) n ↔
      ∀ x, (F (x, ψ x)).1 ∈ Ioo (x + m * ℓ) (x + n * ℓ) :=
  CircleDeg1Lift.translationNumber_ofInjectivePeriod_mem_Ioo_iff hF.period_pos
    (h.continuous_fst_apply hF) (h.strictMono_fst_apply hF).injective (h.fst_apply_add_period hF)

end TauCeti.IsOpenStripInvariantGraph
