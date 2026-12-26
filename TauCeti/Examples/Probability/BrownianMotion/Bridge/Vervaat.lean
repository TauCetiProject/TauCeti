/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.StepPath
public import TauCeti.Probability.BrownianMotion.Bridge.Vervaat

import TauCeti.Probability.BrownianMotion.Bridge.Minimum

/-!
# Examples: rotated random walks converging to the Vervaat transform of the Brownian bridge

Suppose that rescaled step paths of random walks converge in law to a Brownian bridge `b`, for the
J1 topology. If the increments of each walk are rotated at the first minimum of the walk, then the
rescaled step paths of the new walks converge in law to the Vervaat transform of `b`, which is
almost surely positive on `(0, 1)`. The same holds for Łukasiewicz paths of random words `w` with
`w.sum + 1 = w.length`, rotated at their Vervaat index; the rotated words code plane trees.
-/

public section

open Filter MeasureTheory TauCeti TauCeti.CadlagUnit
open scoped unitInterval

variable {Ω : ℕ → Type*} {_ : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
  [IsProbabilityMeasure P] {b : Ω' → C(I, ℝ)} {B : ℕ → ℝ}

/-- Random walks whose step paths converge to a Brownian bridge, rotated at their first minimum. -/
example (hb : IsBrownianBridge b P) {x : ∀ n, Ω n → List ℝ} {k : ∀ n, Ω n → ℕ}
    (h : TendstoInDistribution
      (fun n ω ↦ unitStepPath (x n ω).length fun j ↦ ((x n ω).take j).sum / B n) atTop
      (fun ω ↦ ofContinuous (b ω)) μ P)
    (hB : ∀ n, 0 ≤ B n)
    (hlt : ∀ n ω, ∀ j < k n ω, ((x n ω).take (k n ω)).sum < ((x n ω).take j).sum)
    (hle : ∀ n ω j, k n ω ≤ j → j ≤ (x n ω).length →
      ((x n ω).take (k n ω)).sum ≤ ((x n ω).take j).sum) :
    TendstoInDistribution
        (fun n ω ↦ unitStepPath (x n ω).length fun j ↦ (((x n ω).rotate (k n ω)).take j).sum / B n)
        atTop (fun ω ↦ ofContinuous (b ω).vervaat) μ P ∧
      ∀ᵐ ω ∂P, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < (b ω).vervaat t :=
  ⟨(h.unitStepPath_sum_take_rotate hB (fun n ↦ .of_forall (hlt n)) (fun n ↦ .of_forall (hle n))
      hb.ae_continuousAt_vervaat_ofContinuous).congr (fun _ ↦ .rfl) hb.ae_vervaat_ofContinuous,
    hb.ae_pos_vervaat⟩

/-- Łukasiewicz paths whose step paths converge to a Brownian bridge. -/
example (hb : IsBrownianBridge b P) {w : ∀ n, Ω n → List ℕ}
    (h : TendstoInDistribution
      (fun n ω ↦ unitStepPath (w n ω).length fun j ↦ ((w n ω).lukasiewiczPath j : ℝ) / B n) atTop
      (fun ω ↦ ofContinuous (b ω)) μ P)
    (hB : ∀ n, 0 ≤ B n) (hw : ∀ n ω, (w n ω).sum + 1 = (w n ω).length) :
    TendstoInDistribution
        (fun n ω ↦ unitStepPath (w n ω).length fun j ↦
          (((w n ω).rotate (w n ω).vervaatIndex).lukasiewiczPath j : ℝ) / B n)
        atTop (fun ω ↦ ofContinuous (b ω).vervaat) μ P ∧
      ∀ n ω, ((w n ω).rotate (w n ω).vervaatIndex).IsForestCode 1 :=
  ⟨(h.unitStepPath_lukasiewiczPath_rotate_vervaatIndex
      (fun n ↦ .of_forall fun ω ↦ Nat.lt_of_succ_le (hw n ω).le) hB
      hb.ae_continuousAt_vervaat_ofContinuous).congr (fun _ ↦ .rfl) hb.ae_vervaat_ofContinuous,
    fun n ω ↦ List.isForestCode_one_rotate_vervaatIndex (hw n ω)⟩
