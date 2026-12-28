/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Excursion.Vervaat
import TauCeti.Probability.BrownianMotion.Excursion.Marginal

/-!
# Examples: consequences of Vervaat's theorem

Let `b` be a Brownian bridge and `V b` its Vervaat transform, a normalized excursion by Vervaat's
theorem.

* At time `1 / 2`, `V b` has the density `(8 √2 / √π) x² exp (-2x²)` on `(0, ∞)`.
* The mean of `V b` at time `s` is `2 √(2 s (1 - s) / π)`, while `b` is centred.
-/

public section

open ContinuousMap MeasureTheory Set TauCeti unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)} {P : Measure Ω}

/-- The law of the Vervaat transform of a Brownian bridge at time `1 / 2`, seen as a law on
`Fin 1 → ℝ`. -/
example (hb : IsBrownianBridge b P) :
    P.map (fun ω (_ : Fin 1) ↦ vervaat (b ω) half) =
      (volume.restrict (univ.pi fun _ ↦ Ioi 0)).withDensity fun x ↦
        ENNReal.ofReal (8 * √2 / √Real.pi * x 0 ^ 2 * Real.exp (-2 * x 0 ^ 2)) := by
  rw [isNormalizedExcursion_iff.1 hb.isNormalizedExcursion_vervaat 0 (fun _ ↦ half)
    (Subsingleton.strictMono (α := Fin 1) _) (by simp) (by norm_num)]
  congr 1 with x
  have hx : (fun _ ↦ x 0) = x := funext fun i ↦ congrArg x (Subsingleton.elim (α := Fin 1) _ _)
  rw [← excursionDensity_half, coe_half, hx]

/-- At every time `s`, the Vervaat transform of a Brownian bridge has the mean
`2 √(2 s (1 - s) / π)`, which is positive for `0 < s < 1`, while the bridge is centred. -/
example (hb : IsBrownianBridge b P) (s : I) :
    ∫ ω, vervaat (b ω) s ∂P = 2 * √(2 * (s * (1 - s)) / Real.pi) ∧ ∫ ω, b ω s ∂P = 0 :=
  ⟨hb.isNormalizedExcursion_vervaat.integral_eval s, hb.2.1 s⟩
