/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Minimum

/-!
# Examples for the minimum of the Brownian bridge

The uniqueness of the minimum time of a Brownian bridge is an almost sure statement: the zero path
has infinitely many minimum times, and its Vervaat transform is zero.

By time reversal, the values of the Vervaat transform of the bridge at the times `t` and `1 - t`
have the same law.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval ContinuousMap TauCeti

/-- The zero path attains its minimum at every time of `[0, 1]`, hence infinitely often. -/
example : {s : I | ∀ t, (0 : C(I, ℝ)) s ≤ (0 : C(I, ℝ)) t}.Infinite := by
  have h : (Set.univ : Set I).Infinite := Set.infinite_univ_iff.2
    (Set.Icc_infinite (zero_lt_one (α := ℝ))).to_subtype
  simpa using h

/-- The Vervaat transform of the zero path is the zero path: without a unique minimum time it need
not be positive on `(0, 1)`. -/
example : vervaat (0 : C(I, ℝ)) = 0 := by
  ext t
  simp [vervaat_def, cyclicShift_apply]

/-- The Vervaat transform of a Brownian bridge has the same one-time marginals at the times `1 - t`
and `t`. -/
example {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)} {P : Measure Ω}
    (hb : IsBrownianBridge b P) (t : I) :
    IdentDistrib (fun ω ↦ vervaat (b ω) (σ t)) (fun ω ↦ vervaat (b ω) t) P P :=
  hb.identDistrib_vervaat_comp_symm.comp (ContinuousMap.measurable_eval t)
