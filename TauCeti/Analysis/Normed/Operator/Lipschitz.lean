/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Lipschitz constants of convergent families of continuous linear maps

A continuous linear map `T` is `‖T‖₊`-Lipschitz (`ContinuousLinearMap.lipschitzWith`). Hence a
family of continuous linear maps which converges in operator norm along a filter is eventually
Lipschitz with a single constant (`Filter.Tendsto.exists_eventually_lipschitzWith_clm`). Applied to
the neighbourhood filter of a point, this says that a continuous family has Lipschitz constants
which are locally uniform in the parameter, the hypothesis of the uniqueness theorems for
differential equations in `TauCeti.Analysis.ODE.Gronwall.Uniqueness`.
-/

public section

open scoped NNReal Topology

/-- A family of continuous linear maps converging in operator norm along a filter is eventually
Lipschitz with a single constant. In particular, for `A` continuous at `x`, or within a set at `x`,
the maps `A x'` have a common Lipschitz constant for `x'` near `x`. -/
theorem Filter.Tendsto.exists_eventually_lipschitzWith_clm
    {ι 𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {l : Filter ι} {A : ι → E →SL[σ] F} {T : E →SL[σ] F} (hA : Tendsto A l (𝓝 T)) :
    ∃ L : ℝ≥0, ∀ᶠ i in l, LipschitzWith L (A i) :=
  ⟨‖T‖₊ + 1, (hA.nnNorm.eventually_lt_const (lt_add_one _)).mono fun i hi ↦
    (A i).lipschitzWith.weaken hi.le⟩
