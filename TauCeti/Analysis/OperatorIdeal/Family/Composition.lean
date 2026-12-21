/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Carrier

/-!
# Composition on normed operator ideals

The ideal inequality makes postcomposition continuous for the gauge norm.
In particular, one can compose a trace-norm integral on the left by a bounded operator.
-/

public section

open scoped ENNReal

universe u v w

namespace TauCeti.OperatorIdealFamily

variable {𝕜 : Type u} [RCLike 𝕜] (Φ : OperatorIdealFamily.{u, v, w} 𝕜)
  {E : Type v} {F G : Type w}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Postcomposition by a bounded operator on the normed carriers of an operator ideal. -/
noncomputable def compLeft (L : F →L[𝕜] G) :
    (Φ.operatorGauge E F).Carrier →L[𝕜] (Φ.operatorGauge E G).Carrier :=
  let f := (ContinuousLinearMap.compL 𝕜 E F G L ∘L OperatorGauge.Carrier.toContinuousLinearMapL
    (Φ.operatorGauge E F)).toLinearMap.liftOperatorGaugeCarrier
    (g := Φ.operatorGauge E G) fun A ↦ by
      simpa using comp_left_mem_finiteSubmodule L A.mem_finiteSubmodule
  f.mkContinuous ‖L‖ fun A ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (norm_nonneg L)]
    simpa [f, ofReal_norm] using Φ.gauge_comp_left_le L A.toContinuousLinearMap

@[simp] theorem toContinuousLinearMap_compLeft (L : F →L[𝕜] G)
    (A : (Φ.operatorGauge E F).Carrier) :
    (Φ.compLeft L A).toContinuousLinearMap = L ∘L A.toContinuousLinearMap := by
  simp [compLeft, LinearMap.mkContinuous_apply]

theorem norm_compLeft_le (L : F →L[𝕜] G) :
    ‖Φ.compLeft (E := E) L‖ ≤ ‖L‖ := by
  unfold compLeft
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

end TauCeti.OperatorIdealFamily
