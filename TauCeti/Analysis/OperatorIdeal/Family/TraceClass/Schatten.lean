/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

/-!
# The trace class as the first Schatten class

The normed trace-class carrier and the Schatten class at exponent one have the
same underlying operators with equal gauges. The isometric equivalence below
transports maps between the two descriptions.
-/

public section

noncomputable section

namespace TauCeti

open OperatorIdealFamily

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The identity on operators, from the trace class with nuclear norm to Schatten class one. -/
def traceClassEquivSchattenClass :
    ((traceClass 𝕜).operatorGauge E F).Carrier ≃ₗᵢ[𝕜] SchattenClass 𝕜 1 E F where
  toFun T := ⟨T.toContinuousLinearMap, by
    simpa only [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply,
      schattenGauge_one, operatorGauge_apply, gauge_traceClass] using T.gauge_lt_top⟩
  invFun T := ⟨T.toContinuousLinearMap, by
    simpa only [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, gauge_traceClass,
      schattenOperatorGauge_apply, schattenGauge_one] using T.gauge_lt_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' T := by
    rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
      schattenOperatorGauge_apply, schattenGauge_one, operatorGauge_apply, gauge_traceClass]
    rfl

@[simp]
theorem toContinuousLinearMap_traceClassEquivSchattenClass
    (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    (traceClassEquivSchattenClass 𝕜 E F T).toContinuousLinearMap = T.toContinuousLinearMap :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_traceClassEquivSchattenClass_symm (T : SchattenClass 𝕜 1 E F) :
    ((traceClassEquivSchattenClass 𝕜 E F).symm T).toContinuousLinearMap = T.toContinuousLinearMap :=
  (rfl)

end TauCeti
