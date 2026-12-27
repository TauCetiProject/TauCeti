/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Norming
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.Dual
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance

/-!
# The trace pairing between Schatten classes

For conjugate exponents `p` and `q`, the trace pairing `⟨X, Y⟩ = Tr (X Y)` between `S_p(F, E)` and
`S_q(E, F)` is bounded by `‖X‖_p ‖Y‖_q`, and finite-rank operators `Y` suffice to compute `‖X‖_p`.
Hence `X ↦ Tr (X ·)` embeds `S_p(F, E)` isometrically into the dual of `S_q(E, F)`
(`TauCeti.SchattenClass.tracePairing`), at every conjugate pair including the endpoints `1` and `∞`,
where `S_∞` consists of the compact operators.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 3.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal

namespace TauCeti.SchattenClass

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- The product of elements of conjugate Schatten classes is trace class. -/
theorem comp_mem_finiteSubmodule_traceClass (X : SchattenClass 𝕜 p F E)
    (Y : SchattenClass 𝕜 q E F) :
    X.toContinuousLinearMap ∘L Y.toContinuousLinearMap ∈
      ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule := by
  rw [OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top]
  refine ne_top_of_le_ne_top ?_ (nuclearENorm_comp_le_schattenGauge_mul_schattenGauge p q _ _)
  rw [← enorm_eq_schattenGauge, ← enorm_eq_schattenGauge]
  exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top

/-- The trace pairing `(X, Y) ↦ Tr (X Y)` as a bilinear form. -/
private def tracePairingAux : SchattenClass 𝕜 p F E →ₗ[𝕜] SchattenClass 𝕜 q E F →ₗ[𝕜] 𝕜 :=
  LinearMap.mk₂ 𝕜 (fun X Y ↦ (X.toContinuousLinearMap ∘L Y.toContinuousLinearMap).trace)
    (fun X₁ X₂ Y ↦ by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_add, add_comp, trace_add
        (comp_mem_finiteSubmodule_traceClass p q X₁ Y)
        (comp_mem_finiteSubmodule_traceClass p q X₂ Y)])
    (fun c X Y ↦ by simp)
    (fun X Y₁ Y₂ ↦ by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_add, comp_add, trace_add
        (comp_mem_finiteSubmodule_traceClass p q X Y₁)
        (comp_mem_finiteSubmodule_traceClass p q X Y₂)])
    (fun c X Y ↦ by simp)

private theorem norm_tracePairingAux_le (X : SchattenClass 𝕜 p F E) (Y : SchattenClass 𝕜 q E F) :
    ‖tracePairingAux p q X Y‖ ≤ 1 * ‖X‖ * ‖Y‖ := by
  have h := enorm_trace_comp_le_schattenGauge_mul_schattenGauge p q X.toContinuousLinearMap
    Y.toContinuousLinearMap
  rw [← enorm_eq_schattenGauge, ← enorm_eq_schattenGauge] at h
  rw [one_mul, tracePairingAux, LinearMap.mk₂_apply]
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) h

/-- The trace pairing as a bounded bilinear form. -/
private def tracePairingCLM :
    SchattenClass 𝕜 p F E →L[𝕜] SchattenClass 𝕜 q E F →L[𝕜] 𝕜 :=
  (tracePairingAux p q).mkContinuous₂ 1 (norm_tracePairingAux_le p q)

private theorem tracePairingCLM_apply (X : SchattenClass 𝕜 p F E) (Y : SchattenClass 𝕜 q E F) :
    tracePairingCLM p q X Y = (X.toContinuousLinearMap ∘L Y.toContinuousLinearMap).trace := by
  rw [tracePairingCLM, LinearMap.mkContinuous₂_apply, tracePairingAux, LinearMap.mk₂_apply]

/-- **The trace pairing.** For conjugate exponents `p` and `q`, the map `X ↦ Tr (X ·)` is an
isometric embedding of `S_p(F, E)` into the dual of `S_q(E, F)`. -/
def tracePairing : SchattenClass 𝕜 p F E →ₗᵢ[𝕜] StrongDual 𝕜 (SchattenClass 𝕜 q E F) where
  toLinearMap := (tracePairingCLM p q).toLinearMap
  norm_map' X := by
    rw [ContinuousLinearMap.coe_coe]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun Y ↦ ?_) ?_
    · rw [tracePairingCLM_apply]
      simpa only [one_mul, tracePairingAux, LinearMap.mk₂_apply] using
        norm_tracePairingAux_le p q X Y
    -- Finite-rank operators norm `S_p`.
    rw [← eNorm_le_iff_norm_le, enorm_eq_schattenGauge]
    refine (schattenGauge_le_iff_enorm_trace_comp_le p q fun h ↦ ?_).2 fun B ⟨k, hB⟩ ↦ ?_
    · subst h
      exact (schattenGauge_top_lt_top_iff _).1 (by simpa using X.gauge_lt_top)
    · let Y : SchattenClass 𝕜 q E F :=
        ⟨B, mem_finiteSubmodule_schattenOperatorGauge_of_rank_le q hB⟩
      have h := (tracePairingCLM p q X).le_opENorm Y
      rwa [tracePairingCLM_apply, enorm_eq_schattenGauge q Y] at h

/-- The trace pairing of `X` and `Y` is `Tr (X Y)`. -/
@[simp]
theorem tracePairing_apply (X : SchattenClass 𝕜 p F E) (Y : SchattenClass 𝕜 q E F) :
    tracePairing p q X Y = (X.toContinuousLinearMap ∘L Y.toContinuousLinearMap).trace :=
  tracePairingCLM_apply p q X Y

end TauCeti.SchattenClass
