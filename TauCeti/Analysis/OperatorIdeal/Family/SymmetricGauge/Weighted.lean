/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Carrier
public import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge
public import TauCeti.Analysis.OperatorIdeal.SymmetricGauge.Weighted

/-!
# Operator ideals of weighted symmetric gauges

For an antitone weight `ω : ℕ → ℝ≥0` with `ω 0 = 1`, the weighted symmetric gauge
`TauCeti.SymmetricGauge.weightedGauge` induces an operator-ideal family, Gohberg and Krein's ideal
`S_Π` for the nonincreasing sequence `Π = (ω j)`. Its gauge on a bounded map `T` is the series
`∑ⱼ ω j aⱼ(T)` of weighted approximation numbers, with value `∞` when the series diverges, so
membership in the ideal is summability of the weighted approximation numbers. The gauge is lower
semicontinuous in operator norm, so the normed carriers are complete. A larger weight gives a
larger gauge and hence a smaller ideal.

## Main results

* `TauCeti.SymmetricGauge.opGauge_weightedGauge`: the operator gauge is `∑ⱼ ω j aⱼ(T)`.
* `TauCeti.SymmetricGauge.lowerSemicontinuous_opGauge_weightedGauge`: the operator gauge is lower
  semicontinuous in operator norm.
* `TauCeti.SymmetricGauge.mem_finiteSubmodule_weightedGauge_iff`: membership in the ideal is
  summability of the weighted approximation numbers.
* `TauCeti.SymmetricGauge.operatorIdealFamily_weightedGauge_isComplete`: the normed carriers are
  complete.
* `TauCeti.SymmetricGauge.opGauge_weightedGauge_mono`,
  `TauCeti.SymmetricGauge.finiteSubmodule_weightedGauge_anti`: the operator gauge increases and the
  ideal decreases as the weight grows.

## References

* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Translations of Mathematical Monographs 18, AMS (1969), Chapter III.
-/

public section

open scoped ENNReal NNReal

universe u v w

namespace TauCeti.SymmetricGauge


variable {ω : ℕ → ℝ≥0}

section General

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator gauge of a weighted symmetric gauge is the series `∑ⱼ ω j aⱼ(T)` of weighted
approximation numbers, with value `∞` when it diverges. -/
@[simp]
theorem opGauge_weightedGauge (hω : Antitone ω) (hω0 : ω 0 = 1) (T : E →L[𝕜] F) :
    (weightedGauge ω hω hω0).opGauge T = ∑' j, (ω j : ℝ≥0∞) * T.singularValue j := by
  rw [opGauge_def,
    extend_weightedGauge hω hω0 fun _ _ h ↦ ENNReal.coe_le_coe.2 (T.antitone_singularValue h)]

/-- The operator gauge of a weighted symmetric gauge is lower semicontinuous in the operator-norm
topology. -/
theorem lowerSemicontinuous_opGauge_weightedGauge (hω : Antitone ω) (hω0 : ω 0 = 1) :
    LowerSemicontinuous fun T : E →L[𝕜] F ↦ (weightedGauge ω hω hω0).opGauge T := by
  simp only [opGauge_weightedGauge]
  exact lowerSemicontinuous_tsum fun j ↦
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_coe.comp
        (ContinuousLinearMap.continuous_singularValue j))).lowerSemicontinuous

/-- **The operator gauge of a weighted symmetric gauge is monotone in the weight.** If `ω ≤ ω'`
termwise, then the `ω` operator gauge of every operator is at most its `ω'` operator gauge. -/
theorem opGauge_weightedGauge_mono {ω' : ℕ → ℝ≥0} (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hω' : Antitone ω') (hω0' : ω' 0 = 1) (h : ∀ j, ω j ≤ ω' j) (T : E →L[𝕜] F) :
    (weightedGauge ω hω hω0).opGauge T ≤ (weightedGauge ω' hω' hω0').opGauge T := by
  simp only [opGauge_def]
  exact extend_weightedGauge_mono hω hω0 hω' hω0' h _

end General

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- An operator belongs to the ideal of a weighted symmetric gauge exactly when its weighted
approximation numbers `ω j aⱼ(T)` are summable. -/
theorem mem_finiteSubmodule_weightedGauge_iff (hω : Antitone ω) (hω0 : ω 0 = 1)
    (T : E →L[𝕜] F) :
    T ∈ (((weightedGauge ω hω hω0).operatorIdealFamily 𝕜).operatorGauge E F).finiteSubmodule ↔
      Summable fun j ↦ ω j * T.singularValue j := by
  rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
    operatorIdealFamily_gauge, opGauge_weightedGauge, lt_top_iff_ne_top]
  simp_rw [← ENNReal.coe_mul]
  exact ENNReal.tsum_coe_ne_top_iff_summable

/-- The operator ideal of a weighted symmetric gauge has complete normed carriers. -/
instance operatorIdealFamily_weightedGauge_isComplete (hω : Antitone ω) (hω0 : ω 0 = 1) :
    ((weightedGauge ω hω hω0).operatorIdealFamily.{u, v, w} 𝕜).IsComplete :=
  OperatorIdealFamily.isComplete_of_lowerSemicontinuous fun _ _ _ _ _ _ _ _ ↦ by
    simpa only [operatorIdealFamily_gauge] using lowerSemicontinuous_opGauge_weightedGauge hω hω0

variable (E F) in
/-- **Inclusion of weighted ideals.** If `ω ≤ ω'` termwise, then every operator in the ideal of
the weighted gauge of `ω'` lies in the ideal of the weighted gauge of `ω`. -/
theorem finiteSubmodule_weightedGauge_anti {ω' : ℕ → ℝ≥0} (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hω' : Antitone ω') (hω0' : ω' 0 = 1) (h : ∀ j, ω j ≤ ω' j) :
    (((weightedGauge ω' hω' hω0').operatorIdealFamily 𝕜).operatorGauge E F).finiteSubmodule ≤
      (((weightedGauge ω hω hω0).operatorIdealFamily 𝕜).operatorGauge E F).finiteSubmodule := by
  intro T hT
  rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
    operatorIdealFamily_gauge] at hT ⊢
  exact (opGauge_weightedGauge_mono hω hω0 hω' hω0' h T).trans_lt hT


end TauCeti.SymmetricGauge
