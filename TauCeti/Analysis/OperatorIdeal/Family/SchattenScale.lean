/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# The Schatten scale with the compact endpoint

For an extended exponent `1 ≤ p ≤ ∞`, the **extended Schatten gauge** `‖X‖_p ∈ [0, ∞]` of a
bounded operator `X` between Hilbert spaces (`TauCeti.schattenGauge`) is, for `p < ∞`, the gauge
`(Σ' aₙ(X)^p)^(1/p)` of the Schatten family `TauCeti.OperatorIdealFamily.schatten`, and, for
`p = ∞`, the operator norm when `X` is compact and `∞` otherwise. It is an operator gauge
(`TauCeti.schattenOperatorGauge`): subadditive and absolutely homogeneous, since the compact
operators form a submodule, and it dominates the operator norm. The **Schatten class**
`S_p(E, F)` (`TauCeti.SchattenClass`) is the normed carrier of this gauge; at `p = ∞` its operators
are the compact operators, with the operator norm.

The scale is monotone: `‖X‖_q ≤ ‖X‖_p` for `p ≤ q` (`TauCeti.schattenGauge_le_of_le`). Below `∞`
this is `TauCeti.OperatorIdealFamily.gauge_schatten_le_of_le`; at `q = ∞`, an operator of finite
`p`-gauge has approximation numbers tending to zero, so it is compact, and its operator norm is
at most its `p`-gauge. The gauge is lower semicontinuous for the operator norm
(`TauCeti.lowerSemicontinuous_schattenGauge`; at `p = ∞` because the compact operators are norm
closed), so every Schatten class is a Banach space.

## Main definitions

* `TauCeti.schattenGauge p X`: the extended Schatten `p`-gauge, for `p : ℝ≥0∞` with `1 ≤ p`.
* `TauCeti.schattenOperatorGauge p E F`: the same, as an operator gauge.
* `TauCeti.SchattenClass 𝕜 p E F`: the Schatten class `S_p(E, F)`.

## Main results

* `TauCeti.schattenGauge_of_ne_top`, `TauCeti.schattenGauge_top`: the two cases.
* `TauCeti.mem_finiteSubmodule_schattenOperatorGauge_top_iff`: `S_∞` consists of the compact
  operators.
* `TauCeti.schattenGauge_le_of_le`: monotonicity of the scale.
* `TauCeti.lowerSemicontinuous_schattenGauge`, `TauCeti.completeSpace_schattenClass`: lower
  semicontinuity and completeness.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS, 1969, Chapter III.
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

universe u v w

namespace TauCeti

/-- A finite extended exponent `p ≥ 1` has real value at least `1`. -/
theorem one_le_toReal_of_one_le_of_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    1 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono hp' hp

variable {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

open Classical in
/-- The **extended Schatten gauge** `‖X‖_p` of a bounded operator, for `1 ≤ p ≤ ∞`: for `p < ∞`
the Schatten `p` gauge `(Σ' aₙ(X)^p)^(1/p)` of the approximation numbers, and for `p = ∞` the
operator norm when `X` is compact and `∞` otherwise. -/
def schattenGauge (X : E →L[𝕜] F) : ℝ≥0∞ :=
  if hp' : p = ∞ then (if IsCompactOperator X then ‖X‖ₑ else ∞)
  else (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p.toReal
    (one_le_toReal_of_one_le_of_ne_top hp.out hp')).gauge X

/-- For a finite exponent, the extended Schatten gauge is the gauge of the Schatten family. -/
theorem schattenGauge_of_ne_top (hp' : p ≠ ∞) (X : E →L[𝕜] F) :
    schattenGauge p X = (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p.toReal
      (one_le_toReal_of_one_le_of_ne_top hp.out hp')).gauge X := by
  simp only [schattenGauge, hp', ↓reduceDIte]

/-- For a finite exponent, the extended Schatten gauge is `(Σ' aₙ(X)^p)^(1/p)`. -/
theorem schattenGauge_of_ne_top_eq_tsum (hp' : p ≠ ∞) (X : E →L[𝕜] F) :
    schattenGauge p X =
      (∑' n, (X.singularValue n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [schattenGauge_of_ne_top p hp', OperatorIdealFamily.gauge_schatten]

open Classical in
/-- At `p = ∞` the extended Schatten gauge is the operator norm of a compact operator and `∞`
otherwise. -/
theorem schattenGauge_top (X : E →L[𝕜] F) :
    schattenGauge ∞ X = if IsCompactOperator X then ‖X‖ₑ else ∞ := by
  simp only [schattenGauge, ↓reduceDIte]

/-- The `∞`-gauge of a compact operator is its operator norm. -/
theorem schattenGauge_top_of_isCompactOperator {X : E →L[𝕜] F} (hX : IsCompactOperator X) :
    schattenGauge ∞ X = ‖X‖ₑ := by
  classical
  simp only [schattenGauge_top, hX, ↓reduceIte]

/-- The `∞`-gauge of a non-compact operator is `∞`. -/
theorem schattenGauge_top_of_not_isCompactOperator {X : E →L[𝕜] F}
    (hX : ¬IsCompactOperator X) : schattenGauge ∞ X = ∞ := by
  classical
  simp only [schattenGauge_top, hX, ↓reduceIte]

/-- The extended Schatten gauge dominates the operator norm. -/
theorem enorm_le_schattenGauge (X : E →L[𝕜] F) : ‖X‖ₑ ≤ schattenGauge p X := by
  by_cases hp' : p = ∞
  · subst hp'
    by_cases hX : IsCompactOperator X
    · exact (schattenGauge_top_of_isCompactOperator hX).ge
    · rw [schattenGauge_top_of_not_isCompactOperator hX]
      exact le_top
  · rw [schattenGauge_of_ne_top p hp']
    exact OperatorIdealFamily.enorm_le_gauge _ X

/-- The extended Schatten gauge is subadditive. -/
theorem schattenGauge_add_le (X Y : E →L[𝕜] F) :
    schattenGauge p (X + Y) ≤ schattenGauge p X + schattenGauge p Y := by
  by_cases hp' : p = ∞
  · subst hp'
    by_cases hX : IsCompactOperator X
    · by_cases hY : IsCompactOperator Y
      · have hXY : IsCompactOperator (X + Y) :=
          (compactOperator (RingHom.id 𝕜) E F).add_mem (x := X) (y := Y) hX hY
        rw [schattenGauge_top_of_isCompactOperator hXY, schattenGauge_top_of_isCompactOperator hX,
          schattenGauge_top_of_isCompactOperator hY]
        exact eNorm_add_le X Y
      · rw [schattenGauge_top_of_not_isCompactOperator hY, add_top]
        exact le_top
    · rw [schattenGauge_top_of_not_isCompactOperator hX, top_add]
      exact le_top
  · simp only [schattenGauge_of_ne_top p hp']
    exact OperatorIdealFamily.gauge_add_le _ X Y

/-- The extended Schatten gauge is absolutely homogeneous. -/
theorem schattenGauge_smul (c : 𝕜) (X : E →L[𝕜] F) :
    schattenGauge p (c • X) = ‖c‖ₑ * schattenGauge p X := by
  by_cases hp' : p = ∞
  · subst hp'
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, schattenGauge_top_of_isCompactOperator isCompactOperator_zero]
      simp
    have hiff : IsCompactOperator (c • X) ↔ IsCompactOperator X := by
      refine ⟨fun h ↦ ?_, fun h ↦ (compactOperator (RingHom.id 𝕜) E F).smul_mem (x := X) c h⟩
      have h' := (compactOperator (RingHom.id 𝕜) E F).smul_mem (x := c • X) c⁻¹ h
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'
    by_cases hX : IsCompactOperator X
    · rw [schattenGauge_top_of_isCompactOperator (hiff.2 hX),
        schattenGauge_top_of_isCompactOperator hX, eNorm_smul]
    · have hcX : ¬IsCompactOperator (c • X) := fun h ↦ hX (hiff.1 h)
      rw [schattenGauge_top_of_not_isCompactOperator hcX,
        schattenGauge_top_of_not_isCompactOperator hX, ENNReal.mul_top (eNorm_ne_zero.2 hc)]
  · simp only [schattenGauge_of_ne_top p hp']
    exact OperatorIdealFamily.gauge_smul _ c X

variable (E F) in
/-- The extended Schatten gauge as an operator gauge. -/
@[expose]
def schattenOperatorGauge : OperatorGauge 𝕜 E F where
  toFun := schattenGauge p
  map_add_le' := schattenGauge_add_le p
  map_smul' := schattenGauge_smul p
  enorm_le' := enorm_le_schattenGauge p

@[simp]
theorem schattenOperatorGauge_apply (X : E →L[𝕜] F) :
    schattenOperatorGauge p E F X = schattenGauge p X :=
  rfl

variable (𝕜 E F) in
/-- The **Schatten class** `S_p(E, F)`, for `1 ≤ p ≤ ∞`: the operators of finite extended
Schatten `p`-gauge, normed by the gauge. At `p = ∞` these are the compact operators, with the
operator norm. -/
abbrev SchattenClass : Type _ :=
  (schattenOperatorGauge (𝕜 := 𝕜) p E F).Carrier

/-- An operator lies in `S_∞` exactly when it is compact. -/
theorem mem_finiteSubmodule_schattenOperatorGauge_top_iff (X : E →L[𝕜] F) :
    X ∈ (schattenOperatorGauge ∞ E F).finiteSubmodule ↔ IsCompactOperator X := by
  rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]
  by_cases hX : IsCompactOperator X
  · rw [schattenGauge_top_of_isCompactOperator hX]
    exact iff_of_true eNorm_lt_top hX
  · rw [schattenGauge_top_of_not_isCompactOperator hX]
    exact iff_of_false (lt_irrefl _) hX

omit [CompleteSpace E] in
/-- An operator whose approximation numbers have summable `r`-th powers, for some real
`r > 0`, is compact. -/
theorem isCompactOperator_of_summable_singularValue_rpow {X : E →L[𝕜] F} {r : ℝ} (hr : 0 < r)
    (h : Summable fun n ↦ X.singularValue n ^ r) : IsCompactOperator X := by
  refine ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue ?_
  have h0 := (NNReal.continuousAt_rpow_const (Or.inr (one_div_nonneg.2 hr.le))).tendsto.comp
    (NNReal.tendsto_atTop_zero_of_summable h)
  rw [NNReal.zero_rpow (one_div_ne_zero hr.ne')] at h0
  refine h0.congr fun n ↦ ?_
  simp only [Function.comp_apply, ← NNReal.rpow_mul, mul_one_div_cancel hr.ne', NNReal.rpow_one]

/-- **Monotonicity of the Schatten scale.** For `1 ≤ p ≤ q ≤ ∞`, `‖X‖_q ≤ ‖X‖_p`. -/
theorem schattenGauge_le_of_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) (X : E →L[𝕜] F) :
    schattenGauge q X ≤ schattenGauge p X := by
  by_cases hp' : p = ∞
  · subst hp'
    obtain rfl : q = ∞ := top_le_iff.1 hpq
    exact le_rfl
  by_cases hq' : q = ∞
  · subst hq'
    have hp1 := one_le_toReal_of_one_le_of_ne_top hp.out hp'
    by_cases hfin : schattenGauge p X < ∞
    · have hmem : X ∈ ((OperatorIdealFamily.schatten.{u, v, w} 𝕜 p.toReal hp1).operatorGauge E
          F).finiteSubmodule := by
        rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
          ← schattenGauge_of_ne_top p hp']
        exact hfin
      have hX := isCompactOperator_of_summable_singularValue_rpow (zero_lt_one.trans_le hp1)
        ((OperatorIdealFamily.mem_finiteSubmodule_schatten_iff _ _ X).1 hmem)
      rw [schattenGauge_top_of_isCompactOperator hX]
      exact enorm_le_schattenGauge p X
    · rw [not_lt_top_iff.1 hfin]
      exact le_top
  · rw [schattenGauge_of_ne_top p hp', schattenGauge_of_ne_top q hq']
    exact OperatorIdealFamily.gauge_schatten_le_of_le _ _ ((ENNReal.toReal_le_toReal hp' hq').2
      hpq) X

/-- The `∞`-gauge is lower semicontinuous for the operator norm: the compact operators form a
closed set, on which the gauge is the continuous operator norm, and it is `∞` off it. -/
theorem lowerSemicontinuous_schattenGauge_top :
    LowerSemicontinuous fun X : E →L[𝕜] F ↦ schattenGauge ∞ X := by
  intro X y hy
  change y < schattenGauge ∞ X at hy
  by_cases hX : IsCompactOperator X
  · rw [schattenGauge_top_of_isCompactOperator hX] at hy
    filter_upwards [(continuous_eNorm.tendsto X).eventually (lt_mem_nhds hy)] with Y hY
    exact hY.trans_le (enorm_le_schattenGauge ∞ Y)
  · have hopen : IsOpen {Y : E →L[𝕜] F | ¬IsCompactOperator Y} :=
      (isClosed_setOfPred_isCompactOperator (M₁ := E) (M₂ := F)).isOpen_compl
    filter_upwards [hopen.mem_nhds hX] with Y hY
    rw [schattenGauge_top_of_not_isCompactOperator hY]
    rw [schattenGauge_top_of_not_isCompactOperator hX] at hy
    exact hy

/-- The extended Schatten gauge is lower semicontinuous for the operator norm. -/
theorem lowerSemicontinuous_schattenGauge :
    LowerSemicontinuous fun X : E →L[𝕜] F ↦ schattenGauge p X := by
  by_cases hp' : p = ∞
  · subst hp'
    exact lowerSemicontinuous_schattenGauge_top
  · simp only [schattenGauge_of_ne_top p hp']
    exact OperatorIdealFamily.lowerSemicontinuous_gauge_schatten _ _

/-- Every Schatten class `S_p(E, F)`, `1 ≤ p ≤ ∞`, is a Banach space. -/
instance completeSpace_schattenClass : CompleteSpace (SchattenClass 𝕜 p E F) :=
  OperatorGauge.completeSpace_carrier_of_lowerSemicontinuous
    (lowerSemicontinuous_schattenGauge p)

end TauCeti
