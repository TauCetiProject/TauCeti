/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import TauCeti.Analysis.OperatorIdeal.SymmetricGauge.Lorentz
import TauCeti.Analysis.Asymptotics.Sum.Rpow

/-!
# The Lorentz operator ideals `L^(p,1)`

For a real exponent `p ≥ 1`, the Lorentz family `L^(p,1)` is the operator-ideal family induced by
the Lorentz symmetric gauge. Its gauge on a bounded map `T` between real or complex Hilbert spaces
is

`‖T‖_(p,1) = ∑ⱼ (j + 1) ^ (1 / p - 1) aⱼ(T)`,

with `aⱼ` the zero-based approximation numbers and value `∞` when the series diverges. These ideals
measure the size of commutators in Voiculescu's quasicentral modulus `k_(p,1)` and in his
multiplicity formula for commuting tuples of self-adjoint operators.

From the symmetric-gauge construction the family inherits the triangle inequality, homogeneity,
domination of the operator norm, the two-sided ideal inequality `‖A T B‖_(p,1) ≤ ‖A‖ ‖T‖_(p,1) ‖B‖`,
monotonicity in the approximation numbers, and invariance under adjoints and under composition with
unitaries. Its normed carriers are complete, since the gauge is lower semicontinuous in operator
norm. The weights decrease as `p` grows, so the Lorentz ideals increase with `p`:
`L^(p,1) ⊆ L^(q,1)` for `1 ≤ p ≤ q`. At `p = 1` every weight is `1`, and `L^(1,1)` is the
trace-class family, with the same gauge.

These facts hold for every weighted symmetric gauge: for an antitone weight `ω` with `ω 0 = 1`,
the induced operator gauge is the series `∑ⱼ ω j aⱼ(T)`, membership is summability of the weighted
approximation numbers, and the gauge is lower semicontinuous, so the carriers are complete. The
Lorentz statements specialize these to the weights `(j + 1) ^ (1 / p - 1)`.

A bounded map of rank at most `r` has `‖T‖_(p,1) ≤ p r^(1/p) ‖T‖`: only its first `r` approximation
numbers are nonzero, each is at most `‖T‖`, and `∑_{j=1}^{r} j^(1/p - 1) ≤ p r^(1/p)`.

## Main declarations

* `TauCeti.SymmetricGauge.opGauge_weightedGauge`,
  `TauCeti.SymmetricGauge.mem_finiteSubmodule_weightedGauge_iff`,
  `TauCeti.SymmetricGauge.lowerSemicontinuous_opGauge_weightedGauge`,
  `TauCeti.SymmetricGauge.operatorIdealFamily_weightedGauge_isComplete`: the gauge formula,
  summability criterion, lower semicontinuity and completeness for every weighted gauge.
* `TauCeti.OperatorIdealFamily.lorentz`: the Lorentz operator-ideal family `L^(p,1)`.
* `TauCeti.OperatorIdealFamily.gauge_lorentz`: the gauge is `∑ⱼ (j + 1) ^ (1 / p - 1) aⱼ(T)`.
* `TauCeti.OperatorIdealFamily.mem_finiteSubmodule_lorentz_iff`: membership in `L^(p,1)` is
  summability of the weighted approximation numbers.
* `TauCeti.OperatorIdealFamily.lorentz_isComplete`: the normed carriers are complete.
* `TauCeti.OperatorIdealFamily.gauge_lorentz_le_of_le`,
  `TauCeti.OperatorIdealFamily.finiteSubmodule_lorentz_le_of_le`: the gauges decrease and the
  ideals increase with `p`.
* `TauCeti.OperatorIdealFamily.lorentz_one`: `L^(1,1)` is the trace-class family.
* `TauCeti.OperatorIdealFamily.gauge_lorentz_le_of_rank_le`: `‖T‖_(p,1) ≤ p r^(1/p) ‖T‖` for
  `rank T ≤ r`.
* `TauCeti.SymmetricOperatorIdealFamily.lorentz`: the adjoint-invariant diagonal family.

## References

* D. Voiculescu, *Some results on norm-ideal perturbations of Hilbert space operators*,
  J. Operator Theory 2 (1979), §1.
* A. Connes, *On the spectral characterization of manifolds*, J. Noncommut. Geom. 7 (2013), §9.
* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Translations of Mathematical Monographs 18, AMS (1969), Chapter III.
-/

public section

open scoped ENNReal NNReal

universe u v w

namespace TauCeti

namespace SymmetricGauge

/-! ### Operator gauges of weighted symmetric gauges -/

section Weighted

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

end Weighted

end SymmetricGauge

namespace OperatorIdealFamily

/-- The **Lorentz operator-ideal family** `L^(p,1)` of a real exponent `p ≥ 1`, induced by the
Lorentz symmetric gauge. Its gauge is `∑ⱼ (j + 1) ^ (1 / p - 1) aⱼ(T)` (`gauge_lorentz`). -/
noncomputable def lorentz (𝕜 : Type u) [RCLike 𝕜] (p : ℝ) (hp : 1 ≤ p) :
    OperatorIdealFamily.{u, v, w} 𝕜 :=
  (SymmetricGauge.lorentzGauge p hp).operatorIdealFamily 𝕜

/-- The Lorentz family is the family induced by the Lorentz symmetric gauge. -/
theorem lorentz_def (𝕜 : Type u) [RCLike 𝕜] (p : ℝ) (hp : 1 ≤ p) :
    lorentz.{u, v, w} 𝕜 p hp = (SymmetricGauge.lorentzGauge p hp).operatorIdealFamily 𝕜 := by
  rw [lorentz]

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The Lorentz gauge `‖T‖_(p,1)` is the series `∑ⱼ (j + 1) ^ (1 / p - 1) aⱼ(T)` of weighted
approximation numbers, with value `∞` when it diverges. -/
@[simp]
theorem gauge_lorentz (p : ℝ) (hp : 1 ≤ p) (T : E →L[𝕜] F) :
    (lorentz 𝕜 p hp).gauge T =
      ∑' j : ℕ, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * T.singularValue j := by
  rw [lorentz_def, SymmetricGauge.lorentzGauge_def, SymmetricGauge.operatorIdealFamily_gauge,
    SymmetricGauge.opGauge_weightedGauge]

/-- An operator belongs to the Lorentz ideal `L^(p,1)` exactly when its weighted approximation
numbers `(j + 1) ^ (1 / p - 1) aⱼ(T)` are summable. -/
theorem mem_finiteSubmodule_lorentz_iff (p : ℝ) (hp : 1 ≤ p) (T : E →L[𝕜] F) :
    T ∈ ((lorentz 𝕜 p hp).operatorGauge E F).finiteSubmodule ↔
      Summable fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1) * T.singularValue j := by
  rw [lorentz_def, SymmetricGauge.lorentzGauge_def]
  exact SymmetricGauge.mem_finiteSubmodule_weightedGauge_iff _ _ T

/-- The Lorentz gauge is lower semicontinuous in the operator-norm topology. -/
theorem lowerSemicontinuous_gauge_lorentz (p : ℝ) (hp : 1 ≤ p) :
    LowerSemicontinuous fun T : E →L[𝕜] F ↦ (lorentz 𝕜 p hp).gauge T := by
  simp only [lorentz_def, SymmetricGauge.lorentzGauge_def, SymmetricGauge.operatorIdealFamily_gauge]
  exact SymmetricGauge.lowerSemicontinuous_opGauge_weightedGauge _ _

/-- Every Lorentz ideal `L^(p,1)` has complete normed carriers. -/
instance lorentz_isComplete (p : ℝ) (hp : 1 ≤ p) : (lorentz.{u, v, w} 𝕜 p hp).IsComplete := by
  rw [lorentz_def, SymmetricGauge.lorentzGauge_def]
  infer_instance

/-- **Monotonicity of the Lorentz scale.** For `1 ≤ p ≤ q`, the `L^(q,1)` gauge of an operator is at
most its `L^(p,1)` gauge. -/
theorem gauge_lorentz_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    (T : E →L[𝕜] F) : (lorentz 𝕜 q hq).gauge T ≤ (lorentz 𝕜 p hp).gauge T := by
  simp only [lorentz_def, SymmetricGauge.operatorIdealFamily_gauge, SymmetricGauge.opGauge_def]
  exact SymmetricGauge.extend_lorentzGauge_le_of_le hp hq hpq _

variable (E F) in
/-- **Inclusion of Lorentz ideals.** For `1 ≤ p ≤ q`, every operator in `L^(p,1)` lies in
`L^(q,1)`. -/
theorem finiteSubmodule_lorentz_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q) :
    ((lorentz 𝕜 p hp).operatorGauge E F).finiteSubmodule ≤
      ((lorentz 𝕜 q hq).operatorGauge E F).finiteSubmodule := by
  intro T hT
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hT ⊢
  exact (gauge_lorentz_le_of_le hp hq hpq T).trans_lt hT

variable (𝕜) in
/-- **`L^(1,1)` is the trace class.** The Lorentz family at `p = 1` is the trace-class family, so
their gauges agree. -/
theorem lorentz_one : lorentz.{u, v, w} 𝕜 1 le_rfl = traceClass 𝕜 := by
  rw [lorentz, SymmetricGauge.lorentzGauge_one, ← schatten_def, schatten_one]

/-- **Finite-rank estimate.** A bounded map of rank at most `r` has Lorentz gauge at most
`p r^(1/p) ‖T‖`. -/
theorem gauge_lorentz_le_of_rank_le (p : ℝ) (hp : 1 ≤ p) {T : E →L[𝕜] F} {r : ℕ}
    (hT : T.rank ≤ r) :
    (lorentz 𝕜 p hp).gauge T ≤ ENNReal.ofReal (p * (r : ℝ) ^ (1 / p)) * ‖T‖ₑ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  -- Only the first `r` approximation numbers are nonzero, and each is at most `‖T‖`.
  have hzero (j : ℕ) (hj : j ∉ Finset.range r) :
      ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * T.singularValue j = 0 := by
    rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le
      (hT.trans (Nat.cast_le.2 (not_lt.1 (Finset.mem_range.not.1 hj)))), ENNReal.coe_zero,
      mul_zero]
  -- The weights sum to at most `p r^(1/p)`.
  have hweights : ∑ j ∈ Finset.range r, ((j : ℝ) + 1) ^ (1 / p - 1) ≤ p * (r : ℝ) ^ (1 / p) := by
    have h := sum_range_add_one_rpow_le (α := 1 / p - 1) (by linarith [one_div_pos.2 hp0])
      (sub_nonpos.2 (div_le_one_of_le₀ hp hp0.le)) r
    simpa [div_div_eq_mul_div, mul_comm] using h
  rw [gauge_lorentz, tsum_eq_sum hzero, eNorm_eq_nnNorm]
  calc ∑ j ∈ Finset.range r, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * T.singularValue j
      ≤ ∑ j ∈ Finset.range r, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * ‖T‖₊ := by
        gcongr with j
        exact T.singularValue_le_nnnorm j
    _ = ENNReal.ofReal (∑ j ∈ Finset.range r, ((j : ℝ) + 1) ^ (1 / p - 1)) * ‖T‖₊ := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
        congr 2 with j
        rw [← ENNReal.ofReal_coe_nnreal]
        norm_cast
    _ ≤ ENNReal.ofReal (p * (r : ℝ) ^ (1 / p)) * ‖T‖₊ := by gcongr

end OperatorIdealFamily

namespace SymmetricOperatorIdealFamily

/-- The adjoint-invariant diagonal-universe Lorentz family `L^(p,1)`. -/
noncomputable def lorentz (𝕜 : Type u) [RCLike 𝕜] (p : ℝ) (hp : 1 ≤ p) :
    SymmetricOperatorIdealFamily.{u, v} 𝕜 :=
  (SymmetricGauge.lorentzGauge p hp).symmetricOperatorIdealFamily 𝕜

/-- The underlying rectangular family of the symmetric Lorentz family. -/
@[simp]
theorem lorentz_toOperatorIdealFamily (𝕜 : Type u) [RCLike 𝕜] (p : ℝ) (hp : 1 ≤ p) :
    (lorentz.{u, v} 𝕜 p hp).toOperatorIdealFamily =
      OperatorIdealFamily.lorentz.{u, v, v} 𝕜 p hp :=
  (SymmetricGauge.lorentzGauge p hp).symmetricOperatorIdealFamily_toOperatorIdealFamily 𝕜

/-- The symmetric Lorentz family at `p = 1` is the symmetric trace-class family. -/
theorem lorentz_one (𝕜 : Type u) [RCLike 𝕜] : lorentz.{u, v} 𝕜 1 le_rfl = traceClass 𝕜 := by
  ext E F _ _ _ _ _ _ T
  have h := congrArg (fun Φ : OperatorIdealFamily.{u, v, v} 𝕜 ↦ Φ.gauge T)
    (OperatorIdealFamily.lorentz_one 𝕜)
  rwa [← lorentz_toOperatorIdealFamily, ← traceClass_toOperatorIdealFamily] at h

end SymmetricOperatorIdealFamily

end TauCeti
