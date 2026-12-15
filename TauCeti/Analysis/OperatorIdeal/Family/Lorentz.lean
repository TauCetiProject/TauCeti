/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Weighted
public import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Weighted.Density
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import TauCeti.Analysis.OperatorIdeal.SymmetricGauge.Lorentz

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

These facts hold for every weighted symmetric gauge (see
`TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Weighted`); the Lorentz statements specialize
them to the weights `(j + 1) ^ (1 / p - 1)`.

A bounded map of rank at most `r` has `‖T‖_(p,1) ≤ p r^(1/p) ‖T‖`: only its first `r` approximation
numbers are nonzero, each is at most `‖T‖`, and `∑_{j=1}^{r} j^(1/p - 1) ≤ p r^(1/p)`. A
trace-class operator has `‖T‖_(p,1) ≤ (p + 1) ‖T‖₁^(1/p) ‖T‖^(1 - 1/p)`, the interpolation
estimate between the trace norm and the operator norm; it is the Lorentz-gauge estimate
`TauCeti.SymmetricGauge.extend_lorentzGauge_le_tsum_rpow_mul_rpow` applied to the antitone
approximation numbers, whose sum is `‖T‖₁` and whose first term is `‖T‖`.

Since `1 / p - 1 > -1`, the weights are not summable. Hence the members of `L^(p,1)` are compact
and the finite-rank operators are dense in `L^(p,1)`, as for every weighted ideal with
non-summable weights (see `TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Weighted.Density`).

## Main declarations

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
  `rank T ≤ r`, and `TauCeti.OperatorIdealFamily.gauge_lorentz_lt_top_of_hasFiniteRange`: every
  finite-rank operator lies in `L^(p,1)`.
* `TauCeti.OperatorIdealFamily.gauge_lorentz_le_nuclearENorm_rpow_mul_enorm_rpow`:
  `‖T‖_(p,1) ≤ (p + 1) ‖T‖₁^(1/p) ‖T‖^(1 - 1/p)`.
* `TauCeti.OperatorIdealFamily.isCompactOperator_of_mem_finiteSubmodule_lorentz`: members of
  `L^(p,1)` are compact.
* `TauCeti.OperatorIdealFamily.exists_rank_le_gauge_lorentz_sub_lt`,
  `TauCeti.OperatorIdealFamily.dense_setOf_rank_le_lorentz`: finite-rank operators are dense in
  `L^(p,1)`.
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
  simp only [lorentz_def, SymmetricGauge.operatorIdealFamily_gauge, SymmetricGauge.lorentzGauge_def]
  exact SymmetricGauge.opGauge_weightedGauge_mono _ _ _ _
    (SymmetricGauge.lorentzWeight_le_of_le hp hpq) T

variable (E F) in
/-- **Inclusion of Lorentz ideals.** For `1 ≤ p ≤ q`, every operator in `L^(p,1)` lies in
`L^(q,1)`. -/
theorem finiteSubmodule_lorentz_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q) :
    ((lorentz 𝕜 p hp).operatorGauge E F).finiteSubmodule ≤
      ((lorentz 𝕜 q hq).operatorGauge E F).finiteSubmodule := by
  simp only [lorentz_def, SymmetricGauge.lorentzGauge_def]
  exact SymmetricGauge.finiteSubmodule_weightedGauge_anti E F _ _ _ _
    (SymmetricGauge.lorentzWeight_le_of_le hp hpq)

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
  -- Only the first `r` approximation numbers are nonzero, and each is at most `‖T‖`.
  have hzero (j : ℕ) (hj : j ∉ Finset.range r) :
      ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * T.singularValue j = 0 := by
    rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le
      (hT.trans (Nat.cast_le.2 (not_lt.1 (Finset.mem_range.not.1 hj)))), ENNReal.coe_zero,
      mul_zero]
  rw [gauge_lorentz, tsum_eq_sum hzero, eNorm_eq_nnNorm]
  calc ∑ j ∈ Finset.range r, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * T.singularValue j
      ≤ ∑ j ∈ Finset.range r, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * ‖T‖₊ := by
        gcongr with j
        exact T.singularValue_le_nnnorm j
    _ ≤ ENNReal.ofReal (p * (r : ℝ) ^ (1 / p)) * ‖T‖₊ := by
        rw [← Finset.sum_mul]
        gcongr
        exact SymmetricGauge.sum_range_lorentzWeight_le hp r

/-- **Finite-rank operators lie in `L^(p,1)`.** A bounded map of finite rank has finite Lorentz
gauge. -/
theorem gauge_lorentz_lt_top_of_hasFiniteRange (p : ℝ) (hp : 1 ≤ p) {T : E →L[𝕜] F}
    (hT : (T : E →ₗ[𝕜] F).HasFiniteRange) : (lorentz 𝕜 p hp).gauge T < ∞ := by
  have : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) := Module.Finite.iff_fg.2 hT
  exact (gauge_lorentz_le_of_rank_le p hp
    (Module.finrank_eq_rank (R := 𝕜) (M := LinearMap.range (T : E →ₗ[𝕜] F))).ge).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

/-- **Trace-class interpolation estimate.** Every bounded map satisfies
`‖T‖_(p,1) ≤ (p + 1) ‖T‖₁^(1/p) ‖T‖^(1 - 1/p)`, with `‖T‖₁` the nuclear (trace-class) gauge. At
`p = 1` the sharp form is the equality `‖T‖_(1,1) = ‖T‖₁` of `lorentz_one`. -/
theorem gauge_lorentz_le_nuclearENorm_rpow_mul_enorm_rpow (p : ℝ) (hp : 1 ≤ p)
    (T : E →L[𝕜] F) :
    (lorentz 𝕜 p hp).gauge T ≤
      ENNReal.ofReal (p + 1) * T.nuclearENorm ^ (1 / p) * ‖T‖ₑ ^ (1 - 1 / p) := by
  have ha : Antitone fun j ↦ (T.singularValue j : ℝ≥0∞) := fun _ _ hij ↦
    ENNReal.coe_le_coe.2 (T.antitone_singularValue hij)
  rw [gauge_lorentz, ← SymmetricGauge.extend_lorentzGauge p hp ha,
    ContinuousLinearMap.nuclearENorm_def, eNorm_eq_nnNorm, ← T.singularValue_zero]
  exact SymmetricGauge.extend_lorentzGauge_le_tsum_rpow_mul_rpow p hp ha

/-- **Members of `L^(p,1)` are compact.** The Lorentz weights are not summable, so the
approximation numbers of an operator in `L^(p,1)` tend to zero. -/
theorem isCompactOperator_of_mem_finiteSubmodule_lorentz (p : ℝ) (hp : 1 ≤ p) {T : E →L[𝕜] F}
    (hT : T ∈ ((lorentz 𝕜 p hp).operatorGauge E F).finiteSubmodule) : IsCompactOperator T := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, lorentz_def,
    SymmetricGauge.operatorIdealFamily_gauge, SymmetricGauge.lorentzGauge_def] at hT
  exact SymmetricGauge.isCompactOperator_of_opGauge_weightedGauge_lt_top _ _
    (SymmetricGauge.not_summable_lorentzWeight hp) hT

/-- **Finite-rank approximation in `L^(p,1)`.** Every operator in `L^(p,1)` is approximated in
`‖·‖_(p,1)` by finite-rank operators. -/
theorem exists_rank_le_gauge_lorentz_sub_lt (p : ℝ) (hp : 1 ≤ p) {X : E →L[𝕜] F}
    (hX : X ∈ ((lorentz 𝕜 p hp).operatorGauge E F).finiteSubmodule) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Y : E →L[𝕜] F) (k : ℕ), Y.rank ≤ k ∧ (lorentz 𝕜 p hp).gauge (X - Y) < ε := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hX
  simp only [lorentz_def, SymmetricGauge.operatorIdealFamily_gauge,
    SymmetricGauge.lorentzGauge_def] at hX ⊢
  exact SymmetricGauge.exists_rank_le_opGauge_weightedGauge_sub_lt _ _
    (SymmetricGauge.not_summable_lorentzWeight hp) hX hε

variable (E F) in
/-- **Finite-rank operators are dense in `L^(p,1)`.** -/
theorem dense_setOf_rank_le_lorentz (p : ℝ) (hp : 1 ≤ p) :
    Dense {Y : ((lorentz.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier |
      ∃ k : ℕ, Y.toContinuousLinearMap.rank ≤ k} := by
  rw [lorentz_def, SymmetricGauge.lorentzGauge_def]
  exact SymmetricGauge.dense_setOf_rank_le_weightedGauge E F _ _
    (SymmetricGauge.not_summable_lorentzWeight hp)

end OperatorIdealFamily

namespace SymmetricOperatorIdealFamily

/-- The adjoint-invariant diagonal-universe Lorentz family `L^(p,1)`. -/
noncomputable def lorentz (𝕜 : Type u) [RCLike 𝕜] (p : ℝ) (hp : 1 ≤ p) :
    SymmetricOperatorIdealFamily.{u, v} 𝕜 :=
  (SymmetricGauge.lorentzGauge p hp).symmetricOperatorIdealFamily 𝕜

/-- The symmetric Lorentz family is the symmetric operator-ideal family of the Lorentz gauge. -/
theorem lorentz_def (𝕜 : Type u) [RCLike 𝕜] (p : ℝ) (hp : 1 ≤ p) :
    lorentz.{u, v} 𝕜 p hp = (SymmetricGauge.lorentzGauge p hp).symmetricOperatorIdealFamily 𝕜 := by
  rw [lorentz]

/-- The underlying rectangular family of the symmetric Lorentz family. -/
@[simp]
theorem lorentz_toOperatorIdealFamily (𝕜 : Type u) [RCLike 𝕜] (p : ℝ) (hp : 1 ≤ p) :
    (lorentz.{u, v} 𝕜 p hp).toOperatorIdealFamily =
      OperatorIdealFamily.lorentz.{u, v, v} 𝕜 p hp :=
  (SymmetricGauge.lorentzGauge p hp).symmetricOperatorIdealFamily_toOperatorIdealFamily 𝕜

/-- The symmetric Lorentz family at `p = 1` is the symmetric trace-class family. -/
theorem lorentz_one (𝕜 : Type u) [RCLike 𝕜] : lorentz.{u, v} 𝕜 1 le_rfl = traceClass 𝕜 := by
  rw [lorentz, SymmetricGauge.lorentzGauge_one, ← schatten_def, schatten_one]

end SymmetricOperatorIdealFamily

end TauCeti
