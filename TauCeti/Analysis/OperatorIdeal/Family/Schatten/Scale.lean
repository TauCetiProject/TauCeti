/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
* `TauCeti.rpow_schattenGauge_of_ne_top`: for `p < ∞`, `‖X‖_p^p = Σ' aₙ(X)^p`.
* `TauCeti.schattenGauge_eq_ofReal_tsum`: for `p < ∞` and `p`-summable approximation numbers,
  `‖X‖_p` is the real number `(Σ aₙ^p)^(1/p)`.
* `TauCeti.mem_finiteSubmodule_schattenOperatorGauge_top_iff`,
  `TauCeti.finiteSubmodule_schattenOperatorGauge_top`, `TauCeti.schattenGauge_top_lt_top_iff`:
  `S_∞` consists of the compact operators.
* `TauCeti.mem_finiteSubmodule_schattenOperatorGauge_iff`: for `p < ∞`, `S_p` consists of the
  operators with `Σ aₙ^p < ∞`, and `TauCeti.summable_singularValue_rpow_of_schattenGauge_lt_top`:
  for `p < ∞`, `‖X‖_p < ∞` gives `Σ aₙ^p < ∞`.
* `TauCeti.norm_schattenClass_top`: the norm of `S_∞` is the operator norm.
* `TauCeti.schattenGauge_le_of_le`, `TauCeti.finiteSubmodule_schattenOperatorGauge_le_of_le`:
  monotonicity of the scale and the inclusion `S_p ⊆ S_q` for `p ≤ q`.
* `TauCeti.isCompactOperator_of_schattenGauge_lt_top`: an operator of finite extended gauge is
  compact.
* `TauCeti.lowerSemicontinuous_schattenGauge`, `TauCeti.completeSpace_schattenClass`: lower
  semicontinuity and completeness.
* `TauCeti.SchattenClass.tendsto_iff_tendsto_schattenGauge_sub`,
  `TauCeti.SchattenClass.schattenGauge_le_of_tendsto`: limits in `S_p` are limits in the gauge
  and keep uniform gauge bounds.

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

variable {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

open Classical in
/-- The **extended Schatten gauge** `‖X‖_p` of a bounded operator, for `1 ≤ p ≤ ∞`: for `p < ∞`
the Schatten `p` gauge `(Σ' aₙ(X)^p)^(1/p)` of the approximation numbers, and for `p = ∞` the
operator norm when `X` is compact and `∞` otherwise. -/
def schattenGauge (X : E →L[𝕜] F) : ℝ≥0∞ :=
  if hp' : p = ∞ then (if IsCompactOperator X then ‖X‖ₑ else ∞)
  else (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p.toReal
    ((ENNReal.dichotomy p).resolve_left hp')).gauge X

/-- For a finite exponent, the extended Schatten gauge is the gauge of the Schatten family. -/
theorem schattenGauge_of_ne_top (hp' : p ≠ ∞) (X : E →L[𝕜] F) :
    schattenGauge p X = (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p.toReal
      ((ENNReal.dichotomy p).resolve_left hp')).gauge X := by
  simp only [schattenGauge, hp', ↓reduceDIte]

/-- For a finite exponent, the extended Schatten gauge is `(Σ' aₙ(X)^p)^(1/p)`. -/
theorem schattenGauge_eq_tsum_of_ne_top (hp' : p ≠ ∞) (X : E →L[𝕜] F) :
    schattenGauge p X =
      (∑' n, (X.singularValue n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [schattenGauge_of_ne_top p hp', OperatorIdealFamily.gauge_schatten]

/-- For a finite exponent, the `p`-th power of the extended Schatten gauge is `Σ' aₙ(X)^p`. -/
theorem rpow_schattenGauge_of_ne_top (hp' : p ≠ ∞) (X : E →L[𝕜] F) :
    schattenGauge p X ^ p.toReal = ∑' n, (X.singularValue n : ℝ≥0∞) ^ p.toReal := by
  have hp : p.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp').ne'
  rw [schattenGauge_eq_tsum_of_ne_top p hp', ← ENNReal.rpow_mul, one_div_mul_cancel hp,
    ENNReal.rpow_one]

/-- For a finite exponent and `p`-summable approximation numbers, the extended Schatten gauge is
the real number `(Σ aₙ(X)^p)^(1/p)`. -/
theorem schattenGauge_eq_ofReal_tsum (hp' : p ≠ ∞) {X : E →L[𝕜] F}
    (hX : Summable fun n ↦ (X.singularValue n : ℝ) ^ p.toReal) :
    schattenGauge p X =
      ENNReal.ofReal ((∑' n, (X.singularValue n : ℝ) ^ p.toReal) ^ (1 / p.toReal)) := by
  rw [schattenGauge_eq_tsum_of_ne_top p hp',
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hX]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
    ENNReal.ofReal_coe_nnreal]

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
      · rw [schattenGauge_top_of_isCompactOperator (hX.add hY),
          schattenGauge_top_of_isCompactOperator hX, schattenGauge_top_of_isCompactOperator hY]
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
      simpa using IsCompactOperator.smul_iff₀ (f := ⇑X) hc
    by_cases hX : IsCompactOperator X
    · rw [schattenGauge_top_of_isCompactOperator (hiff.2 hX),
        schattenGauge_top_of_isCompactOperator hX, eNorm_smul]
    · rw [schattenGauge_top_of_not_isCompactOperator (hiff.not.2 hX),
        schattenGauge_top_of_not_isCompactOperator hX, ENNReal.mul_top (eNorm_ne_zero.2 hc)]
  · simp only [schattenGauge_of_ne_top p hp']
    exact OperatorIdealFamily.gauge_smul _ c X

variable (E F) in
/-- The extended Schatten gauge as an operator gauge. -/
def schattenOperatorGauge : OperatorGauge 𝕜 E F where
  toFun := schattenGauge p
  map_add_le' := schattenGauge_add_le p
  map_smul' := schattenGauge_smul p
  enorm_le' := enorm_le_schattenGauge p

@[simp]
theorem schattenOperatorGauge_apply (X : E →L[𝕜] F) :
    schattenOperatorGauge p E F X = schattenGauge p X :=
  (rfl)

/-- The extended Schatten gauge vanishes only at `0`. -/
@[simp]
theorem schattenGauge_eq_zero_iff {X : E →L[𝕜] F} : schattenGauge p X = 0 ↔ X = 0 := by
  rw [← schattenOperatorGauge_apply, OperatorGauge.map_eq_zero_iff]

/-- The extended Schatten gauge is invariant under negation. -/
@[simp]
theorem schattenGauge_neg (X : E →L[𝕜] F) : schattenGauge p (-X) = schattenGauge p X := by
  rw [← schattenOperatorGauge_apply, OperatorGauge.map_neg, schattenOperatorGauge_apply]

/-- The extended Schatten gauge of a difference is at most the sum of the gauges. -/
theorem schattenGauge_sub_le (X Y : E →L[𝕜] F) :
    schattenGauge p (X - Y) ≤ schattenGauge p X + schattenGauge p Y := by
  rw [sub_eq_add_neg, ← schattenGauge_neg p Y]
  exact schattenGauge_add_le p X (-Y)

/-- The extended Schatten gauge of a finite sum is at most the sum of the gauges. -/
theorem schattenGauge_sum_le {ι : Type*} (s : Finset ι) (X : ι → E →L[𝕜] F) :
    schattenGauge p (∑ i ∈ s, X i) ≤ ∑ i ∈ s, schattenGauge p (X i) := by
  simpa only [schattenOperatorGauge_apply] using
    Finset.le_sum_of_subadditive (schattenOperatorGauge p E F) (by simp)
      (schattenGauge_add_le p) s X

variable (E F) in
/-- For a finite exponent, the extended Schatten operator gauge is the operator gauge of the
Schatten family. -/
theorem schattenOperatorGauge_of_ne_top (hp' : p ≠ ∞) :
    schattenOperatorGauge p E F = (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p.toReal
      ((ENNReal.dichotomy p).resolve_left hp')).operatorGauge E F := by
  ext X
  rw [schattenOperatorGauge_apply, OperatorIdealFamily.operatorGauge_apply,
    schattenGauge_of_ne_top p hp']

variable (𝕜 E F) in
/-- The **Schatten class** `S_p(E, F)`, for `1 ≤ p ≤ ∞`: the operators of finite extended
Schatten `p`-gauge, normed by the gauge. At `p = ∞` these are the compact operators, with the
operator norm. -/
abbrev SchattenClass : Type _ :=
  (schattenOperatorGauge (𝕜 := 𝕜) p E F).Carrier

/-- The extended norm of `S_p` is the extended Schatten gauge. -/
theorem SchattenClass.enorm_eq_schattenGauge (A : SchattenClass 𝕜 p E F) :
    ‖A‖ₑ = schattenGauge p A.toContinuousLinearMap :=
  OperatorGauge.Carrier.enorm_eq_gauge A

/-- **Convergence in `S_p`.** A net in `S_p` converges to `B` exactly when the underlying
operators converge to `B` in the extended Schatten gauge. -/
theorem SchattenClass.tendsto_iff_tendsto_schattenGauge_sub {α : Type*} {l : Filter α}
    {f : α → SchattenClass 𝕜 p E F} {B : SchattenClass 𝕜 p E F} :
    Tendsto f l (𝓝 B) ↔ Tendsto (fun a ↦
      schattenGauge p ((f a).toContinuousLinearMap - B.toContinuousLinearMap)) l (𝓝 0) := by
  simp only [tendsto_iff_eNorm_sub_tendsto_zero, SchattenClass.enorm_eq_schattenGauge,
    OperatorGauge.Carrier.toContinuousLinearMap_sub]

/-- A limit in `S_p` of operators of gauge at most `c` has gauge at most `c`. -/
theorem SchattenClass.schattenGauge_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → SchattenClass 𝕜 p E F} {B : SchattenClass 𝕜 p E F} (hf : Tendsto f l (𝓝 B))
    {c : ℝ≥0∞} (hc : ∀ a, schattenGauge p (f a).toContinuousLinearMap ≤ c) :
    schattenGauge p B.toContinuousLinearMap ≤ c := by
  simp only [← SchattenClass.enorm_eq_schattenGauge] at hc ⊢
  exact le_of_tendsto' hf.eNorm hc

/-- For a finite exponent, an operator lies in `S_p` exactly when the `p`-th powers of its
approximation numbers are summable. -/
theorem mem_finiteSubmodule_schattenOperatorGauge_iff (hp' : p ≠ ∞) (X : E →L[𝕜] F) :
    X ∈ (schattenOperatorGauge p E F).finiteSubmodule ↔
      Summable fun n ↦ X.singularValue n ^ p.toReal := by
  rw [schattenOperatorGauge_of_ne_top p E F hp']
  exact OperatorIdealFamily.mem_finiteSubmodule_schatten_iff _ _ X


/-- For a finite exponent, an operator of finite extended Schatten gauge has `p`-summable
approximation numbers. -/
theorem summable_singularValue_rpow_of_schattenGauge_lt_top (hp' : p ≠ ∞) {X : E →L[𝕜] F}
    (hX : schattenGauge p X < ∞) : Summable fun n ↦ X.singularValue n ^ p.toReal :=
  (mem_finiteSubmodule_schattenOperatorGauge_iff p hp' X).1
    (OperatorGauge.mem_finiteSubmodule.2 (by rwa [schattenOperatorGauge_apply]))

/-- The `∞`-gauge of an operator is finite exactly when the operator is compact. This is the
simp normal form of membership in `S_∞`. -/
@[simp]
theorem schattenGauge_top_lt_top_iff (X : E →L[𝕜] F) :
    schattenGauge ∞ X < ∞ ↔ IsCompactOperator X := by
  by_cases hX : IsCompactOperator X
  · rw [schattenGauge_top_of_isCompactOperator hX]
    exact iff_of_true eNorm_lt_top hX
  · rw [schattenGauge_top_of_not_isCompactOperator hX]
    exact iff_of_false (lt_irrefl _) hX

/-- An operator lies in `S_∞` exactly when it is compact. -/
theorem mem_finiteSubmodule_schattenOperatorGauge_top_iff (X : E →L[𝕜] F) :
    X ∈ (schattenOperatorGauge ∞ E F).finiteSubmodule ↔ IsCompactOperator X := by
  rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply, schattenGauge_top_lt_top_iff]

/-- Pointwise polynomial decay of singular values implies membership in every larger Schatten
class, including the compact endpoint. -/
theorem mem_finiteSubmodule_schattenOperatorGauge_of_singularValue_le
    {X : E →L[𝕜] F} {p : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hp : 0 < p)
    (hpq : ENNReal.ofReal p < q) {C : ℝ}
    (hC : ∀ n : ℕ, (X.singularValue n : ℝ) ≤ C / ((n : ℝ) + 1) ^ (1 / p)) :
    X ∈ (schattenOperatorGauge q E F).finiteSubmodule := by
  rcases eq_or_ne q ∞ with rfl | hq
  · apply (mem_finiteSubmodule_schattenOperatorGauge_top_iff X).2
    apply ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue
    apply NNReal.tendsto_coe.1
    have hindex : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hdecay : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (-(1 / p))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop (one_div_pos.mpr hp)).comp hindex).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdecay
      (fun _ ↦ NNReal.coe_nonneg _) fun n ↦ ?_
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    exact hC n
  apply (mem_finiteSubmodule_schattenOperatorGauge_iff q hq X).2
  apply NNReal.summable_coe.1
  simp only [NNReal.coe_rpow]
  have hpq' : p < q.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hp.le hq).1 hpq
  have hseries : Summable (fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (q.toReal / p)) :=
    (Real.summable_one_div_nat_add_rpow 1 (q.toReal / p)).2 ((one_lt_div hp).2 hpq')
  refine (hseries.mul_left (max C 0 ^ q.toReal)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hweight : 0 < ((n : ℝ) + 1) ^ (1 / p) := Real.rpow_pos_of_pos hn _
  calc
    (X.singularValue n : ℝ) ^ q.toReal ≤ (max C 0 / ((n : ℝ) + 1) ^ (1 / p)) ^ q.toReal :=
      Real.rpow_le_rpow (by positivity)
        ((hC n).trans (div_le_div_of_nonneg_right (le_max_left _ _) hweight.le)) (by positivity)
    _ = max C 0 ^ q.toReal * (1 / |(n : ℝ) + 1| ^ (q.toReal / p)) := by
      rw [abs_of_pos hn, Real.div_rpow (le_max_right _ _) hweight.le, ← Real.rpow_mul hn.le]
      ring_nf

variable (𝕜 E F) in
/-- The operators of `S_∞` are exactly those of Mathlib's submodule of compact operators. -/
theorem finiteSubmodule_schattenOperatorGauge_top :
    (schattenOperatorGauge (𝕜 := 𝕜) ∞ E F).finiteSubmodule = compactOperator (RingHom.id 𝕜) E F :=
  Submodule.ext mem_finiteSubmodule_schattenOperatorGauge_top_iff

/-- On `S_∞`, the norm is the operator norm. -/
@[simp]
theorem norm_schattenClass_top (X : SchattenClass 𝕜 ∞ E F) :
    ‖X‖ = ‖X.toContinuousLinearMap‖ := by
  have hX := (mem_finiteSubmodule_schattenOperatorGauge_top_iff X.toContinuousLinearMap).1
    (OperatorGauge.mem_finiteSubmodule.2 X.gauge_lt_top)
  rw [OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply,
    schattenGauge_top_of_isCompactOperator hX, toReal_eNorm]

/-- **Monotonicity of the Schatten scale.** For `1 ≤ p ≤ q ≤ ∞`, `‖X‖_q ≤ ‖X‖_p`. -/
theorem schattenGauge_le_of_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) (X : E →L[𝕜] F) :
    schattenGauge q X ≤ schattenGauge p X := by
  by_cases hp' : p = ∞
  · subst hp'
    obtain rfl : q = ∞ := top_le_iff.1 hpq
    exact le_rfl
  by_cases hq' : q = ∞
  · subst hq'
    have hp1 := (ENNReal.dichotomy p).resolve_left hp'
    by_cases hfin : schattenGauge p X < ∞
    · have hX := ContinuousLinearMap.isCompactOperator_of_summable_singularValue_rpow
        (zero_lt_one.trans_le hp1)
        ((mem_finiteSubmodule_schattenOperatorGauge_iff p hp' X).1
          (OperatorGauge.mem_finiteSubmodule.2 hfin))
      rw [schattenGauge_top_of_isCompactOperator hX]
      exact enorm_le_schattenGauge p X
    · rw [not_lt_top_iff.1 hfin]
      exact le_top
  · rw [schattenGauge_of_ne_top p hp', schattenGauge_of_ne_top q hq']
    exact OperatorIdealFamily.gauge_schatten_le_of_le _ _ ((ENNReal.toReal_le_toReal hp' hq').2
      hpq) X

variable (𝕜 E F) in
/-- **Inclusion of Schatten classes.** For `1 ≤ p ≤ q ≤ ∞`, `S_p ⊆ S_q`. -/
theorem finiteSubmodule_schattenOperatorGauge_le_of_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) :
    (schattenOperatorGauge (𝕜 := 𝕜) p E F).finiteSubmodule ≤
      (schattenOperatorGauge (𝕜 := 𝕜) q E F).finiteSubmodule := by
  intro X hX
  rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply] at hX ⊢
  exact (schattenGauge_le_of_le p hpq X).trans_lt hX

section Inclusion

variable {p} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The continuous inclusion of the smaller Schatten class into the larger one.
At the upper endpoint its codomain is the compact operators. -/
def SchattenClass.inclusion (hpq : p ≤ q) :
    SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 q E F :=
  OperatorGauge.Carrier.inclusion (schattenGauge_le_of_le p hpq)

@[simp]
theorem SchattenClass.toContinuousLinearMap_inclusion (hpq : p ≤ q) (A : SchattenClass 𝕜 p E F) :
    (inclusion hpq A).toContinuousLinearMap = A.toContinuousLinearMap :=
  OperatorGauge.Carrier.toContinuousLinearMap_inclusion _ A

/-- The inclusion between ordered Schatten exponents is contractive. -/
theorem SchattenClass.norm_inclusion_le (hpq : p ≤ q) :
    ‖inclusion (𝕜 := 𝕜) (E := E) (F := F) hpq‖ ≤ 1 :=
  OperatorGauge.Carrier.norm_inclusion_le _

/-- The inclusion between ordered Schatten classes is injective. -/
theorem SchattenClass.inclusion_injective (hpq : p ≤ q) :
    Function.Injective (inclusion (𝕜 := 𝕜) (E := E) (F := F) hpq) :=
  OperatorGauge.Carrier.inclusion_injective _

@[simp]
theorem SchattenClass.inclusion_self :
    inclusion (𝕜 := 𝕜) (E := E) (F := F) (le_refl p) = ContinuousLinearMap.id 𝕜 _ :=
  OperatorGauge.Carrier.inclusion_self _

@[simp]
theorem SchattenClass.inclusion_comp_inclusion {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hqr : q ≤ r) :
    (inclusion (𝕜 := 𝕜) (E := E) (F := F) hqr).comp (inclusion hpq) =
      inclusion (hpq.trans hqr) :=
  OperatorGauge.Carrier.inclusion_comp_inclusion _ _

@[simp]
theorem SchattenClass.inclusion_inclusion {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hqr : q ≤ r) (A : SchattenClass 𝕜 p E F) :
    inclusion hqr (inclusion hpq A) = inclusion (hpq.trans hqr) A :=
  OperatorGauge.Carrier.inclusion_inclusion _ _ A

end Inclusion

/-- An operator of finite extended Schatten gauge is compact. -/
theorem isCompactOperator_of_schattenGauge_lt_top {X : E →L[𝕜] F}
    (hX : schattenGauge p X < ∞) : IsCompactOperator X :=
  (schattenGauge_top_lt_top_iff X).1 ((schattenGauge_le_of_le p le_top X).trans_lt hX)

/-- The `∞`-gauge is lower semicontinuous for the operator norm: the compact operators form a
closed set, on which the gauge is the continuous operator norm, and it is `∞` off it. -/
theorem lowerSemicontinuous_schattenGauge_top :
    LowerSemicontinuous fun X : E →L[𝕜] F ↦ schattenGauge ∞ X := by
  intro X y hy
  beta_reduce at hy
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
