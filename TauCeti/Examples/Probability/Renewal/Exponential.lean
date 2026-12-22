/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Excess.Memoryless
public import TauCeti.Probability.Renewal.Exponential.Equilibrium
public import TauCeti.Probability.Renewal.Exponential.Measure

/-!
# Examples: renewal processes with exponential increments

Worked values for the exponential law `nnrealExpMeasure r` of rate `r` on `ℝ≥0`.

* The renewal function is `m(t) = r * t`, so `m(t + h) - m(t) = r * h` for every `t`: the
  nonlattice renewal limit `h · (1 / mean)` holds exactly, at every time, since the mean of the
  increments is `1 / r`.
* The renewal central limit theorem normalizes by `σ √(t / μ³) = √(r t)`, where `μ = σ = 1 / r`;
  the normalization `σ √(t / μ)` would give `√(t / r)` instead.
* The renewal measure is `δ₀ + r • nnvolume`; at rate `2` it gives `[0, 1]` the mass `3`.
* The process has no arrival in `[0, t]` with probability `e^{-r t}`, which is also the
  probability that the first increment exceeds `t`.
* The excess satisfies `P(E_t ≤ x) = 1 - e^{-r x}` at every time `t`. This is already the
  limit `(1 / μ) ∫₀ˣ P(T₁ > s) ds` of the excess-life limit theorem: the exponential law is its
  own equilibrium excess law, so the process starts in equilibrium.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd
  edition, Wiley, 1971, Chapter XI.
* V. Tassion, *Applied Stochastic Processes*, ETH Zürich lecture notes (2025), Chapters 5, 6
  and 9.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal

namespace TauCeti.Examples.ExponentialRenewal

/-! ### The renewal function -/

/-- For exponential increments of rate `r`, the renewal function increases by exactly `r * h`
over every window of length `h`, whatever its starting time. -/
example (r t h : ℝ≥0) :
    ((nnrealExpMeasure r).renewalFunction (t + h)).toReal -
      ((nnrealExpMeasure r).renewalFunction t).toReal = r * h := by
  simp only [renewalFunction_nnrealExpMeasure, ← ENNReal.coe_mul, ENNReal.coe_toReal,
    NNReal.coe_mul, NNReal.coe_add]
  ring

/-- For a positive rate `r`, the reciprocal mean of the exponential increments is `r`: the
renewal increments `m(t + h) - m(t) = r * h` are `h` times the reciprocal mean, as the
nonlattice renewal theorem predicts. At the zero rate the measure is zero, so its mean is zero
and the reciprocal mean is `∞`; the identity holds there only by the convention
`ENNReal.toReal ∞ = 0`. -/
example (r : ℝ≥0) : ((∫⁻ x, (x : ℝ≥0∞) ∂nnrealExpMeasure r)⁻¹).toReal = r := by
  rw [lintegral_coe_nnrealExpMeasure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    inv_inv]

/-- At rate `2` the renewal function is `m(3) = 6`. -/
example : (nnrealExpMeasure ((2 : ℝ≥0) : ℝ)).renewalFunction 3 = 6 := by
  rw [renewalFunction_nnrealExpMeasure]
  norm_num

/-! ### The renewal measure -/

/-- The renewal measure of exponential increments of rate `2` gives `[0, 1]` the mass `3`: the
artificial arrival at zero plus twice the length. -/
example : (nnrealExpMeasure ((2 : ℝ≥0) : ℝ)).renewalMeasure (Iic 1) = 3 := by
  rw [renewalMeasure_nnrealExpMeasure, add_apply,
    dirac_apply_of_mem (by simp), smul_apply, nnvolume_Iic, smul_eq_mul]
  norm_num

/-! ### The normalization of the renewal central limit theorem -/

/-- For exponential increments of rate `r`, with mean `μ = 1 / r` and variance `σ² = 1 / r²`,
the normalization `σ √(t / μ³)` of the renewal central limit theorem is `√(r t)`, the standard
deviation of the Poisson count of mean `r t`. -/
example {r : ℝ} (hr : 0 < r) (t : ℝ) :
    √(Var[id; expMeasure r]) * √(t / (∫ x, x ∂expMeasure r) ^ 3) = √(r * t) := by
  rw [variance_id_expMeasure hr, integral_id_expMeasure hr, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- The normalization `σ √(t / μ)` would give `√(t / r)`, which differs from `√(r t)` unless
`r = 1`. -/
example {r : ℝ} (hr : 0 < r) (t : ℝ) :
    √(Var[id; expMeasure r]) * √(t / ∫ x, x ∂expMeasure r) = √(t / r) := by
  rw [variance_id_expMeasure hr, integral_id_expMeasure hr, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-! ### No arrival before `t` -/

/-- For independent exponential increments of rate `r`, there is no arrival in `[0, t]` with
probability `e^{-r t}`, which is also the probability that the first increment exceeds `t`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P)
    (t : ℝ≥0) :
    P.real {ω | renewalCountNat T t ω = 0} = Real.exp (-(r * t)) ∧
      P.real {ω | renewalCountNat T t ω = 0} = P.real {ω | t < T 0 ω} := by
  have := hindep.isProbabilityMeasure
  have hr : 0 < (r : ℝ) := pos_of_hasLaw_expMeasure (hlaw 0)
  have h0 : P.real {ω | renewalCountNat T t ω = 0} = Real.exp (-(r * t)) := by
    simpa using measureReal_renewalCountNat_eq_of_expMeasure hindep hlaw t 0
  refine ⟨h0, h0.trans ?_⟩
  simp_rw [← NNReal.coe_lt_coe]
  rw [(hlaw 0).measureReal_eq (p := fun x ↦ (t : ℝ) < x) measurableSet_Ioi, Ioi_def,
    measureReal_Ioi_expMeasure hr]
  simp

/-! ### The excess life -/

/-- For independent exponential increments of rate `r`, the excess at every time `t` satisfies
`P(E_t ≤ x) = 1 - e^{-r x}`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t x : ℝ≥0) :
    P.real {ω | renewalExcess T t ω ≤ x} = 1 - Real.exp (-(r * x)) := by
  have := hindep.isProbabilityMeasure
  have hr : 0 < (r : ℝ) := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hr
  simp_rw [← NNReal.coe_le_coe]
  rw [(hasLaw_renewalExcess_expMeasure hT hindep hlaw t).measureReal_le_eq_cdf,
    cdf_expMeasure_eq hr, ite_eq_left x.coe_nonneg]

/-- For independent exponential increments, `P(E_t ≤ x)` equals at every time `t` the limit
`(1 / μ) ∫₀ˣ P(T₁ > s) ds` of the excess-life limit theorem
`TauCeti.Probability.tendsto_measureReal_renewalExcess_le_integral_tail`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t x : ℝ≥0) :
    P.real {ω | renewalExcess T t ω ≤ x} =
      ((∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P)⁻¹).toReal *
        ∫ s in Ioc 0 (x : ℝ), P.real {ω | s < (T 0 ω : ℝ)} := by
  have := hindep.isProbabilityMeasure
  have hE : HasLaw (fun ω ↦ (renewalExcess T t ω : ℝ)) (P.map (T 0)).equilibriumExcessLaw P := by
    rw [(hasLaw_nnrealExpMeasure_iff.2 (hlaw 0)).map_eq, equilibriumExcessLaw_nnrealExpMeasure]
    exact hasLaw_renewalExcess_expMeasure hT hindep hlaw t
  simp_rw [← NNReal.coe_le_coe]
  rw [hE.measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic, Iic_def,
    Measure.equilibriumExcessLaw_map_real_Iic P (hT 0).aemeasurable]

end TauCeti.Examples.ExponentialRenewal
