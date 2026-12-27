/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Independence.Lattice

/-!
# The extremes of a finite independent family

Let `X : ι → Ω → ℝ` be an independent family over a nonempty finite index type, with
member `X i` having law `μ i`. This file computes the law of the two extremes of the family: the
maximum `Finset.univ.sup' Finset.univ_nonempty fun i => X i ω` and the minimum
`Finset.univ.inf' Finset.univ_nonempty fun i => X i ω`. Their cumulative distribution functions
are the product of the marginal cdfs and one minus the product of their survival probabilities.

For an identically distributed family with common law `μ`, writing `d = Fintype.card ι`, these
specialize to `(cdf μ x) ^ d` and `1 - (1 - cdf μ x) ^ d`, and at an interior probability level
`u ∈ (0, 1)` their lower quantiles are `μ.quantile (u ^ d⁻¹)` and
`μ.quantile (1 - (1 - u) ^ d⁻¹)` with no continuity or atomlessness assumption on `μ`.

Both extremes are taken over `Finset.univ` together with its nonemptiness proof, so neither
formula acquires the default value that an empty family would force on a `Finset.sup` or a
`Finset.inf`: `d = 0` never occurs.

**One event identity does the work.** The maximum is at most `x` exactly when every member is
(`Finset.sup'_le_iff`), and `x` is below the minimum exactly when it is below every member
(`Finset.lt_inf'_iff`). Independence turns each of those intersections into the product of the
corresponding marginal probabilities. The minimum is then read off its complementary event,
which is why its formula has an outer subtraction. Only the order enters these identities, so the
tail probabilities `measure_setOf_max_le_indep` and `measure_setOf_lt_min_indep`, and their
identically distributed forms, hold for families valued in any sup-semilattice, respectively
linear order, with closed lower rays `Iic x` and measurable open sets.

`cdf_min_iid` specialises to the exponential family as `hasLaw_min_iid_expMeasure`: the minimum
of `d` i.i.d. exponentials of rate `r` is exponential of rate `d * r`.

## Main results

* `TauCeti.Probability.cdf_max_indep`, `TauCeti.Probability.cdf_min_indep`,
  `TauCeti.Probability.cdf_map_max_pi`, `TauCeti.Probability.cdf_map_min_pi` — the cdfs of the
  extremes as products of the marginal cdfs or survival probabilities;
* `TauCeti.Probability.cdf_max_iid`, `TauCeti.Probability.cdf_min_iid` — the corresponding powers
  for a common marginal law;
* `ProbabilityTheory.iIndepFun.measureReal_setOf_max_le_iid_le_exp` — the bound
  `exp (-(d * μ (x, ∞)))` on the probability that an iid maximum is at most `x`;
* `ProbabilityTheory.iIndepFun.mul_one_sub_exp_neg_sub_integral_negPart_le_integral_sup'_iid` —
  the lower bound `t * (1 - exp (-a)) - ∫ x⁻ dμ` on the expected maximum of iid variables of which
  at least `a` are expected to exceed `t ≥ 0`, and
  `ProbabilityTheory.iIndepFun.mul_one_sub_exp_neg_le_integral_sup'_iid`, its case of nonnegative
  variables;
* `ProbabilityTheory.iIndepFun.measureReal_setOf_max_le_le_exp_of_tail`,
  `ProbabilityTheory.iIndepFun.log_card_div_mul_one_sub_exp_le_integral_max_of_tail` — for an
  iid nonnegative family with exponential lower tail `c * exp (-(a * t)) ≤ μ (t, ∞)`, the
  resulting bound on the maximum at every threshold, and the lower bound
  `log d / a * (1 - exp (-c))` on its expectation;
* `TauCeti.Probability.quantile_map_max_pi`, `TauCeti.Probability.quantile_map_min_pi`,
  `TauCeti.Probability.quantile_max_iid`, `TauCeti.Probability.quantile_min_iid` — lower quantiles
  of iid sample maxima and minima at interior probability levels, atoms included.

The other order statistics are in `TauCeti.Probability.Distributions.OrderStatistic.Basic`, where
`TauCeti.orderStatistic_zero` and `TauCeti.orderStatistic_last` identify
the minimum and the maximum as the extreme order statistics.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

namespace Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι] {P : Measure Ω}

section Order

/-! ### Tail probabilities in an ordered space -/

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} {μs : ι → Measure α} {X : ι → Ω → α}

/-- The maximum of a finite independent family in a sup-semilattice is at most `x` with
probability equal to the product of the marginal lower-tail probabilities. -/
theorem measure_setOf_max_le_indep [SemilatticeSup α] [ClosedIicTopology α]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : α) :
    P {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x} =
      ∏ i, μs i (Iic x) := by
  -- The maximum is at most `x` exactly when every member is.
  have hset : {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x}
      = ⋂ i ∈ (Finset.univ : Finset ι), X i ⁻¹' Iic x := by
    ext ω
    simp [Finset.sup'_le_iff]
  rw [hset,
    hindep.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Iic x)
      fun i _ => measurableSet_Iic]
  exact Finset.prod_congr rfl fun i _ =>
    (hlaw i).measure_eq (p := fun y => y ≤ x) measurableSet_Iic

/-- The minimum of a finite independent family in a linear order exceeds `x` with probability
equal to the product of the marginal upper-tail probabilities. -/
theorem measure_setOf_lt_min_indep [LinearOrder α] [ClosedIicTopology α]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : α) :
    P {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω} =
      ∏ i, μs i (Ioi x) := by
  -- The minimum exceeds `x` exactly when every member does.
  have hset : {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω}
      = ⋂ i ∈ (Finset.univ : Finset ι), X i ⁻¹' Ioi x := by
    ext ω
    simp [Finset.lt_inf'_iff]
  rw [hset,
    hindep.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Ioi x)
      fun i _ => measurableSet_Ioi]
  exact Finset.prod_congr rfl fun i _ =>
    (hlaw i).measure_eq (p := fun y => x < y) measurableSet_Ioi

/-- The maximum of an independent identically distributed finite family is at most `x` with
probability the `Fintype.card ι`-th power of the common lower-tail probability. -/
theorem measure_setOf_max_le_iid [SemilatticeSup α] [ClosedIicTopology α]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : α) :
    P {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x}
      = μ (Iic x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measure_setOf_max_le_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The minimum of an independent identically distributed finite family exceeds `x` with
probability the `Fintype.card ι`-th power of the common upper-tail probability. -/
theorem measure_setOf_lt_min_iid [LinearOrder α] [ClosedIicTopology α]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : α) :
    P {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω}
      = μ (Ioi x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measure_setOf_lt_min_indep (μs := fun _ : ι => μ) hindep hlaw x

end Order

/-! ### Real-valued families -/

variable {μ : Measure ℝ} {μs : ι → Measure ℝ} {X : ι → Ω → ℝ}

/-- The real-valued lower-tail formula for the maximum of a finite independent family. -/
theorem measureReal_setOf_max_le_indep
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    P.real {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x} =
      ∏ i, cdf (μs i) x := by
  have := hindep.isProbabilityMeasure
  have _ i : IsProbabilityMeasure (μs i) := (hlaw i).isProbabilityMeasure_iff.1 this
  rw [measureReal_def, measure_setOf_max_le_indep hindep hlaw x, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [← measureReal_def, ← cdf_eq_real]

/-- The real-valued upper-tail formula for the minimum of a finite independent family. -/
theorem measureReal_setOf_lt_min_indep
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    P.real {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω} =
      ∏ i, (1 - cdf (μs i) x) := by
  have := hindep.isProbabilityMeasure
  have _ i : IsProbabilityMeasure (μs i) := (hlaw i).isProbabilityMeasure_iff.1 this
  rw [measureReal_def, measure_setOf_lt_min_indep hindep hlaw x, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← measureReal_def, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      ← cdf_eq_real]

/-- The minimum of a finite independent family is at most `x` with probability one minus the
product of the marginal upper-tail probabilities. -/
theorem measureReal_setOf_min_le_indep
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    P.real {ω | (Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) ≤ x} =
      1 - ∏ i, (1 - cdf (μs i) x) := by
  have := hindep.isProbabilityMeasure
  have hmin : AEMeasurable (fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) P := by
    simp_rw [Finset.inf'_univ_eq_ciInf]
    exact AEMeasurable.iInf fun i => (hlaw i).aemeasurable
  rw [← measureReal_setOf_lt_min_indep hindep hlaw x,
    ← probReal_compl_eq_one_sub₀ (nullMeasurableSet_lt aemeasurable_const hmin)]
  simp only [compl_ofPred, not_lt]

/-- The real-valued form of `TauCeti.Probability.measure_setOf_max_le_iid`: the maximum of `d`
independent identically distributed variables has cumulative distribution function
`(cdf μ x) ^ d`. -/
theorem measureReal_setOf_max_le_iid (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x}
      = cdf μ x ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measureReal_setOf_max_le_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The real-valued form of `TauCeti.Probability.measure_setOf_lt_min_iid`: the minimum of `d`
independent identically distributed variables exceeds `x` with probability
`(1 - cdf μ x) ^ d`. -/
theorem measureReal_setOf_lt_min_iid (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | x < Finset.univ.inf' Finset.univ_nonempty fun i => X i ω}
      = (1 - cdf μ x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measureReal_setOf_lt_min_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The minimum of `d` independent identically distributed variables has cumulative distribution
function `1 - (1 - cdf μ x) ^ d`. -/
theorem measureReal_setOf_min_le_iid (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | (Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) ≤ x}
      = 1 - (1 - cdf μ x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    measureReal_setOf_min_le_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The cdf of the maximum of a finite independent family is the product of the marginal cdfs. -/
theorem cdf_max_indep (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    cdf (P.map fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) x =
      ∏ i, cdf (μs i) x := by
  have := hindep.isProbabilityMeasure
  have hmax : AEMeasurable (fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) P := by
    simp_rw [Finset.sup'_univ_eq_ciSup]
    exact AEMeasurable.iSup fun i => (hlaw i).aemeasurable
  rw [cdf_eq_real, ← Iic_def, ← (hasLaw_map hmax).measureReal_eq measurableSet_Iic,
    measureReal_setOf_max_le_indep hindep hlaw x]

/-- The cdf of the minimum of a finite independent family is one minus the product of the
marginal survival probabilities. -/
theorem cdf_min_indep (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μs i) P) (x : ℝ) :
    cdf (P.map fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) x =
      1 - ∏ i, (1 - cdf (μs i) x) := by
  have := hindep.isProbabilityMeasure
  have hmin : AEMeasurable (fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) P := by
    simp_rw [Finset.inf'_univ_eq_ciInf]
    exact AEMeasurable.iInf fun i => (hlaw i).aemeasurable
  rw [cdf_eq_real, ← Iic_def, ← (hasLaw_map hmin).measureReal_eq measurableSet_Iic,
    measureReal_setOf_min_le_indep hindep hlaw x]

/-- The law of the maximum of `d` independent identically distributed variables, in cumulative
distribution function form. -/
theorem cdf_max_iid (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    cdf (P.map fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) x
      = cdf μ x ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    cdf_max_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The law of the minimum of `d` independent identically distributed variables, in cumulative
distribution function form. -/
theorem cdf_min_iid (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    cdf (P.map fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) x
      = 1 - (1 - cdf μ x) ^ Fintype.card ι := by
  simpa [Finset.card_univ] using
    cdf_min_indep (μs := fun _ : ι => μ) hindep hlaw x

/-- The cumulative distribution function of the coordinatewise maximum under a nonempty finite
product of real probability measures is the product of the marginal cumulative distribution
functions. Atoms are allowed. -/
@[simp]
theorem cdf_map_max_pi (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (x : ℝ) :
    cdf ((Measure.pi μ).map fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i) x =
      ∏ i, cdf (μ i) x :=
  cdf_max_indep (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    (fun i ↦ (measurePreserving_eval μ i).hasLaw) x

/-- The cumulative distribution function of the coordinatewise minimum under a nonempty finite
product of real probability measures is one minus the product of the marginal survival
probabilities. Atoms are allowed. -/
@[simp]
theorem cdf_map_min_pi (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (x : ℝ) :
    cdf ((Measure.pi μ).map fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i) x =
      1 - ∏ i, (1 - cdf (μ i) x) :=
  cdf_min_indep (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    (fun i ↦ (measurePreserving_eval μ i).hasLaw) x

/-- **Lower quantile of the iid sample maximum.** For any real probability measure `μ` (atoms and
flat stretches included) and any interior level `u ∈ (0, 1)`, the quantile of the coordinatewise
maximum of a nonempty finite iid product is `μ.quantile (u ^ (Fintype.card ι : ℝ)⁻¹)`. -/
@[simp]
theorem quantile_map_max_pi [IsProbabilityMeasure μ] {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ((Measure.pi fun _ : ι ↦ μ).map
      fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i).quantile u =
      μ.quantile (u ^ (Fintype.card ι : ℝ)⁻¹) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  simp only [cdf_map_max_pi, Finset.prod_const, Finset.card_univ]
  rw [← Real.rpow_natCast (cdf μ x) (Fintype.card ι),
    ← Real.rpow_le_rpow_iff (Real.rpow_nonneg hu.1.le _) (cdf_nonneg μ x) hd,
    ← Real.rpow_mul hu.1.le, inv_mul_cancel₀ hd.ne', Real.rpow_one]

/-- **Lower quantile of the iid sample minimum.** For any real probability measure `μ` (atoms and
flat stretches included) and any interior level `u ∈ (0, 1)`, the quantile of the coordinatewise
minimum of a nonempty finite iid product is `μ.quantile (1 - (1 - u) ^ (Fintype.card ι : ℝ)⁻¹)`. -/
@[simp]
theorem quantile_map_min_pi [IsProbabilityMeasure μ] {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ((Measure.pi fun _ : ι ↦ μ).map
      fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i).quantile u =
      μ.quantile (1 - (1 - u) ^ (Fintype.card ι : ℝ)⁻¹) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  have hcdf1 : 0 ≤ 1 - cdf μ x := sub_nonneg.mpr (cdf_le_one μ x)
  simp only [cdf_map_min_pi, Finset.prod_const, Finset.card_univ]
  rw [le_sub_comm, ← Real.rpow_natCast (1 - cdf μ x) (Fintype.card ι),
    sub_le_comm, ← Real.rpow_le_rpow_iff hcdf1 (Real.rpow_nonneg hu1 _) hd,
    ← Real.rpow_mul hu1, inv_mul_cancel₀ hd.ne', Real.rpow_one]

/-- Random-variable form of `TauCeti.Probability.quantile_map_max_pi` for a nonempty finite iid
family, with no continuity or atomlessness hypothesis. -/
theorem quantile_max_iid (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {u : ℝ}
    (hu : u ∈ Ioo 0 1) :
    (P.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω).quantile u =
      μ.quantile (u ^ (Fintype.card ι : ℝ)⁻¹) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure_iff.1 this
  rw [(hindep.hasLaw_sup' hlaw).map_eq, quantile_map_max_pi hu]

/-- Random-variable form of `TauCeti.Probability.quantile_map_min_pi` for a nonempty finite iid
family, with no continuity or atomlessness hypothesis. -/
theorem quantile_min_iid (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {u : ℝ}
    (hu : u ∈ Ioo 0 1) :
    (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω).quantile u =
      μ.quantile (1 - (1 - u) ^ (Fintype.card ι : ℝ)⁻¹) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure_iff.1 this
  rw [(hindep.hasLaw_inf' hlaw).map_eq, quantile_map_min_pi hu]

end Probability

end TauCeti

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι] {P : Measure Ω}
  {μ : Measure ℝ} {X : ι → Ω → ℝ}

/-- The maximum of `d` independent identically distributed real variables with law `μ` is at most
`x` with probability at most `exp (-(d * μ (x, ∞)))`, since `(1 - p) ^ d ≤ exp (-(d * p))`. -/
theorem measureReal_setOf_max_le_iid_le_exp (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (x : ℝ) :
    P.real {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ x} ≤
      Real.exp (-(Fintype.card ι * μ.real (Ioi x))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure_iff.1 this
  have hcdf : cdf μ x = 1 - μ.real (Ioi x) := by
    rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  rw [measureReal_setOf_max_le_iid hindep hlaw x, mul_comm, ← neg_mul, Real.exp_mul_natCast]
  exact pow_le_pow_left₀ (cdf_nonneg μ x) (hcdf ▸ Real.one_sub_le_exp_neg _) _

/-- **Expected maximum from expected exceedances.** If `d` independent identically distributed
integrable variables have law `μ`, and the expected number `d * μ (t, ∞)` of them exceeding `t ≥ 0`
is at least `a`, then their expected maximum is at least `t * (1 - exp (-a))` minus the mean
negative part of `μ`.

Adapted from LML (https://github.com/anhhuyalex/LML at commit
3e9c56282aa894f8ba05cd008cd6d399a2104501, Apache 2.0), file
`LeanMachineLearning/ForMathlib/Probability/Distributions/Gaussian/ExpectedMaximum.lean`. -/
theorem mul_one_sub_exp_neg_sub_integral_negPart_le_integral_sup'_iid (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (hint : Integrable id μ) {t a : ℝ} (ht : 0 ≤ t)
    (ha : a ≤ Fintype.card ι * μ.real (Ioi t)) :
    t * (1 - Real.exp (-a)) - ∫ x, x⁻ ∂μ ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let i₀ := Classical.arbitrary ι
  let M (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω
  have hM : Integrable M P := integrable_finset_sup' _ fun i _ ↦ (hlaw i).integrable hint
  have hN : Integrable (fun ω ↦ (X i₀ ω)⁻) P := ((hlaw i₀).integrable hint).neg_part
  have hneg : ∫ ω, (X i₀ ω)⁻ ∂P = ∫ x, x⁻ ∂μ :=
    (hlaw i₀).integral_comp (f := fun x : ℝ ↦ x⁻) (by fun_prop)
  -- Adding the negative part of one variable makes the maximum nonnegative.
  have h0 (ω : Ω) : 0 ≤ M ω + (X i₀ ω)⁻ := by
    have h1 : X i₀ ω ≤ M ω := Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ i₀)
    linarith [neg_le_negPart (X i₀ ω)]
  have htail : P.real {ω | M ω + (X i₀ ω)⁻ ≤ t} ≤ Real.exp (-a) :=
    calc P.real {ω | M ω + (X i₀ ω)⁻ ≤ t} ≤ P.real {ω | M ω ≤ t} :=
          measureReal_mono fun ω hω ↦ (le_add_of_nonneg_right (negPart_nonneg (X i₀ ω))).trans hω
      _ ≤ _ := (hindep.measureReal_setOf_max_le_iid_le_exp hlaw t).trans (by gcongr)
  have h := TauCeti.MeasureTheory.mul_one_sub_le_integral_of_measureReal_le (.of_forall h0)
    (hM.add hN) ht htail
  rw [integral_add hM hN, hneg] at h
  exact sub_le_iff_le_add.2 h

/-- The case of nonnegative variables of
`mul_one_sub_exp_neg_sub_integral_negPart_le_integral_sup'_iid`: the expected maximum is at least
`t * (1 - exp (-a))`. -/
theorem mul_one_sub_exp_neg_le_integral_sup'_iid (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (h0 : ∀ i, 0 ≤ᵐ[P] X i) (hint : ∀ i, Integrable (X i) P)
    {t a : ℝ} (ht : 0 ≤ t) (ha : a ≤ Fintype.card ι * μ.real (Ioi t)) :
    t * (1 - Real.exp (-a)) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂P := by
  let i₀ := Classical.arbitrary ι
  have hμ : Integrable id μ := by
    rw [← (hlaw i₀).map_eq]
    exact (integrable_map_measure aestronglyMeasurable_id (hlaw i₀).aemeasurable).2 (hint i₀)
  have hneg : ∫ x, x⁻ ∂μ = 0 := by
    rw [← (hlaw i₀).integral_comp (f := fun x : ℝ ↦ x⁻) (by fun_prop)]
    exact integral_eq_zero_of_ae ((h0 i₀).mono fun ω hω ↦ negPart_eq_zero.2 hω)
  simpa only [hneg, sub_zero] using
    hindep.mul_one_sub_exp_neg_sub_integral_negPart_le_integral_sup'_iid hlaw hμ ht ha

/-- The maximum of `d` independent identically distributed nonnegative real variables whose law
`μ` exceeds each `s ≥ 0` with probability at least `c * exp (-(a * s))` is at most `t` with
probability at most `exp (-(d * (c * exp (-(a * t)))))`. For `t < 0` the event is null. -/
theorem measureReal_setOf_max_le_le_exp_of_tail (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (hX0 : ∀ i, 0 ≤ᵐ[P] X i) {a c : ℝ}
    (htail : ∀ s, 0 ≤ s → c * Real.exp (-(a * s)) ≤ μ.real (Ioi s)) (t : ℝ) :
    P.real {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ t} ≤
      Real.exp (-(Fintype.card ι * (c * Real.exp (-(a * t))))) := by
  rcases lt_or_ge t 0 with ht | ht
  · -- Almost surely, a maximum of nonnegative values is not at most a negative `t`.
    have hnull : P {ω | (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ≤ t} = 0 :=
      measure_eq_zero_iff_ae_notMem.2 <| (hX0 (Classical.arbitrary ι)).mono fun ω h hω ↦
        (h.trans ((Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ _)).trans hω)).not_gt ht
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  exact (hindep.measureReal_setOf_max_le_iid_le_exp hlaw t).trans (by gcongr; exact htail t ht)

/-- **Maxima under an exponential lower tail.** If `d` independent identically distributed
nonnegative real variables have an integrable law `μ` that exceeds each `s ≥ 0` with probability
at least `c * exp (-(a * s))`, with `a > 0`, then their expected maximum is at least
`log d / a * (1 - exp (-c))`: Markov's inequality at the threshold `log d / a`. -/
theorem log_card_div_mul_one_sub_exp_le_integral_max_of_tail (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (hX0 : ∀ i, 0 ≤ᵐ[P] X i) (hint : Integrable id μ)
    {a c : ℝ} (ha : 0 < a) (htail : ∀ s, 0 ≤ s → c * Real.exp (-(a * s)) ≤ μ.real (Ioi s)) :
    Real.log (Fintype.card ι) / a * (1 - Real.exp (-c)) ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i => X i ω) ∂P := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  -- At `t = log d / a` the exponent `d * (c * exp (-(a * t)))` is exactly `c`.
  have hc : (Fintype.card ι : ℝ) * (c * Real.exp (-(a * (Real.log (Fintype.card ι) / a)))) =
      c := by
    rw [mul_div_cancel₀ _ ha.ne', Real.exp_neg, Real.exp_log hN]
    field_simp
  have ht : 0 ≤ Real.log (Fintype.card ι) / a :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) ha.le
  exact hindep.mul_one_sub_exp_neg_le_integral_sup'_iid hlaw hX0
    (fun i ↦ (hlaw i).integrable hint) ht
    (hc.symm.trans_le (mul_le_mul_of_nonneg_left (htail _ ht) hN.le))

end ProbabilityTheory.iIndepFun
