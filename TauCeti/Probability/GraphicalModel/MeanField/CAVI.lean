/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GraphicalModel.MeanField.Gain
public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Coordinate ascent variational inference for naive mean field

For a law `p : (∀ v, X v) → ℝ≥0` on configurations of finitely many finite-state variables and a
family `q` of probability vectors in `TauCeti.productSimplex`, `lawMeasure p` is the discrete
measure `∑ x, (p x : ℝ≥0∞) • Measure.dirac x` and `productLaw q` is the product probability measure
giving configuration `x` the mass `∏ v, q v (x v)`.

This file connects the measure-theoretic evidence lower bound `MeasureTheory.Measure.elbo` to the
algebraic free entropy `meanFieldFreeEntropy` of `TauCeti.Probability.GraphicalModel.MeanField.Gain`
and establishes the optimality of a single coordinate update as well as the monotonicity,
fixed-point characterization, and limit-point convergence of coordinate-ascent sweeps.

## Main definitions

* `TauCeti.GraphicalModel.lawMeasure`: the discrete measure `∑ x, (p x : ℝ≥0∞) • Measure.dirac x`.
* `TauCeti.GraphicalModel.productLaw`: the product measure giving `x` mass `∏ v, q v (x v)`.
* `TauCeti.GraphicalModel.caviSweep`: sequential CAVI coordinate updates along a list of vertices.

## Main results

* `TauCeti.GraphicalModel.sum_negMulLog_prod`: the joint entropy of a product distribution is the
  sum of the factor entropies.
* `TauCeti.GraphicalModel.meanFieldFreeEntropy_update_le_caviUpdate` and
  `TauCeti.GraphicalModel.meanFieldFreeEntropy_update_eq_caviUpdate_iff`: `caviCoord p q v` is the
  unique maximizer of `meanFieldFreeEntropy` over `simplex (X v)`.
* `TauCeti.GraphicalModel.elbo_productLaw_eq_sum` and
  `TauCeti.GraphicalModel.elbo_productLaw_eq_meanFieldFreeEntropy`: on a space with measurable
  singletons, when `p` is positive on the support of `productLaw q`, `elbo (lawMeasure p)
  (productLaw q)` equals `meanFieldFreeEntropy p q`.
* `TauCeti.GraphicalModel.elbo_caviUpdate_sub_elbo`,
  `TauCeti.GraphicalModel.elbo_update_le_elbo_caviUpdate`, and
  `TauCeti.GraphicalModel.elbo_update_eq_elbo_caviUpdate_iff`: for a positive law `p`, updating the
  factor at `v` increases the ELBO by the relative entropy of `q v` from `caviCoord p q v`, and
  `caviCoord p q v` is the unique maximizer over `simplex (X v)`.
* `TauCeti.GraphicalModel.caviSweep_eq_self_iff_forall_mem` and
  `TauCeti.GraphicalModel.caviSweep_eq_self_iff`: a product law is fixed by a sweep through `l`
  exactly when every vertex in `l` already equals its CAVI update.
* `TauCeti.GraphicalModel.exists_mapClusterPt_caviSweep_iterate` and
  `TauCeti.GraphicalModel.mem_productSimplex_and_caviCoord_eq_of_mapClusterPt`: sweep iterates
  stay in the compact set `productSimplex`, admit a cluster point, and every cluster point lies in
  `productSimplex` and is fixed at every vertex visited by `l`.
* `TauCeti.GraphicalModel.caviSweep_iterate`: combines ELBO monotonicity, the `log Z` upper bound,
  the fixed-point characterization, and cluster-point stationarity along sweeps visiting every
  vertex.

## References

* D. M. Blei, A. Kucukelbir, and J. D. McAuliffe, *Variational inference: a review for
  statisticians*, J. Amer. Statist. Assoc. 112 (2017), 859–877; arXiv:1601.00670v9, Section 2.4,
  equations (18)–(19).
* M. J. Wainwright and M. I. Jordan, *Graphical models, exponential families, and variational
  inference*, Found. Trends Mach. Learn. 1 (2008), Example 5.2, equations (5.16)–(5.17).
-/

public section

noncomputable section

open Finset Function MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace TauCeti.GraphicalModel

/-! ### Compactness of the product simplex -/

/-- The product of finite-dimensional probability simplices is compact. -/
theorem isCompact_productSimplex {V : Type*} {X : V → Type*} [∀ v, Finite (X v)] :
    IsCompact (productSimplex (X := X)) := by
  rw [productSimplex_def]
  exact isCompact_univ_pi fun v ↦ isCompact_simplex (X v)

/-- Replacing one coordinate of a point in `productSimplex` by a point of `simplex (X v)` stays in
`productSimplex`. -/
theorem update_mem_productSimplex {V : Type*} [DecidableEq V] {X : V → Type*}
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) (v : V) {r : X v → ℝ}
    (hr : r ∈ simplex (X v)) : update q v r ∈ productSimplex := by
  rw [productSimplex_def, Set.update_mem_pi_iff]
  exact ⟨fun w _ ↦ mem_productSimplex_iff.1 hq w, fun _ ↦ hr⟩

section FreeEntropy

variable {V : Type*} {X : V → Type*} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

/-! ### Product entropy, coordinate optimality, and continuity -/

private theorem negMulLog_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) :
    Real.negMulLog (∏ w ∈ s, g w) =
      ∑ w ∈ s, (∏ u ∈ s.erase w, g u) * Real.negMulLog (g w) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert v s hv ih =>
    rw [prod_insert hv, Real.negMulLog_mul, ih, sum_insert hv, erase_insert hv, mul_sum]
    congr 1
    refine sum_congr rfl fun w hw ↦ ?_
    have hvw : v ≠ w := fun h ↦ hv (h ▸ hw)
    rw [erase_insert_of_ne hvw, prod_insert (fun h ↦ hv (mem_of_mem_erase h)), mul_assoc]

/-- The entropy of a product distribution whose factors each sum to one is the sum of the factor
entropies. -/
theorem sum_negMulLog_prod {q : ∀ v, X v → ℝ} (hq : ∀ v, ∑ a, q v a = 1) :
    ∑ x : ∀ v, X v, Real.negMulLog (∏ w, q w (x w)) = ∑ w, entropy (q w) := by
  simp_rw [negMulLog_prod univ (fun w ↦ q w _)]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  have hprod (x : ∀ v, X v) :
      (∏ u ∈ univ.erase w, q u (x u)) * Real.negMulLog (q w (x w)) =
        ∏ u, update q w (fun a ↦ Real.negMulLog (q w a)) u (x u) := by
    rw [← mul_prod_erase univ _ (mem_univ w), update_self, mul_comm]
    congr 1
    exact prod_congr rfl fun u hu ↦ by rw [update_of_ne (ne_of_mem_erase hu)]
  simp_rw [hprod, ← Fintype.prod_sum]
  rw [← mul_prod_erase univ _ (mem_univ w), update_self, entropy_def]
  have hrest : ∏ u ∈ univ.erase w, ∑ a, update q w (fun b ↦ Real.negMulLog (q w b)) u a = 1 :=
    prod_eq_one fun u hu ↦ by rw [update_of_ne (ne_of_mem_erase hu), hq u]
  rw [hrest, mul_one]

/-- When each factor sums to one, `meanFieldFreeEntropy` equals the expected log target plus the
joint entropy of the product weights. -/
theorem meanFieldFreeEntropy_eq_sum_negMulLog_prod (p : (∀ v, X v) → ℝ≥0) {q : ∀ v, X v → ℝ}
    (hq : ∀ v, ∑ a, q v a = 1) :
    meanFieldFreeEntropy p q =
      ∑ x : ∀ w, X w, (∏ w, q w (x w)) * Real.log (p x) +
        ∑ x : ∀ w, X w, Real.negMulLog (∏ w, q w (x w)) := by
  rw [meanFieldFreeEntropy_def, sum_negMulLog_prod hq]

/-- Exact gain of replacing an arbitrary unit-sum factor `r` at `v` by `caviCoord p q v`. -/
theorem meanFieldFreeEntropy_caviUpdate_sub_update (p : (∀ v, X v) → ℝ≥0) (q : ∀ v, X v → ℝ)
    (v : V) {r : X v → ℝ} (hr : ∑ a, r a = 1) :
    meanFieldFreeEntropy p (caviUpdate p q v) - meanFieldFreeEntropy p (update q v r) =
      ∑ a, r a * Real.log (r a / caviCoord p q v a) := by
  have h := meanFieldFreeEntropy_caviUpdate_sub p (update q v r) v (by simpa using hr)
  simpa only [caviUpdate_update, caviCoord_update, update_self] using h

/-- Replacing the factor at `v` by `caviCoord p q v` maximizes `meanFieldFreeEntropy` over all
probability vectors `r` on `X v`. -/
theorem meanFieldFreeEntropy_update_le_caviUpdate (p : (∀ v, X v) → ℝ≥0) (q : ∀ v, X v → ℝ)
    (v : V) {r : X v → ℝ} (hr : r ∈ simplex (X v)) :
    meanFieldFreeEntropy p (update q v r) ≤ meanFieldFreeEntropy p (caviUpdate p q v) := by
  have : Nonempty (X v) := nonempty_of_mem_simplex hr
  have hsub := meanFieldFreeEntropy_caviUpdate_sub_update p q v (mem_simplex_iff.1 hr).right
  have hkl := neg_log_sum_le_sum_mul_log_div (caviCoord_pos p q v) hr
  rw [sum_caviCoord, Real.log_one, neg_zero] at hkl
  linarith

/-- The free entropy at `update q v r` matches `caviUpdate p q v` if and only if
`r = caviCoord p q v`. -/
theorem meanFieldFreeEntropy_update_eq_caviUpdate_iff (p : (∀ v, X v) → ℝ≥0) (q : ∀ v, X v → ℝ)
    (v : V) {r : X v → ℝ} (hr : r ∈ simplex (X v)) :
    meanFieldFreeEntropy p (update q v r) = meanFieldFreeEntropy p (caviUpdate p q v) ↔
      r = caviCoord p q v := by
  have : Nonempty (X v) := nonempty_of_mem_simplex hr
  have hsub := meanFieldFreeEntropy_caviUpdate_sub_update p q v (mem_simplex_iff.1 hr).right
  have heq := sum_mul_log_div_eq_neg_log_sum_iff (caviCoord_pos p q v) hr
  have hnorm : normalizeWeights (caviCoord p q v) = caviCoord p q v := by
    funext a
    rw [normalizeWeights_apply, sum_caviCoord, div_one]
  rw [sum_caviCoord, Real.log_one, neg_zero, hnorm] at heq
  rw [eq_comm, ← sub_eq_zero, hsub, heq]

/-- A CAVI coordinate update does not decrease `meanFieldFreeEntropy`. -/
theorem meanFieldFreeEntropy_le_caviUpdate (p : (∀ v, X v) → ℝ≥0) {q : ∀ v, X v → ℝ} {v : V}
    (hqv : q v ∈ simplex (X v)) :
    meanFieldFreeEntropy p q ≤ meanFieldFreeEntropy p (caviUpdate p q v) := by
  simpa only [update_eq_self] using meanFieldFreeEntropy_update_le_caviUpdate p q v hqv

/-- A CAVI coordinate update leaves `meanFieldFreeEntropy` unchanged if and only if the factor
at `v` already equals its CAVI update. -/
theorem meanFieldFreeEntropy_eq_caviUpdate_iff (p : (∀ v, X v) → ℝ≥0) {q : ∀ v, X v → ℝ} {v : V}
    (hqv : q v ∈ simplex (X v)) :
    meanFieldFreeEntropy p q = meanFieldFreeEntropy p (caviUpdate p q v) ↔
      q v = caviCoord p q v := by
  simpa only [update_eq_self] using meanFieldFreeEntropy_update_eq_caviUpdate_iff p q v hqv

/-- For a product law supported where `p` is positive, `meanFieldFreeEntropy p q` is bounded above
by `log (∑ x, p x)`. -/
theorem meanFieldFreeEntropy_le_log {p : (∀ v, X v) → ℝ≥0} {q : ∀ v, X v → ℝ}
    (hq : q ∈ productSimplex) (hp : ∀ x, (∏ w, q w (x w)) ≠ 0 → p x ≠ 0) :
    meanFieldFreeEntropy p q ≤ Real.log (∑ x, (p x : ℝ)) := by
  have hprod : (fun x : ∀ w, X w ↦ ∏ w, q w (x w)) ∈ simplex (∀ w, X w) :=
    prod_mem_simplex fun v ↦ mem_productSimplex_iff.1 hq v
  obtain ⟨hnn, hsum⟩ := mem_simplex_iff.1 hprod
  have hls := sum_mul_log_div_le_of_nonneg (s := univ)
    (a := fun x ↦ ∏ w, q w (x w)) (b := fun x ↦ (p x : ℝ))
    (fun x _ ↦ hnn x) (fun x _ ↦ NNReal.coe_nonneg _)
    (fun x _ hpx ↦ not_not.1 fun hqx ↦ hp x hqx (NNReal.coe_eq_zero.1 hpx))
  rw [hsum, one_mul, one_div, Real.log_inv] at hls
  have hterm (x : ∀ w, X w) :
      (∏ w, q w (x w)) * Real.log ((∏ w, q w (x w)) / (p x : ℝ)) =
        -((∏ w, q w (x w)) * Real.log (p x) + Real.negMulLog (∏ w, q w (x w))) := by
    by_cases hqx : (∏ w, q w (x w)) = 0
    · simp [hqx]
    · have hpx : (p x : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hp x hqx)
      rw [Real.log_div hqx hpx, Real.negMulLog]
      ring
  simp_rw [hterm, sum_neg_distrib, sum_add_distrib] at hls
  rw [meanFieldFreeEntropy_eq_sum_negMulLog_prod p fun v ↦
    (mem_simplex_iff.1 (mem_productSimplex_iff.1 hq v)).right]
  linarith

@[fun_prop]
theorem continuous_expectedLog (p : (∀ v, X v) → ℝ≥0) (v : V) :
    Continuous fun q : ∀ w, X w → ℝ ↦ expectedLog p q v := by
  classical
  refine continuous_pi fun a ↦ ?_
  simp_rw [expectedLog_apply]
  refine continuous_finsetSum _ fun y _ ↦
    (continuous_finsetProd _ fun w _ ↦ ?_).mul continuous_const
  by_cases hw : w = v
  · subst hw
    simp only [update_self]
    exact continuous_const
  · simp only [update_of_ne hw]
    exact (continuous_apply (y w)).comp (continuous_apply w)

@[fun_prop]
theorem continuous_caviCoord (p : (∀ v, X v) → ℝ≥0) (v : V) :
    Continuous fun q : ∀ w, X w → ℝ ↦ caviCoord p q v := by
  simp_rw [caviCoord_def]
  exact differentiable_softmax.continuous.comp (continuous_expectedLog p v)

@[fun_prop]
theorem continuous_caviUpdate (p : (∀ v, X v) → ℝ≥0) (v : V) :
    Continuous fun q : ∀ w, X w → ℝ ↦ caviUpdate p q v := by
  refine continuous_pi fun w ↦ ?_
  by_cases hw : w = v
  · subst hw
    simpa only [caviUpdate_self] using continuous_caviCoord p w
  · simpa only [caviUpdate_of_ne (h := hw)] using continuous_apply w

@[fun_prop]
theorem continuous_meanFieldFreeEntropy (p : (∀ v, X v) → ℝ≥0) :
    Continuous (meanFieldFreeEntropy p) := by
  have heq : meanFieldFreeEntropy p = fun q ↦
      ∑ x : ∀ v, X v, (∏ w, q w (x w)) * Real.log (p x) +
        ∑ w, ∑ a, Real.negMulLog (q w a) := by
    funext q
    simp only [meanFieldFreeEntropy_def, entropy_def]
  rw [heq]
  refine (continuous_finsetSum _ fun x _ ↦ ?_).add
    (continuous_finsetSum _ fun w _ ↦ continuous_finsetSum _ fun a _ ↦ ?_)
  · exact (continuous_finsetProd _ fun w _ ↦
      (continuous_apply (x w)).comp (continuous_apply w)).mul continuous_const
  · exact Real.continuous_negMulLog.comp ((continuous_apply a).comp (continuous_apply w))

end FreeEntropy

/-! ### Discrete measures and the evidence lower bound -/

section Measures

variable {V : Type*} {X : V → Type*} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [MeasurableSpace (∀ v, X v)]

/-- The finite discrete measure `∑ x, (p x : ℝ≥0∞) • Measure.dirac x` on configurations. -/
def lawMeasure (p : (∀ v, X v) → ℝ≥0) : Measure (∀ v, X v) :=
  ∑ x, (p x : ℝ≥0∞) • Measure.dirac x

theorem lawMeasure_def (p : (∀ v, X v) → ℝ≥0) :
    lawMeasure p = ∑ x, (p x : ℝ≥0∞) • Measure.dirac x := (rfl)

/-- The total mass of `lawMeasure p` is `∑ x, (p x : ℝ≥0∞)`. -/
@[simp] theorem lawMeasure_univ (p : (∀ v, X v) → ℝ≥0) :
    lawMeasure p Set.univ = ∑ x, (p x : ℝ≥0∞) := by simp [lawMeasure_def]

/-- The real total mass of `lawMeasure p` is `∑ x, (p x : ℝ)`. -/
@[simp] theorem lawMeasure_real_univ (p : (∀ v, X v) → ℝ≥0) :
    (lawMeasure p).real Set.univ = ∑ x, (p x : ℝ) := by
  simp [measureReal_def, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top)]

instance isFiniteMeasure_lawMeasure (p : (∀ v, X v) → ℝ≥0) : IsFiniteMeasure (lawMeasure p) :=
  ⟨by rw [lawMeasure_univ]; exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.coe_lt_top⟩

/-- The product law of `q`, assigning to each configuration `x` the mass `∏ v, q v (x v)`. -/
def productLaw (q : ∀ v, X v → ℝ) : Measure (∀ v, X v) :=
  ∑ x, ENNReal.ofReal (∏ v, q v (x v)) • Measure.dirac x

theorem productLaw_def (q : ∀ v, X v → ℝ) :
    productLaw q = ∑ x, ENNReal.ofReal (∏ v, q v (x v)) • Measure.dirac x := (rfl)

/-- The total mass of `productLaw q` is `∑ x, ENNReal.ofReal (∏ v, q v (x v))`. -/
@[simp] theorem productLaw_univ (q : ∀ v, X v → ℝ) :
    productLaw q Set.univ = ∑ x : ∀ v, X v, ENNReal.ofReal (∏ v, q v (x v)) := by
  simp [productLaw_def]

instance isFiniteMeasure_productLaw (q : ∀ v, X v → ℝ) : IsFiniteMeasure (productLaw q) :=
  ⟨by rw [productLaw_univ]; exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top⟩

/-- For `q ∈ productSimplex`, `productLaw q` is a probability measure. -/
theorem isProbabilityMeasure_productLaw {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) :
    IsProbabilityMeasure (productLaw q) := by
  have hprod := mem_simplex_iff.1 (prod_mem_simplex fun v ↦ mem_productSimplex_iff.1 hq v)
  exact ⟨by rw [productLaw_univ, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hprod.left x),
    hprod.right, ENNReal.ofReal_one]⟩

section MeasurableSingletons

variable [MeasurableSingletonClass (∀ v, X v)]

private theorem sum_smul_dirac_singleton (f : (∀ v, X v) → ℝ≥0∞) (x : ∀ v, X v) :
    (∑ y : ∀ v, X v, f y • Measure.dirac y) {x} = f x := by
  classical
  rw [sum_apply, sum_eq_single x]
  · simp
  · intro y _ hy; simp [Measure.dirac_apply' _ (measurableSet_singleton x), hy.symm]
  · simp

/-- At a configuration `x`, `lawMeasure p` puts mass `p x` on `{x}`. -/
@[simp] theorem lawMeasure_singleton (p : (∀ v, X v) → ℝ≥0) (x : ∀ v, X v) :
    lawMeasure p {x} = p x := sum_smul_dirac_singleton (fun y ↦ (p y : ℝ≥0∞)) x

/-- The real singleton mass of `lawMeasure p` at `x` is `p x`. -/
@[simp] theorem lawMeasure_real_singleton (p : (∀ v, X v) → ℝ≥0) (x : ∀ v, X v) :
    (lawMeasure p).real {x} = p x := by simp [measureReal_def]

/-- At a configuration `x`, `productLaw q` puts mass `ENNReal.ofReal (∏ v, q v (x v))` on `{x}`. -/
@[simp] theorem productLaw_singleton (q : ∀ v, X v → ℝ) (x : ∀ v, X v) :
    productLaw q {x} = ENNReal.ofReal (∏ v, q v (x v)) :=
  sum_smul_dirac_singleton (fun y ↦ ENNReal.ofReal (∏ v, q v (y v))) x

/-- For nonnegative factors `q`, the real singleton mass of `productLaw q` at `x` is
`∏ v, q v (x v)`. -/
theorem productLaw_real_singleton {q : ∀ v, X v → ℝ} (hq : ∀ v a, 0 ≤ q v a) (x : ∀ v, X v) :
    (productLaw q).real {x} = ∏ v, q v (x v) := by
  rw [measureReal_def, productLaw_singleton, ENNReal.toReal_ofReal (prod_nonneg fun v _ ↦ hq v _)]

/-- **Evidence lower bound at atoms.** On a space with measurable singletons, for nonnegative
factors `q` and a law `p` positive on the support of `productLaw q`, the measure-theoretic ELBO
equals `∑ x, (∏ w, q w (x w)) * log (p x) + ∑ x, negMulLog (∏ w, q w (x w))`. -/
theorem elbo_productLaw_eq_sum {p : (∀ v, X v) → ℝ≥0} {q : ∀ v, X v → ℝ}
    (hq : ∀ v a, 0 ≤ q v a) (hp : ∀ x, (∏ w, q w (x w)) ≠ 0 → p x ≠ 0) :
    Measure.elbo (lawMeasure p) (productLaw q) =
      ∑ x : ∀ w, X w, (∏ w, q w (x w)) * Real.log (p x) +
        ∑ x : ∀ w, X w, Real.negMulLog (∏ w, q w (x w)) := by
  rw [Measure.elbo_eq_integral_llr, integral_fintype Integrable.of_finite, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, productLaw_real_singleton hq]
  by_cases hqx : (∏ w, q w (x w)) = 0
  · simp [hqx]
  · have hpos : 0 < ∏ w, q w (x w) := lt_of_le_of_ne (prod_nonneg fun w _ ↦ hq w _) (Ne.symm hqx)
    have hQ0 : productLaw q {x} ≠ 0 := by
      rw [productLaw_singleton]
      exact (ENNReal.ofReal_pos.2 hpos).ne'
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hQ0 (measure_ne_top _ _),
      lawMeasure_real_singleton, productLaw_real_singleton hq,
      Real.log_div (NNReal.coe_ne_zero.2 (hp x hqx)) hqx, Real.negMulLog]
    ring

/-- On a space with measurable singletons, for `q ∈ productSimplex` and `p` positive on the
support of `productLaw q`, `elbo (lawMeasure p) (productLaw q)` is `meanFieldFreeEntropy p q`. -/
theorem elbo_productLaw_eq_meanFieldFreeEntropy {p : (∀ v, X v) → ℝ≥0} {q : ∀ v, X v → ℝ}
    (hq : q ∈ productSimplex) (hp : ∀ x, (∏ w, q w (x w)) ≠ 0 → p x ≠ 0) :
    Measure.elbo (lawMeasure p) (productLaw q) = meanFieldFreeEntropy p q := by
  have hmem := fun v ↦ mem_simplex_iff.1 (mem_productSimplex_iff.1 hq v)
  rw [elbo_productLaw_eq_sum (fun v a ↦ (hmem v).left a) hp,
    meanFieldFreeEntropy_eq_sum_negMulLog_prod p (fun v ↦ (hmem v).right)]

/-- For `q ∈ productSimplex` and `p` positive on the support of `productLaw q`, the evidence lower
bound is at most `log (∑ x, p x)`. -/
theorem elbo_productLaw_le_log {p : (∀ v, X v) → ℝ≥0} {q : ∀ v, X v → ℝ}
    (hq : q ∈ productSimplex) (hp : ∀ x, (∏ w, q w (x w)) ≠ 0 → p x ≠ 0) :
    Measure.elbo (lawMeasure p) (productLaw q) ≤ Real.log (∑ x, (p x : ℝ)) := by
  rw [elbo_productLaw_eq_meanFieldFreeEntropy hq hp]
  exact meanFieldFreeEntropy_le_log hq hp

/-- **Exact gain of a CAVI coordinate update.** For a positive law `p` and `q ∈ productSimplex`,
updating the factor at `v` raises the evidence lower bound by exactly the relative entropy of
`q v` from `caviCoord p q v`. -/
theorem elbo_caviUpdate_sub_elbo {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) (v : V) :
    Measure.elbo (lawMeasure p) (productLaw (caviUpdate p q v)) -
        Measure.elbo (lawMeasure p) (productLaw q) =
      ∑ a, q v a * Real.log (q v a / caviCoord p q v a) := by
  rw [elbo_productLaw_eq_meanFieldFreeEntropy (caviUpdate_mem_productSimplex p q v hq)
      (fun x _ ↦ (hp x).ne'),
    elbo_productLaw_eq_meanFieldFreeEntropy hq (fun x _ ↦ (hp x).ne')]
  exact meanFieldFreeEntropy_caviUpdate_sub p q v
    (mem_simplex_iff.1 (mem_productSimplex_iff.1 hq v)).right

/-- For a positive law `p` and `q ∈ productSimplex`, updating the factor at `v` to
`caviCoord p q v` maximizes the evidence lower bound over all probability vectors `r` on `X v`. -/
theorem elbo_update_le_elbo_caviUpdate {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) (v : V) {r : X v → ℝ} (hr : r ∈ simplex (X v)) :
    Measure.elbo (lawMeasure p) (productLaw (update q v r)) ≤
      Measure.elbo (lawMeasure p) (productLaw (caviUpdate p q v)) := by
  rw [elbo_productLaw_eq_meanFieldFreeEntropy (update_mem_productSimplex hq v hr)
      (fun x _ ↦ (hp x).ne'),
    elbo_productLaw_eq_meanFieldFreeEntropy (caviUpdate_mem_productSimplex p q v hq)
      (fun x _ ↦ (hp x).ne')]
  exact meanFieldFreeEntropy_update_le_caviUpdate p q v hr

/-- For a positive law `p` and `q ∈ productSimplex`, `caviCoord p q v` is the unique maximizer of
the evidence lower bound over probability vectors `r` on `X v`. -/
theorem elbo_update_eq_elbo_caviUpdate_iff {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) (v : V) {r : X v → ℝ} (hr : r ∈ simplex (X v)) :
    Measure.elbo (lawMeasure p) (productLaw (update q v r)) =
        Measure.elbo (lawMeasure p) (productLaw (caviUpdate p q v)) ↔
      r = caviCoord p q v := by
  rw [elbo_productLaw_eq_meanFieldFreeEntropy (update_mem_productSimplex hq v hr)
      (fun x _ ↦ (hp x).ne'),
    elbo_productLaw_eq_meanFieldFreeEntropy (caviUpdate_mem_productSimplex p q v hq)
      (fun x _ ↦ (hp x).ne')]
  exact meanFieldFreeEntropy_update_eq_caviUpdate_iff p q v hr

/-- A CAVI coordinate update does not decrease the evidence lower bound of a positive law. -/
theorem elbo_le_elbo_caviUpdate {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) (v : V) :
    Measure.elbo (lawMeasure p) (productLaw q) ≤
      Measure.elbo (lawMeasure p) (productLaw (caviUpdate p q v)) := by
  simpa only [update_eq_self] using
    elbo_update_le_elbo_caviUpdate hp hq v (mem_productSimplex_iff.1 hq v)

/-- A CAVI coordinate update leaves the evidence lower bound unchanged if and only if the factor
at `v` already equals `caviCoord p q v`. -/
theorem elbo_eq_elbo_caviUpdate_iff {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) (v : V) :
    Measure.elbo (lawMeasure p) (productLaw q) =
        Measure.elbo (lawMeasure p) (productLaw (caviUpdate p q v)) ↔
      q v = caviCoord p q v := by
  simpa only [update_eq_self] using
    elbo_update_eq_elbo_caviUpdate_iff hp hq v (mem_productSimplex_iff.1 hq v)

end MeasurableSingletons

end Measures

/-! ### Sweeps: monotonicity, fixed points, and limit points -/

section Sweeps

variable {V : Type*} {X : V → Type*} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

/-- One coordinate-ascent sweep: apply `caviUpdate` sequentially at the vertices in `l`. -/
def caviSweep (p : (∀ v, X v) → ℝ≥0) (l : List V) (q : ∀ v, X v → ℝ) : ∀ v, X v → ℝ :=
  l.foldl (fun q v ↦ caviUpdate p q v) q

theorem caviSweep_def (p : (∀ v, X v) → ℝ≥0) (l : List V) (q : ∀ v, X v → ℝ) :
    caviSweep p l q = l.foldl (fun q v ↦ caviUpdate p q v) q := (rfl)

@[simp] theorem caviSweep_nil (p : (∀ v, X v) → ℝ≥0) (q : ∀ v, X v → ℝ) :
    caviSweep p [] q = q := (rfl)

@[simp] theorem caviSweep_cons (p : (∀ v, X v) → ℝ≥0) (v : V) (l : List V) (q : ∀ v, X v → ℝ) :
    caviSweep p (v :: l) q = caviSweep p l (caviUpdate p q v) := (rfl)

theorem caviSweep_append (p : (∀ v, X v) → ℝ≥0) (l₁ l₂ : List V) (q : ∀ v, X v → ℝ) :
    caviSweep p (l₁ ++ l₂) q = caviSweep p l₂ (caviSweep p l₁ q) := by
  simp [caviSweep_def, List.foldl_append]

/-- A CAVI sweep preserves the product simplex. -/
theorem caviSweep_mem_productSimplex (p : (∀ v, X v) → ℝ≥0) (l : List V) {q : ∀ v, X v → ℝ}
    (hq : q ∈ productSimplex) : caviSweep p l q ∈ productSimplex := by
  induction l generalizing q with
  | nil => exact hq
  | cons v _ ih => exact ih (caviUpdate_mem_productSimplex p q v hq)

/-- Iterated CAVI sweeps remain in the product simplex. -/
theorem caviSweep_iterate_mem_productSimplex (p : (∀ v, X v) → ℝ≥0) (l : List V)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) (k : ℕ) :
    (caviSweep p l)^[k] q ∈ productSimplex := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => simpa only [iterate_succ_apply] using ih (caviSweep_mem_productSimplex p l hq)

@[fun_prop]
theorem continuous_caviSweep (p : (∀ v, X v) → ℝ≥0) (l : List V) :
    Continuous (caviSweep p l) := by
  induction l with
  | nil => exact continuous_id
  | cons v l ih =>
    have heq : caviSweep p (v :: l) = caviSweep p l ∘ fun q ↦ caviUpdate p q v :=
      funext fun q ↦ caviSweep_cons p v l q
    rw [heq]
    exact ih.comp (continuous_caviUpdate p v)

/-- A CAVI sweep does not decrease `meanFieldFreeEntropy`. -/
theorem meanFieldFreeEntropy_le_caviSweep (p : (∀ v, X v) → ℝ≥0) (l : List V)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) :
    meanFieldFreeEntropy p q ≤ meanFieldFreeEntropy p (caviSweep p l q) := by
  induction l generalizing q with
  | nil => exact le_rfl
  | cons v _ ih =>
    exact (meanFieldFreeEntropy_le_caviUpdate p (mem_productSimplex_iff.1 hq v)).trans
      (ih (caviUpdate_mem_productSimplex p q v hq))

/-- Along iterated CAVI sweeps, `meanFieldFreeEntropy` is nondecreasing. -/
theorem monotone_meanFieldFreeEntropy_caviSweep_iterate (p : (∀ v, X v) → ℝ≥0) (l : List V)
    {q₀ : ∀ v, X v → ℝ} (hq₀ : q₀ ∈ productSimplex) :
    Monotone fun k : ℕ ↦ meanFieldFreeEntropy p ((caviSweep p l)^[k] q₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [iterate_succ_apply']
  exact meanFieldFreeEntropy_le_caviSweep p l (caviSweep_iterate_mem_productSimplex p l hq₀ k)

/-- A sweep through `l` leaves `meanFieldFreeEntropy` unchanged if and only if every vertex in `l`
already equals its CAVI update. -/
theorem meanFieldFreeEntropy_caviSweep_eq_iff (p : (∀ v, X v) → ℝ≥0) (l : List V)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) :
    meanFieldFreeEntropy p (caviSweep p l q) = meanFieldFreeEntropy p q ↔
      ∀ v ∈ l, caviCoord p q v = q v := by
  induction l generalizing q with
  | nil => simp
  | cons v l ih =>
    have h1 := meanFieldFreeEntropy_le_caviUpdate p (mem_productSimplex_iff.1 hq v)
    have h2 := meanFieldFreeEntropy_le_caviSweep p l (caviUpdate_mem_productSimplex p q v hq)
    constructor
    · intro h
      have hv : caviCoord p q v = q v :=
        ((meanFieldFreeEntropy_eq_caviUpdate_iff p (mem_productSimplex_iff.1 hq v)).1
          (le_antisymm h1 (h ▸ h2))).symm
      have hupd : caviUpdate p q v = q := by rw [caviUpdate_def, hv, update_eq_self]
      rw [caviSweep_cons, hupd] at h
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hwl
      · exact hv
      · exact (ih hq).1 h w hwl
    · intro h
      have hupd : caviUpdate p q v = q := by
        rw [caviUpdate_def, h v List.mem_cons_self, update_eq_self]
      rw [caviSweep_cons, hupd]
      exact (ih hq).2 fun w hw ↦ h w (List.mem_cons_of_mem v hw)

/-- A product law is fixed by `caviSweep p l` if and only if every vertex in `l` already equals its
CAVI update. -/
theorem caviSweep_eq_self_iff_forall_mem (p : (∀ v, X v) → ℝ≥0) (l : List V)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) :
    caviSweep p l q = q ↔ ∀ v ∈ l, caviCoord p q v = q v := by
  constructor
  · intro h
    exact (meanFieldFreeEntropy_caviSweep_eq_iff p l hq).1 (congrArg (meanFieldFreeEntropy p) h)
  · intro h
    induction l with
    | nil => rfl
    | cons v l ih =>
      have hupd : caviUpdate p q v = q := by
        rw [caviUpdate_def, h v List.mem_cons_self, update_eq_self]
      rw [caviSweep_cons, hupd]
      exact ih fun w hw ↦ h w (List.mem_cons_of_mem v hw)

/-- When `l` visits every vertex, a product law is fixed by `caviSweep p l` if and only if every
factor equals its CAVI update. -/
theorem caviSweep_eq_self_iff (p : (∀ v, X v) → ℝ≥0) {l : List V} (hl : ∀ v, v ∈ l)
    {q : ∀ v, X v → ℝ} (hq : q ∈ productSimplex) :
    caviSweep p l q = q ↔ ∀ v, caviCoord p q v = q v := by
  rw [caviSweep_eq_self_iff_forall_mem p l hq]
  exact ⟨fun h v ↦ h v (hl v), fun h v _ ↦ h v⟩

/-- The sequence of CAVI sweep iterates admits a cluster point. -/
theorem exists_mapClusterPt_caviSweep_iterate (p : (∀ v, X v) → ℝ≥0) (l : List V)
    {q₀ : ∀ v, X v → ℝ} (hq₀ : q₀ ∈ productSimplex) :
    ∃ q, MapClusterPt q atTop fun k : ℕ ↦ (caviSweep p l)^[k] q₀ := by
  obtain ⟨q, -, hq⟩ := isCompact_productSimplex.exists_mapClusterPt (f := atTop)
    (Filter.tendsto_principal.2 <| Eventually.of_forall fun k ↦
      caviSweep_iterate_mem_productSimplex p l hq₀ k)
  exact ⟨q, hq⟩

/-- Every cluster point of the CAVI sweep iterates lies in `productSimplex` and is fixed at every
vertex visited by `l`. -/
theorem mem_productSimplex_and_caviCoord_eq_of_mapClusterPt (p : (∀ v, X v) → ℝ≥0) (l : List V)
    {q₀ : ∀ v, X v → ℝ} (hq₀ : q₀ ∈ productSimplex) {q : ∀ v, X v → ℝ}
    (hq : MapClusterPt q atTop fun k : ℕ ↦ (caviSweep p l)^[k] q₀) :
    q ∈ productSimplex ∧ ∀ v ∈ l, caviCoord p q v = q v := by
  have hmem : q ∈ productSimplex :=
    isCompact_productSimplex.isClosed.mem_of_mapClusterPt hq
      (Eventually.of_forall fun k ↦ caviSweep_iterate_mem_productSimplex p l hq₀ k)
  refine ⟨hmem, (meanFieldFreeEntropy_caviSweep_eq_iff p l hmem).1 ?_⟩
  set u : ℕ → ∀ v, X v → ℝ := fun k ↦ (caviSweep p l)^[k] q₀
  have hbdd : BddAbove (Set.range fun k ↦ meanFieldFreeEntropy p (u k)) := by
    obtain ⟨M, hM⟩ := (isCompact_productSimplex.image
      (continuous_meanFieldFreeEntropy p)).bddAbove
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hM ⟨u k, caviSweep_iterate_mem_productSimplex p l hq₀ k, rfl⟩
  set L := ⨆ k, meanFieldFreeEntropy p (u k)
  have hlim : Tendsto (fun k ↦ meanFieldFreeEntropy p (u k)) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (monotone_meanFieldFreeEntropy_caviSweep_iterate p l hq₀) hbdd
  have hlim_succ : Tendsto (fun k ↦ meanFieldFreeEntropy p (caviSweep p l (u k))) atTop (𝓝 L) := by
    simpa only [u, ← iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).2 hlim
  have h1 : meanFieldFreeEntropy p q = L :=
    eq_of_nhds_neBot (ClusterPt.mono
      (hq.continuousAt_comp (continuous_meanFieldFreeEntropy p).continuousAt) hlim).neBot
  have h2 : meanFieldFreeEntropy p (caviSweep p l q) = L :=
    eq_of_nhds_neBot (ClusterPt.mono (hq.continuousAt_comp
      ((continuous_meanFieldFreeEntropy p).comp (continuous_caviSweep p l)).continuousAt)
      hlim_succ).neBot
  rw [h1, h2]

section ELBOSweeps

variable [MeasurableSpace (∀ v, X v)] [MeasurableSingletonClass (∀ v, X v)]

/-- Along iterated CAVI sweeps for a positive law, the evidence lower bound is nondecreasing. -/
theorem monotone_elbo_productLaw_caviSweep_iterate {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    (l : List V) {q₀ : ∀ v, X v → ℝ} (hq₀ : q₀ ∈ productSimplex) :
    Monotone fun k : ℕ ↦ Measure.elbo (lawMeasure p) (productLaw ((caviSweep p l)^[k] q₀)) := by
  have heq : (fun k : ℕ ↦ Measure.elbo (lawMeasure p) (productLaw ((caviSweep p l)^[k] q₀))) =
      fun k : ℕ ↦ meanFieldFreeEntropy p ((caviSweep p l)^[k] q₀) :=
    funext fun k ↦ elbo_productLaw_eq_meanFieldFreeEntropy
      (caviSweep_iterate_mem_productSimplex p l hq₀ k) (fun x _ ↦ (hp x).ne')
  rw [heq]
  exact monotone_meanFieldFreeEntropy_caviSweep_iterate p l hq₀

/-- Along iterated CAVI sweeps for a positive law, the evidence lower bound is bounded above by
`log (∑ x, p x)`. -/
theorem elbo_productLaw_caviSweep_iterate_le_log {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    (l : List V) {q₀ : ∀ v, X v → ℝ} (hq₀ : q₀ ∈ productSimplex) (k : ℕ) :
    Measure.elbo (lawMeasure p) (productLaw ((caviSweep p l)^[k] q₀)) ≤
      Real.log (∑ x, (p x : ℝ)) :=
  elbo_productLaw_le_log (caviSweep_iterate_mem_productSimplex p l hq₀ k) (fun x _ ↦ (hp x).ne')

/-- **Coordinate ascent by sweeps.** For a positive law `p`, a list `l` visiting every vertex, and
`q₀ ∈ productSimplex`: the evidence lower bound along iterates of `caviSweep p l` is nondecreasing
and bounded above by `log (∑ x, p x)`; a point of `productSimplex` is fixed by a sweep iff every
factor equals its own CAVI update; the iterates admit a cluster point, and every cluster point lies
in `productSimplex` and is fixed by every coordinate update. -/
theorem caviSweep_iterate {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x) {l : List V}
    (hl : ∀ v, v ∈ l) {q₀ : ∀ v, X v → ℝ} (hq₀ : q₀ ∈ productSimplex) :
    Monotone (fun k : ℕ ↦ Measure.elbo (lawMeasure p) (productLaw ((caviSweep p l)^[k] q₀))) ∧
      (∀ k : ℕ, Measure.elbo (lawMeasure p) (productLaw ((caviSweep p l)^[k] q₀)) ≤
        Real.log (∑ x, (p x : ℝ))) ∧
      (∀ q ∈ productSimplex, caviSweep p l q = q ↔ ∀ v, caviCoord p q v = q v) ∧
      (∃ q, MapClusterPt q atTop fun k : ℕ ↦ (caviSweep p l)^[k] q₀) ∧
      ∀ q, MapClusterPt q atTop (fun k : ℕ ↦ (caviSweep p l)^[k] q₀) →
        q ∈ productSimplex ∧ ∀ v, caviCoord p q v = q v := by
  refine ⟨monotone_elbo_productLaw_caviSweep_iterate hp l hq₀,
    elbo_productLaw_caviSweep_iterate_le_log hp l hq₀,
    fun q hq ↦ caviSweep_eq_self_iff p hl hq,
    exists_mapClusterPt_caviSweep_iterate p l hq₀, fun q hq ↦ ?_⟩
  obtain ⟨hmem, hfix⟩ := mem_productSimplex_and_caviCoord_eq_of_mapClusterPt p l hq₀ hq
  exact ⟨hmem, fun v ↦ hfix v (hl v)⟩

end ELBOSweeps

end Sweeps

/-! ### Concrete checks and necessity of hypotheses -/

section Examples

private theorem sum_bool_arrow {M : Type*} [AddCommMonoid M] (f : (Bool → Bool) → M) :
    ∑ x : Bool → Bool, f x =
      f (fun _ ↦ false) + f (fun b ↦ b) + f (fun b ↦ !b) + f (fun _ ↦ true) := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have heq (a b : Bool) (g : Bool → Bool) (h0 : g false = a) (h1 : g true = b) :
      (Equiv.boolArrowEquivProd Bool).symm (a, b) = g := by
    funext x; cases x <;> simp [Equiv.boolArrowEquivProd, h0, h1]
  rw [heq false false (fun _ ↦ false) rfl rfl, heq false true (fun b ↦ b) rfl rfl,
    heq true false (fun b ↦ !b) rfl rfl, heq true true (fun _ ↦ true) rfl rfl]
  abel

private def twoBinLaw (c : ℝ≥0) (x : Bool → Bool) : ℝ≥0 :=
  if x false && x true then c else 1

private theorem uniform_mem_productSimplex :
    (fun _ _ : Bool ↦ (1 / 2 : ℝ)) ∈ productSimplex (X := fun _ : Bool ↦ Bool) := by
  rw [mem_productSimplex_iff]; intro _; rw [mem_simplex_iff]
  exact ⟨fun _ ↦ by norm_num, by simp only [Fintype.sum_bool]; norm_num⟩

private theorem expectedLog_twoBinLaw_uniform (c : ℝ≥0) (a : Bool) :
    expectedLog (twoBinLaw c) (fun _ _ : Bool ↦ (1 / 2 : ℝ)) false a =
      if a then (1 / 2 : ℝ) * Real.log c else 0 := by
  rw [expectedLog_apply, sum_bool_arrow]; cases a <;> simp [twoBinLaw]

private theorem caviCoord_twoBinLaw_four :
    caviCoord (twoBinLaw 4) (fun _ _ : Bool ↦ (1 / 2 : ℝ)) false =
      fun a : Bool ↦ if a then (2 / 3 : ℝ) else 1 / 3 := by
  have h4 : (1 / 2 : ℝ) * Real.log ((4 : ℝ≥0) : ℝ) = Real.log 2 := by
    rw [show ((4 : ℝ≥0) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  funext a
  rw [caviCoord_apply, Fintype.sum_bool]
  cases a <;> simp only [expectedLog_twoBinLaw_uniform, h4, ite_true, Bool.false_eq_true,
    ite_false, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)] <;> norm_num

private theorem elbo_twoBinLaw_zero_uniform :
    Measure.elbo (lawMeasure (twoBinLaw 0)) (productLaw (fun _ _ : Bool ↦ (1 / 2 : ℝ))) =
      (3 / 2 : ℝ) * Real.log 2 := by
  set q : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  have hne (x : Bool → Bool) : productLaw q {x} ≠ 0 := by
    rw [productLaw_singleton]; exact (ENNReal.ofReal_pos.2 (by simp [q])).ne'
  rw [Measure.elbo_eq_integral_llr, integral_fintype Integrable.of_finite, sum_bool_arrow]
  simp only [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton _ _ _ (hne _)
    (measure_ne_top _ _), lawMeasure_real_singleton,
    productLaw_real_singleton (fun _ _ ↦ by norm_num : ∀ v a, 0 ≤ q v a),
    twoBinLaw, Fintype.prod_bool, q]
  norm_num; rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring

private theorem elbo_twoBinLaw_zero_threeFifths :
    Measure.elbo (lawMeasure (twoBinLaw 0))
        (productLaw (update (fun _ _ : Bool ↦ (1 / 2 : ℝ)) false
          (fun a ↦ if a then 2 / 5 else 3 / 5))) =
      (3 / 5 : ℝ) * Real.log (10 / 3) + (1 / 5 : ℝ) * Real.log 5 := by
  set q : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  set r : Bool → ℝ := fun a ↦ if a then 2 / 5 else 3 / 5
  have hr_nn : ∀ v a, 0 ≤ update q false r v a := fun v a ↦ by
    cases v <;> cases a <;> simp [q, r] <;> norm_num
  have hne (x : Bool → Bool) : productLaw (update q false r) {x} ≠ 0 := by
    rw [productLaw_singleton]
    exact (ENNReal.ofReal_pos.2 (by cases h0 : x false <;> simp [q, r, h0])).ne'
  rw [Measure.elbo_eq_integral_llr, integral_fintype Integrable.of_finite, sum_bool_arrow]
  simp only [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton _ _ _ (hne _)
    (measure_ne_top _ _), lawMeasure_real_singleton, productLaw_real_singleton hr_nn,
    twoBinLaw, Fintype.prod_bool, q, r]
  norm_num; ring

/-- Concrete check on `p = (1, 1, 1, 4)` with uniform `q`: the coordinate update at the first
variable is `(1/3, 2/3)` and the exact ELBO gain is `log 3 - (3/2) log 2`. -/
example :
    caviCoord (twoBinLaw 4) (fun _ _ : Bool ↦ (1 / 2 : ℝ)) false =
        (fun a : Bool ↦ if a then (2 / 3 : ℝ) else 1 / 3) ∧
      Measure.elbo (lawMeasure (twoBinLaw 4))
          (productLaw (caviUpdate (twoBinLaw 4) (fun _ _ : Bool ↦ (1 / 2 : ℝ)) false)) -
        Measure.elbo (lawMeasure (twoBinLaw 4)) (productLaw (fun _ _ : Bool ↦ (1 / 2 : ℝ))) =
        Real.log 3 - (3 / 2 : ℝ) * Real.log 2 := by
  have hp : ∀ x, 0 < twoBinLaw 4 x := fun x ↦ by unfold twoBinLaw; split_ifs <;> norm_num
  refine ⟨caviCoord_twoBinLaw_four, ?_⟩
  rw [elbo_caviUpdate_sub_elbo hp uniform_mem_productSimplex false, caviCoord_twoBinLaw_four,
    Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [show (1 / 2 : ℝ) / (2 / 3) = 3 / (2 ^ (2 : ℕ) : ℝ) by norm_num,
    show (1 / 2 : ℝ) / (1 / 3) = 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  ring

/-- Concrete check of the atomic ELBO formula: for `p ≡ 1` and uniform `q` on two binary variables,
the ELBO equals the entropy `2 log 2`. -/
example :
    Measure.elbo (lawMeasure (fun _ : Bool → Bool ↦ (1 : ℝ≥0)))
        (productLaw (fun _ _ : Bool ↦ (1 / 2 : ℝ))) = 2 * Real.log 2 := by
  rw [elbo_productLaw_eq_meanFieldFreeEntropy uniform_mem_productSimplex (fun _ _ ↦ by norm_num),
    meanFieldFreeEntropy_def]
  simp only [NNReal.coe_one, Real.log_one, mul_zero, sum_const_zero, zero_add, entropy_def,
    Fintype.sum_bool, Real.negMulLog, one_div, Real.log_inv]
  ring

/-- Sharpness of positivity (`p > 0`): for `p = (1, 1, 1, 0)` and uniform `q`, `caviUpdate` leaves
`q` unchanged, yet `r = (3/5, 2/5)` strictly increases the ELBO. -/
example :
    caviUpdate (twoBinLaw 0) (fun _ _ : Bool ↦ (1 / 2 : ℝ)) false =
        (fun _ _ : Bool ↦ (1 / 2 : ℝ)) ∧
      ∃ r ∈ simplex Bool,
        Measure.elbo (lawMeasure (twoBinLaw 0))
            (productLaw (caviUpdate (twoBinLaw 0) (fun _ _ : Bool ↦ (1 / 2 : ℝ)) false)) <
          Measure.elbo (lawMeasure (twoBinLaw 0))
            (productLaw (update (fun _ _ : Bool ↦ (1 / 2 : ℝ)) false r)) := by
  set q : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  have hcoord : caviCoord (twoBinLaw 0) q false = q false := by
    funext a; rw [caviCoord_apply, Fintype.sum_bool]
    simp only [expectedLog_twoBinLaw_uniform, NNReal.coe_zero, Real.log_zero, mul_zero, ite_self,
      Real.exp_zero, q]; norm_num
  have hupd : caviUpdate (twoBinLaw 0) q false = q := by rw [caviUpdate_def, hcoord, update_eq_self]
  refine ⟨hupd, fun a ↦ if a then 2 / 5 else 3 / 5, ?_, ?_⟩
  · rw [mem_simplex_iff]
    exact ⟨fun a ↦ by cases a <;> norm_num, by simp only [Fintype.sum_bool]; norm_num⟩
  · rw [hupd, elbo_twoBinLaw_zero_uniform, elbo_twoBinLaw_zero_threeFifths]
    have hdiff : 10 * ((3 / 5 : ℝ) * Real.log (10 / 3) + (1 / 5 : ℝ) * Real.log 5 -
        (3 / 2 : ℝ) * Real.log 2) = Real.log ((390625 : ℝ) / 373248) := by
      rw [Real.log_div (by norm_num) (by norm_num), show (10 : ℝ) = 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        show (390625 : ℝ) = (5 : ℝ) ^ (8 : ℕ) by norm_num,
        show (373248 : ℝ) = (3 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (9 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]; ring
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 390625 / 373248)]

/-- Sharpness of measurable singletons: under the indiscrete σ-algebra `⊥`, every product law has
the same ELBO `log Z`, so the gain on `p = (1, 1, 1, 4)` is `0` rather than
`log 3 - (3/2) log 2`. -/
example :
    let : MeasurableSpace (Bool → Bool) := ⊥
    Measure.elbo (lawMeasure (twoBinLaw 4))
        (productLaw (caviUpdate (twoBinLaw 4) (fun _ _ : Bool ↦ (1 / 2 : ℝ)) false)) -
      Measure.elbo (lawMeasure (twoBinLaw 4)) (productLaw (fun _ _ : Bool ↦ (1 / 2 : ℝ))) = 0 ∧
      (0 : ℝ) < Real.log 3 - (3 / 2 : ℝ) * Real.log 2 := by
  let : MeasurableSpace (Bool → Bool) := ⊥
  have helbo_bot {q : Bool → Bool → ℝ} (hq : q ∈ productSimplex) :
      Measure.elbo (lawMeasure (twoBinLaw 4)) (productLaw q) =
        Real.log ((lawMeasure (twoBinLaw 4)).real Set.univ) := by
    have := isProbabilityMeasure_productLaw hq
    have hZ0 : lawMeasure (twoBinLaw 4) Set.univ ≠ 0 := by
      rw [lawMeasure_univ, sum_bool_arrow]; simp [twoBinLaw]
    have hQ : productLaw q = (lawMeasure (twoBinLaw 4) Set.univ)⁻¹ • lawMeasure (twoBinLaw 4) := by
      ext s hs
      rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
      · simp
      · rw [smul_apply, smul_eq_mul, measure_univ, ENNReal.inv_mul_cancel hZ0 (measure_ne_top _ _)]
    rw [hQ, Measure.elbo_inv_smul_self]
  refine ⟨by rw [helbo_bot (caviUpdate_mem_productSimplex _ _ _ uniform_mem_productSimplex),
      helbo_bot uniform_mem_productSimplex, sub_self], ?_⟩
  have h : 2 * (Real.log 3 - (3 / 2 : ℝ) * Real.log 2) = Real.log ((9 : ℝ) / 8) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num,
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]; ring
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 9 / 8)]

/-- Sharpness of visiting every vertex in a sweep: the empty sweep fixes every product law, even
when a coordinate update moves it. -/
example :
    caviSweep (twoBinLaw 4) [] (fun _ _ : Bool ↦ (1 / 2 : ℝ)) = (fun _ _ : Bool ↦ (1 / 2 : ℝ)) ∧
      ¬ ∀ v, caviCoord (twoBinLaw 4) (fun _ _ : Bool ↦ (1 / 2 : ℝ)) v =
        (fun _ _ : Bool ↦ (1 / 2 : ℝ)) v := by
  refine ⟨rfl, fun h ↦ ?_⟩
  have h0 := congrFun (h false) false
  rw [caviCoord_twoBinLaw_four] at h0
  norm_num at h0

private def twoSpinFerro (x : Bool → Bool) : ℝ≥0 :=
  (Real.exp (if x false = x true then 2 else -2)).toNNReal

private def threeQuarter (b : Bool) (v a : Bool) : ℝ :=
  if v then (if a = b then 1 / 4 else 3 / 4) else (if a then 1 / 4 else 3 / 4)

private theorem threeQuarter_mem_productSimplex (b : Bool) :
    threeQuarter b ∈ productSimplex := by
  rw [mem_productSimplex_iff]; intro v; rw [mem_simplex_iff]
  exact ⟨fun a ↦ by cases v <;> cases a <;> cases b <;> simp [threeQuarter] <;> norm_num,
    by cases v <;> cases b <;> simp [threeQuarter] <;> norm_num⟩

private theorem twoSpinFerro_elbo_threeQuarter (b : Bool) :
    Measure.elbo (lawMeasure twoSpinFerro) (productLaw (threeQuarter b)) =
      (if b then (1 / 2 : ℝ) else -1 / 2) + 4 * Real.log 2 - (3 / 2 : ℝ) * Real.log 3 := by
  have hpos (x : Bool → Bool) : 0 < twoSpinFerro x := by
    rw [twoSpinFerro, Real.toNNReal_pos]; exact Real.exp_pos _
  have hlog (x : Bool → Bool) :
      Real.log (twoSpinFerro x : ℝ) = if x false = x true then 2 else -2 := by
    rw [twoSpinFerro, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
  rw [elbo_productLaw_eq_meanFieldFreeEntropy (threeQuarter_mem_productSimplex b)
      (fun x _ ↦ (hpos x).ne'), meanFieldFreeEntropy_def, sum_bool_arrow]
  simp only [hlog, entropy_def, Fintype.sum_bool, Fintype.prod_bool, Real.negMulLog, threeQuarter]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, Bool.not_false, Bool.not_true,
    Bool.true_eq_false] <;>
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] <;>
    ring

/-- A CAVI fixed point need not be a local maximum: for the ferromagnetic two-spin law
`p(x) = exp (2 σ₁ σ₂)`, the uniform product law is fixed by every coordinate update, yet it is a
saddle point of the ELBO (strictly beaten along `(t, t)` and strictly above `(t, -t)` at
`t = 1/2`). -/
example :
    let q : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
    (∀ v, caviCoord twoSpinFerro q v = q v) ∧
      ∃ q₁ ∈ productSimplex, ∃ q₂ ∈ productSimplex,
        Measure.elbo (lawMeasure twoSpinFerro) (productLaw q₁) <
            Measure.elbo (lawMeasure twoSpinFerro) (productLaw q) ∧
          Measure.elbo (lawMeasure twoSpinFerro) (productLaw q) <
            Measure.elbo (lawMeasure twoSpinFerro) (productLaw q₂) := by
  dsimp only
  set q : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  have hpos (x : Bool → Bool) : 0 < twoSpinFerro x := by
    rw [twoSpinFerro, Real.toNNReal_pos]; exact Real.exp_pos _
  have hlog (x : Bool → Bool) :
      Real.log (twoSpinFerro x : ℝ) = if x false = x true then 2 else -2 := by
    rw [twoSpinFerro, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
  have hfix : ∀ v, caviCoord twoSpinFerro q v = q v := fun v ↦ by
    funext a
    have hexp (b : Bool) : expectedLog twoSpinFerro q v b = 0 := by
      rw [expectedLog_apply, sum_bool_arrow]
      cases v <;> cases b <;> simp [hlog, q]
    rw [caviCoord_apply, Fintype.sum_bool, hexp, hexp, hexp]; norm_num [q]
  have helbo_q : Measure.elbo (lawMeasure twoSpinFerro) (productLaw q) = 2 * Real.log 2 := by
    rw [elbo_productLaw_eq_meanFieldFreeEntropy uniform_mem_productSimplex (fun x _ ↦ (hpos x).ne'),
      meanFieldFreeEntropy_def, sum_bool_arrow]
    simp only [hlog, entropy_def, Fintype.sum_bool, Fintype.prod_bool, Real.negMulLog, one_div,
      Real.log_inv, ite_true, ite_false, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      Bool.true_eq_false]
    ring
  refine ⟨hfix, threeQuarter false, threeQuarter_mem_productSimplex false,
    threeQuarter true, threeQuarter_mem_productSimplex true, ?_, ?_⟩
  · rw [twoSpinFerro_elbo_threeQuarter false, helbo_q]
    have h := Real.log_pos (by norm_num : (1 : ℝ) < 27 / 16)
    rw [Real.log_div (by norm_num) (by norm_num), show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Real.log_pow] at h
    push_cast at h; simp only [Bool.false_eq_true, ite_false]; linarith
  · rw [twoSpinFerro_elbo_threeQuarter true, helbo_q]
    have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    have h := Real.log_pos (by rw [lt_div_iff₀] <;> linarith : (1 : ℝ) < Real.exp 1 * 16 / 27)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (Real.exp_pos 1).ne' (by norm_num),
      Real.log_exp, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow] at h
    push_cast at h; simp only [ite_true]; linarith

end Examples

end TauCeti.GraphicalModel
