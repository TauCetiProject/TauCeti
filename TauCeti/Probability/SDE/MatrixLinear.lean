/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Propagator
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Analysis.ODE.VariationOfConstants
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.ProductRule
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Order.Interval.Basic

/-!
# Linear systems of stochastic differential equations

For an integrable matrix coefficient `A` with propagator `Φ` (`TauCeti.propagator`), a path in `ℝⁿ`
with

`X t = ξ + ∫₀ᵗ (A u (X u) + a u) du + ∑ₖ ∫₀ᵗ Hₖ dWₖ`

is given by the variation of constants formula

`X t = Φ(t, 0) (ξ + ∫₀ᵗ Φ(0, u) (a u) du + ∑ₖ ∫₀ᵗ Φ(0, u) (Hₖ u) dWₖ u)`.

The coefficients `A` and `a` are deterministic and integrable on finite intervals, without
continuity. The noise coefficients `Hₖ` are random and need no moments, and nothing is assumed on
the joint law of the driving Brownian motions `Wₖ`.

Integration by parts in the Itô integral replaces the noise in the formula by the pathwise
expression `Φ(0, t) (N t) + ∫₀ᵗ Φ(0, u) (A u (N u)) du`, for `N` the Itô integral of `Hₖ`. The
theorem is then a statement on each path, `TauCeti.eq_add_integral_add_iff`.

Throughout, the `Wₖ` are pre-Brownian motions relative to the filtration with almost surely
continuous paths.

## Main results

* `TauCeti.Probability.IsItoIntegral.propagator_apply`: the Itô integral of `Φ(0, t) (H t)` is
  `Φ(0, t) (N t) + ∫₀ᵗ Φ(0, u) (A u (N u)) du`.
* `TauCeti.Probability.LinearSDE.ae_forall_eq_add_integral_add_iff_eq_propagator_apply`: the
  equation is equivalent to the formula, for processes with almost surely continuous paths.
* `TauCeti.Probability.LinearSDE.ae_forall_eq_add_integral_add_iff_eq_exp_apply`: the same for a
  constant matrix `B`, for which the propagator is `exp (t B)`.
* `TauCeti.Probability.LinearSDE.exists_isStronglyProgressive`: there is a progressive solution
  with almost surely continuous paths.
* `TauCeti.Probability.LinearSDE.integrable_and_integral_eq`: for square-integrable noise
  coefficients the mean solves the equation without noise.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.6.
-/

public section

noncomputable section

open MeasureTheory NormedSpace ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [Fintype ι] {A : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ)}

/-- The inverse propagator `Φ(0, t)` is continuous in `t`. -/
private theorem continuous_propagator_zero_left (hA : ∀ T : ℝ≥0, IntegrableOn A (Icc 0 T)) :
    Continuous fun t : ℝ≥0 ↦ propagator A 0 t :=
  (continuousOn_Ici_of_forall_Icc fun T hT ↦ continuousOn_propagator_right (hA ⟨T, hT⟩)
    (left_mem_Icc.2 hT)).comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg

/-- The path `∫₀ᵗ Φ(0, u) (a u) du` is continuous in `t`. -/
private theorem continuous_integral_propagator_apply (hA : ∀ T : ℝ≥0, IntegrableOn A (Icc 0 T))
    {a : ℝ → ι → ℝ} (ha : ∀ T : ℝ≥0, IntegrableOn a (Icc 0 T)) :
    Continuous fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..t, propagator A 0 u (a u) :=
  (continuousOn_Ici_of_forall_Icc
    (f := fun t ↦ ∫ u in (0 : ℝ)..t, propagator A 0 u (a u)) fun T hT ↦
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (((ha ⟨T, hT⟩).continuousOn_clm_apply (continuousOn_propagator_right (hA ⟨T, hT⟩)
          (left_mem_Icc.2 hT)) isCompact_Icc).mono_set Ioo_subset_Icc_self)
        (left_mem_Icc.2 hT)).comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg

/-- For a continuous path `x`, the integrand `Φ(0, u) (A u (x u))` is integrable on `[0, t]`. -/
private theorem intervalIntegrable_propagator_apply (hA : ∀ T : ℝ≥0, IntegrableOn A (Icc 0 T))
    {x : ℝ → ι → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    IntervalIntegrable (fun u ↦ propagator A 0 u (A u (x u))) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).2
    (((hA t).clm_apply_continuousOn hx.continuousOn isCompact_Icc).continuousOn_clm_apply
      (continuousOn_propagator_right (hA t) (left_mem_Icc.2 t.coe_nonneg)) isCompact_Icc)

/-- Applying the inverse propagator preserves Brownian integrability of all coordinates. -/
private theorem brownianIntegrable_propagator_apply [IsFiniteMeasure P]
    (hA : ∀ T : ℝ≥0, IntegrableOn A (Icc 0 T)) {H : ℝ≥0 → Ω → ι → ℝ}
    (hH : ∀ i, BrownianIntegrable ℱ P fun t ω ↦ H t ω i) (i : ι) :
    BrownianIntegrable ℱ P fun t ω ↦ propagator A 0 t (H t ω) i := by
  classical
  have hc (j : ι) : Continuous fun t : ℝ≥0 ↦ propagator A 0 t (Pi.single j 1) i :=
    (continuous_apply i).comp ((continuous_propagator_zero_left hA).clm_apply continuous_const)
  have hj (j : ι) : BrownianIntegrable ℱ P
      fun t ω ↦ H t ω j * propagator A 0 t (Pi.single j 1) i :=
    (hH j).mul (brownianIntegrable_fst (P := P) (hc j).measurable
      ((hc j).memLp_timeMeasure 2)).isStronglyPredictable fun T ↦ by
        have h := ((hc j).memLp_timeMeasure ⊤ T).comp_fst P
        rwa [timeMeasure_def, ← Measure.comap_coe_nnreal_restrict_Ioc, NNReal.coe_zero] at h
  have h0 : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (ξ := fun _ ↦ 0)).2 ⟨stronglyMeasurable_const, memLp_const 0⟩
  convert Finset.sum_induction (s := Finset.univ) _ (BrownianIntegrable ℱ P)
    (fun _ _ hK hK' ↦ hK.add hK') h0 fun j _ ↦ hj j using 1
  ext t ω
  rw [ContinuousLinearMap.apply_eq_sum_smul_single]
  simp

/-- Integration by parts for a linear functional `L` of the inverse propagator `Φ(0, t)`: if `I` is
the Itô integral of `K`, then the Itô integral of `L (Φ(0, t)) K t` is
`L (Φ(0, t)) I t + ∫₀ᵗ L (Φ(0, u) A u) I u du`. -/
private theorem isItoIntegral_propagator_mul {W K I : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hA : ∀ T : ℝ≥0, IntegrableOn A (Icc 0 T)) (hI : IsItoIntegral ℱ P W K I)
    (L : ((ι → ℝ) →L[ℝ] (ι → ℝ)) →L[ℝ] ℝ) :
    IsItoIntegral ℱ P W (fun t ω ↦ L (propagator A 0 t) * K t ω) fun t ω ↦
      L (propagator A 0 t) * I t ω +
        ∫ u in (0 : ℝ)..t, L (propagator A 0 u ∘L A u) * I u.toNNReal ω := by
  have h0 (T : ℝ≥0) : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.2 T.coe_nonneg
  have hT (T : ℝ≥0) : (T : ℝ) ∈ Icc (0 : ℝ) T := right_mem_Icc.2 T.coe_nonneg
  have hB (T : ℝ≥0) :
      IntervalIntegrable (fun u ↦ propagator A 0 u ∘L A u) volume 0 T :=
    (intervalIntegrable_propagator_comp_right (hA T) (hT T) (h0 T)).symm
  have hint (T : ℝ≥0) :
      IntervalIntegrable (fun u ↦ -L (propagator A 0 u ∘L A u)) volume 0 T :=
    IntervalIntegrable.neg ⟨L.integrable_comp (hB T).1, L.integrable_comp (hB T).2⟩
  have hh (t : ℝ≥0) : L (propagator A 0 t) =
      L (propagator A 0 0) + ∫ u in (0 : ℝ)..t, -L (propagator A 0 u ∘L A u) := by
    rw [propagator_eq_one_add_integral_right (hA t) (hT t) (h0 t), propagator_self, map_add,
      intervalIntegral.integral_symm, map_neg, intervalIntegral.integral_neg,
      L.intervalIntegral_comp_comm (hB t)]
  have hc : Continuous fun t : ℝ≥0 ↦ L (propagator A 0 t) :=
    L.continuous.comp (continuous_propagator_zero_left hA)
  convert hI.mul_sub_integral hW hWc
    (a := fun t _ ↦ L (propagator A 0 t)) (a' := fun u _ ↦ -L (propagator A 0 u ∘L A u))
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ hc)
    (.of_forall fun _ T ↦ integrable_timeMeasure_iff.2 ((hint T).congr fun u hu ↦ by
      rw [uIoc_of_le T.coe_nonneg] at hu
      simp only [Real.coe_toNNReal u hu.1.le]))
    (.of_forall fun _ t ↦ (hh t).trans (by rw [← integral_coe_timeMeasure, NNReal.coe_zero]))
    using 3 with t ω
  have h := integral_coe_timeMeasure t fun u ↦ L (propagator A 0 u ∘L A u) * I u.toNNReal ω
  simp only [Real.toNNReal_coe] at h
  simp only [neg_mul, integral_neg, sub_neg_eq_add, h]

/-- **Itô integrals and the inverse propagator.** Let `Φ` be the propagator of a deterministic
coefficient `A` that is integrable on finite intervals. Let `W` be a pre-Brownian motion relative to
the filtration with almost surely continuous paths, and let `N` be the Itô integral of the
vector-valued process `H` against `W`, coordinate by coordinate. Then the Itô integral of
`Φ(0, t) (H t)` is `Φ(0, t) (N t) + ∫₀ᵗ Φ(0, u) (A u (N u)) du`. -/
theorem IsItoIntegral.propagator_apply {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hA : ∀ T : ℝ≥0, IntegrableOn A (Icc 0 T))
    {H N : ℝ≥0 → Ω → ι → ℝ}
    (hN : ∀ i, IsItoIntegral ℱ P W (fun t ω ↦ H t ω i) fun t ω ↦ N t ω i) (i : ι) :
    IsItoIntegral ℱ P W (fun t ω ↦ propagator A 0 t (H t ω) i) fun t ω ↦
      (propagator A 0 t (N t ω) +
        ∫ u in (0 : ℝ)..t, propagator A 0 u (A u (N u.toNNReal ω))) i := by
  classical
  have h0 (T : ℝ≥0) : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.2 T.coe_nonneg
  -- The entries of the inverse propagator in row `i`.
  let L (j : ι) : ((ι → ℝ) →L[ℝ] (ι → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1))
  have hL (M : (ι → ℝ) →L[ℝ] (ι → ℝ)) (x : ι → ℝ) : M x i = ∑ j, L j M * x j := by
    rw [M.apply_eq_sum_smul_single x]
    simp [L, mul_comm]
  have hsum := Finset.sum_hom_rel (s := Finset.univ) (r := IsItoIntegral ℱ P W) .zero
    fun j _ _ h ↦ (isItoIntegral_propagator_mul hW hWc hA (hN j) (L j)).add h
  convert hsum.congr ?_ using 1
  · ext t ω
    simp only [Finset.sum_apply]
    exact hL _ _
  filter_upwards [ae_all_iff.2 fun j ↦ (hN j).ae_continuous] with ω hω t
  have hNc : Continuous fun u : ℝ ↦ N u.toNNReal ω :=
    (continuous_pi hω).comp continuous_real_toNNReal
  have hF : IntervalIntegrable (fun u ↦ propagator A 0 u (A u (N u.toNNReal ω))) volume 0 t :=
    intervalIntegrable_propagator_apply hA hNc t
  have hB := (intervalIntegrable_propagator_comp_right (hA t) (right_mem_Icc.2 t.coe_nonneg)
    (h0 t)).symm
  have hNi (j : ι) (_ : j ∈ Finset.univ) : IntervalIntegrable
      (fun u ↦ L j (propagator A 0 u ∘L A u) * N u.toNNReal ω j) volume 0 t :=
    IntervalIntegrable.mul_continuousOn
      ⟨(L j).integrable_comp hB.1, (L j).integrable_comp hB.2⟩
      ((continuous_apply j).comp hNc).continuousOn
  have hint : (∫ u in (0 : ℝ)..t, propagator A 0 u (A u (N u.toNNReal ω))) i =
      ∫ u in (0 : ℝ)..t, ∑ j, L j (propagator A 0 u ∘L A u) * N u.toNNReal ω j := by
    rw [← ContinuousLinearMap.proj_apply (R := ℝ) i (∫ u in (0 : ℝ)..t, _),
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ hF]
    simp only [ContinuousLinearMap.proj_apply, ← hL, ContinuousLinearMap.comp_apply]
  simp only [Finset.sum_apply, Finset.sum_add_distrib, Pi.add_apply]
  rw [hL (propagator A 0 t), hint, intervalIntegral.integral_finsetSum hNi]

namespace LinearSDE

/-- **Variation of constants for linear systems of stochastic differential equations.** Let `A` and
`a` be integrable on finite intervals, and let the `W k` be pre-Brownian motions relative to the
filtration with almost surely continuous paths. Let `Φ` be the propagator of `A`, let `N k` be the
Itô integral of `H k` against `W k` and `J k` that of `Φ(0, t) (H k t)`, coordinate by coordinate.
For a process `X` with almost surely continuous paths, almost surely the equation
`X t = ξ + ∫₀ᵗ (A u (X u) + a u) du + ∑ₖ N k t` holds for all `t` if and only if
`X t = Φ(t, 0) (ξ + ∫₀ᵗ Φ(0, u) (a u) du + ∑ₖ J k t)` for all `t`. The initial value `ξ` need not be
measurable. -/
theorem ae_forall_eq_add_integral_add_iff_eq_propagator_apply [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
    (hWc : ∀ k, ∀ᵐ ω ∂P, Continuous (W k · ω)) (hA : ∀ T : ℝ≥0, IntegrableOn A (Icc 0 T))
    {a : ℝ → ι → ℝ} (ha : ∀ T : ℝ≥0, IntegrableOn a (Icc 0 T))
    {H N J : κ → ℝ≥0 → Ω → ι → ℝ}
    (hN : ∀ k i, IsItoIntegral ℱ P (W k) (fun t ω ↦ H k t ω i) fun t ω ↦ N k t ω i)
    (hJ : ∀ k i, IsItoIntegral ℱ P (W k) (fun t ω ↦ propagator A 0 t (H k t ω) i)
      fun t ω ↦ J k t ω i)
    (ξ : Ω → ι → ℝ) {X : ℝ≥0 → Ω → ι → ℝ} (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, X t ω = ξ ω + (∫ u in (0 : ℝ)..t, (A u (X u.toNNReal ω) + a u)) +
        ∑ k, N k t ω) ↔
      ∀ t : ℝ≥0, X t ω = propagator A t 0 (ξ ω +
        (∫ u in (0 : ℝ)..t, propagator A 0 u (a u)) + ∑ k, J k t ω) := by
  have hJN := ae_all_iff.2 fun k ↦ ae_all_iff.2 fun i ↦
    isItoIntegral_unique (hW k) (hJ k i) (.propagator_apply (hW k) (hWc k) hA (hN k) i)
  filter_upwards [hX, hJN, ae_all_iff.2 fun k ↦ ae_all_iff.2 fun i ↦ (hN k i).ae_continuous]
    with ω hXω hJω hNω
  let n (t : ℝ) : ι → ℝ := ∑ k, N k t.toNNReal ω
  have hNc (k : κ) : Continuous fun t : ℝ ↦ N k t.toNNReal ω :=
    (continuous_pi (hNω k)).comp continuous_real_toNNReal
  have hn : Continuous n := continuous_finsetSum _ fun k _ ↦ hNc k
  have hJn (t : ℝ≥0) : ∑ k, J k t ω = propagator A 0 t (n t) +
      ∫ u in (0 : ℝ)..t, propagator A 0 u (A u (n u)) := by
    have hJ' (k : κ) : J k t ω = propagator A 0 t (N k t ω) +
        ∫ u in (0 : ℝ)..t, propagator A 0 u (A u (N k u.toNNReal ω)) :=
      funext fun i ↦ hJω k i t
    simp only [hJ', Finset.sum_add_distrib, n, map_sum, Real.toNNReal_coe]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      intervalIntegrable_propagator_apply hA (hNc k) t]
  -- Both statements hold at all times if they hold on every interval `[0, T]`.
  have key (T : ℝ≥0) := eq_add_integral_add_iff (hA T) (ha T)
    (left_mem_Icc.2 T.coe_nonneg) (n := n) (x := fun t ↦ X t.toNNReal ω) hn.continuousOn
    (hXω.comp continuous_real_toNNReal).continuousOn (ξ ω)
  simp only [hJn]
  constructor <;> intro h t
  · simpa using (key t).1 (fun s hs ↦ by lift s to ℝ≥0 using hs.1; simpa [n] using h s) t
      (right_mem_Icc.2 t.coe_nonneg)
  · simpa [n] using (key t).2 (fun s hs ↦ by lift s to ℝ≥0 using hs.1; simpa using h s) t
      (right_mem_Icc.2 t.coe_nonneg)

/-- **Variation of constants for a constant matrix.** Let `a` be integrable on finite intervals, and
let the `W k` be pre-Brownian motions relative to the filtration with almost surely continuous
paths. Let `N k` be the Itô integral of `H k` against `W k` and `J k` that of `exp (-t B) (H k t)`,
coordinate by coordinate. For a process `X` with almost surely continuous paths, almost surely the
equation `X t = ξ + ∫₀ᵗ (B (X u) + a u) du + ∑ₖ N k t` holds for all `t` if and only if
`X t = exp (t B) (ξ + ∫₀ᵗ exp (-u B) (a u) du + ∑ₖ J k t)` for all `t`. -/
theorem ae_forall_eq_add_integral_add_iff_eq_exp_apply [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
    (hWc : ∀ k, ∀ᵐ ω ∂P, Continuous (W k · ω)) (B : (ι → ℝ) →L[ℝ] (ι → ℝ))
    {a : ℝ → ι → ℝ} (ha : ∀ T : ℝ≥0, IntegrableOn a (Icc 0 T))
    {H N J : κ → ℝ≥0 → Ω → ι → ℝ}
    (hN : ∀ k i, IsItoIntegral ℱ P (W k) (fun t ω ↦ H k t ω i) fun t ω ↦ N k t ω i)
    (hJ : ∀ k i, IsItoIntegral ℱ P (W k) (fun t ω ↦ exp (-((t : ℝ) • B)) (H k t ω) i)
      fun t ω ↦ J k t ω i)
    (ξ : Ω → ι → ℝ) {X : ℝ≥0 → Ω → ι → ℝ} (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, X t ω = ξ ω + (∫ u in (0 : ℝ)..t, (B (X u.toNNReal ω) + a u)) +
        ∑ k, N k t ω) ↔
      ∀ t : ℝ≥0, X t ω = exp ((t : ℝ) • B) (ξ ω +
        (∫ u in (0 : ℝ)..t, exp (-(u • B)) (a u)) + ∑ k, J k t ω) := by
  simpa using ae_forall_eq_add_integral_add_iff_eq_propagator_apply (A := fun _ ↦ B) hW hWc
    (fun _ ↦ continuousOn_const.integrableOn_Icc) ha hN (J := J) (by simpa using hJ) ξ hX

/-- **Existence of solutions of linear systems.** Let `A` and `a` be integrable on finite intervals,
and let the `W k` be pre-Brownian motions relative to the filtration with almost surely continuous
paths. Let `N k` be the Itô integral of `H k` against `W k`, coordinate by coordinate, and let `ξ`
be measurable at time `0`. There is a progressive process `X` with almost surely continuous paths
and, almost surely, `X t = ξ + ∫₀ᵗ (A u (X u) + a u) du + ∑ₖ N k t` for all `t`. No integrability of
`ξ` is needed. -/
theorem exists_isStronglyProgressive [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
    (hWc : ∀ k, ∀ᵐ ω ∂P, Continuous (W k · ω)) (hA : ∀ T : ℝ≥0, IntegrableOn A (Icc 0 T))
    {a : ℝ → ι → ℝ} (ha : ∀ T : ℝ≥0, IntegrableOn a (Icc 0 T))
    {H N : κ → ℝ≥0 → Ω → ι → ℝ}
    (hN : ∀ k i, IsItoIntegral ℱ P (W k) (fun t ω ↦ H k t ω i) fun t ω ↦ N k t ω i)
    {ξ : Ω → ι → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ) :
    ∃ X : ℝ≥0 → Ω → ι → ℝ, IsStronglyProgressive ℱ X ∧ (∀ᵐ ω ∂P, Continuous (X · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω =
        ξ ω + (∫ u in (0 : ℝ)..t, (A u (X u.toNNReal ω) + a u)) + ∑ k, N k t ω := by
  choose J hJ hJp _ using fun k i ↦ (IsItoIntegral.propagator_apply (hW k) (hWc k) hA (hN k)
    i).locallyBrownianIntegrable.exists_isItoIntegral (hW k) (hWc k)
  have hΦ : Continuous fun t : ℝ≥0 ↦ propagator A t 0 :=
    (continuousOn_Ici_of_forall_Icc fun T hT ↦ continuousOn_propagator_left (hA ⟨T, hT⟩)
      (left_mem_Icc.2 hT)).comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg
  have hg := continuous_integral_propagator_apply hA ha
  let X (t : ℝ≥0) (ω : Ω) : ι → ℝ := propagator A t 0 (ξ ω +
    (∫ u in (0 : ℝ)..t, propagator A 0 u (a u)) + ∑ k, fun i ↦ J k i t ω)
  have hXc : ∀ᵐ ω ∂P, Continuous (X · ω) := by
    filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 fun i ↦ (hJ k i).ae_continuous] with ω hω
    exact hΦ.clm_apply ((continuous_const.add hg).add
      (continuous_finsetSum _ fun k _ ↦ continuous_pi (hω k)))
  have hJk (k : κ) : IsStronglyProgressive ℱ fun t ω i ↦ J k i t ω :=
    fun T ↦ .of_eval fun i ↦ hJp k i T
  have hv : IsStronglyProgressive ℱ fun t ω ↦ ξ ω + (∫ u in (0 : ℝ)..t, propagator A 0 u (a u)) +
      ∑ k, fun i ↦ J k i t ω :=
    ((StronglyAdapted.isStronglyProgressive_of_continuous
      (fun _ ↦ hξ.mono (ℱ.mono zero_le)) fun _ ↦ continuous_const).add
        (StronglyAdapted.isStronglyProgressive_of_continuous
          (fun _ ↦ stronglyMeasurable_const) fun _ ↦ hg)).add
      (.finsetSum fun k _ ↦ hJk k)
  refine ⟨X, fun T ↦ (StronglyAdapted.isStronglyProgressive_of_continuous
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hΦ) T).clm_apply (hv T), hXc, ?_⟩
  filter_upwards [ae_forall_eq_add_integral_add_iff_eq_propagator_apply hW hWc hA ha hN
    (J := fun k t ω i ↦ J k i t ω) hJ ξ hXc] with ω hω
  exact hω.2 fun t ↦ rfl

/-- **The mean of the solution of a linear system.** Let `A` and `a` be integrable on finite
intervals, and let the `W k` be pre-Brownian motions relative to the filtration with almost surely
continuous paths. Let `X` be a process with almost surely continuous paths and, almost surely,
`X t = ξ + ∫₀ᵗ (A u (X u) + a u) du + ∑ₖ N k t` for all `t`, where `N k` is the Itô integral of a
square-integrable `H k`. If `ξ` is integrable, then so is `X t`, and its mean is
`Φ(t, 0) (E ξ + ∫₀ᵗ Φ(0, u) (a u) du)`, for `Φ` the propagator of `A`. -/
theorem integrable_and_integral_eq [Fintype κ] [IsProbabilityMeasure P] {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
    (hWc : ∀ k, ∀ᵐ ω ∂P, Continuous (W k · ω)) (hA : ∀ T : ℝ≥0, IntegrableOn A (Icc 0 T))
    {a : ℝ → ι → ℝ} (ha : ∀ T : ℝ≥0, IntegrableOn a (Icc 0 T))
    {H N : κ → ℝ≥0 → Ω → ι → ℝ}
    (hN : ∀ k i, IsItoIntegral ℱ P (W k) (fun t ω ↦ H k t ω i) fun t ω ↦ N k t ω i)
    (hH : ∀ k i, BrownianIntegrable ℱ P fun t ω ↦ H k t ω i)
    {ξ : Ω → ι → ℝ} (hξ : Integrable ξ P) {X : ℝ≥0 → Ω → ι → ℝ}
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω =
      ξ ω + (∫ u in (0 : ℝ)..t, (A u (X u.toNNReal ω) + a u)) + ∑ k, N k t ω) (t : ℝ≥0) :
    Integrable (X t) P ∧ ∫ ω, X t ω ∂P =
      propagator A t 0 (∫ ω, ξ ω ∂P + ∫ u in (0 : ℝ)..t, propagator A 0 u (a u)) := by
  classical
  have hHb (k : κ) (i : ι) : BrownianIntegrable ℱ P fun t ω ↦ propagator A 0 t (H k t ω) i :=
    brownianIntegrable_propagator_apply hA (hH k) i
  let J (k : κ) (t : ℝ≥0) (ω : Ω) : ι → ℝ := propagator A 0 t (N k t ω) +
    ∫ u in (0 : ℝ)..t, propagator A 0 u (A u (N k u.toNNReal ω))
  have hJ (k : κ) (i : ι) := IsItoIntegral.propagator_apply (hW k) (hWc k) hA (hN k) i
  have hJi (k : κ) (i : ι) : Integrable (fun ω ↦ J k t ω i) P :=
    ((hJ k i).memLp (hW k) (hHb k i) t).integrable one_le_two
  have hJ0 (k : κ) : ∫ ω, J k t ω ∂P = 0 := by
    ext i
    rw [eval_integral (hJi k)]
    exact IsItoIntegral.integral_eq_zero (hW k) (hHb k i) (hJ k i) t
  have hY : Integrable (fun ω ↦ ξ ω + (∫ u in (0 : ℝ)..t, propagator A 0 u (a u)) +
      ∑ k, J k t ω) P :=
    (hξ.add (integrable_const _)).add (integrable_finsetSum _ fun k _ ↦ .of_eval (hJi k))
  have hXe : X t =ᵐ[P] fun ω ↦ propagator A t 0 (ξ ω +
      (∫ u in (0 : ℝ)..t, propagator A 0 u (a u)) + ∑ k, J k t ω) := by
    filter_upwards [ae_forall_eq_add_integral_add_iff_eq_propagator_apply hW hWc hA ha hN
      (J := J) hJ ξ hXc, hX] with ω hω h
    exact hω.1 h t
  refine ⟨((propagator A t 0).integrable_comp hY).congr hXe.symm, ?_⟩
  have hJs : Integrable (fun ω ↦ ∑ k, J k t ω) P :=
    integrable_finsetSum _ fun k _ ↦ .of_eval (hJi k)
  rw [integral_congr_ae hXe, (propagator A t 0).integral_comp_comm hY,
    integral_add (f := fun ω ↦ ξ ω + ∫ u in (0 : ℝ)..t, propagator A 0 u (a u))
      (hξ.add (integrable_const _)) hJs, integral_add hξ (integrable_const _),
    integral_finsetSum _ fun k _ ↦ .of_eval (hJi k)]
  simp [hJ0]

end LinearSDE

end TauCeti.Probability
