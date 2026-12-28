/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Dynamics.BirkhoffSum.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Orbit averages of probability measures

For a measurable map, averaging the pushforwards of an arbitrary probability measure over a nonempty
finite orbit segment gives another probability measure. For a continuous map of a topological space
with its Borel σ-algebra and `HasOuterApproxClosed`, such as a metrizable space, weak cluster points
of long such averages are invariant, even when the initial probability law varies with the horizon.

The mass of a measurable set under the orbit average of length `N > 0` for a measurable map is at
most `D + n / N` for a probability measure, when its preimages have mass at most `D`, with `D ≥ 0`,
at all times `j` with `j + n ≤ N` (`TauCeti.measureReal_measureOrbitAverage_le_add_div`). It is at
least `(1 - q / N) E / (τ + 1)` for a finite measure, when the masses of the preimages sum to at
least `E` over each of `N - q` consecutive windows of `τ + 1` times below `N`
(`TauCeti.sub_mul_le_mul_measureReal_measureOrbitAverage`).
-/

public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Cesàro average of the first n pushforwards of a measure. -/
noncomputable def measureOrbitAverage (T : X → X) (μ : Measure X) (n : ℕ) : Measure X :=
  (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, μ.map (T^[j])

/-- The measure-valued Cesàro formula for an orbit average. -/
theorem measureOrbitAverage_def (T : X → X) (μ : Measure X) (n : ℕ) :
    measureOrbitAverage T μ n = (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, μ.map (T^[j]) := by
  unfold measureOrbitAverage
  rfl

/-- The empty orbit average is the zero measure. -/
@[simp]
theorem measureOrbitAverage_zero (T : X → X) (μ : Measure X) :
    measureOrbitAverage T μ 0 = 0 := by
  simp [measureOrbitAverage_def]

/-- The length-one orbit average is the input measure. -/
@[simp]
theorem measureOrbitAverage_one (T : X → X) (μ : Measure X) :
    measureOrbitAverage T μ 1 = μ := by
  simp [measureOrbitAverage_def]

theorem measureOrbitAverage_apply (T : X → X) (μ : Measure X) (n : ℕ) (s : Set X) :
    measureOrbitAverage T μ n s = (n : ℝ≥0∞)⁻¹ *
      ∑ j ∈ Finset.range n, μ.map (T^[j]) s := by
  rw [measureOrbitAverage, smul_apply, sum_apply]
  rfl

/-- The real mass of a set under an orbit average of a finite measure is the average of its real
masses under the pushforwards. Neither the set nor the map need be measurable. -/
theorem measureReal_measureOrbitAverage (T : X → X) (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ)
    (s : Set X) :
    (measureOrbitAverage T μ n).real s =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (μ.map (T^[j])).real s := by
  rw [measureReal_def, measureOrbitAverage_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun j _ ↦ measure_ne_top _ _]
  simp only [measureReal_def]

/-- Let `T` and `s` be measurable and `μ` a probability measure, and let `D ≥ 0`. If the preimages
of `s` under `T^[j]` have mass at most `D` at every time `j` with `j + n ≤ N`, then `s` has mass at
most `D + n / N` under the orbit average of length `N`. -/
theorem measureReal_measureOrbitAverage_le_add_div {T : X → X} (hT : Measurable T) (μ : Measure X)
    [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s) {D : ℝ} (hD : 0 ≤ D) {n N : ℕ}
    (h : ∀ j, j + n ≤ N → μ.real (T^[j] ⁻¹' s) ≤ D) :
    (measureOrbitAverage T μ N).real s ≤ D + n / N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using hD
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [measureReal_measureOrbitAverage, inv_mul_le_iff₀ hN', mul_add, mul_div_cancel₀ _ hN'.ne']
  simp only [map_measureReal_apply (hT.iterate _) hs]
  have hone (t : Finset ℕ) (f : ℕ → ℕ) : ∑ i ∈ t, μ.real (T^[f i] ⁻¹' s) ≤ t.card :=
    (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ measureReal_le_one).trans_eq (by simp)
  rcases le_total N n with hn | hn
  · have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h₁ := hone (Finset.range N) id
    simp only [id, Finset.card_range] at h₁
    linarith [mul_nonneg hN'.le hD]
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_add]
  have h₁ : ∑ j ∈ Finset.range L, μ.real (T^[j] ⁻¹' s) ≤ L * D :=
    (Finset.sum_le_card_nsmul _ _ D fun j hj ↦
      h j (by have := Finset.mem_range.1 hj; omega)).trans_eq (by simp)
  have h₂ := hone (Finset.range n) (L + ·)
  rw [Finset.card_range] at h₂
  push_cast
  linarith [mul_nonneg n.cast_nonneg hD]

/-- Let `T` and `s` be measurable and `μ` finite. If the preimages of `s` under
`T^[a], …, T^[a + τ]` have total mass at least `E` for each of the `N - q` times
`a = l, …, l + N - q - 1`, where `l + τ ≤ q ≤ N` and `N > 0`, then the mass of `s` under the orbit
average of length `N` is at least `(1 - q / N) E / (τ + 1)`. -/
theorem sub_mul_le_mul_measureReal_measureOrbitAverage {T : X → X} (hT : Measurable T)
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) {E : ℝ} {τ l q N : ℕ}
    (hq : l + τ ≤ q) (hN : q ≤ N)
    (h : ∀ a, l ≤ a → a + q < N + l →
      E ≤ ∑ g ∈ Finset.range (τ + 1), μ.real (T^[a + g] ⁻¹' s)) :
    (N - q) * E ≤ (τ + 1) * (N * (measureOrbitAverage T μ N).real s) := by
  rcases N.eq_zero_or_pos with rfl | hN₀
  · simp [Nat.le_zero.1 hN]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN₀.ne'
  let t (j : ℕ) : ℝ := μ.real (T^[j] ⁻¹' s)
  rw [measureReal_measureOrbitAverage, mul_inv_cancel_left₀ hN']
  simp only [map_measureReal_apply (hT.iterate _) hs]
  have hcol (g : ℕ) (hg : g ∈ Finset.range (τ + 1)) :
      ∑ i ∈ Finset.range (N - q), t (l + i + g) ≤ ∑ j ∈ Finset.range N, t j := by
    have hg := Finset.mem_range.1 hg
    calc ∑ i ∈ Finset.range (N - q), t (l + i + g)
        = ∑ i ∈ Finset.range (N - q), t (l + g + i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [add_right_comm]
      _ ≤ ∑ j ∈ Finset.range (l + g + (N - q)), t j := by
          rw [Finset.sum_range_add]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      _ ≤ ∑ j ∈ Finset.range N, t j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            fun _ _ _ ↦ measureReal_nonneg
  calc ((N : ℝ) - q) * E = ∑ _i ∈ Finset.range (N - q), E := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hN]
    _ ≤ ∑ i ∈ Finset.range (N - q), ∑ g ∈ Finset.range (τ + 1), t (l + i + g) :=
        Finset.sum_le_sum fun i hi ↦
          h (l + i) (by omega) (by have := Finset.mem_range.1 hi; omega)
    _ ≤ ∑ _g ∈ Finset.range (τ + 1), ∑ j ∈ Finset.range N, t j := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum hcol
    _ = _ := by
        simp only [t, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]

/-- For a measurable map and a nonzero horizon, the orbit average of a probability measure is a
probability measure. -/
theorem isProbabilityMeasure_measureOrbitAverage {T : X → X} (hT : Measurable T)
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0) :
    IsProbabilityMeasure (measureOrbitAverage T μ n) := by
  refine ⟨?_⟩
  rw [measureOrbitAverage_apply]
  have h (j : ℕ) : μ.map (T^[j]) univ = 1 := by
    rw [Measure.map_apply (hT.iterate j) MeasurableSet.univ, preimage_univ, measure_univ]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)

section Topological

variable [TopologicalSpace X] [BorelSpace X]
  {T : X → X}

/-- For a measurable map of a topological space with its Borel σ-algebra, the integral of a bounded
continuous function against an orbit average of a probability measure is the average of its
integrals along the orbit. -/
theorem integral_measureOrbitAverage_bounded (hT : Measurable T) (μ : ProbabilityMeasure X)
    (g : X →ᵇ ℝ) (n : ℕ) :
    ∫ x, g x ∂(measureOrbitAverage T μ n) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, g (T^[j] x) ∂(μ : Measure X) := by
  rw [measureOrbitAverage, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_finsetSum_measure]
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦
      integral_map (hT.iterate j).aemeasurable g.continuous.aestronglyMeasurable
  · intro j _
    let _ : IsProbabilityMeasure ((μ : Measure X).map (T^[j])) :=
      (Measure.isProbabilityMeasure_map_iff (hT.iterate j).aemeasurable).2 inferInstance
    exact BoundedContinuousFunction.integrable _ g

/-- For a continuous map of a topological space with its Borel σ-algebra, applying the time-one map
to an orbit average of a probability measure changes a bounded continuous integral by at most the
two endpoint contributions divided by the horizon. -/
theorem norm_integral_comp_sub_integral_measureOrbitAverage_le
    (hT : Continuous T) (μ : ProbabilityMeasure X) (g : X →ᵇ ℝ) (n : ℕ) :
    ‖(∫ x, g (T x) ∂(measureOrbitAverage T μ n)) -
        ∫ x, g x ∂(measureOrbitAverage T μ n)‖ ≤ 2 * ‖g‖ / n := by
  have hC : (fun x ↦ g (T x)) = ⇑(g.compContinuous ⟨T, hT⟩) := rfl
  rw [hC, integral_measureOrbitAverage_bounded hT.measurable μ (g.compContinuous ⟨T, hT⟩),
    integral_measureOrbitAverage_bounded hT.measurable μ g, ← mul_sub, norm_mul]
  let F (j : ℕ) := ∫ x, g (T^[j] x) ∂(μ : Measure X)
  have hF (j : ℕ) : ‖F j‖ ≤ ‖g‖ := by
    simpa only [probReal_univ, mul_one] using (norm_integral_le_of_norm_le_const
      (μ := (μ : Measure X))
      (Eventually.of_forall fun x ↦ g.norm_coe_le_norm (T^[j] x)))
  have hshift :
      (∑ j ∈ Finset.range n, ∫ x, (g.compContinuous ⟨T, hT⟩) (T^[j] x) ∂(μ : Measure X)) =
        ∑ j ∈ Finset.range n, F (j + 1) := by
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      ← Function.iterate_succ_apply', F]
  have htel : (∑ j ∈ Finset.range n, F (j + 1)) - (∑ j ∈ Finset.range n, F j) = F n - F 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub]
  have hsum :
      (∑ j ∈ Finset.range n, ∫ x, g (T^[j] x) ∂(μ : Measure X)) = ∑ j ∈ Finset.range n, F j :=
    rfl
  rw [hshift, hsum, htel, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv,
    mul_comm (2 * ‖g‖)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hF n, hF 0]))
    (by positivity)

/-- For a continuous map of a topological space with its Borel σ-algebra and `HasOuterApproxClosed`,
such as a metrizable space, a weak cluster point of long orbit averages of probability measures is
invariant, even if the input laws vary. -/
theorem mem_invariantProbabilities_of_mapClusterPt_measureOrbitAverage [HasOuterApproxClosed X]
    (hT : Continuous T) {F : Filter ℕ} (hF : F ≤ atTop) {μ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X}
    (hν : MapClusterPt ν F fun n ↦
      ⟨measureOrbitAverage T (μ n) (n + 1),
        isProbabilityMeasure_measureOrbitAverage hT.measurable (μ n) (Nat.succ_ne_zero n)⟩) :
    ν ∈ invariantProbabilities T := by
  refine (mem_invariantProbabilities_iff_map_eq hT.measurable).2
    (ProbabilityMeasure.toMeasure_injective ?_)
  rw [ProbabilityMeasure.toMeasure_map]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  rw [integral_map hT.aemeasurable g.continuous.aestronglyMeasurable]
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT hν ?_
  have h0 : Tendsto (fun n : ℕ ↦ 2 * ‖g‖ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖g‖)).comp (tendsto_add_atTop_nat 1)
  exact (squeeze_zero_norm (fun n ↦ norm_integral_comp_sub_integral_measureOrbitAverage_le
    hT (μ n) g (n + 1)) h0).mono_left hF

end Topological

section Compact

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] {T : X → X}

/-- On a compact space with its Borel σ-algebra, integration of a continuous function against an
orbit average of a probability measure under a measurable map is the ordinary average of integrals
along its orbit. -/
theorem integral_measureOrbitAverage (hT : Measurable T) (μ : ProbabilityMeasure X)
    (g : C(X, ℝ)) (n : ℕ) :
    ∫ x, g x ∂(measureOrbitAverage T μ n) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, g (T^[j] x) ∂(μ : Measure X) :=
  integral_measureOrbitAverage_bounded hT μ (BoundedContinuousFunction.mkOfCompact g) n

/-- On a compact space with its Borel σ-algebra, for a continuous map `T`, a continuous potential
`φ` and `n > 0`, the integral of the length-`n` Birkhoff sum against a probability measure equals
`n` times the mean of `φ` under the length-`n` orbit average of that measure. -/
theorem integral_birkhoffSum_eq_mul_integral_orbitAverage {φ : X → ℝ} (hT : Continuous T)
    (hφ : Continuous φ) (σ : ProbabilityMeasure X) {n : ℕ} (hn : 0 < n) :
    (∫ x, birkhoffSum T φ n x ∂(σ : Measure X)) =
      n * ∫ x, φ x ∂(measureOrbitAverage T (σ : Measure X) n) := by
  let f : C(X, ℝ) := ⟨φ, hφ⟩
  have h := integral_measureOrbitAverage hT.measurable σ f n
  simp only [f, ContinuousMap.coe_mk] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
  exact integral_finsetSum _ fun j _ ↦ (hφ.comp (hT.iterate j)).integrable_of_compactSpace

end Compact

end TauCeti
