/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.MeasureTheory.Integral.Kernel.L2Contraction
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Kernels of Bessel functions as `L²` contractions

Let `W` be a Bessel function on the unitary group `G` of the split form of `diag(1_κ, -1)`, with
values in `ℂ^I`. For `s` and `t` in the Bessel subgroup, the squared Hilbert-Schmidt norm of
`∫ ψ(y) W(s g y) ⊗ conj W(t y) dy` is the sum over `j` of `‖∫ ψ(y) conj W_j(y) W(g y) dy‖²`. Hence
a bound for the integrals `∫ β(y) W(g(x) y) dy` in the mean over `x` makes the kernels
`W(s g(x) y) ⊗ conj W(t(x) y)` on a compact set `A` an `L²` contraction
(`TauCeti.IsL2Contraction`), into `L²` of the measure of density `‖W‖²` on `A`.

## Main results

* `TauCeti.IsBesselFunction.sum_enorm_sq_integral_mul_star`: the Hilbert-Schmidt norm.
* `TauCeti.IsBesselFunction.isL2Contraction_of_columns`: the contraction.

## References

* Adapted from `New.sum_enorm_sq_integral_mul_star`, `New.sum_lintegral_enorm_indicator_mul_star_sq`
  and `New.isL2Contraction_of_columns` in `src/New/Spanning/Bessel/OpenCellBound.lean` of the Lean
  project leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC). There the measure on `G` is the Haar measure `volume`; here it is any measure.
-/

public section

open Matrix MeasureTheory Finset ComplexConjugate ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "G" => unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]

namespace IsBesselFunction

variable {I : Type*} [Fintype I]
  {π : unitaryGroup κ ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)}
  {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → EuclideanSpace ℂ I}

/-- The squared norm of a vector of `ℂ^I` is the sum of the squared norms of its coordinates. -/
private theorem eNorm_sq_eq_sum (u : EuclideanSpace ℂ I) : ‖u‖ₑ ^ 2 = ∑ i, ‖u i‖ₑ ^ 2 := by
  simp [eNorm_eq_nnNorm, u.nnNorm_eq, ← ENNReal.coe_pow]

/-- A translate of a Bessel function is essentially bounded. -/
theorem memLp_top_comp_mul (hW : IsBesselFunction ϱ 1 π W) (μ : Measure G) (b : G) :
    MemLp (fun y ↦ W (b * y)) ⊤ μ := by
  obtain ⟨C, hC⟩ := hW.exists_norm_le
  exact memLp_top_of_bound
    (hW.stronglyMeasurable.comp_measurable (measurable_const_mul b)).aestronglyMeasurable C
    (.of_forall fun y ↦ hC _)

/-- An integrable weight times a translate of a Bessel function is integrable. -/
theorem integrable_smul_comp_mul (hW : IsBesselFunction ϱ 1 π W) {μ : Measure G} {β : G → ℂ}
    (hβ : Integrable β μ) (b : G) : Integrable (fun y ↦ β y • W (b * y)) μ :=
  hβ.smul_of_top_left (hW.memLp_top_comp_mul μ b)

/-- The squared norm of `∫ β(y) W(b y) dy` is the sum of the squared norms of its coordinates. -/
private theorem enorm_sq_integral_smul (hW : IsBesselFunction ϱ 1 π W) {μ : Measure G}
    {β : G → ℂ} (hβ : Integrable β μ) (b : G) :
    ‖∫ y, β y • W (b * y) ∂μ‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i ∂μ‖ₑ ^ 2 := by
  have h := hW.integrable_smul_comp_mul hβ b
  rw [eNorm_sq_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [eval_integral_piLp (integrable_piLp_iff.1 h)]
  -- `(β y • W (b y)) i = β y * W (b y) i` by definition of the scalar action.
  rfl

/-- **The Hilbert-Schmidt norm of a kernel of a Bessel function.** For `s, t` in the Bessel
subgroup and integrable `ψ`, the squared Hilbert-Schmidt norm of
`∫ ψ(y) W(s g y) ⊗ conj W(t y) dy` is `∑ j ‖∫ ψ(y) conj W_j(y) W(g y) dy‖²`. -/
theorem sum_enorm_sq_integral_mul_star (hW : IsBesselFunction ϱ 1 π W) {μ : Measure G}
    {ψ : G → ℂ} (hψ : Integrable ψ μ) {s t : G} (hs : s ∈ besselS ϱ (middleGram 1))
    (ht : t ∈ besselS ϱ (middleGram 1)) (g : G) :
    ∑ i : I × I, ‖∫ y, ψ y * (W (s * g * y) i.1 * star (W (t * y) i.2)) ∂μ‖ₑ ^ 2 =
      ∑ j : I, ‖∫ y, (ψ y * star (W y j)) • W (g * y) ∂μ‖ₑ ^ 2 := by
  -- the norm of a weighted integral of `W` is invariant under the Bessel subgroup
  have h_inv {β : G → ℂ} (hβ : Integrable β μ) {a : G} (ha : a ∈ besselS ϱ (middleGram 1))
      (b : G) :
      ∑ i, ‖∫ y, β y * W (a * b * y) i ∂μ‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i ∂μ‖ₑ ^ 2 := by
    rw [← hW.enorm_sq_integral_smul hβ, ← hW.enorm_sq_integral_smul hβ, ← ofReal_norm,
      ← ofReal_norm, hW.norm_integral_mul one_ne_zero (star_one ℂ) ha μ β b]
  have h_bdd (j : I) : MemLp (fun y ↦ star (W y j)) ⊤ μ := by
    have h := ((hW.memLp_top_comp_mul μ 1).eval_piLp j).star
    simp only [one_mul] at h
    exact h
  -- each row: conjugate the integrals and remove `t`
  have h_row (i : I) : ∑ j, ‖∫ y, ψ y * (W (s * g * y) i * star (W (t * y) j)) ∂μ‖ₑ ^ 2 =
      ∑ j, ‖∫ y, ψ y * star (W y j) * W (s * g * y) i ∂μ‖ₑ ^ 2 := by
    have h_int : Integrable (fun y ↦ star (ψ y * W (s * g * y) i)) μ :=
      Complex.conjCLE.integrable_comp_iff.mpr
        (integrable_piLp_iff.1 (hW.integrable_smul_comp_mul hψ (s * g)) i)
    have h := h_inv h_int ht 1
    simp only [mul_one, one_mul] at h
    have h_conj (y : G) (j : I) : star (ψ y * W (s * g * y) i) * W (t * y) j =
        conj (ψ y * (W (s * g * y) i * star (W (t * y) j))) := by
      simp [mul_comm, mul_left_comm]
    have h_conj' (y : G) (j : I) : star (ψ y * W (s * g * y) i) * W y j =
        conj (ψ y * star (W y j) * W (s * g * y) i) := by
      simp [mul_comm, mul_left_comm]
    simp only [h_conj, h_conj', integral_conj, RCLike.eNorm_conj] at h
    exact h
  -- each column: remove `s`
  have h_int (j : I) : Integrable (fun y ↦ ψ y * star (W y j)) μ :=
    hψ.mul_of_top_left (h_bdd j)
  rw [Fintype.sum_prod_type, sum_congr rfl fun i _ ↦ h_row i, Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [h_inv (h_int j) hs g, hW.enorm_sq_integral_smul (h_int j) g]

end IsBesselFunction

/-- For measurable `A`, `φ` and `W`, the sum over `j` of `∫ ‖1_A φ conj W_j‖²` is `∫ ‖φ‖²` for the
measure of density `1_A ‖W‖²`. -/
theorem sum_lintegral_enorm_indicator_mul_star_sq {α I : Type*} [MeasurableSpace α] [Fintype I]
    {μ : Measure α} {A : Set α} (hA : MeasurableSet A) {φ : α → ℂ} (hφ : Measurable φ)
    [TopologicalSpace α] [OpensMeasurableSpace α] {W : α → EuclideanSpace ℂ I} (hW : Continuous W) :
    ∑ j : I, ∫⁻ y, ‖A.indicator φ y * star (W y j)‖ₑ ^ 2 ∂μ =
      ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ.withDensity fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 := by
  have h_dens : Measurable fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 :=
    (measurable_one.indicator hA).mul
      ((continuous_eNorm.comp hW).measurable.pow_const 2)
  have h_term (j : I) : Measurable fun y ↦ ‖A.indicator φ y * star (W y j)‖ₑ ^ 2 :=
    ((hφ.indicator hA).mul
      (continuous_star.comp ((PiLp.continuous_apply 2 _ j).comp hW)).measurable).eNorm.pow_const 2
  rw [← lintegral_finsetSum _ fun j _ ↦ h_term j,
    lintegral_withDensity_eq_lintegral_mul _ h_dens (hφ.eNorm.pow_const 2)]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply, eNorm_mul, mul_pow, Complex.star_def, RCLike.eNorm_conj, ← mul_sum,
    ← IsBesselFunction.eNorm_sq_eq_sum]
  by_cases hy : y ∈ A
  · simp [Set.indicator_of_mem hy, mul_comm]
  · simp [Set.indicator_of_notMem hy]

namespace IsBesselFunction

variable {I : Type*} [Fintype I]
  {π : unitaryGroup κ ℂ →* (EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)}

/-- **Kernels of a Bessel function are `L²` contractions.** Let `W` be a continuous Bessel
function, `A` compact, `g` measurable, and `s` and all `t x` in the Bessel subgroup. Suppose that
`∫_S ‖∫ β(y) W(g(x) y) dν(y)‖² dμ(x) ≤ K ∫ ‖β‖² dν` for every measurable integrable `β` vanishing
off `A`. Then the kernels `W(s g(x) y) ⊗ conj W(t(x) y)` on `A` form an `L²` contraction from
`L²` of `(μ S)⁻¹ K` times the measure of density `1_A ‖W‖²` to `L²` of `μ` conditioned on `S`. -/
theorem isL2Contraction_of_columns
    {W : C(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))), EuclideanSpace ℂ I)}
    (hW : IsBesselFunction ϱ 1 π W) {ν : Measure G} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {A : Set G} (hA : IsCompact A) {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {S : Set T} {s : G} {g t : T → G} (hs : s ∈ besselS ϱ (middleGram 1))
    (ht : ∀ x, t x ∈ besselS ϱ (middleGram 1)) (hg : Measurable g) {K : ℝ≥0∞}
    (h_bound : ∀ β : G → ℂ, Measurable β → Integrable β ν → Function.support β ⊆ A →
      ∫⁻ x in S, ‖∫ y, β y • W (g x * y) ∂ν‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y, ‖β y‖ₑ ^ 2 ∂ν) :
    IsL2Contraction μ[|S] (ν.restrict A)
      (((μ S)⁻¹ * K) • ν.withDensity fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2)
      fun (i : I × I) (x : T) (y : G) ↦ W (s * g x * y) i.1 * conj (W (t x * y) i.2) := by
  classical
  borelize (EuclideanSpace ℂ I)
  rw [isL2Contraction_iff]
  intro φ C hφ hC
  have hA_meas : MeasurableSet A := hA.measurableSet
  have hψ : Integrable (A.indicator φ) ν := (IntegrableOn.integrable_indicator
    (Measure.integrableOn_of_bounded hA.measure_lt_top.ne hφ.aestronglyMeasurable
      (.of_forall hC)) hA_meas)
  let β (j : I) (y : G) : ℂ := A.indicator φ y * star (W y j)
  have hβ_meas (j : I) : Measurable (β j) :=
    (hφ.indicator hA_meas).mul
      (continuous_star.comp ((PiLp.continuous_apply 2 _ j).comp W.continuous)).measurable
  have hβ (j : I) : Integrable (β j) ν := by
    have h := ((hW.memLp_top_comp_mul ν 1).eval_piLp j).star
    simp only [one_mul] at h
    exact hψ.mul_of_top_left h
  have h_columns (x : T) :
      ∑ i : I × I, ‖∫ y in A, φ y * (W (s * g x * y) i.1 * conj (W (t x * y) i.2)) ∂ν‖ₑ ^ 2 =
        ∑ j, ‖∫ y, β j y • W (g x * y) ∂ν‖ₑ ^ 2 := by
    simp only [← integral_indicator hA_meas, Set.indicator_mul_left]
    exact hW.sum_enorm_sq_integral_mul_star hψ hs (ht x) (g x)
  have h_column (j : I) :
      ∫⁻ x in S, ‖∫ y, β j y • W (g x * y) ∂ν‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y, ‖β j y‖ₑ ^ 2 ∂ν :=
    h_bound (β j) (hβ_meas j) (hβ j) fun y hy ↦
      Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hy)
  have h_weight : ∑ j, ∫⁻ y, ‖β j y‖ₑ ^ 2 ∂ν =
      ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂ν.withDensity fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 :=
    sum_lintegral_enorm_indicator_mul_star_sq hA_meas hφ W.continuous
  have h_col_meas (j : I) : Measurable fun x ↦ ‖∫ y, β j y • W (g x * y) ∂ν‖ₑ ^ 2 := by
    have h : StronglyMeasurable (Function.uncurry fun x y ↦ β j y • W (g x * y)) :=
      (((hβ_meas j).comp measurable_snd).smul (W.continuous.measurable.comp
        ((hg.comp measurable_fst).mul measurable_snd))).stronglyMeasurable
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := ν) h).eNorm.pow_const 2
  calc ∫⁻ x, ∑ i : I × I,
        ‖∫ y in A, φ y * (W (s * g x * y) i.1 * conj (W (t x * y) i.2)) ∂ν‖ₑ ^ 2 ∂μ[|S]
      = (μ S)⁻¹ * ∑ j : I, ∫⁻ x in S, ‖∫ y, β j y • W (g x * y) ∂ν‖ₑ ^ 2 ∂μ := by
        rw [lintegral_congr h_columns, ProbabilityTheory.cond, lintegral_smul_measure,
          smul_eq_mul, lintegral_finsetSum _ fun j _ ↦ (h_col_meas j)]
    _ ≤ (μ S)⁻¹ * ∑ j : I, (K * ∫⁻ y, ‖β j y‖ₑ ^ 2 ∂ν) := by
        gcongr with j
        exact h_column j
    _ = ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂(((μ S)⁻¹ * K) •
          ν.withDensity fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2) := by
        rw [← mul_sum, h_weight, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]

end IsBesselFunction

end TauCeti
