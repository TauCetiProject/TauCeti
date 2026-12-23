/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Lattice
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Discrete
import TauCeti.Probability.CentralLimitTheorem.CharFun
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.LocalLimit.Analytic
import TauCeti.Probability.LocalLimit.CharFun
import TauCeti.Probability.Moments.AbsThird
import TauCeti.Probability.Moments.WeakConvergence

/-!
# The local limit theorem for triangular arrays of integer laws

Gnedenko's local limit theorem (`TauCeti.Probability.localLimit_lattice`) concerns the partial sums
of one sequence of independent identically distributed integer variables. Here the common law of the
summands may change with the number of summands. Let `μ i` be laws on `ℤ` which converge weakly to a
law `ν`, let `N i → ∞`, and let `S i` be a sum of `N i` independent variables of law `μ i`, so that
`S i` has the law `(μ i).convolutionPower (N i)`. Suppose that `ν` has maximal span `d` on `c + dℤ`,
that the `μ i` are carried by `c + dℤ` too, and that their third absolute moments are bounded.
Then, uniformly in the integer `k`,

`(√(N i) / d) · P(S i = N i c + d k) - (2πσ²)^(-1/2) exp (-(N i c + d k - N i m i)² / (2 N i σ²))`

tends to `0`, where `m i` is the mean of `μ i` and `σ²` the variance of `ν`. In particular, if
`N i m i` is an integer `K i` in `N i c + dℤ`, then `P(S i = K i)` is equivalent to
`d / √(2πσ² N i)`.

Weak convergence of laws on `ℤ` is stated as convergence of the mass of every point, to which it is
equivalent (`MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton`). The rows are
indexed by a countably generated filter with their lengths `N i` as a separate function, so that
the lengths may run through an arithmetic progression.

The span in question is that of the limit law. The bound on the third moments makes the variances
of the `μ i` converge to that of `ν`, and it controls the characteristic functions near `0`
uniformly over all sufficiently late rows.

## Proof

For `d = 1` the proof follows that of `TauCeti.Probability.localLimit_lattice_of_memLp`. Inversion
on the integers bounds the error in row `i`, uniformly in `k`, by
`(2π)⁻¹ ∫ |1_{|u| ≤ π√(N i)} χ i (u / √(N i)) ^ N i - exp (-σ² u² / 2)| du`, where `χ i` is the
characteristic function of the centred law of row `i`. The three inputs of dominated convergence
are a pointwise limit and two bounds that hold uniformly over all sufficiently late rows:

* the integrand tends to `0` pointwise, by the central limit theorem for characteristic functions
  of triangular arrays;
* by the cubic Taylor bound, there is `δ > 0` such that `|χ i t| ≤ exp (-σ² t² / 8)` for
  `|t| ≤ δ` and all sufficiently late `i`;
* there is `η < 1` such that `|χ i t| ≤ η` for `δ ≤ |t| ≤ π` and all sufficiently late `i`, since
  the characteristic functions converge uniformly on compact sets and that of `ν` has modulus less
  than `1` there.

The general case reduces to this one by the change of variable `k ↦ (k - c) / d`.

## Main results

* `TauCeti.Probability.localLimit_lattice_triangularArray`: the theorem for a limit law of maximal
  span one, uniformly over the integers.
* `TauCeti.Probability.localLimit_lattice_triangularArray_of_hasMaximalSpan`: the theorem for a
  limit law of maximal span `d`, uniformly over the coset that carries the sums.
* `TauCeti.Probability.tendsto_sqrt_mul_convolutionPower_real_singleton_of_hasMaximalSpan`: the
  limit of `√(N i) · P(S i = K i)` when `K i` eventually lies in `N i c + dℤ` and
  `(K i - N i m i) / √(N i)` converges.
* `TauCeti.Probability.tendsto_sqrt_mul_convolutionPower_real_singleton_of_eq_mean`: the limit
  `d / √(2πσ²)` when `K i` eventually lies in `N i c + dℤ` and is the mean of the sum.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probability Surveys 9 (2012), 103–252, Lemma 13.1 and its proof
  (arXiv:1112.0510v1, pp. 52–53).
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.5.3 (p. 162), for one
  sequence of summands.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex Real
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {μ : ι → Measure ℤ} {ν : Measure ℤ} {C : ℝ≥0}

/-! ### Span one -/

/-- The laws `μ i` are eventually cubically integrable, and their third absolute central moments
are eventually at most `8 C`, when the third absolute moments are eventually at most `C`. -/
private theorem eventually_memLp_and_integral_abs_sub_integral_pow_three_le
    [∀ i, IsProbabilityMeasure (μ i)] (hC : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ i ≤ C) :
    ∀ᶠ i in l, MemLp id 3 ((μ i).map (Int.cast : ℤ → ℝ)) ∧
      ∫ x, |x - ∫ y, y ∂(μ i).map (Int.cast : ℤ → ℝ)| ^ 3 ∂(μ i).map (Int.cast : ℤ → ℝ) ≤
        8 * C := by
  filter_upwards [hC] with i hi
  have hcast : Measurable (Int.cast : ℤ → ℝ) := .of_discrete
  have : IsProbabilityMeasure ((μ i).map (Int.cast : ℤ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).2 inferInstance
  refine memLp_three_and_integral_abs_sub_integral_pow_three_le (X := id) (by fun_prop) ?_
  rwa [lintegral_map (by fun_prop) hcast]

/-- Under weak convergence to a law of maximal span one, with bounded third absolute moments, the
variances converge to that of the limit law, which is positive. -/
private theorem variance_pos_and_tendsto_variance [l.NeBot] {μ : ι → ProbabilityMeasure ℤ}
    {ν : ProbabilityMeasure ℤ} (hμ : Tendsto μ l (𝓝 ν)) (hν : (ν : Measure ℤ).HasMaximalSpanOne)
    (hC : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂(μ i : Measure ℤ) ≤ C) :
    0 < Var[fun j : ℤ ↦ (j : ℝ); (ν : Measure ℤ)] ∧
      Tendsto (fun i ↦ Var[id; (μ i : Measure ℤ).map (Int.cast : ℤ → ℝ)]) l
        (𝓝 Var[fun j : ℤ ↦ (j : ℝ); (ν : Measure ℤ)]) := by
  have hcont : Continuous (Int.cast : ℤ → ℝ) := continuous_of_discreteTopology
  have hC' : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ (3 : ℝ) ∂(μ i : Measure ℤ) ≤ C := by
    simpa only [ENNReal.rpow_ofNat] using hC
  constructor
  · have hmem : MemLp (fun j : ℤ ↦ (j : ℝ)) (.ofReal 3) (ν : Measure ℤ) :=
      memLp_of_tendsto_of_rpow_bound hcont
        ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1 hμ) hC'
    refine Measure.HasMaximalSpan.variance_pos (X := id) (c := 0) (d := 1)
      (by rwa [Measure.map_id, Measure.hasMaximalSpan_one_iff]) (hmem.mono_exponent ?_)
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · simp only [variance_map aemeasurable_id hcont.measurable.aemeasurable, Function.id_comp]
    exact ProbabilityMeasure.tendsto_variance_of_tendsto_of_rpow_bound hμ hcont
      (by norm_num : (2 : ℝ) < 3) hC'

/-- **The local limit theorem for triangular arrays, limit law of maximal span one.** Let `μ i` be
laws on `ℤ` whose masses converge to those of a law `ν` of maximal span one, with bounded third
absolute moments, and let `N i → ∞`. Then, uniformly in the integer `k`, `√(N i)` times the
probability that a sum of `N i` independent variables of law `μ i` equals `k` is approximated by
the centred normal density of variance `Var ν` at `(k - N i m i) / √(N i)`, with `m i` the mean of
`μ i`. -/
theorem localLimit_lattice_triangularArray [l.IsCountablyGenerated]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν] (hN : Tendsto N l atTop)
    (hμ : ∀ k, Tendsto (fun i ↦ μ i {k}) l (𝓝 (ν {k}))) (hν : ν.HasMaximalSpanOne)
    (hC : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ i ≤ C) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ k : ℤ,
      |√(N i) * ((μ i).convolutionPower (N i)).real {k} -
          gaussianPDFReal 0 Var[fun j : ℤ ↦ (j : ℝ); ν].toNNReal
            ((k - N i * ∫ j, (j : ℝ) ∂μ i) / √(N i))| ≤ ε := by
  intro ε hε
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hcast : Measurable (Int.cast : ℤ → ℝ) := .of_discrete
  have hprob (i : ι) : IsProbabilityMeasure ((μ i).map (Int.cast : ℤ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).2 inferInstance
  let μ' (i : ι) : ProbabilityMeasure ℤ := ⟨μ i, inferInstance⟩
  let ν' : ProbabilityMeasure ℤ := ⟨ν, inferInstance⟩
  have hweak : Tendsto μ' l (𝓝 ν') :=
    ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton.2 fun k ↦ by
      simpa only [μ', ν', ProbabilityMeasure.mk_apply, Function.comp_def] using
        (ENNReal.tendsto_toNNReal (measure_ne_top ν {k})).comp (hμ k)
  have hν' : (ν' : Measure ℤ).HasMaximalSpanOne := by rwa [ProbabilityMeasure.coe_mk]
  set V := Var[fun j : ℤ ↦ (j : ℝ); ν]
  obtain ⟨hV, hvar⟩ : 0 < V ∧ Tendsto (fun i ↦ Var[id; (μ i).map (Int.cast : ℤ → ℝ)]) l (𝓝 V) := by
    simpa only [μ', ν', ProbabilityMeasure.coe_mk] using variance_pos_and_tendsto_variance hweak hν'
      (by simpa only [μ', ProbabilityMeasure.coe_mk] using hC)
  have hmom := eventually_memLp_and_integral_abs_sub_integral_pow_three_le hC
  -- The characteristic functions `χ i` of the centred laws.
  set m : ι → ℝ := fun i ↦ ∫ x, x ∂(μ i).map (Int.cast : ℤ → ℝ)
  set χ : ι → ℝ → ℂ := fun i t ↦ charFun ((μ i).map (Int.cast : ℤ → ℝ)) t *
    cexp (-(t * m i) * I)
  have hχ (i : ι) : Continuous (χ i) := by fun_prop
  have hnorm (i : ι) (t : ℝ) : ‖χ i t‖ = ‖charFun ((μ i).map (Int.cast : ℤ → ℝ)) t‖ := by
    simp only [χ, charFun_mul_cexp_neg_mul_I, Measure.norm_charFun_map_add_const]
  have hφ (i : ι) (t : ℝ) : charFun ((μ i).map (Int.cast : ℤ → ℝ)) t =
      cexp (t * m i * I) * χ i t := by
    rw [mul_left_comm, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
  have hv : V.toNNReal ≠ 0 := by simpa using hV
  have hlim (u : ℝ) := tendsto_charFun_mul_exp_neg_pow_of_integral_abs_sub_integral_pow_three_le hN
    (by rwa [Real.coe_toNNReal _ hV.le]) (hmom.mono fun _ h ↦ h.1) (hmom.mono fun _ h ↦ h.2) u
  -- The bounds near `0` and away from `0`, both uniform over the late rows.
  obtain ⟨δ₀, hδ₀, hsmall₀⟩ := exists_eventually_forall_norm_charFun_le_exp hV hvar hmom
  obtain ⟨δ, hδ, hδπ, hδδ₀⟩ : ∃ δ, 0 < δ ∧ δ < π ∧ δ ≤ δ₀ :=
    ⟨min δ₀ (π / 2), by positivity, (min_le_right _ _).trans_lt (by linarith [pi_pos]),
      min_le_left _ _⟩
  obtain ⟨η, hη, hfar⟩ :=
    hν'.exists_lt_one_eventually_forall_norm_charFun_le_of_tendsto_of_le_abs hweak hδ
  simp only [μ', ProbabilityMeasure.coe_mk] at hfar
  have hcore := tendsto_integral_norm_indicator_Ioc_pow_sub hN
    (.of_forall fun i ↦ (hχ i).aemeasurable)
    (integrable_charFun_gaussianReal 0 hv) (.of_forall hlim) hδ hδπ (by positivity)
    (hsmall₀.mono fun i hi t ht ↦ (hnorm i t).trans_le (hi t (ht.trans hδδ₀))) hη
    (hfar.mono fun i hi t h₁ h₂ ↦ (hnorm i t).trans_le (hi t h₁ h₂))
  filter_upwards [(hcore.const_mul (2 * π)⁻¹).eventually (ge_mem_nhds (by simpa using hε))]
    with i hi k
  have hmi : ∫ j, (j : ℝ) ∂μ i = m i :=
    (integral_map (f := fun x : ℝ ↦ x) hcast.aemeasurable (by fun_prop)).symm
  rw [hmi]
  exact (abs_sqrt_mul_convolutionPower_real_singleton_sub_gaussianPDFReal_le (hφ i) hv _ k).trans hi

/-! ### Arbitrary span -/

/-- On the real line, a measure on `c + dℤ` is the image under `x ↦ c + d x` of its image under
`k ↦ (k - c) / d`. -/
private theorem map_intCast_eq_map_affine {ρ : Measure ℤ} {c d : ℤ} (h : ∀ᵐ k ∂ρ, d ∣ k - c) :
    ρ.map (Int.cast : ℤ → ℝ) =
      ((ρ.map fun k ↦ (k - c) / d).map (Int.cast : ℤ → ℝ)).map fun x ↦ (c : ℝ) + d * x := by
  rw [← congrArg (Measure.map Int.cast) (Measure.map_add_mul_map_sub_ediv h),
    Measure.map_map (f := fun j ↦ c + d * j) .of_discrete .of_discrete,
    Measure.map_map (g := fun x : ℝ ↦ c + d * x) (by fun_prop) .of_discrete]
  congr 1 with j
  simp

/-- **The local limit theorem for triangular arrays, limit law of maximal span `d`.** Let `μ i` be
laws on `ℤ` carried by `c + dℤ`, whose masses converge to those of a law `ν` of maximal span `d` on
`c + dℤ`, with bounded third absolute moments, and let `N i → ∞`. Then, uniformly in the integer
`k`, `√(N i) / d` times the probability that a sum of `N i` independent variables of law `μ i`
equals `N i c + d k` is approximated by the centred normal density of variance `Var ν` at
`(N i c + d k - N i m i) / √(N i)`, with `m i` the mean of `μ i`. The points `N i c + d k` are those
of the coset that carries the sum. -/
theorem localLimit_lattice_triangularArray_of_hasMaximalSpan [l.IsCountablyGenerated]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν] {c : ℤ} {d : ℕ}
    (hN : Tendsto N l atTop) (hμ : ∀ k, Tendsto (fun i ↦ μ i {k}) l (𝓝 (ν {k})))
    (hν : ν.HasMaximalSpan c d) (hdvd : ∀ᶠ i in l, ∀ᵐ k ∂μ i, (d : ℤ) ∣ k - c)
    (hC : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ i ≤ C) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ k : ℤ,
      |√(N i) / d * ((μ i).convolutionPower (N i)).real {N i * c + d * k} -
          gaussianPDFReal 0 Var[fun j : ℤ ↦ (j : ℝ); ν].toNNReal
            ((N i * c + d * k - N i * ∫ j, (j : ℝ) ∂μ i) / √(N i))| ≤ ε := by
  intro ε hε
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast hν.pos.ne'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hν.pos
  set f : ℤ → ℤ := fun k ↦ (k - c) / (d : ℤ)
  have hcast : Measurable (Int.cast : ℤ → ℝ) := .of_discrete
  have hprob (ρ : Measure ℤ) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (ρ.map f) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  have hprob' (ρ : Measure ℤ) [IsProbabilityMeasure ρ] :
      IsProbabilityMeasure (ρ.map (Int.cast : ℤ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).2 inferInstance
  have hvar : Var[fun j : ℤ ↦ (j : ℝ); ν] = d ^ 2 * Var[fun j : ℤ ↦ (j : ℝ); ν.map f] := by
    rw [← variance_id_map hcast.aemeasurable, map_intCast_eq_map_affine hν.ae_dvd_sub,
      variance_id_map_affine, variance_id_map hcast.aemeasurable, Int.cast_natCast]
  have hμ' (j : ℤ) : Tendsto (fun i ↦ (μ i).map f {j}) l (𝓝 (ν.map f {j})) := by
    rw [Measure.map_sub_ediv_singleton hd hν.ae_dvd_sub]
    refine (hμ (c + d * j)).congr' ?_
    filter_upwards [hdvd] with i hi
    exact (Measure.map_sub_ediv_singleton hd hi j).symm
  have hC' : ∀ᶠ i in l, ∫⁻ j, ‖(j : ℝ)‖ₑ ^ 3 ∂(μ i).map f ≤
      (4 * (C + ‖(c : ℝ)‖₊ ^ 3) : ℝ≥0) := by
    filter_upwards [hC] with i hi
    refine ((μ i).lintegral_eNorm_pow_three_map_sub_ediv_le c d).trans ?_
    rw [measure_univ, mul_one, eNorm_eq_nnNorm (c : ℝ)]
    push_cast
    gcongr
  filter_upwards [localLimit_lattice_triangularArray hN hμ' hν.hasMaximalSpanOne_map_sub_ediv hC'
    (d * ε) (by positivity), hdvd,
    eventually_memLp_and_integral_abs_sub_integral_pow_three_le hC'] with i hi hdi hmem k
  have hmean : ∫ j, (j : ℝ) ∂μ i = c + d * ∫ j, (j : ℝ) ∂(μ i).map f := by
    have hid (ρ : Measure ℤ) : ∫ j, (j : ℝ) ∂ρ = ∫ x, x ∂ρ.map (Int.cast : ℤ → ℝ) :=
      (integral_map (f := fun x : ℝ ↦ x) hcast.aemeasurable (by fun_prop)).symm
    rw [hid, map_intCast_eq_map_affine hdi,
      integral_id_map_affine (hmem.1.integrable (by norm_num)), ← hid, Int.cast_natCast]
  rw [measureReal_def, ← Measure.convolutionPower_map_sub_ediv_singleton hd hdi, ← measureReal_def,
    hvar, hmean, abs_sqrt_div_mul_sub_gaussianPDFReal_eq hd', inv_mul_le_iff₀ hd']
  exact hi k

/-- Under the hypotheses of `localLimit_lattice_triangularArray_of_hasMaximalSpan`, let `K i` be
integers in the coset `N i c + dℤ` with `(K i - N i m i) / √(N i) → x`. Then `√(N i)` times the
probability that a sum of `N i` independent variables of law `μ i` equals `K i` tends to `d` times
the centred normal density of variance `Var ν` at `x`. -/
theorem tendsto_sqrt_mul_convolutionPower_real_singleton_of_hasMaximalSpan [l.IsCountablyGenerated]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν] {c : ℤ} {d : ℕ}
    (hN : Tendsto N l atTop) (hμ : ∀ k, Tendsto (fun i ↦ μ i {k}) l (𝓝 (ν {k})))
    (hν : ν.HasMaximalSpan c d) (hdvd : ∀ᶠ i in l, ∀ᵐ k ∂μ i, (d : ℤ) ∣ k - c)
    (hC : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ i ≤ C) {K : ι → ℤ} {x : ℝ}
    (hK : ∀ᶠ i in l, (d : ℤ) ∣ K i - N i * c)
    (hx : Tendsto (fun i ↦ (K i - N i * ∫ j, (j : ℝ) ∂μ i) / √(N i)) l (𝓝 x)) :
    Tendsto (fun i ↦ √(N i) * ((μ i).convolutionPower (N i)).real {K i}) l
      (𝓝 (d * gaussianPDFReal 0 Var[fun j : ℤ ↦ (j : ℝ); ν].toNNReal x)) := by
  set g := gaussianPDFReal 0 Var[fun j : ℤ ↦ (j : ℝ); ν].toNNReal
  have hg : Continuous g := (contDiff_gaussianPDFReal 0 _ (n := 0)).continuous
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast hν.pos.ne'
  have hdiff : Tendsto (fun i ↦ √(N i) / d * ((μ i).convolutionPower (N i)).real {K i} -
      g ((K i - N i * ∫ j, (j : ℝ) ∂μ i) / √(N i))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [localLimit_lattice_triangularArray_of_hasMaximalSpan hN hμ hν hdvd hC
      (ε / 2) (half_pos hε), hK] with i hi ⟨k, hk⟩
    have hKi : K i = N i * c + d * k := by linarith
    rw [dist_zero_right, Real.norm_eq_abs, hKi]
    push_cast
    exact (hi k).trans_lt (half_lt_self hε)
  refine ((hdiff.add ((hg.tendsto x).comp hx)).const_mul (d : ℝ)).congr' (.of_forall fun i ↦ ?_)
    |>.trans (by rw [zero_add])
  simp only [Function.comp_apply, sub_add_cancel]
  field_simp

/-- **The local limit theorem for triangular arrays, at the mean.** Under the hypotheses of
`localLimit_lattice_triangularArray_of_hasMaximalSpan`, let the mean `N i m i` of a sum of `N i`
independent variables of law `μ i` be an integer `K i` in the coset `N i c + dℤ`. Then the
probability that the sum equals `K i` is `(d + o(1)) / √(2πσ² N i)`, with `σ² = Var ν`. -/
theorem tendsto_sqrt_mul_convolutionPower_real_singleton_of_eq_mean [l.IsCountablyGenerated]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν] {c : ℤ} {d : ℕ}
    (hN : Tendsto N l atTop) (hμ : ∀ k, Tendsto (fun i ↦ μ i {k}) l (𝓝 (ν {k})))
    (hν : ν.HasMaximalSpan c d) (hdvd : ∀ᶠ i in l, ∀ᵐ k ∂μ i, (d : ℤ) ∣ k - c)
    (hC : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ i ≤ C) {K : ι → ℤ}
    (hK : ∀ᶠ i in l, (d : ℤ) ∣ K i - N i * c)
    (hmean : ∀ᶠ i in l, (K i : ℝ) = N i * ∫ j, (j : ℝ) ∂μ i) :
    Tendsto (fun i ↦ √(N i) * ((μ i).convolutionPower (N i)).real {K i}) l
      (𝓝 (d / √(2 * π * Var[fun j : ℤ ↦ (j : ℝ); ν]))) := by
  have h := tendsto_sqrt_mul_convolutionPower_real_singleton_of_hasMaximalSpan hN hμ hν hdvd hC
    hK (x := 0) (tendsto_const_nhds.congr' (by filter_upwards [hmean] with i hi; simp [hi]))
  rwa [gaussianPDFReal_self, Real.coe_toNNReal _ (variance_nonneg _ _), ← div_eq_mul_inv] at h

end TauCeti.Probability
