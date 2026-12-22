/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.LocalLimit.Lattice
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Discrete
import TauCeti.Probability.CentralLimitTheorem.CharFun
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Independence.ConvolutionPower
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
uniformly in the row.

## Proof

For `d = 1` the proof follows that of `TauCeti.Probability.localLimit_lattice_of_memLp`. Inversion
on the integers bounds the error in row `i`, uniformly in `k`, by
`(2π)⁻¹ ∫ |1_{|u| ≤ π√(N i)} χ i (u / √(N i)) ^ N i - exp (-σ² u² / 2)| du`, where `χ i` is the
characteristic function of the centred law of row `i`. The three inputs of dominated convergence
hold uniformly in the row:

* the integrand tends to `0` pointwise, by the central limit theorem for characteristic functions
  of triangular arrays;
* by the cubic Taylor bound, `|χ i t| ≤ exp (-σ² t² / 8)` on a window `|t| ≤ δ` independent of `i`;
* `|χ i t| ≤ η < 1` for `δ ≤ |t| ≤ π`, since the characteristic functions converge uniformly on
  compact sets and that of `ν` has modulus less than `1` there.

The general case reduces to this one by the change of variable `k ↦ (k - c) / d`.

## Main results

* `TauCeti.Probability.localLimit_lattice_triangularArray`: the theorem for a limit law of maximal
  span one, uniformly over the integers.
* `TauCeti.Probability.localLimit_lattice_triangularArray_of_hasMaximalSpan`: the theorem for a
  limit law of maximal span `d`, uniformly over the coset that carries the sums.
* `TauCeti.Probability.tendsto_sqrt_mul_convolutionPower_of_hasMaximalSpan`: the limit of
  `√(N i) · P(S i = K i)` when `(K i - N i m i) / √(N i)` converges.
* `TauCeti.Probability.tendsto_sqrt_mul_convolutionPower_of_eq_mean`: the limit `d / √(2πσ²)` when
  `K i` is the mean of the sum.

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

/-- For a law `μ` on `ℤ` whose characteristic function is `exp (i t m) χ(t)`, the error of the
normal approximation of `√n · μ^{*n} {k}` is bounded, independently of `k`, by
`(2π)⁻¹ ∫ ‖1_{|u| ≤ π√n} χ(u / √n)ⁿ - charFun (gaussianReal 0 v) u‖ du`. -/
private theorem abs_sqrt_mul_convolutionPower_sub_gaussianPDFReal_le {μ : Measure ℤ}
    [IsProbabilityMeasure μ] {m : ℝ} {χ : ℝ → ℂ} (hχ : Continuous χ)
    (hφ : ∀ t, charFun (μ.map (Int.cast : ℤ → ℝ)) t = cexp (t * m * I) * χ t)
    {v : ℝ≥0} (hv : v ≠ 0) {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    |√n * (μ.convolutionPower n).real {k} - gaussianPDFReal 0 v ((k - n * m) / √n)| ≤
      (2 * π)⁻¹ * ∫ u, ‖(Set.Ioc (-(π * √n)) (π * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u -
        charFun (gaussianReal 0 v) u‖ := by
  -- Realize the row by the coordinates of an infinite product.
  set P := Measure.infinitePi fun _ : ℕ ↦ μ
  have hlaw (i : ℕ) : HasLaw (fun ω : ℕ → ℤ ↦ ω i) μ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).hasLaw
  have hindep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℤ) ↦ ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hsum : (μ.convolutionPower n).real {k} =
      P.real {ω | ∑ i ∈ Finset.range n, ω i = k} := by
    have h := hindep.hasLaw_finset_sum_convolutionPower hlaw (Finset.range n)
    rw [Finset.card_range] at h
    rw [← h.map_eq,
      map_measureReal_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton k)]
    simp [Set.preimage]
  rw [hsum]
  exact abs_sqrt_mul_measureReal_sum_sub_gaussianPDFReal_le hindep
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hχ
    (fun t ↦ by rw [(hlaw 0).map_eq]; exact hφ t) hv hn k

/-- The laws `μ i` are eventually cubically integrable, and their third absolute central moments
are eventually at most `8 C`, when the third absolute moments are eventually at most `C`. -/
private theorem eventually_memLp_and_integral_abs_pow_three_le [∀ i, IsProbabilityMeasure (μ i)]
    (hC : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ i ≤ C) :
    ∀ᶠ i in l, MemLp id 3 ((μ i).map (Int.cast : ℤ → ℝ)) ∧
      ∫ x, |x - ∫ y, y ∂(μ i).map (Int.cast : ℤ → ℝ)| ^ 3 ∂(μ i).map (Int.cast : ℤ → ℝ) ≤
        8 * C := by
  filter_upwards [hC] with i hi
  have hcast : Measurable (Int.cast : ℤ → ℝ) := .of_discrete
  have : IsProbabilityMeasure ((μ i).map (Int.cast : ℤ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).2 inferInstance
  have hle : ∫⁻ x, ‖x‖ₑ ^ 3 ∂(μ i).map (Int.cast : ℤ → ℝ) ≤ C := by
    rwa [lintegral_map (by fun_prop) hcast]
  have hmem : MemLp id 3 ((μ i).map (Int.cast : ℤ → ℝ)) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) (by fun_prop)]
    simpa using hle.trans_lt ENNReal.coe_lt_top
  refine ⟨hmem, hmem.integral_abs_sub_integral_pow_three_le.trans ?_⟩
  gcongr
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ by positivity) (by fun_prop)]
  refine ENNReal.toReal_le_of_le_ofReal C.coe_nonneg ?_
  rw [ENNReal.ofReal_coe_nnreal]
  refine (lintegral_congr fun x ↦ ?_).trans_le hle
  rw [id, ENNReal.ofReal_pow (abs_nonneg x), Real.eNorm_eq_ofReal_abs]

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
  · have hmem := ProbabilityMeasure.memLp_of_tendsto_of_rpow_bound hμ hcont three_pos hC'
    refine Measure.HasMaximalSpanOne.variance_pos (X := id) (by rwa [Measure.map_id])
      (hmem.mono_exponent ?_)
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · simp only [variance_map aemeasurable_id hcont.measurable.aemeasurable, Function.id_comp]
    exact ProbabilityMeasure.tendsto_variance_of_tendsto_of_rpow_bound hμ hcont
      (by norm_num : (2 : ℝ) < 3) hC'

/-- If the variances of laws `ρ i` on the line tend to `V > 0` and their third absolute central
moments are at most `B`, then `‖charFun (ρ i) t‖ ≤ exp (-V t² / 8)` on a window `|t| ≤ δ` that does
not depend on `i`. -/
private theorem exists_forall_norm_charFun_le_exp {ρ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ρ i)] {V B : ℝ} (hV : 0 < V)
    (hvar : Tendsto (fun i ↦ Var[id; ρ i]) l (𝓝 V))
    (hB : ∀ᶠ i in l, MemLp id 3 (ρ i) ∧ ∫ x, |x - ∫ y, y ∂ρ i| ^ 3 ∂ρ i ≤ B) :
    ∃ δ, 0 < δ ∧ δ < π ∧
      ∀ᶠ i in l, ∀ t, |t| ≤ δ → ‖charFun (ρ i) t‖ ≤ Real.exp (-(V / 8) * t ^ 2) := by
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < π := nhdsWithin_le_nhds (gt_mem_nhds pi_pos)
  have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ^ 2 * (2 * V) < 2 := nhdsWithin_le_nhds
    ((by fun_prop : Continuous fun δ : ℝ ↦ δ ^ 2 * (2 * V)).tendsto' 0 0 (by simp) |>.eventually
      (gt_mem_nhds two_pos))
  have h₃ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * B < 3 / 2 * (V / 2) := nhdsWithin_le_nhds
    ((by fun_prop : Continuous fun δ : ℝ ↦ δ * B).tendsto' 0 0 (by simp) |>.eventually
      (gt_mem_nhds (by positivity)))
  obtain ⟨δ, hδ, hδπ, hδV, hδB⟩ := (eventually_mem_nhdsWithin.and (h₁.and (h₂.and h₃))).exists
  have hδ : 0 < δ := hδ
  refine ⟨δ, hδ, hδπ, ?_⟩
  filter_upwards [hB, hvar.eventually (lt_mem_nhds (half_lt_self hV)),
    hvar.eventually (gt_mem_nhds (by linarith : V < 2 * V))] with i hi hlow hup t ht
  have ht2 : t ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
  refine (hi.1.norm_charFun_le_exp_of_cube ?_ ?_).trans ?_
  · exact (mul_le_mul ht2 hup.le (variance_nonneg _ _) (sq_nonneg δ)).trans hδV.le
  · exact (mul_le_mul ht hi.2 (integral_nonneg fun _ ↦ by positivity) hδ.le).trans
      (hδB.le.trans (by linarith))
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t))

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
    ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton.2 fun k ↦
      (ENNReal.tendsto_toNNReal (measure_ne_top ν {k})).comp (hμ k)
  set V := Var[fun j : ℤ ↦ (j : ℝ); ν]
  obtain ⟨hV, hvar⟩ : 0 < V ∧ Tendsto (fun i ↦ Var[id; (μ i).map (Int.cast : ℤ → ℝ)]) l (𝓝 V) :=
    variance_pos_and_tendsto_variance hweak hν hC
  have hmom := eventually_memLp_and_integral_abs_pow_three_le hC
  -- The characteristic functions `χ i` of the centred laws.
  set m : ι → ℝ := fun i ↦ ∫ x, x ∂(μ i).map (Int.cast : ℤ → ℝ)
  set χ : ι → ℝ → ℂ := fun i t ↦ charFun ((μ i).map (Int.cast : ℤ → ℝ)) t *
    cexp (-(t * m i) * I)
  have hχ (i : ι) : Continuous (χ i) := by fun_prop
  have hnorm (i : ι) (t : ℝ) : ‖χ i t‖ = ‖charFun ((μ i).map (Int.cast : ℤ → ℝ)) t‖ := by
    rw [norm_mul, show -(t * m i : ℂ) * I = ((-(t * m i) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have hφ (i : ι) (t : ℝ) : charFun ((μ i).map (Int.cast : ℤ → ℝ)) t =
      cexp (t * m i * I) * χ i t := by
    rw [mul_left_comm, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
  have hv : V.toNNReal ≠ 0 := by simpa using hV
  have hlim (u : ℝ) := tendsto_charFun_mul_exp_neg_pow_of_integral_abs_pow_three_le hN
    (by rwa [Real.coe_toNNReal _ hV.le]) (hmom.mono fun _ h ↦ h.1) (hmom.mono fun _ h ↦ h.2) u
  -- The bounds near `0` and away from `0`, both uniform in the row.
  obtain ⟨δ, hδ, hδπ, hsmall⟩ := exists_forall_norm_charFun_le_exp hV hvar hmom
  obtain ⟨η, hη, hfar⟩ :=
    hν.exists_lt_one_eventually_forall_norm_charFun_le_of_tendsto (ν := ν') hweak hδ
  have hcore := tendsto_integral_norm_indicator_Ioc_pow_sub hN (fun i ↦ (hχ i).measurable)
    (integrable_charFun_gaussianReal 0 hv) hlim hδ hδπ (by positivity)
    (hsmall.mono fun i hi t ht ↦ (hnorm i t).trans_le (hi t ht)) hη
    (hfar.mono fun i hi t h₁ h₂ ↦ (hnorm i t).trans_le (hi t h₁ h₂))
  filter_upwards [(hcore.const_mul (2 * π)⁻¹).eventually (ge_mem_nhds (by simpa using hε)),
    hN.eventually_ne_atTop 0] with i hi hNi k
  have hmi : ∫ j, (j : ℝ) ∂μ i = m i :=
    (integral_map (f := fun x : ℝ ↦ x) hcast.aemeasurable (by fun_prop)).symm
  rw [hmi]
  exact (abs_sqrt_mul_convolutionPower_sub_gaussianPDFReal_le (hχ i) (hφ i) hv hNi k).trans hi

/-! ### Arbitrary span -/

section Rescale

variable {μ : Measure ℤ} {c : ℤ} {d : ℕ}

/-- A measure on `c + dℤ` is the image under `j ↦ c + d j` of its image under
`k ↦ (k - c) / d`. -/
private theorem map_add_mul_map_sub_ediv (h : ∀ᵐ k ∂μ, (d : ℤ) ∣ k - c) :
    (μ.map fun k ↦ (k - c) / (d : ℤ)).map (fun j ↦ c + d * j) = μ := by
  rw [Measure.map_map .of_discrete .of_discrete]
  conv_rhs => rw [← Measure.map_id (μ := μ)]
  refine Measure.map_congr ?_
  filter_upwards [h] with k hk
  simp [Int.mul_ediv_cancel' hk]

/-- The convolution powers of a measure on `c + dℤ` at `n c + d k` are those of its image under
`k ↦ (k - c) / d` at `k`. -/
private theorem measureReal_convolutionPower_add_mul [IsProbabilityMeasure μ] (hd : d ≠ 0)
    (h : ∀ᵐ k ∂μ, (d : ℤ) ∣ k - c) (n : ℕ) (k : ℤ) :
    (μ.convolutionPower n).real {n * c + d * k} =
      ((μ.map fun k ↦ (k - c) / (d : ℤ)).convolutionPower n).real {k} := by
  set μ' := μ.map fun k ↦ (k - c) / (d : ℤ)
  have : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  have hμ : μ = Measure.dirac c ∗ μ'.map (AddMonoidHom.mulLeft (d : ℤ)) := by
    rw [Measure.dirac_conv, Measure.map_map .of_discrete .of_discrete]
    exact (map_add_mul_map_sub_ediv h).symm
  have hpow : μ.convolutionPower n = (μ'.convolutionPower n).map (fun j ↦ n * c + d * j) := by
    conv_lhs => rw [hμ]
    rw [Measure.convolutionPower_conv, Measure.convolutionPower_dirac,
      ← Measure.map_convolutionPower _ _ .of_discrete, Measure.dirac_conv,
      Measure.map_map .of_discrete .of_discrete]
    simp [Function.comp_def]
  rw [hpow, map_measureReal_apply .of_discrete (measurableSet_singleton _)]
  congr 1
  ext j
  simp [hd]

/-- The image of a law on `c + dℤ` under `k ↦ (k - c) / d` gives `j` the mass of `c + d j`. -/
private theorem map_sub_ediv_singleton (hd : d ≠ 0) (h : ∀ᵐ k ∂μ, (d : ℤ) ∣ k - c) (j : ℤ) :
    (μ.map fun k ↦ (k - c) / (d : ℤ)) {j} = μ {c + d * j} := by
  conv_rhs => rw [← map_add_mul_map_sub_ediv h]
  rw [Measure.map_apply (f := fun j ↦ c + d * j) .of_discrete (measurableSet_singleton _)]
  congr 1
  ext i
  simp [hd]

/-- The third absolute moment of the image of a probability measure under `k ↦ (k - c) / d` is
bounded in terms of `c` and the third absolute moment of the measure. -/
private theorem lintegral_eNorm_pow_three_map_sub_ediv_le [IsProbabilityMeasure μ] {C : ℝ≥0}
    (hC : ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ ≤ C) :
    ∫⁻ j, ‖(j : ℝ)‖ₑ ^ 3 ∂(μ.map fun k ↦ (k - c) / (d : ℤ)) ≤
      (4 * (C + ‖(c : ℝ)‖₊ ^ 3) : ℝ≥0) := by
  have hpt (k : ℤ) : ‖(((k - c) / (d : ℤ) : ℤ) : ℝ)‖ₑ ^ 3 ≤
      4 * (‖(k : ℝ)‖ₑ ^ 3 + ‖(c : ℝ)‖ₑ ^ 3) := by
    have h₁ : ‖(((k - c) / (d : ℤ) : ℤ) : ℝ)‖ₑ ≤ ‖(k : ℝ)‖ₑ + ‖(c : ℝ)‖ₑ := by
      refine le_trans (eNorm_le_iff_norm_le.2 ?_) (eNorm_sub_le (E := ℝ))
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact_mod_cast Int.abs_ediv_le_abs (k - c) d
    have h₂ := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖(k : ℝ)‖ₑ ‖(c : ℝ)‖ₑ
      (by norm_num : (1 : ℝ) ≤ 3)
    norm_num at h₂
    exact (pow_le_pow_left h₁ 3).trans h₂
  rw [lintegral_map .of_discrete .of_discrete]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ .of_discrete, lintegral_add_right _ measurable_const, lintegral_const,
    measure_univ, mul_one]
  push_cast
  gcongr
  exact le_rfl

end Rescale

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
  have hd : d ≠ 0 := hν.pos.ne'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hν.pos
  set f : ℤ → ℤ := fun k ↦ (k - c) / (d : ℤ)
  have hf : AEMeasurable f ν := Measurable.of_discrete.aemeasurable
  have hprob (i : ι) : IsProbabilityMeasure ((μ i).map f) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have hcast {ρ : Measure ℤ} (hρ : ∀ᵐ k ∂ρ, (d : ℤ) ∣ k - c) :
      (fun k : ℤ ↦ (k : ℝ)) =ᵐ[ρ] fun k ↦ c + d * (f k : ℝ) := by
    filter_upwards [hρ] with k hk
    exact_mod_cast (by simp [f, Int.mul_ediv_cancel' hk] : k = c + d * f k)
  have hvar : Var[fun j : ℤ ↦ (j : ℝ); ν] = d ^ 2 * Var[fun j : ℤ ↦ (j : ℝ); ν.map f] := by
    rw [variance_congr (hcast hν.ae_dvd_sub), variance_const_add (by fun_prop),
      variance_const_mul, variance_map (by fun_prop) hf]
    rfl
  have hμ' (j : ℤ) : Tendsto (fun i ↦ (μ i).map f {j}) l (𝓝 (ν.map f {j})) := by
    rw [map_sub_ediv_singleton hd hν.ae_dvd_sub]
    refine (hμ (c + d * j)).congr' ?_
    filter_upwards [hdvd] with i hi
    exact (map_sub_ediv_singleton hd hi j).symm
  have hC' := hC.mono fun i hi ↦ lintegral_eNorm_pow_three_map_sub_ediv_le (c := c) (d := d) hi
  filter_upwards [localLimit_lattice_triangularArray hN hμ' hν.hasMaximalSpanOne_map_sub_ediv hC'
    (d * ε) (by positivity), hdvd, eventually_memLp_and_integral_abs_pow_three_le hC'] with
    i hi hdi hmem k
  have hmean : ∫ j, (j : ℝ) ∂μ i = c + d * ∫ j, (j : ℝ) ∂(μ i).map f := by
    have hint : Integrable (fun k ↦ (f k : ℝ)) (μ i) :=
      ((hmem.1.integrable (by norm_num)).comp_measurable .of_discrete).comp_measurable .of_discrete
    rw [integral_congr_ae (hcast hdi), integral_add (integrable_const _) (hint.const_mul _),
      integral_const_mul, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
    simp
  rw [measureReal_convolutionPower_add_mul hd hdi, hvar, hmean,
    show (N i * c + d * k - N i * (c + d * ∫ j, (j : ℝ) ∂(μ i).map f)) / √(N i) =
      d * ((k - N i * ∫ j, (j : ℝ) ∂(μ i).map f) / √(N i)) by ring,
    gaussianPDFReal_zero_toNNReal_sq_mul_mul hd', div_mul_eq_mul_div, div_eq_inv_mul, ← mul_sub,
    abs_mul, abs_of_pos (inv_pos.2 hd'), inv_mul_le_iff₀ hd']
  exact hi k

/-- Under the hypotheses of `localLimit_lattice_triangularArray_of_hasMaximalSpan`, let `K i` be
integers in the coset `N i c + dℤ` with `(K i - N i m i) / √(N i) → x`. Then `√(N i)` times the
probability that a sum of `N i` independent variables of law `μ i` equals `K i` tends to `d` times
the centred normal density of variance `Var ν` at `x`. -/
theorem tendsto_sqrt_mul_convolutionPower_of_hasMaximalSpan [l.IsCountablyGenerated]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν] {c : ℤ} {d : ℕ}
    (hN : Tendsto N l atTop) (hμ : ∀ k, Tendsto (fun i ↦ μ i {k}) l (𝓝 (ν {k})))
    (hν : ν.HasMaximalSpan c d) (hdvd : ∀ᶠ i in l, ∀ᵐ k ∂μ i, (d : ℤ) ∣ k - c)
    (hC : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ i ≤ C) {K : ι → ℤ} {x : ℝ}
    (hK : ∀ᶠ i in l, (d : ℤ) ∣ K i - N i * c)
    (hx : Tendsto (fun i ↦ (K i - N i * ∫ j, (j : ℝ) ∂μ i) / √(N i)) l (𝓝 x)) :
    Tendsto (fun i ↦ √(N i) * ((μ i).convolutionPower (N i)).real {K i}) l
      (𝓝 (d * gaussianPDFReal 0 Var[fun j : ℤ ↦ (j : ℝ); ν].toNNReal x)) := by
  set g := gaussianPDFReal 0 Var[fun j : ℤ ↦ (j : ℝ); ν].toNNReal
  have hg : Continuous g := by unfold g gaussianPDFReal; fun_prop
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
theorem tendsto_sqrt_mul_convolutionPower_of_eq_mean [l.IsCountablyGenerated]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν] {c : ℤ} {d : ℕ}
    (hN : Tendsto N l atTop) (hμ : ∀ k, Tendsto (fun i ↦ μ i {k}) l (𝓝 (ν {k})))
    (hν : ν.HasMaximalSpan c d) (hdvd : ∀ᶠ i in l, ∀ᵐ k ∂μ i, (d : ℤ) ∣ k - c)
    (hC : ∀ᶠ i in l, ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂μ i ≤ C) {K : ι → ℤ}
    (hK : ∀ᶠ i in l, (d : ℤ) ∣ K i - N i * c)
    (hmean : ∀ᶠ i in l, (K i : ℝ) = N i * ∫ j, (j : ℝ) ∂μ i) :
    Tendsto (fun i ↦ √(N i) * ((μ i).convolutionPower (N i)).real {K i}) l
      (𝓝 (d / √(2 * π * Var[fun j : ℤ ↦ (j : ℝ); ν]))) := by
  have h := tendsto_sqrt_mul_convolutionPower_of_hasMaximalSpan hN hμ hν hdvd hC hK (x := 0)
    (tendsto_const_nhds.congr' (by filter_upwards [hmean] with i hi; simp [hi]))
  rwa [gaussianPDFReal_self, Real.coe_toNNReal _ (variance_nonneg _ _), ← div_eq_mul_inv] at h

end TauCeti.Probability
