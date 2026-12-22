/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.Tree
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Geometric
import TauCeti.Combinatorics.Tree.Plane.Weight
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.LocalLimit.RealLattice

/-!
# The probability that a critical Bienaymé–Galton–Watson tree has `n` vertices

Let `ν` be an offspring law on `ℕ` of span `d`, the largest integer dividing every number of
children of positive probability, and let `T` be the Bienaymé–Galton–Watson (BGW) tree with
offspring law `ν`. If `ν` is critical, of mean `1`, and has a finite variance `σ² > 0`, then

`P(|T| = n) ∼ d (2πσ²)^(-1/2) n^(-3/2)` as `n → ∞` along `n ≡ 1 (mod d)`.

By the discrete Vervaat transform, `n P(|T| = n)` is the probability that `n` independent offspring
numbers add up to `n - 1`. Their sums are multiples of `d`, and when `ν` charges `0` no coarser
lattice carries them, so Gnedenko's local limit theorem gives their local probabilities with lattice
spacing `d`.

No second moment is needed for the limit of `n^(3/2) P(|T| = n)`. When the offspring variance is
infinite, the real variance `Var[·; ν]` is `0` by convention, the constant `d / √(2πσ²)` is
`d / 0 = 0`, and the theorem says that `P(|T| = n) = o(n^(-3/2))`.

## Main results

* `MeasureTheory.Measure.hasMaximalSpan_map_natCast_offspringSpan`: for a law charging `0`, the
  greatest common divisor of the charged values is the maximal span of the lattice local limit
  theorem.
* `MeasureTheory.Measure.localLimit_convolutionPower_offspringSpan`: the local limit theorem for
  sums of independent offspring numbers of a law charging `0`.
* `MeasureTheory.Measure.tendsto_sqrt_mul_convolutionPower_offspringSpan`: for critical `ν`,
  `√n P(ξ₁ + ⋯ + ξₙ = n - 1) → d / √(2πσ²)` along `n ≡ 1 (mod d)`.
* `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount`: for critical `ν`,
  `n^(3/2) P(|T| = n) → d / √(2πσ²)` along `n ≡ 1 (mod d)`.
* `MeasureTheory.Measure.isEquivalent_bgwLaw_vertexCount`: the same limit as an asymptotic
  equivalence, when the variance is finite.
* `MeasureTheory.Measure.bgwLaw_geometricMeasure_vertexCount`: with geometric offspring of
  parameter `p`, `P(|T| = n) = catalan (n - 1) (1 - p)^(n - 1) p^n` for `n ≥ 1`.

## References

* S. Janson, *Asymptotic normality of fringe subtrees and additive functionals in conditioned
  Galton–Watson trees*, arXiv:1312.1211v1, (4.13), p. 15, where the asymptotics of `P(|T| = n)` are
  attributed to Kolchin.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1, (2.6), p. 6, (3.2)–(3.3), p. 7, and Theorem 14.5, p. 63.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.LocallyFinite.WalkLaw`: an earlier Lean formalization of the identity between `n P(|T| = n)`
  and the law of the sum of `n` offspring numbers (`natCast_mul_bienaymeLaw_sizeEvent_eq_pi`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ}

/-! ### The span of an offspring law and the lattice local limit theorem -/

/-- For a law on `ℕ` charging `0` and some `k ≠ 0`, the greatest common divisor `ν.offspringSpan`
of the charged values is the maximal span in the sense of the lattice local limit theorem: `ν` is
carried by `dℤ`, and by no coset `b + hℤ` with `h > d`. Without an atom at `0` the two can differ:
the law uniform on `{1, 3}` is carried by `1 + 2ℤ`, while its charged values have greatest common
divisor `1`. -/
theorem hasMaximalSpan_map_natCast_offspringSpan (h0 : ν {0} ≠ 0) (hd : ν.offspringSpan ≠ 0) :
    (ν.map (Nat.cast : ℕ → ℤ)).HasMaximalSpan 0 ν.offspringSpan := by
  have hatom (k : ℕ) : ν.map (Nat.cast : ℕ → ℤ) {(k : ℤ)} = ν {k} := by
    rw [map_apply .of_discrete .of_discrete]
    congr 1
    ext
    simp
  rw [hasMaximalSpan_iff_exists_measure_singleton_ne_zero]
  refine ⟨Nat.pos_of_ne_zero hd, fun k hk ↦ ?_, fun b h hh ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = k := by
      by_contra! H
      refine hk ?_
      rw [map_apply .of_discrete .of_discrete]
      convert measure_empty (μ := ν)
      ext m
      simpa using H m
    rw [hatom] at hk
    simpa using Int.natCast_dvd_natCast.2 (offspringSpan_dvd hk)
  · -- A coset `b + hℤ` carrying `ν` contains `0`, so it is `hℤ`, and `h` divides `d`.
    by_contra! H
    have hb : (h : ℤ) ∣ b := by simpa using H 0 (by simpa using (hatom 0).trans_ne h0)
    refine hh.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (dvd_offspringSpan_iff.2 fun k hk ↦ ?_))
    exact Int.natCast_dvd_natCast.1 ((dvd_sub_left hb).1 (H k ((hatom k).trans_ne hk)))

/-- The real sum of the first `n` terms of an independent sequence of law `ν` on `ℕ` equals `m` with
the probability that the `n`-fold convolution power of `ν` gives to `m`. -/
private theorem measureReal_infinitePi_sum_range_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n m : ℕ) : (infinitePi fun _ : ℕ ↦ ν).real {ω | ∑ i ∈ Finset.range n, (ω i : ℝ) = (m : ℕ)} =
      (ν.convolutionPower n).real {m} := by
  have hS := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ (id : ℕ → ℕ))
    fun _ ↦ measurable_id).hasLaw_finset_sum_convolutionPower
      (fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw) (Finset.range n)
  rw [Finset.card_range] at hS
  rw [← Set.ofPred_eq_eq_singleton, ← hS.measureReal_eq .of_discrete]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.sum_apply, id_eq]
  norm_cast

/-- **The local limit theorem for sums of offspring numbers.** Let `ν` be a law on `ℕ` charging
`0`, of span `d`, mean `m` and variance `σ²`. Then, uniformly in `k`, the probability that `n`
independent numbers of law `ν` add up to `d k` satisfies
`(√n / d) P(ξ₁ + ⋯ + ξₙ = d k) - (2πσ²)^(-1/2) exp (-(d k - n m)² / (2 n σ²)) → 0`; the second term
is the normal density with mean `0` and variance `σ²` at `(d k - n m) / √n`. No moment is assumed:
if `ν` has no finite second moment, then `σ² = 0` by the convention of `variance` and the normal
term is `0`. The hypothesis `ν {0} ≠ 0` cannot be dropped: for `ν = δ₁` the sum is `n`. -/
theorem localLimit_convolutionPower_offspringSpan (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : ν {0} ≠ 0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |√(n : ℝ) / ν.offspringSpan * (ν.convolutionPower n).real {ν.offspringSpan * k} -
          gaussianPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal
            ((ν.offspringSpan * k - n * ∫ k, (k : ℝ) ∂ν) / √(n : ℝ))| ≤ ε := by
  intro ε hε
  rcases eq_or_ne ν.offspringSpan 0 with hd | hd
  · have hae : (fun k : ℕ ↦ (k : ℝ)) =ᵐ[ν] 0 := ae_iff_of_countable.2 fun k hk ↦ by
      simpa using offspringSpan_eq_zero_iff.1 hd k hk
    exact Eventually.of_forall fun n k ↦ by simp [hd, variance_congr hae, hε.le]
  set d := ν.offspringSpan
  -- The offspring numbers are `ξ i = d * Y i`, with integers `Y i` of maximal span one.
  let P : Measure (ℕ → ℕ) := infinitePi fun _ ↦ ν
  let Y : ℕ → (ℕ → ℕ) → ℤ := fun i ω ↦ ((ω i : ℤ) - 0) / (d : ℤ)
  have hξ : iIndepFun (fun i (ω : ℕ → ℕ) ↦ ω i) P :=
    iIndepFun_infinitePi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ measurable_id
  have hlaw (i : ℕ) : HasLaw (fun ω : ℕ → ℕ ↦ ω i) ν P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw
  have hident (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ((hlaw i).identDistrib (hlaw 0)).comp (u := fun k : ℕ ↦ ((k : ℤ) - 0) / (d : ℤ)) .of_discrete
  have hspan : (P.map (Y 0)).HasMaximalSpanOne := by
    have := (hasMaximalSpan_map_natCast_offspringSpan h0 hd).hasMaximalSpanOne_map_sub_ediv
    rwa [map_map .of_discrete .of_discrete,
      ← ((hasLaw_map .of_discrete).fun_comp (hlaw 0)).map_eq] at this
  have hXY (i : ℕ) : (fun ω : ℕ → ℕ ↦ (ω i : ℝ)) =ᵐ[P] fun ω ↦ 0 + (d : ℝ) * Y i ω := by
    have hdvd : ∀ᵐ k ∂ν, d ∣ k := ae_iff_of_countable.2 fun k hk ↦ offspringSpan_dvd hk
    filter_upwards [(hlaw i).ae_iff (p := fun k ↦ d ∣ k) .of_discrete |>.2 hdvd] with ω hω
    obtain ⟨m, hm⟩ := hω
    simp [Y, hm, hd]
  have hlim := localLimit_lattice Y
    (hξ.comp (fun _ k ↦ ((k : ℤ) - 0) / (d : ℤ)) fun _ ↦ .of_discrete) hident hspan
    (d * ε) (by positivity)
  filter_upwards [hlim] with n hn k
  have hsum := measureReal_infinitePi_sum_range_eq ν n (d * k)
  have key := abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq (P := P) (b := 0)
    (Nat.cast_nonneg d) (hident 0).aemeasurable_fst hXY n k
  have hvar : Var[fun ω : ℕ → ℕ ↦ (ω 0 : ℝ); P] = Var[fun k : ℕ ↦ (k : ℝ); ν] :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).variance_fun_comp .of_discrete
  have hmean : ∫ ω, (ω 0 : ℝ) ∂P = ∫ k, (k : ℝ) ∂ν :=
    (hlaw 0).integral_comp (f := fun k : ℕ ↦ (k : ℝ)) .of_discrete
  rw [mul_zero, zero_add, Int.cast_natCast, ← Nat.cast_mul, hsum, hvar, hmean, Nat.cast_mul] at key
  rw [key]
  calc (d : ℝ)⁻¹ * _ ≤ (d : ℝ)⁻¹ * (d * ε) := by gcongr; exact_mod_cast hn k
    _ = ε := by field_simp

/-! ### Critical laws -/

/-- **Local probabilities of critical offspring sums.** For a critical offspring law `ν` of span
`d` and variance `σ²`, the probability that `n` independent offspring numbers add up to `n - 1`
satisfies `√n P(ξ₁ + ⋯ + ξₙ = n - 1) → d / √(2πσ²)` as `n = d j + 1 → ∞`. When the variance is
infinite, or `ν = δ₁`, the real variance is `0` and the limit is `d / 0 = 0`. -/
theorem tendsto_sqrt_mul_convolutionPower_offspringSpan (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) :
    Tendsto (fun j : ℕ ↦ √((ν.offspringSpan * j + 1 : ℕ) : ℝ) *
        (ν.convolutionPower (ν.offspringSpan * j + 1)).real {ν.offspringSpan * j}) atTop
      (𝓝 (ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]))) := by
  by_cases h0 : ν {0} = 0
  · have hν := eq_dirac_one_of_offspringMean_le_one hcrit.le h0
    simp [hν, convolutionPower_dirac, measureReal_def, variance_dirac, -convolutionPower_succ]
  have hd : ν.offspringSpan ≠ 0 :=
    offspringSpan_eq_zero_iff_offspringMean_eq_zero.not.2 (by simp [hcrit])
  have hmean : ∫ k, (k : ℝ) ∂ν = 1 := by
    rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit, ENNReal.toReal_one]
  set d := ν.offspringSpan
  set v := (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal
  have hn : Tendsto (fun j : ℕ ↦ d * j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hd)).trans
      (Nat.le_succ _)) tendsto_id
  -- The local limit theorem at `d j = n - 1`, whose distance to the mean `n` of the sum is `1`.
  have hdiff : Tendsto (fun j : ℕ ↦ √((d * j + 1 : ℕ) : ℝ) / d *
      (ν.convolutionPower (d * j + 1)).real {d * j} -
        gaussianPDFReal 0 v (-1 / √((d * j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hn.eventually
      (localLimit_convolutionPower_offspringSpan ν h0 (ε / 2) (half_pos hε))] with j hj
    have := hj j
    rw [hmean, show ((d : ℝ) * j - ((d * j + 1 : ℕ) : ℝ) * 1) = -1 by push_cast; ring] at this
    rw [Real.dist_eq, sub_zero]
    exact this.trans_lt (half_lt_self hε)
  have hgauss : Tendsto (fun j : ℕ ↦ gaussianPDFReal 0 v (-1 / √((d * j + 1 : ℕ) : ℝ))) atTop
      (𝓝 (gaussianPDFReal 0 v 0)) := by
    have hcont : Continuous (gaussianPDFReal 0 v) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact (hcont.tendsto 0).comp (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)))
  have hlim := (hdiff.add hgauss).const_mul (d : ℝ)
  have hconst : (d : ℝ) * (0 + gaussianPDFReal 0 v 0) =
      d / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]) := by
    simp [gaussianPDFReal, v, Real.coe_toNNReal _ (variance_nonneg _ _), div_eq_mul_inv]
  rw [hconst] at hlim
  refine hlim.congr fun j ↦ ?_
  field_simp
  ring

/-! ### The number of vertices of the tree -/

/-- The BGW tree has `n` vertices with probability `∑_{|t| = n} ∏_v ν {k_v(t)}`. -/
private theorem measure_vertexCount_eq_partitionFunction (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) : bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} =
      PlaneTree.partitionFunction (fun k ↦ ν {k}) n := by
  have hset : {T : LocallyFiniteTree | T.vertexCount = n} =
      ⋃ t : {t : PlaneTree Unit // t.size = n}, {t.val.toLocallyFinite} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    refine ⟨fun hT ↦ ?_, ?_⟩
    · obtain ⟨t, rfl⟩ : T ∈ Set.range (PlaneTree.toLocallyFinite : PlaneTree Unit → _) := by
        rw [PlaneTree.range_toLocallyFinite]
        exact LocallyFiniteTree.vertexCount_ne_top_iff.1 (by simp [hT])
      exact ⟨⟨t, by simpa using hT⟩, rfl⟩
    · rintro ⟨⟨t, rfl⟩, rfl⟩
      simp
  rw [hset, measure_iUnion (fun s t hst ↦ by simpa [Function.onFun, Subtype.val_inj] using hst)
    fun _ ↦ measurableSet_singleton _, PlaneTree.partitionFunction_def]
  simp only [bgwLaw_singleton, PlaneTree.weight_def]

/-- `n` times the probability that the BGW tree has `n` vertices is the probability that `n`
independent offspring numbers add up to `n - 1`, at `n = m + 1`. -/
private theorem mul_measureReal_vertexCount_eq (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = (m + 1 : ℕ)} =
      (ν.convolutionPower (m + 1)).real {m} := by
  have h : ((m + 1 : ℕ) : ℝ≥0∞) *
      bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = (m + 1 : ℕ)} =
        ν.convolutionPower (m + 1) {m} := by
    rw [measure_vertexCount_eq_partitionFunction, PlaneTree.mul_partitionFunction_eq_tsum_prod,
      ← (hasLaw_sum_pi_convolutionPower ν (m + 1)).map_eq,
      map_apply (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) .of_discrete,
      show (fun x : Fin (m + 1) → ℕ ↦ ∑ i, x i) ⁻¹' {m} = {x | ∑ i, x i + 1 = m + 1} by ext; simp,
      ← setLIntegral_one, lintegral_countable _ (Set.to_countable _)]
    simp only [pi_singleton, one_mul]
    -- The two sums range over the subtype and over the corresponding set of words.
    rfl
  rw [measureReal_def, measureReal_def, ← h, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- **The size of a critical BGW tree.** For a critical offspring law `ν` of span `d` and variance
`σ²`, the number of vertices `|T|` of the BGW tree satisfies
`n^(3/2) P(|T| = n) → d / √(2πσ²)` as `n = d j + 1 → ∞`. No second moment is assumed: when the
variance is infinite, or `ν = δ₁`, the real variance is `0`, the limit is `d / 0 = 0`, and the
statement says that `P(|T| = n) = o(n^(-3/2))`. -/
theorem tendsto_bgwLaw_vertexCount (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) :
    Tendsto (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
        (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)})
      atTop (𝓝 (ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]))) := by
  refine (tendsto_sqrt_mul_convolutionPower_offspringSpan ν hcrit).congr fun j ↦ ?_
  rw [← mul_measureReal_vertexCount_eq, ← mul_assoc, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add_one (by positivity), ← Real.sqrt_eq_rpow]

/-- **The size of a critical BGW tree, finite variance.** For a critical offspring law `ν` of span
`d` and finite variance `σ²`, `P(|T| = n) ∼ d (2πσ²)^(-1/2) n^(-3/2)` as `n = d j + 1 → ∞`. The
law `δ₁` is allowed: both sides are then `0`. For infinite variance the right side is `0` by the
convention of `variance` and the equivalence fails. -/
theorem isEquivalent_bgwLaw_vertexCount (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    (fun j : ℕ ↦ (bgwLaw ν).real
        {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)}) ~[atTop]
      fun j ↦ ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]) *
        ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
  rcases eq_or_ne (Var[fun k : ℕ ↦ (k : ℝ); ν]) 0 with hv | hv
  · -- The offspring number is almost surely its mean `1`, and no tree is finite.
    have hae := ae_eq_integral_of_variance_eq_zero hν hv
    have h0 : ν {0} = 0 := by
      by_contra h0
      have := ae_iff_of_countable.1 hae 0 h0
      simp [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit] at this
    have hzero (j : ℕ) : (bgwLaw ν).real
        {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)} = 0 := by
      have h := mul_measureReal_vertexCount_eq ν (ν.offspringSpan * j)
      rw [eq_dirac_one_of_offspringMean_le_one hcrit.le h0] at h ⊢
      rw [convolutionPower_dirac] at h
      simpa [measureReal_def, Nat.cast_add_one_ne_zero] using h
    simp only [hzero, hv, mul_zero, Real.sqrt_zero, div_zero, zero_mul]
    exact .refl
  have hc : ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]) ≠ 0 := by
    have := (offspringSpan_eq_zero_iff_offspringMean_eq_zero (ν := ν)).not.2 (by simp [hcrit])
    have := (variance_nonneg (fun k : ℕ ↦ (k : ℝ)) ν).lt_of_ne' hv
    positivity
  refine (((isEquivalent_const_iff_tendsto hc).2 (tendsto_bgwLaw_vertexCount ν hcrit)).mul
    (.refl (u := fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)))).congr_left
      (.of_forall fun j ↦ ?_)
  rw [Pi.mul_apply, mul_right_comm, ← Real.rpow_add (by positivity)]
  simp

/-- **Geometric offspring.** With the geometric offspring law `ν {k} = (1 - p)^k p`, `p ≠ 0`, the
BGW tree has `n ≥ 1` vertices with probability `catalan (n - 1) (1 - p)^(n - 1) p^n`: each of the
`catalan (n - 1)` plane trees with `n` vertices has probability `(1 - p)^(n - 1) p^n`. -/
theorem bgwLaw_geometricMeasure_vertexCount {p : unitInterval} (hp : p ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    bgwLaw (geometricMeasure p) {T : LocallyFiniteTree | T.vertexCount = n} =
      catalan (n - 1) * ENNReal.ofReal (1 - p) ^ (n - 1) * ENNReal.ofReal p ^ n := by
  have hw : (fun k ↦ geometricMeasure p {k}) =
      fun k ↦ ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ k * 1 := by
    funext k
    have hq : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
    rw [geometricMeasure_singleton hp, ENNReal.ofReal_mul (pow_nonneg hq k),
      ENNReal.ofReal_pow hq, mul_one, mul_comm]
  rw [measure_vertexCount_eq_partitionFunction, hw,
    PlaneTree.partitionFunction_tilt (fun _ ↦ 1), PlaneTree.partitionFunction_one hn]
  ring

end MeasureTheory.Measure
