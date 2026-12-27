/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Percolation.FirstPassage
import Mathlib.Basic.Denumerable
import Mathlib.Probability.BorelCantelli
import TauCeti.MeasureTheory.Integral.Lebesgue.LatticeTail
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Percolation.TimeConstant
import TauCeti.Probability.ProductMeasure

/-!
# Necessity of a moment condition for the shape theorem

In first-passage percolation on `ℤ^d` with i.i.d. edge weights of law `ν` on `ℝ≥0`, write
`Y(x)` for `TauCeti.FirstPassage.minIncidentWeight τ x`, the infimum of the `2d` edge weights
incident to a lattice site `x`. Any lattice path connecting distinct sites `x` and `y`
must traverse an edge incident to `y`, so `Y(y) ≤ T(x, y)`.

On the even sublattice `2 • ℤ^d`, distinct sites share no incident edges, so the random variables
`Y(2 x)` are mutually independent and each has the law of `Y(0)`. If `E Y(0)^d = ∞`, counting the
points of `2 • ℕ^d` inside an `ℓ¹` ball shows that for every `C > 0` the tail probabilities
`P(Y(2 x) > C ‖2 x‖₁)` have divergent sum. The second Borel–Cantelli lemma then implies that
almost surely, for every real `C`, infinitely many lattice points `x` satisfy `Y(x) > C ‖x‖₁`,
and hence `T(0, x) > C ‖x‖₁`. In particular, finite `d`-th moment of `Y(0)` is necessary for the
shape theorem and for an eventual linear upper bound on `T(0, x)`.

## Main results

* `TauCeti.FirstPassage.iIndepFun_minIncidentWeight_two_smul`: on a lattice with countably many
  directions, the minimal incident weights at the even lattice points `2 • x` are mutually
  independent.
* `TauCeti.FirstPassage.ae_frequently_lt_minIncidentWeight_of_lintegral_eq_top`: if
  `E Y(0)^{|ι|} = ∞`, then almost surely, for every `C : ℝ`, infinitely many `x` satisfy
  `C ‖x‖₁ < Y(x)`.
* `TauCeti.FirstPassage.ae_frequently_lt_passageTime_of_lintegral_minIncidentWeight_pow_eq_top`:
  the lower bound for `T(x₀, x)` simultaneously for every starting site `x₀`.
* `TauCeti.FirstPassage.ae_frequently_lt_passageTime_div_of_lintegral_minIncidentWeight_pow_eq_top`:
  the corresponding statement for normalized passage times.
* `TauCeti.FirstPassage.ae_frequently_lt_passageTime_of_lintegral_eq_top`: on `ℤ^d`, if the `d`-th
  moment of the infimum of the `2d` edge weights at the origin is infinite, then almost surely, for
  every `C : ℝ`, infinitely many `x ∈ ℤ^d` satisfy `C ‖x‖₁ < T(0, x)`.
* `TauCeti.FirstPassage.ae_frequently_lt_passageTime_div_of_lintegral_eq_top`: under the same
  hypothesis, almost surely `T(0, x) / ‖x‖₁` exceeds every `C : ℝ` for infinitely many `x`.

## References

* A. Auffinger, M. Damron and J. Hanson, *50 years of first-passage percolation*, University
  Lecture Series 68, American Mathematical Society, 2017, Remark 2.18, p. 16.
-/

public section

open MeasureTheory Filter ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.FirstPassage

/-! ### Measurability, moments, and independence on the even sublattice -/

section Independence

variable {ι : Type*} [DecidableEq ι]

/-- On a lattice with countably many directions, `minIncidentWeight` is a measurable function of
the edge weights. -/
theorem measurable_minIncidentWeight [Countable ι] (x : ι → ℤ) :
    Measurable fun τ : ι × (ι → ℤ) → ℝ≥0 ↦ minIncidentWeight τ x := by
  simp only [minIncidentWeight_def]
  exact Measurable.iInf fun i ↦ (measurable_pi_apply (i, x)).min (measurable_pi_apply _)

/-- Every moment of the minimal incident weight is bounded above by the same moment of a single
edge weight. -/
theorem lintegral_minIncidentWeight_pow_le (ν : Measure ℝ≥0) (x : ι → ℤ) (i : ι) (k : ℕ) :
    ∫⁻ τ, (minIncidentWeight τ x : ℝ≥0∞) ^ k
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) ≤
      ∫⁻ t, (t : ℝ≥0∞) ^ k ∂ν := by
  by_cases hν : IsProbabilityMeasure ν
  · calc _ ≤ ∫⁻ τ, (τ (i, x) : ℝ≥0∞) ^ k ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) :=
          lintegral_mono fun τ ↦
            pow_le_pow_left (ENNReal.coe_le_coe.2 (minIncidentWeight_le_apply τ x i)) k
      _ = ∫⁻ t, (t : ℝ≥0∞) ^ k ∂ν :=
          (measurePreserving_eval_infinitePi (fun _ ↦ ν) (i, x)).lintegral_comp
            (measurable_coe_nnreal_ennreal.pow_const k)
  · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      fun h ↦ hν (h (i, x))]
    simp

/-- The set of lattice edges incident to a site `x`. -/
private def incidentEdges (x : ι → ℤ) : Set (ι × (ι → ℤ)) :=
  ⋃ i : ι, {(i, x), (i, x - Pi.single i 1)}

/-- Distinct points of the even sublattice `2 • (ι → ℤ)` have disjoint sets of incident edges. -/
private theorem disjoint_incidentEdges_two_smul {x y : ι → ℤ} (hxy : x ≠ y) :
    Disjoint (incidentEdges (2 • x)) (incidentEdges (2 • y)) := by
  refine Set.disjoint_left.2 fun e hx hy ↦ hxy ?_
  simp only [incidentEdges, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  obtain ⟨i, rfl | rfl⟩ := hx <;> obtain ⟨j, hj | hj⟩ := hy <;>
    obtain ⟨rfl, hz⟩ := Prod.mk.inj hj <;>
    funext k <;>
    have hk := congrFun hz k
  all_goals
    rcases eq_or_ne k i with rfl | hki
    · simp [two_smul] at hk
      omega
    · simp [hki, two_smul] at hk
      omega

/-- The minimal incident weight at `x` is measurable with respect to the σ-algebra generated by
the edges incident to `x`. -/
private theorem measurable_blockSigma_minIncidentWeight [Countable ι] (x : ι → ℤ) :
    Measurable[blockSigma (fun e (τ : ι × (ι → ℤ) → ℝ≥0) ↦ τ e) (incidentEdges x)]
      fun τ : ι × (ι → ℤ) → ℝ≥0 ↦ minIncidentWeight τ x := by
  simp only [minIncidentWeight_def]
  refine Measurable.iInf fun i ↦ ?_
  have hfwd : (i, x) ∈ incidentEdges x :=
    Set.mem_iUnion.2 ⟨i, Set.mem_insert _ _⟩
  have hbwd : (i, x - Pi.single i 1) ∈ incidentEdges x :=
    Set.mem_iUnion.2 ⟨i, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  exact (measurable_blockSigma_of_mem (Z := fun e (τ : ι × (ι → ℤ) → ℝ≥0) ↦ τ e) hfwd).min
    (measurable_blockSigma_of_mem (Z := fun e (τ : ι × (ι → ℤ) → ℝ≥0) ↦ τ e) hbwd)

/-- **Independence on the even sublattice.** On a lattice with countably many directions, the
minimal incident weights at the even lattice sites `2 • x` are mutually independent under i.i.d.
edge weights. -/
theorem iIndepFun_minIncidentWeight_two_smul [Countable ι] (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] :
    iIndepFun (fun (x : ι → ℤ) τ ↦ minIncidentWeight τ (2 • x))
      (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) := by
  have hblocks := (iIndepFun_eval_infinitePi (fun _ : ι × (ι → ℤ) ↦ ν)).iIndep_blockSigma
    (B := fun x : ι → ℤ ↦ incidentEdges (2 • x)) (fun _ _ _ ↦ measurable_pi_apply _)
    fun _ _ h ↦ disjoint_incidentEdges_two_smul h
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le hblocks fun x ↦
    (measurable_blockSigma_minIncidentWeight (2 • x)).comap_le

/-- By translation invariance, `minIncidentWeight · x` has the same tail probabilities as
`minIncidentWeight · 0`. -/
private theorem measure_lt_minIncidentWeight_eq [Countable ι] (ν : Measure ℝ≥0)
    (x : ι → ℤ) (r : ℝ) :
    (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | r < (minIncidentWeight τ x : ℝ)} =
      (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | r < (minIncidentWeight τ 0 : ℝ)} := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · rcases isEmpty_or_nonempty ι with hi | hi
    · rw [Subsingleton.elim x 0]
    obtain ⟨i⟩ := hi
    rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      fun h ↦ hν (h (i, 0))]
    simp
  have hset : {τ : ι × (ι → ℤ) → ℝ≥0 | r < (minIncidentWeight τ x : ℝ)} =
      translateWeights x ⁻¹' {τ | r < (minIncidentWeight τ 0 : ℝ)} := by
    ext τ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, minIncidentWeight_translate, zero_add]
  have hmeas : MeasurableSet {τ : ι × (ι → ℤ) → ℝ≥0 | r < (minIncidentWeight τ 0 : ℝ)} :=
    (measurable_coe_nnreal_real.comp (measurable_minIncidentWeight 0)) measurableSet_Ioi
  rw [hset, (measurePreserving_translateWeights ν x).measure_preimage hmeas.nullMeasurableSet]

end Independence

/-! ### Divergence of the Borel–Cantelli tail sum -/

section TailSum

variable {ι : Type*} [Fintype ι]

/-- Comparing the moment at the origin to the sum of the translated tails on the even sites. -/
private theorem lintegral_minIncidentWeight_pow_le_mul_tsum [DecidableEq ι] [Nonempty ι]
    (ν : Measure ℝ≥0) {C : ℝ} (hC : 0 < C) :
    ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) ≤
        ENNReal.ofReal (2 * C * Fintype.card ι) ^ Fintype.card ι *
          ∑' n : ι → ℕ, (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
            {τ | C * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| <
              (minIncidentWeight τ (2 • fun j ↦ (n j : ℤ)) : ℝ)} := by
  set P := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  have heq (n : ι → ℕ) :
      P {τ | C * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| <
          (minIncidentWeight τ (2 • fun j ↦ (n j : ℤ)) : ℝ)} =
      P {τ | C * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| <
          (minIncidentWeight τ 0 : ℝ)} :=
    measure_lt_minIncidentWeight_eq ν (2 • fun j ↦ (n j : ℤ)) _
  rw [tsum_congr heq]
  have hs (n : ι → ℕ) :
      C * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| =
        (2 * C) * ∑ i : ι, (n i : ℝ) := by
    have ht (i : ι) : |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| = 2 * (n i : ℝ) := by
      simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      exact abs_of_nonneg (by positivity)
    simp only [ht]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm C]
  simp_rw [hs]
  have hbound := lintegral_pow_le_mul_tsum_measure_sum_lt (ι := ι) P
    (fun τ ↦ (minIncidentWeight τ 0 : ℝ)) (show 0 < 2 * C by positivity)
  simp only [ENNReal.ofReal_coe_nnreal] at hbound
  exact hbound

end TailSum

/-! ### Second Borel–Cantelli lemma and necessity of the moment condition -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An infinite moment rules out both the empty lattice and the zero infinite product. -/
private theorem nonempty_and_isProbabilityMeasure_of_lintegral_eq_top (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = ∞) :
    Nonempty ι ∧ IsProbabilityMeasure ν := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · have hprob : ∀ _ : ι × (ι → ℤ), IsProbabilityMeasure ν := fun e ↦ isEmptyElim e.fst
    simp [Fintype.card_eq_zero] at hmin
  refine ⟨hi, ?_⟩
  by_contra hν
  obtain ⟨i⟩ := hi
  rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
    fun h ↦ hν (h (i, 0))] at hmin
  simp at hmin

/-- At each positive integer threshold `k + 1`, infinitely many sites `x` satisfy
`(k + 1) ‖x‖₁ < minIncidentWeight τ x` almost surely. -/
private theorem ae_frequently_lt_minIncidentWeight_nat (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = ∞)
    (k : ℕ) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      ∃ᶠ x in cofinite, (k.succ : ℝ) * ∑ i : ι, |(x i : ℝ)| < (minIncidentWeight τ x : ℝ) := by
  obtain ⟨hι, hν⟩ := nonempty_and_isProbabilityMeasure_of_lintegral_eq_top ν hmin
  set C := k.succ
  set P := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  have : Infinite (ι → ℕ) := Infinite.of_injective (Function.const ι) Function.const_injective
  obtain ⟨_⟩ := nonempty_denumerable (ι → ℕ)
  let e : ℕ ≃ (ι → ℕ) := (Denumerable.eqv (ι → ℕ)).symm
  let embed : (ι → ℕ) → (ι → ℤ) := fun n i ↦ (n i : ℤ)
  have hembed : Function.Injective embed := Int.ofNat_injective.comp_left
  let g : ℕ → (ι → ℤ) := fun k ↦ 2 • embed (e k)
  let s : ℕ → Set (ι × (ι → ℤ) → ℝ≥0) := fun k ↦
    {τ | (C : ℝ) * ∑ i : ι, |(g k i : ℝ)| < (minIncidentWeight τ (g k) : ℝ)}
  have hs_meas (k : ℕ) : MeasurableSet (s k) :=
    (measurable_coe_nnreal_real.comp (measurable_minIncidentWeight (g k))) measurableSet_Ioi
  have hs_indep : iIndepSet s P := by
    have hind := (iIndepFun_minIncidentWeight_two_smul (ι := ι) ν).precomp
      (hembed.comp e.injective)
    exact hind.iIndepSet_preimage
      (s := fun k ↦ {y : ℝ≥0 | (C : ℝ) * ∑ i : ι, |(g k i : ℝ)| < (y : ℝ)})
      fun _ ↦ measurable_coe_nnreal_real measurableSet_Ioi
  have hs_sum : ∑' k : ℕ, P (s k) = ∞ := by
    rw [e.tsum_eq fun n ↦ P {τ | (C : ℝ) * ∑ i : ι, |((2 • embed n) i : ℝ)| <
      (minIncidentWeight τ (2 • embed n) : ℝ)}]
    have hbound := lintegral_minIncidentWeight_pow_le_mul_tsum (ι := ι) ν
      (show 0 < (C : ℝ) from Nat.cast_pos.mpr (Nat.succ_pos _))
    rw [hmin, top_le_iff] at hbound
    by_contra hne
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hne hbound
  have hls_meas : MeasurableSet (limsup s atTop) :=
    MeasurableSet.measurableSet_limsup hs_meas
  have hae : ∀ᵐ τ ∂P, τ ∈ limsup s atTop :=
    (mem_ae_iff_prob_eq_one hls_meas).2 (measure_limsup_eq_one hs_meas hs_indep hs_sum)
  have hgtend : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    have hdouble : Function.Injective (fun v : ι → ℤ ↦ 2 • v) :=
      (nsmul_right_injective (M := ℤ) (by decide : (2 : ℕ) ≠ 0)).comp_left
    exact (hdouble.comp (hembed.comp e.injective)).tendsto_cofinite
  exact hae.mono fun τ hτ h ↦
    (Filter.mem_limsup_iff_frequently_mem.1 hτ) (hgtend.eventually h)

/-- **Unboundedness of minimal incident weights under infinite `|ι|`-th moment.** If
`E Y(0)^{|ι|} = ∞`, then almost surely, for every `C : ℝ`, infinitely many lattice sites `x`
satisfy `C ‖x‖₁ < Y(x)`. -/
theorem ae_frequently_lt_minIncidentWeight_of_lintegral_eq_top (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ C : ℝ,
      ∃ᶠ x in cofinite, C * ∑ i : ι, |(x i : ℝ)| < (minIncidentWeight τ x : ℝ) := by
  have hall := ae_all_iff.2 fun k : ℕ ↦ ae_frequently_lt_minIncidentWeight_nat ν hmin k
  refine hall.mono fun τ hτ C ↦ ?_
  have hCm : C ≤ (⌈C⌉₊.succ : ℝ) :=
    (Nat.le_ceil C).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine (hτ ⌈C⌉₊).mono fun x hx ↦ lt_of_le_of_lt ?_ hx
  exact mul_le_mul_of_nonneg_right hCm (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

/-- **Necessity of the moment condition for any starting site.** If `E Y(0)^{|ι|} = ∞`, then
almost surely, simultaneously for every starting site `x₀` and every `C : ℝ`, infinitely many
lattice sites `x` satisfy `C ‖x‖₁ < T(x₀, x)`. -/
theorem ae_frequently_lt_passageTime_of_lintegral_minIncidentWeight_pow_eq_top (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ (x₀ : ι → ℤ) (C : ℝ),
      ∃ᶠ x in cofinite, C * ∑ i : ι, |(x i : ℝ)| < (passageTime τ x₀ x : ℝ) := by
  refine (ae_frequently_lt_minIncidentWeight_of_lintegral_eq_top ν hmin).mono fun τ hτ x₀ C ↦ ?_
  have hne : ∀ᶠ x : ι → ℤ in cofinite, x₀ ≠ x := by
    simpa only [Finset.mem_singleton, ne_eq, eq_comm] using
      (Finset.eventually_cofinite_notMem {x₀})
  refine ((hτ C).and_eventually hne).mono fun x ⟨hx, hne⟩ ↦ ?_
  exact hx.trans_le (by exact_mod_cast minIncidentWeight_le_passageTime τ hne)

/-- The same lower bound after normalization, for every starting site simultaneously. -/
theorem ae_frequently_lt_passageTime_div_of_lintegral_minIncidentWeight_pow_eq_top
    (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ (x₀ : ι → ℤ) (C : ℝ),
      ∃ᶠ x in cofinite, C < (passageTime τ x₀ x : ℝ) / ∑ i : ι, |(x i : ℝ)| := by
  refine (ae_frequently_lt_passageTime_of_lintegral_minIncidentWeight_pow_eq_top
    ν hmin).mono fun τ hτ x₀ C ↦ ?_
  have hne : ∀ᶠ x : ι → ℤ in cofinite, x ≠ 0 := by
    simpa only [Finset.mem_singleton] using
      (Finset.eventually_cofinite_notMem {(0 : ι → ℤ)})
  refine ((hτ x₀ C).and_eventually hne).mono fun x ⟨hx, hne⟩ ↦ ?_
  have hpos : 0 < ∑ i : ι, |(x i : ℝ)| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact Finset.sum_pos' (fun j _ ↦ abs_nonneg _)
      ⟨i, Finset.mem_univ i, abs_pos.2 (Int.cast_ne_zero.2 hi)⟩
  exact (lt_div_iff₀ hpos).2 hx

/-- **A moment condition is necessary for the shape theorem.** On `ℤ^d`, if the `d`-th moment of
the infimum of the `2d` edge weights at the origin is infinite, then almost surely, for every
`C : ℝ`, infinitely many lattice points `x` have `T(0, x) > C ‖x‖₁`. -/
theorem ae_frequently_lt_passageTime_of_lintegral_eq_top {d : ℕ} (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, ((⨅ i : Fin d, min (τ (i, 0)) (τ (i, -Pi.single i 1)) : ℝ≥0) : ℝ≥0∞) ^ d
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν), ∀ C : ℝ,
      ∃ᶠ x in cofinite, C * ∑ i : Fin d, |(x i : ℝ)| < (passageTime τ 0 x : ℝ) := by
  have hmin' : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card (Fin d)
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) = ∞ := by
    simpa only [minIncidentWeight_zero, Fintype.card_fin] using hmin
  exact (ae_frequently_lt_passageTime_of_lintegral_minIncidentWeight_pow_eq_top
    ν hmin').mono fun _ h C ↦ h 0 C

/-- Under the same infinite-moment condition, almost surely the normalized passage time
`T(0, x) / ‖x‖₁` exceeds every `C : ℝ` for infinitely many `x ∈ ℤ^d`. -/
theorem ae_frequently_lt_passageTime_div_of_lintegral_eq_top {d : ℕ} (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, ((⨅ i : Fin d, min (τ (i, 0)) (τ (i, -Pi.single i 1)) : ℝ≥0) : ℝ≥0∞) ^ d
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν), ∀ C : ℝ,
      ∃ᶠ x in cofinite, C < (passageTime τ 0 x : ℝ) / ∑ i : Fin d, |(x i : ℝ)| := by
  have hmin' : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card (Fin d)
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) = ∞ := by
    simpa only [minIncidentWeight_zero, Fintype.card_fin] using hmin
  exact (ae_frequently_lt_passageTime_div_of_lintegral_minIncidentWeight_pow_eq_top
    ν hmin').mono fun _ h C ↦ h 0 C

/-! ### Sharpness examples -/


/-- The infinite-moment hypothesis in `ae_frequently_lt_passageTime_of_lintegral_eq_top` is sharp:
for the point mass at `0` on `ℤ¹`, the first moment of the minimal incident weight vanishes and
all passage times are `0`, so the conclusion fails. -/
example :
    (∫⁻ τ, ((⨅ i : Fin 1, min (τ (i, 0)) (τ (i, -Pi.single i 1)) : ℝ≥0) : ℝ≥0∞) ^ 1
      ∂(Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ Measure.dirac (0 : ℝ≥0)) ≠ ∞) ∧
    ¬ (∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ Measure.dirac (0 : ℝ≥0)),
      ∀ C : ℝ, ∃ᶠ x in cofinite, C * ∑ i : Fin 1, |(x i : ℝ)| < (passageTime τ 0 x : ℝ)) := by
  rw [Measure.infinitePi_dirac (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ (0 : ℝ≥0))]
  constructor
  · simp
  · intro h
    have h0 : ∀ C : ℝ, ∃ᶠ x in cofinite,
        C * ∑ i : Fin 1, |(x i : ℝ)| < (passageTime (fun _ ↦ 0) 0 x : ℝ) := by
      simpa [ae_dirac_iff] using h
    have hfalse : ∀ x : Fin 1 → ℤ,
        ¬ (0 : ℝ) * ∑ i : Fin 1, |(x i : ℝ)| < (passageTime (fun _ ↦ 0) 0 x : ℝ) := by
      intro x
      obtain ⟨p, hp⟩ := exists_pathEnd_eq (0 : Fin 1 → ℤ) x
      have hT : passageTime (fun _ ↦ 0) 0 x = 0 :=
        nonpos_iff_eq_zero.1 ((passageTime_le_pathWeight hp).trans_eq (by simp))
      simp [hT]
    exact h0 0 (Eventually.of_forall hfalse)

end Main

end TauCeti.FirstPassage
