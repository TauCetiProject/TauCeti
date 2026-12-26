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
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Percolation.TimeConstant
import TauCeti.Probability.ProductMeasure

/-!
# Necessity of a moment condition for the shape theorem

In first-passage percolation on `ℤ^d` with i.i.d. edge weights of law `ν` on `ℝ≥0`, write
`Y(x)` for `TauCeti.FirstPassage.minIncidentWeight τ x`, the smallest weight among the `2d`
edges incident to a lattice site `x`. Any lattice path connecting distinct sites `x` and `y`
must traverse an edge incident to `y`, so `Y(y) ≤ T(x, y)`.

On the even sublattice `2 • ℤ^d`, distinct sites share no incident edges, so the random variables
`Y(2 x)` are mutually independent and each has the law of `Y(0)`. If `E Y(0)^d = ∞`, counting the
points of `2 • ℕ^d` inside an `ℓ¹` ball shows that for every `C > 0` the tail probabilities
`P(Y(2 x) > C ‖2 x‖₁)` have divergent sum. The second Borel–Cantelli lemma then implies that
almost surely, for every real `C`, infinitely many lattice points `x` satisfy `Y(x) > C ‖x‖₁`,
and hence `T(0, x) > C ‖x‖₁`. In particular, finite `d`-th moment of `Y(0)` is necessary for the
shape theorem and for linear growth of `T(0, x) / ‖x‖₁`.

## Main definitions

* `TauCeti.FirstPassage.minIncidentWeight`: the smallest weight among the edges incident to a
  lattice site.

## Main results

* `TauCeti.FirstPassage.minIncidentWeight_le_passageTime`: for distinct sites `x ≠ y` on a
  finite-dimensional lattice, `Y(y) ≤ T(x, y)`.
* `TauCeti.FirstPassage.iIndepFun_minIncidentWeight_two_smul`: on a lattice with countably many
  directions, the minimal incident weights at the even lattice points `2 • x` are mutually
  independent.
* `TauCeti.FirstPassage.frequently_lt_minIncidentWeight_of_lintegral_eq_top`: if
  `E Y(0)^{|ι|} = ∞`, then almost surely, for every `C : ℝ`, infinitely many `x` satisfy
  `C ‖x‖₁ < Y(x)`.
* `TauCeti.FirstPassage.frequently_lt_passageTime_of_minIncidentWeight`: the corresponding lower
  bound for `T(x₀, x)` simultaneously for every starting site `x₀`.
* `TauCeti.FirstPassage.frequently_lt_passageTime_of_lintegral_eq_top`: on `ℤ^d`, if the `d`-th
  moment of the least weight of the `2d` edges at the origin is infinite, then almost surely, for
  every `C : ℝ`, infinitely many `x ∈ ℤ^d` satisfy `C ‖x‖₁ < T(0, x)`.
* `TauCeti.FirstPassage.frequently_lt_passageTime_div_of_lintegral_eq_top`: under the same
  hypothesis, almost surely `T(0, x) / ‖x‖₁` exceeds every `C : ℝ` for infinitely many `x`.

## References

* A. Auffinger, M. Damron and J. Hanson, *50 years of first-passage percolation*, University
  Lecture Series 68, American Mathematical Society, 2017, Remark 2.18, p. 16.
-/

public section

open MeasureTheory Filter ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.FirstPassage

/-! ### Minimal incident edge weight -/

section Deterministic

variable {ι : Type*} [DecidableEq ι]

/-- The smallest weight among the edges incident to the lattice site `x`. -/
noncomputable def minIncidentWeight (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ) : ℝ≥0 :=
  ⨅ i : ι, min (τ (i, x)) (τ (i, x - Pi.single i 1))

/-- Unfolding `minIncidentWeight`. -/
theorem minIncidentWeight_def (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ) :
    minIncidentWeight τ x = ⨅ i : ι, min (τ (i, x)) (τ (i, x - Pi.single i 1)) :=
  (rfl)

/-- At the origin, the backward incident edges are `(i, -eᵢ)`. -/
@[simp]
theorem minIncidentWeight_zero (τ : ι × (ι → ℤ) → ℝ≥0) :
    minIncidentWeight τ 0 = ⨅ i : ι, min (τ (i, 0)) (τ (i, -Pi.single i 1)) := by
  simp only [minIncidentWeight_def, zero_sub]

/-- Translating the edge weights by `z` translates `minIncidentWeight` by `z`. -/
@[simp]
theorem minIncidentWeight_translate (τ : ι × (ι → ℤ) → ℝ≥0) (z x : ι → ℤ) :
    minIncidentWeight (translateWeights z τ) x = minIncidentWeight τ (x + z) := by
  simp only [minIncidentWeight_def, translateWeights_apply, sub_add_eq_add_sub]

/-- The minimal incident weight at `x` is at most the weight of any forward edge at `x`. -/
theorem minIncidentWeight_le_apply (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ) (i : ι) :
    minIncidentWeight τ x ≤ τ (i, x) :=
  (ciInf_le (OrderBot.bddBelow _) i).trans (min_le_left _ _)

/-- The minimal incident weight at `x` is at most the weight of any backward edge at `x`. -/
theorem minIncidentWeight_le_apply_sub (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ) (i : ι) :
    minIncidentWeight τ x ≤ τ (i, x - Pi.single i 1) :=
  (ciInf_le (OrderBot.bddBelow _) i).trans (min_le_right _ _)

/-- Every nonempty lattice path starting at `x` has travel time at least `minIncidentWeight τ x`. -/
theorem minIncidentWeight_le_pathWeight (τ : ι × (ι → ℤ) → ℝ≥0) {x : ι → ℤ} {s : ι × Bool}
    {p : List (ι × Bool)} : minIncidentWeight τ x ≤ pathWeight τ x (s :: p) := by
  obtain ⟨i, b⟩ := s
  rw [pathWeight_cons]
  refine (ciInf_le (OrderBot.bddBelow _) i).trans ?_
  cases b with
  | false => exact (min_le_right _ _).trans le_self_add
  | true => exact (min_le_left _ _).trans le_self_add

/-- Any two distinct sites connected by a lattice path have passage time at least the minimal
incident weight at the destination. -/
theorem minIncidentWeight_le_passageTime_of_exists_pathEnd (τ : ι × (ι → ℤ) → ℝ≥0) {x y : ι → ℤ}
    (hxy : x ≠ y) (hp : ∃ p, pathEnd x p = y) :
    minIncidentWeight τ y ≤ passageTime τ x y := by
  rw [passageTime_comm]
  obtain ⟨p, rfl⟩ := hp
  have hyx : ∃ q, pathEnd (pathEnd x p) q = x :=
    ⟨(p.map fun s ↦ (s.fst, !s.snd)).reverse, pathEnd_reverse x p⟩
  refine le_passageTime τ hyx fun q hq ↦ ?_
  cases q with
  | nil => exact absurd (by simpa only [pathEnd_nil] using hq) hxy.symm
  | cons s q => exact minIncidentWeight_le_pathWeight τ

/-- On a finite-dimensional lattice, the passage time between distinct sites is at least the
minimal incident weight at the destination. -/
theorem minIncidentWeight_le_passageTime [Finite ι] (τ : ι × (ι → ℤ) → ℝ≥0) {x y : ι → ℤ}
    (hxy : x ≠ y) : minIncidentWeight τ y ≤ passageTime τ x y :=
  minIncidentWeight_le_passageTime_of_exists_pathEnd τ hxy (exists_pathEnd_eq x y)

end Deterministic

/-! ### Measurability, moments, and independence on the even sublattice -/

section Independence

variable {ι : Type*} [DecidableEq ι]

/-- On a lattice with countably many directions, `minIncidentWeight` is a measurable function of
the edge weights. -/
theorem measurable_minIncidentWeight [Countable ι] (x : ι → ℤ) :
    Measurable fun τ : ι × (ι → ℤ) → ℝ≥0 ↦ minIncidentWeight τ x :=
  Measurable.iInf fun i ↦ (measurable_pi_apply (i, x)).min (measurable_pi_apply _)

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
    [IsProbabilityMeasure ν] (x : ι → ℤ) (r : ℝ) :
    (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | r < (minIncidentWeight τ x : ℝ)} =
      (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | r < (minIncidentWeight τ 0 : ℝ)} := by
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

/-- Elementary comparison `(k + 1) ^ d ≤ 2 ^ d * (k ^ d + 1)` on `ℕ`. -/
private theorem succ_pow_le_two_pow_mul_pow_add_one (k d : ℕ) :
    (k + 1) ^ d ≤ 2 ^ d * (k ^ d + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_add, one_pow]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.two_pow_pos d) (Nat.succ_pos _))
  · calc (k + 1) ^ d ≤ (2 * k) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 2 ^ d * k ^ d := mul_pow 2 k d
      _ ≤ 2 ^ d * (k ^ d + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- The `ℓ¹` norm of `2 • n` for nonnegative coordinates `n : ι → ℕ`. -/
private theorem mul_sum_abs_two_smul_nat (C : ℕ) (n : ι → ℕ) :
    (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| =
      ((2 * C * ∑ i : ι, n i : ℕ) : ℝ) := by
  have hterm (i : ι) : |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| = 2 * (n i : ℝ) := by
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact abs_of_nonneg (by positivity)
  simp only [hterm, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
  ring

/-- Counting lattice points in the nonnegative box `[0, k)^ι` bounds `k ^ |ι|` by the sum of
indicators over `n : ι → ℕ` with `2 C ∑ n_i < y`. -/
private theorem floor_pow_le_tsum_indicator [Nonempty ι] {C : ℕ} (hC : 0 < C) (y : ℝ≥0) :
    (⌊(y : ℝ) / (2 * C * Fintype.card ι : ℕ)⌋₊ : ℝ≥0∞) ^ Fintype.card ι ≤
      ∑' n : ι → ℕ, Set.indicator
        {z : ℝ≥0 | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| < (z : ℝ)}
        (1 : ℝ≥0 → ℝ≥0∞) y := by
  classical
  set d := Fintype.card ι
  set k := ⌊(y : ℝ) / (2 * C * d : ℕ)⌋₊
  have hd : 0 < d := Fintype.card_pos
  rcases Nat.eq_zero_or_pos k with hk | _
  · simp [hk, zero_pow hd.ne']
  let S : Finset (ι → ℕ) := Fintype.piFinset fun _ : ι ↦ Finset.range k
  have hmem : ∀ n ∈ S,
      (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| < (y : ℝ) := by
    intro n hn
    have hsum : ∑ i : ι, n i < d * k := by
      simpa [d, Finset.sum_const, smul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι)) fun i _ ↦
          Finset.mem_range.1 (Fintype.mem_piFinset.1 hn i)
    have hmul : 2 * C * ∑ i : ι, n i < 2 * C * d * k := by
      calc 2 * C * ∑ i : ι, n i < 2 * C * (d * k) := Nat.mul_lt_mul_of_pos_left hsum (by omega)
        _ = 2 * C * d * k := by ring
    have hpos : (0 : ℝ) < (2 * C * d : ℕ) := Nat.cast_pos.2 (by positivity)
    have hfloor : ((2 * C * d : ℕ) : ℝ) * (k : ℝ) ≤ (y : ℝ) :=
      (le_div_iff₀' hpos).1 (Nat.floor_le (div_nonneg y.coe_nonneg hpos.le))
    rw [mul_sum_abs_two_smul_nat]
    exact lt_of_lt_of_le (Nat.cast_lt.2 hmul) (by simpa [Nat.cast_mul] using hfloor)
  calc (k : ℝ≥0∞) ^ d = (S.card : ℝ≥0∞) := by simp [S, d]
    _ = ∑ n ∈ S, Set.indicator
          {z : ℝ≥0 | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| < (z : ℝ)}
          (1 : ℝ≥0 → ℝ≥0∞) y := by
        rw [Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (hmem n hn) _]
        simp
    _ ≤ _ := sum_le_tsum S

/-- Pointwise comparison bounding `y ^ |ι|` by a constant multiple of `1` plus the indicator sum
over `n : ι → ℕ`. -/
private theorem pow_le_mul_tsum_indicator_add_one [Nonempty ι] {C : ℕ} (hC : 0 < C) (y : ℝ≥0) :
    (y : ℝ≥0∞) ^ Fintype.card ι ≤
      ((4 * C * Fintype.card ι : ℕ) : ℝ≥0∞) ^ Fintype.card ι *
        ((∑' n : ι → ℕ, Set.indicator
          {z : ℝ≥0 | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| < (z : ℝ)}
          (1 : ℝ≥0 → ℝ≥0∞) y) + 1) := by
  set d := Fintype.card ι
  set M := 2 * C * d
  set k := ⌊(y : ℝ) / (M : ℕ)⌋₊
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hC) Fintype.card_pos
  have hy_real : (y : ℝ) ≤ ((M * (k + 1) : ℕ) : ℝ) := by
    have hMpos : (0 : ℝ) < (M : ℕ) := Nat.cast_pos.2 hM
    have := (div_lt_iff₀' hMpos).1 (Nat.lt_floor_add_one ((y : ℝ) / (M : ℕ)))
    push_cast
    exact this.le
  have hy_enn : (y : ℝ≥0∞) ≤ (M : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞) := by
    have h1 : (y : ℝ≥0∞) ≤ ((M * (k + 1) : ℕ) : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast] using
        ENNReal.ofReal_le_ofReal hy_real
    rwa [Nat.cast_mul] at h1
  have hpow : ((k + 1 : ℕ) : ℝ≥0∞) ^ d ≤ (2 : ℝ≥0∞) ^ d * ((k : ℝ≥0∞) ^ d + 1) := by
    exact_mod_cast succ_pow_le_two_pow_mul_pow_add_one k d
  have h4 : (M : ℝ≥0∞) * 2 = ((4 * C * d : ℕ) : ℝ≥0∞) := by
    have hnat : M * 2 = 4 * C * d := by
      dsimp only [M]
      ring
    exact_mod_cast hnat
  calc (y : ℝ≥0∞) ^ d ≤ ((M : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)) ^ d := pow_le_pow_left hy_enn d
    _ = (M : ℝ≥0∞) ^ d * ((k + 1 : ℕ) : ℝ≥0∞) ^ d := mul_pow _ _ _
    _ ≤ (M : ℝ≥0∞) ^ d * ((2 : ℝ≥0∞) ^ d * ((k : ℝ≥0∞) ^ d + 1)) := mul_le_mul_right hpow _
    _ = ((4 * C * d : ℕ) : ℝ≥0∞) ^ d * ((k : ℝ≥0∞) ^ d + 1) := by
        rw [← mul_assoc, ← mul_pow, h4]
    _ ≤ _ := mul_le_mul_right (add_le_add_left (floor_pow_le_tsum_indicator hC y) 1) _

omit [Fintype ι] in
/-- The map sending `n : ι → ℕ` to the even nonnegative lattice site `2 • n` is injective. -/
private theorem injective_two_smul_nat :
    Function.Injective fun n : ι → ℕ ↦ (2 • fun j ↦ (n j : ℤ)) := by
  intro n m h
  funext i
  have hi := congrFun h i
  simp only [two_smul, Pi.add_apply] at hi
  omega

/-- The lower integral of the indicator sum over `n : ι → ℕ` equals the sum of the corresponding
tail probabilities of `minIncidentWeight · 0`. -/
private theorem lintegral_tsum_indicator_lt [DecidableEq ι] (ν : Measure ℝ≥0) (C : ℕ) :
    ∫⁻ τ, ∑' n : ι → ℕ, Set.indicator
        {z : ℝ≥0 | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| < (z : ℝ)}
        (1 : ℝ≥0 → ℝ≥0∞) (minIncidentWeight τ 0)
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) =
      ∑' n : ι → ℕ, (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| <
          (minIncidentWeight τ 0 : ℝ)} := by
  let A (n : ι → ℕ) : Set (ι × (ι → ℤ) → ℝ≥0) :=
    {τ | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| < (minIncidentWeight τ 0 : ℝ)}
  have hA (n : ι → ℕ) : MeasurableSet (A n) :=
    (measurable_coe_nnreal_real.comp (measurable_minIncidentWeight 0)) measurableSet_Ioi
  have hind (τ : ι × (ι → ℤ) → ℝ≥0) (n : ι → ℕ) :
      Set.indicator
        {z : ℝ≥0 | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| < (z : ℝ)}
        (1 : ℝ≥0 → ℝ≥0∞) (minIncidentWeight τ 0) = (A n).indicator 1 τ := by
    by_cases h : (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| <
        (minIncidentWeight τ 0 : ℝ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  simp_rw [hind]
  rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hA n)).aemeasurable]
  simp_rw [lintegral_indicator_one (hA _)]
  rfl

/-- When `E Y(0)^{|ι|} = ∞`, the tail probabilities `P(C ‖2 n‖₁ < Y(2 n))` summed over
`n : ι → ℕ` diverge for every positive integer `C`. -/
private theorem tsum_measure_lt_minIncidentWeight_eq_top [DecidableEq ι] [Nonempty ι]
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hmin : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = ∞)
    {C : ℕ} (hC : 0 < C) :
    ∑' n : ι → ℕ, (Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν)
        {τ | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| <
          (minIncidentWeight τ (2 • fun j ↦ (n j : ℤ)) : ℝ)} = ∞ := by
  set P := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  set d := Fintype.card ι
  have heq (n : ι → ℕ) :
      P {τ | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| <
          (minIncidentWeight τ (2 • fun j ↦ (n j : ℤ)) : ℝ)} =
      P {τ | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| <
          (minIncidentWeight τ 0 : ℝ)} :=
    measure_lt_minIncidentWeight_eq ν (2 • fun j ↦ (n j : ℤ)) _
  rw [tsum_congr heq]
  have hbound : ∞ ≤ ((4 * C * d : ℕ) : ℝ≥0∞) ^ d *
      ((∑' n : ι → ℕ, P {τ | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| <
          (minIncidentWeight τ 0 : ℝ)}) + 1) := by
    calc ∞ = ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ d ∂P := hmin.symm
      _ ≤ ∫⁻ τ, ((4 * C * d : ℕ) : ℝ≥0∞) ^ d *
            ((∑' n : ι → ℕ, Set.indicator
              {z : ℝ≥0 | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| < (z : ℝ)}
              (1 : ℝ≥0 → ℝ≥0∞) (minIncidentWeight τ 0)) + 1) ∂P :=
          lintegral_mono fun τ ↦
            pow_le_mul_tsum_indicator_add_one (ι := ι) hC (minIncidentWeight τ 0)
      _ = ((4 * C * d : ℕ) : ℝ≥0∞) ^ d *
            ((∫⁻ τ, ∑' n : ι → ℕ, Set.indicator
              {z : ℝ≥0 | (C : ℝ) * ∑ i : ι, |((2 • fun j ↦ (n j : ℤ)) i : ℝ)| < (z : ℝ)}
              (1 : ℝ≥0 → ℝ≥0∞) (minIncidentWeight τ 0) ∂P) + 1) := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
            lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
      _ = _ := by rw [lintegral_tsum_indicator_lt]
  by_contra hne
  exact not_lt_of_ge hbound <|
    ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top _))
      (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, ENNReal.one_lt_top⟩)

end TailSum

/-! ### Second Borel–Cantelli lemma and necessity of the moment condition -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a fixed positive integer `C`, infinitely many lattice sites `x` satisfy
`C ‖x‖₁ < minIncidentWeight τ x` almost surely. -/
private theorem ae_frequently_lt_minIncidentWeight_nat [Nonempty ι] (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν]
    (hmin : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = ∞)
    {C : ℕ} (hC : 0 < C) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν),
      ∃ᶠ x in cofinite, (C : ℝ) * ∑ i : ι, |(x i : ℝ)| < (minIncidentWeight τ x : ℝ) := by
  set P := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  have : Infinite (ι → ℕ) := Infinite.of_injective (Function.const ι) Function.const_injective
  obtain ⟨_⟩ := nonempty_denumerable (ι → ℕ)
  let e : ℕ ≃ (ι → ℕ) := (Denumerable.eqv (ι → ℕ)).symm
  let embed : (ι → ℕ) → (ι → ℤ) := fun n i ↦ (n i : ℤ)
  have hembed : Function.Injective embed := fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)
  let g : ℕ → (ι → ℤ) := fun k ↦ 2 • embed (e k)
  let s : ℕ → Set (ι × (ι → ℤ) → ℝ≥0) := fun k ↦
    {τ | (C : ℝ) * ∑ i : ι, |(g k i : ℝ)| < (minIncidentWeight τ (g k) : ℝ)}
  have hs_meas (k : ℕ) : MeasurableSet (s k) :=
    (measurable_coe_nnreal_real.comp (measurable_minIncidentWeight (g k))) measurableSet_Ioi
  have hs_indep : iIndepSet s P := by
    have hind := (iIndepFun_minIncidentWeight_two_smul (ι := ι) ν).precomp
      (hembed.comp e.injective)
    exact hind.iIndep.iIndepSets'.iIndepSet_of_mem
      (fun k ↦ MeasurableSpace.measurableSet_comap.2
        ⟨_, measurable_coe_nnreal_real measurableSet_Ioi, rfl⟩)
      hs_meas
  have hs_sum : ∑' k : ℕ, P (s k) = ∞ := by
    rw [e.tsum_eq fun n ↦ P {τ | (C : ℝ) * ∑ i : ι, |((2 • embed n) i : ℝ)| <
      (minIncidentWeight τ (2 • embed n) : ℝ)}]
    exact tsum_measure_lt_minIncidentWeight_eq_top ν hmin hC
  have hls_meas : MeasurableSet (limsup s atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hs_meas _
  have hae : ∀ᵐ τ ∂P, τ ∈ limsup s atTop := by
    rw [ae_iff]
    change P (limsup s atTop)ᶜ = 0
    rw [prob_compl_eq_one_sub hls_meas, measure_limsup_eq_one hs_meas hs_indep hs_sum, tsub_self]
  have hgtend : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (injective_two_smul_nat.comp e.injective).tendsto_cofinite
  exact hae.mono fun τ hτ h ↦
    (Filter.mem_limsup_iff_frequently_mem.1 hτ) (hgtend.eventually h)

/-- **Unboundedness of minimal incident weights under infinite `|ι|`-th moment.** If
`E Y(0)^{|ι|} = ∞`, then almost surely, for every `C : ℝ`, infinitely many lattice sites `x`
satisfy `C ‖x‖₁ < Y(x)`. -/
theorem frequently_lt_minIncidentWeight_of_lintegral_eq_top (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ C : ℝ,
      ∃ᶠ x in cofinite, C * ∑ i : ι, |(x i : ℝ)| < (minIncidentWeight τ x : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hprob : ∀ _ : ι × (ι → ℤ), IsProbabilityMeasure ν := fun e ↦ isEmptyElim e.fst
    simp [Fintype.card_eq_zero] at hmin
  by_cases hν : IsProbabilityMeasure ν
  swap
  · obtain ⟨i₀⟩ := hι
    rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      fun h ↦ hν (h (i₀, 0))]
    simp
  have hall : ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ C : ℕ, 0 < C →
      ∃ᶠ x in cofinite, (C : ℝ) * ∑ i : ι, |(x i : ℝ)| < (minIncidentWeight τ x : ℝ) := by
    rw [ae_all_iff]
    intro C
    by_cases hC : 0 < C
    · exact (ae_frequently_lt_minIncidentWeight_nat ν hmin hC).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ absurd h hC
  refine hall.mono fun τ hτ C ↦ ?_
  set m : ℕ := max 1 ⌈C⌉₊
  have hm_pos : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCm : C ≤ (m : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 1 ⌈C⌉₊)
  refine (hτ m hm_pos).mono fun x hx ↦ lt_of_le_of_lt ?_ hx
  exact mul_le_mul_of_nonneg_right hCm (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

/-- **Necessity of the moment condition for any starting site.** If `E Y(0)^{|ι|} = ∞`, then
almost surely, simultaneously for every starting site `x₀` and every `C : ℝ`, infinitely many
lattice sites `x` satisfy `C ‖x‖₁ < T(x₀, x)`. -/
theorem frequently_lt_passageTime_of_minIncidentWeight (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card ι
      ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν), ∀ (x₀ : ι → ℤ) (C : ℝ),
      ∃ᶠ x in cofinite, C * ∑ i : ι, |(x i : ℝ)| < (passageTime τ x₀ x : ℝ) := by
  refine (frequently_lt_minIncidentWeight_of_lintegral_eq_top ν hmin).mono fun τ hτ x₀ C ↦ ?_
  have hne : ∀ᶠ x : ι → ℤ in cofinite, x₀ ≠ x := by
    rw [Filter.eventually_cofinite]
    exact (Set.finite_singleton x₀).subset fun x hx ↦ by simpa using hx
  refine ((hτ C).and_eventually hne).mono fun x ⟨hx, hne⟩ ↦ ?_
  exact hx.trans_le (by exact_mod_cast minIncidentWeight_le_passageTime τ hne)

/-- **A moment condition is necessary for the shape theorem.** On `ℤ^d`, if the `d`-th moment of
the smallest weight of the `2d` edges at the origin is infinite, then almost surely, for every
`C : ℝ`, infinitely many lattice points `x` have `T(0, x) > C ‖x‖₁`. -/
theorem frequently_lt_passageTime_of_lintegral_eq_top {d : ℕ} (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, ((⨅ i : Fin d, min (τ (i, 0)) (τ (i, -Pi.single i 1)) : ℝ≥0) : ℝ≥0∞) ^ d
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν), ∀ C : ℝ,
      ∃ᶠ x in cofinite, C * ∑ i : Fin d, |(x i : ℝ)| < (passageTime τ 0 x : ℝ) := by
  have hmin' : ∫⁻ τ, (minIncidentWeight τ 0 : ℝ≥0∞) ^ Fintype.card (Fin d)
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) = ∞ := by
    simpa only [minIncidentWeight_zero, Fintype.card_fin] using hmin
  exact (frequently_lt_passageTime_of_minIncidentWeight ν hmin').mono fun _ h C ↦ h 0 C

/-- Under the same infinite-moment condition, almost surely the normalized passage time
`T(0, x) / ‖x‖₁` exceeds every `C : ℝ` for infinitely many `x ∈ ℤ^d`. -/
theorem frequently_lt_passageTime_div_of_lintegral_eq_top {d : ℕ} (ν : Measure ℝ≥0)
    (hmin : ∫⁻ τ, ((⨅ i : Fin d, min (τ (i, 0)) (τ (i, -Pi.single i 1)) : ℝ≥0) : ℝ≥0∞) ^ d
      ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν) = ∞) :
    ∀ᵐ τ ∂(Measure.infinitePi fun _ : Fin d × (Fin d → ℤ) ↦ ν), ∀ C : ℝ,
      ∃ᶠ x in cofinite, C < (passageTime τ 0 x : ℝ) / ∑ i : Fin d, |(x i : ℝ)| := by
  refine (frequently_lt_passageTime_of_lintegral_eq_top ν hmin).mono fun τ hτ C ↦ ?_
  have hne : ∀ᶠ x : Fin d → ℤ in cofinite, x ≠ 0 := by
    rw [Filter.eventually_cofinite]
    exact (Set.finite_singleton 0).subset fun x hx ↦ by simpa using hx
  refine ((hτ C).and_eventually hne).mono fun x ⟨hx, hne⟩ ↦ ?_
  have hpos : 0 < ∑ i : Fin d, |(x i : ℝ)| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact Finset.sum_pos' (fun j _ ↦ abs_nonneg _)
      ⟨i, Finset.mem_univ i, abs_pos.2 (Int.cast_ne_zero.2 hi)⟩
  exact (lt_div_iff₀ hpos).2 hx

/-! ### Sharpness examples -/

/-- The distinctness hypothesis `x ≠ y` in `minIncidentWeight_le_passageTime` is necessary:
for constant unit weights on `ℤ¹`, `minIncidentWeight = 1 > 0 = passageTime τ 0 0`. -/
example :
    ¬ minIncidentWeight (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ (1 : ℝ≥0)) 0 ≤
      passageTime (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ (1 : ℝ≥0)) 0 0 := by
  simp [minIncidentWeight_def]

/-- The infinite-moment hypothesis in `frequently_lt_passageTime_of_lintegral_eq_top` is sharp:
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
