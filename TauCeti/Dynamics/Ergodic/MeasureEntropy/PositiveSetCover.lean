/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.ShannonMcMillanBreiman
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.SmallPartitions
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Measure.SmallPartition
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Measure entropy is bounded by the covering growth of any set of positive measure

Let `T` be an ergodic measure-preserving map of a compact pseudometric space with an
invariant weakly regular Borel probability `μ` (automatic for the Borel σ-algebra), and let `Y` be
any set with `μ Y ≠ 0`. Then the measure entropy is
at most the lower covering growth of `Y`: `h_μ(T) ≤ coverEntropyInf T Y`
(`TauCeti.measureEntropy_le_coverEntropyInf`), where `coverEntropyInf T Y` is the limit as the
scale `ε → 0` of `liminf (log r_n(Y, ε)) / n`, with `r_n(Y, ε)` the least number of `(ε, n)`
dynamical balls covering `Y` (Mathlib's `Dynamics.coverMincard`). No continuity of `T` and no
measurability of `Y` are needed. For a nonergodic `μ` the bound fails: on the disjoint union of a
fixed point and a fair binary shift, the fixed point has positive measure and covering growth `0`.

The proof uses the Shannon–McMillan–Breiman theorem
(`TauCeti.ae_tendsto_neg_log_measureReal_div_partitionEntropyRate`) and Birkhoff's theorem. Fix
a finite partition `P`, given by a label `a`, whose atoms have frontiers of measure zero. The
points within distance `η` of a point with a different label (`TauCeti.nearLabelBoundary a η`)
form a set of measure tending to `0` with `η`. By Birkhoff's theorem almost every orbit visits it
at a fraction of times less than `α`, and by SMB the atom of `Pⁿ` containing almost every `x` has
measure at most `exp (-n (h_μ(T, P) - γ))` for large `n`. Two points in a dynamical ball of radius
`η / 2` can only have different labels at the times when the first one is near a boundary, so
such a ball meets at most `card ι ^ (α n)` atoms of `Pⁿ` among these points
(`TauCeti.measure_le_pow_mul_of_forall_mem`). Covering a large part of `Y` gives
`μ Y / 2 ≤ r_n card ι ^ (α n) exp (-n (h_μ(T, P) - γ))`, hence
`h_μ(T, P) ≤ coverEntropyInf T Y` (`TauCeti.partitionEntropyRate_le_coverEntropyInf`). Partitions
with small atoms and null frontiers exist in compact spaces, and their entropy rates converge to
`h_μ(T)`.

## Main results

* `TauCeti.measure_le_card_mul_pow_mul_of_isDynCoverOf`: the counting step.
* `TauCeti.partitionEntropyRate_le_coverEntropyInf`: `h_μ(T, P) ≤ coverEntropyInf T Y` for a
  finite partition with null frontiers.
* `TauCeti.measureEntropy_le_coverEntropyInf`: `h_μ(T) ≤ coverEntropyInf T Y`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), §4.6.3,
  pp. 122–123.
* M. Yu. Lyubich, *Entropy properties of rational endomorphisms of the Riemann sphere*, Ergodic
  Theory and Dynamical Systems 3 (1983), 351–385, §7, Lemma 1, pp. 379–380.
-/

public section

open MeasureTheory Set Filter Topology Dynamics ExpGrowth Metric
open scoped ENNReal Uniformity

namespace TauCeti

variable {X ι : Type*}

section Counting

variable [MeasurableSpace X] {μ : Measure X} {T : X → X} {a : X → ι} [Fintype ι] {V : SetRel X X}
  {B : Set X} [DecidablePred (· ∈ B)] {n m : ℕ} {c : ℝ≥0∞}

/-- **Counting atoms in a dynamical ball.** Suppose that two points related by `V` have the same
label whenever the first lies outside `B`. Let `E` be a set any two points of which are
`V`-related at every time `i < n`, whose points visit `B` at most `m` times before `n`, and whose
points lie in atoms of `Pⁿ` of measure at most `c`. Then `μ E ≤ card ι ^ m * c`: the labels of the
points of `E` agree with those of one of them outside its visits to `B`. -/
theorem measure_le_pow_mul_of_forall_mem (hV : ∀ z w, z ∉ B → (z, w) ∈ V → a w = a z)
    {E : Set X} (hE : ∀ x ∈ E, ∀ y ∈ E, ∀ i < n, (T^[i] x, T^[i] y) ∈ V)
    (hbad : ∀ x ∈ E, ((Finset.range n).filter fun i ↦ T^[i] x ∈ B).card ≤ m)
    (hc : ∀ x ∈ E, μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≤ c) :
    μ E ≤ Fintype.card ι ^ m * c := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  set w := iteratedPartitionLabel T a n
  set S : Finset (Fin n → ι) := (w '' E).toFinset
  have hcover : E ⊆ ⋃ v ∈ S, w ⁻¹' {v} := fun x hx ↦
    mem_biUnion (Set.mem_toFinset.2 (mem_image_of_mem w hx)) rfl
  -- the labels of points of `E` agree with those of `x₀` outside the visits of `x₀` to `B`
  set D := (Finset.range n).filter fun i ↦ T^[i] x₀ ∈ B
  have hagree (y : X) (hy : y ∈ E) (i : Fin n) (hi : (i : ℕ) ∉ D) : w y i = w x₀ i := by
    simp only [D, Finset.mem_filter, Finset.mem_range, i.isLt, true_and] at hi
    simp only [w, iteratedPartitionLabel_apply]
    exact hV _ _ hi (hE x₀ hx₀ y hy i i.isLt)
  have hinj : Set.InjOn (fun v : Fin n → ι ↦ fun i : D ↦
      v ⟨i, Finset.mem_range.1 (Finset.mem_filter.1 i.property).1⟩) S := by
    intro v hv v' hv' hvv'
    obtain ⟨y, hy, rfl⟩ := Set.mem_toFinset.1 hv
    obtain ⟨y', hy', rfl⟩ := Set.mem_toFinset.1 hv'
    funext i
    by_cases hi : (i : ℕ) ∈ D
    · exact congrFun hvv' ⟨i, hi⟩
    · rw [hagree y hy i hi, hagree y' hy' i hi]
  have hcard : S.card ≤ Fintype.card ι ^ m := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨a x₀⟩
    calc S.card ≤ (Finset.univ : Finset (D → ι)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) hinj
      _ = Fintype.card ι ^ D.card := by simp
      _ ≤ Fintype.card ι ^ m := Nat.pow_le_pow_right hpos (hbad x₀ hx₀)
  calc μ E ≤ ∑ v ∈ S, μ (w ⁻¹' {v}) := (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _v ∈ S, c := Finset.sum_le_sum fun v hv ↦ by
        obtain ⟨y, hy, rfl⟩ := Set.mem_toFinset.1 hv
        exact hc y hy
    _ = S.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card ι ^ m * c := by gcongr; exact_mod_cast hcard

/-- **The counting step.** Suppose that two points related by `V` have the same label whenever
the first lies outside `B`, and that two points `U`-related to a common point are `V`-related.
If `s` is a dynamical `(U, n)`-cover of `E`, every point of `E` visits `B` at most `m` times
before `n`, and every point of `E` lies in an atom of `Pⁿ` of measure at most `c`, then
`μ E ≤ card s * (card ι ^ m * c)`. -/
theorem measure_le_card_mul_pow_mul_of_isDynCoverOf
    (hV : ∀ z w, z ∉ B → (z, w) ∈ V → a w = a z) {U : SetRel X X}
    (hUV : ∀ x y z, (x, z) ∈ U → (y, z) ∈ U → (x, y) ∈ V) {E : Set X} {s : Finset X}
    (hs : IsDynCoverOf T E U n s)
    (hbad : ∀ x ∈ E, ((Finset.range n).filter fun i ↦ T^[i] x ∈ B).card ≤ m)
    (hc : ∀ x ∈ E, μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≤ c) :
    μ E ≤ s.card * (Fintype.card ι ^ m * c) := by
  have hcover : E ⊆ ⋃ z ∈ s, {x | x ∈ E ∧ (x, z) ∈ dynEntourage T U n} := fun x hx ↦ by
    obtain ⟨z, hz, hxz⟩ := hs hx
    exact mem_biUnion (Finset.mem_coe.1 hz) ⟨hx, hxz⟩
  calc μ E ≤ ∑ z ∈ s, μ {x | x ∈ E ∧ (x, z) ∈ dynEntourage T U n} :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _z ∈ s, Fintype.card ι ^ m * c := Finset.sum_le_sum fun z _ ↦
        measure_le_pow_mul_of_forall_mem hV
          (fun x hx y hy i hi ↦ hUV _ _ _ (mem_dynEntourage.1 hx.2 i hi)
            (mem_dynEntourage.1 hy.2 i hi))
          (fun x hx ↦ hbad x hx.1) fun x hx ↦ hc x hx.1
    _ = s.card * (Fintype.card ι ^ m * c) := by rw [Finset.sum_const, nsmul_eq_mul]

end Counting

section Bound

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- **SMB step.** For ergodic `T`, a measurable label `a` with finitely many values and `γ > 0`,
the atom of `Pⁿ` containing almost every `x` has measure at most `exp (-(h_μ(T, P) - γ) n)` for
all large `n`. -/
private theorem ae_eventually_measure_le [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hT : Ergodic T μ) {a : X → ι} (ha : Measurable a) {γ : ℝ}
    (hγ : 0 < γ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≤
        ENNReal.ofReal (Real.exp (-((partitionEntropyRate μ T a).toReal - γ) * n)) := by
  filter_upwards [ae_tendsto_neg_log_measureReal_div_partitionEntropyRate hT ha] with x hx
  filter_upwards [(tendsto_order.1 hx).1 _ (sub_lt_self _ hγ), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  set r := μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})
  have hr0 : 0 ≤ r := measureReal_nonneg
  rcases hr0.eq_or_lt with hr | hr
  · rw [← hr]
    exact (Real.exp_pos _).le
  rw [lt_div_iff₀ hn'] at hn
  rw [← Real.exp_log hr]
  exact Real.exp_le_exp.2 (by linarith)

/-- The exponential bookkeeping of the covering bound: if `b ≤ r * (K * exp (-(h - γ) n))` with
`K ≤ exp (γ n)`, then `b * exp ((h - 2 γ) n) ≤ r`. -/
private theorem mul_exp_le_of_le_mul {b r K : ℝ≥0∞} {h γ t : ℝ}
    (hK : K ≤ ENNReal.ofReal (Real.exp (γ * t)))
    (hb : b ≤ r * (K * ENNReal.ofReal (Real.exp (-(h - γ) * t)))) :
    b * ENNReal.ofReal (Real.exp ((h - 2 * γ) * t)) ≤ r := by
  have hone : ENNReal.ofReal (Real.exp (γ * t)) * ENNReal.ofReal (Real.exp (-(h - γ) * t)) *
      ENNReal.ofReal (Real.exp ((h - 2 * γ) * t)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, ← Real.exp_add]
    convert ENNReal.ofReal_one using 2
    rw [Real.exp_eq_one_iff]
    ring
  calc b * ENNReal.ofReal (Real.exp ((h - 2 * γ) * t))
      ≤ r * (K * ENNReal.ofReal (Real.exp (-(h - γ) * t))) *
          ENNReal.ofReal (Real.exp ((h - 2 * γ) * t)) := by gcongr
    _ ≤ r * (ENNReal.ofReal (Real.exp (γ * t)) * ENNReal.ofReal (Real.exp (-(h - γ) * t)) *
          ENNReal.ofReal (Real.exp ((h - 2 * γ) * t))) := by
        rw [mul_assoc r]
        gcongr
    _ = r := by rw [hone, mul_one]

omit [MeasurableSpace X] in
/-- `k ^ ⌊α t⌋ ≤ exp (γ t)` when `α log k ≤ γ`. -/
private theorem natCast_pow_floor_le_ofReal_exp {k : ℕ} (hk : 0 < k) {α γ : ℝ} (hα : 0 ≤ α)
    (hαk : α * Real.log k ≤ γ) (n : ℕ) :
    (k : ℝ≥0∞) ^ ⌊α * n⌋₊ ≤ ENNReal.ofReal (Real.exp (γ * n)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlogk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hk0.le, ← Real.exp_log hk0,
    ← Real.exp_natCast_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hfl : (⌊α * n⌋₊ : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  nlinarith

end Bound

section Main

variable [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {T : X → X}

omit [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
/-- **The covering step.** Let `F ⊆ Y` consist of points visiting `nearLabelBoundary a η` at most
`⌊α n⌋` times before `n` and lying in atoms of `Pⁿ` of measure at most `exp (-(h - γ) n)`, where
`card ι ^ ⌊α n⌋ ≤ exp (γ n)`. Then `μ F * exp ((h - 2 γ) n)` is at most the least number of
dynamical `(U, n)`-balls covering `Y`, for the entourage `U = {dist < η / 2}`. -/
private theorem measure_mul_exp_le_coverMincard [Fintype ι] {a : X → ι} {η α γ h : ℝ} {n : ℕ}
    [DecidablePred (· ∈ nearLabelBoundary a η)] {F Y : Set X} (hFY : F ⊆ Y)
    (hbad : ∀ x ∈ F,
      ((Finset.range n).filter fun i ↦ T^[i] x ∈ nearLabelBoundary a η).card ≤ ⌊α * n⌋₊)
    (hc : ∀ x ∈ F, μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≤
      ENNReal.ofReal (Real.exp (-(h - γ) * n)))
    (hK : (Fintype.card ι : ℝ≥0∞) ^ ⌊α * n⌋₊ ≤ ENNReal.ofReal (Real.exp (γ * n))) :
    μ F * ENNReal.ofReal (Real.exp ((h - 2 * γ) * n)) ≤
      coverMincard T Y {p | dist p.1 p.2 < η / 2} n := by
  rcases eq_top_or_lt_top (coverMincard T Y {p | dist p.1 p.2 < η / 2} n) with htop | hfin
  · simp [htop]
  obtain ⟨s, hs, hcard⟩ := (coverMincard_finite_iff T Y _ n).1 hfin
  rw [← hcard]
  have hE := measure_le_card_mul_pow_mul_of_isDynCoverOf (μ := μ) (V := {p | dist p.1 p.2 < η})
    (fun z w hz hw ↦ eq_of_notMem_nearLabelBoundary hz hw)
    (fun x y z hx hy ↦ by
      have := dist_triangle_right x y z
      simp only [mem_ofPred_eq] at hx hy ⊢
      linarith)
    (hs.anti hFY) hbad hc
  exact_mod_cast mul_exp_le_of_le_mul hK hE

/-- **Entropy rates are bounded by the covering growth of a set of positive measure.** For an
ergodic measure-preserving map `T` of a pseudometric space with an invariant Borel probability
`μ`, a measurable label `a` with finitely many values whose atoms have frontiers of measure zero,
and any set `Y` with `μ Y ≠ 0`, the entropy rate of `a` is at most `coverEntropyInf T Y`. -/
theorem partitionEntropyRate_le_coverEntropyInf [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hT : Ergodic T μ) {a : X → ι} (ha : Measurable a)
    (hnull : ∀ i, μ (frontier (a ⁻¹' {i})) = 0) {Y : Set X} (hY : μ Y ≠ 0) :
    (partitionEntropyRate μ T a : EReal) ≤ coverEntropyInf T Y := by
  -- For every `z < h_μ(T, P)` we choose a margin `γ`, a visit fraction `α`, a boundary
  -- neighbourhood of radius `η` and a time `N`, and show that the minimal `(η / 2, n)`-covers of
  -- `Y` grow at least like `exp (z n)` from `N` on.
  classical
  have := Fintype.ofFinite ι
  set h := (partitionEntropyRate μ T a).toReal with h_def
  rw [← EReal.coe_ennreal_toReal (partitionEntropyRate_ne_top_of_finite a), ← h_def]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  have hzh : z < h := EReal.coe_lt_coe_iff.1 hz
  set γ := (h - z) / 2 with hγ_def
  have hγ : 0 < γ := by rw [hγ_def]; linarith
  have hz' : z = h - 2 * γ := by rw [hγ_def]; ring
  -- the allowed fraction `α` of visits near the boundaries
  set k := Fintype.card ι
  have hlogk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  set α := γ / (Real.log k + 1) with hα_def
  have hα : 0 < α := div_pos hγ (by linarith)
  have hαk : α * Real.log k ≤ γ := by
    rw [hα_def, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨η, hη, hbad⟩ :=
    exists_measure_nearLabelBoundary_lt (μ := μ) hnull (ENNReal.ofReal_pos.2 hα)
  set B := nearLabelBoundary a η
  have hBm : MeasurableSet B := (isOpen_nearLabelBoundary a η).measurableSet
  have hBα : μ.real B < α := ENNReal.toReal_lt_of_lt_ofReal hbad
  refine le_trans ?_ (coverEntropyInfEntourage_le_coverEntropyInf T Y
    (dist_mem_uniformity (half_pos hη)))
  -- the points that are good at every time from `N` on
  set G : ℕ → Set X := fun n ↦ {x | ((Finset.range n).filter fun i ↦ T^[i] x ∈ B).card ≤
      ⌊α * n⌋₊ ∧ μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≤
        ENNReal.ofReal (Real.exp (-(h - γ) * n))}
  have hev : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n := by
    filter_upwards [hT.ae_eventually_card_filter_iterate_mem_le_floor hBm.nullMeasurableSet hBα,
      ae_eventually_measure_le hT ha hγ] with x h1 h2
    filter_upwards [h1, h2] with n hn1 hn2 using ⟨hn1, hn2⟩
  obtain ⟨N, hN⟩ :=
    exists_lt_measure_inter_setOf_forall_ge hev (ENNReal.half_lt_self hY (measure_ne_top μ Y))
  have hk0 : 0 < k := Fintype.card_pos_iff.2 ⟨a (nonempty_of_isProbabilityMeasure μ).some⟩
  rw [hz', ← expGrowthInf_exp (a := ((h - 2 * γ : ℝ) : EReal))]
  refine expGrowthInf_of_eventually_ge (ENNReal.half_pos hY).ne'
    (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
  simp only [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
  exact le_trans (by gcongr)
    (measure_mul_exp_le_coverMincard (F := Y ∩ {x | ∀ n ≥ N, x ∈ G n}) inter_subset_left
    (fun x hx ↦ (hx.2 n hn).1) (fun x hx ↦ (hx.2 n hn).2)
    (natCast_pow_floor_le_ofReal_exp hk0 hα.le hαk n))

/-- **Measure entropy is bounded by the covering growth of a set of positive measure.** For an
ergodic measure-preserving map `T` of a compact pseudometric space with an invariant weakly regular
Borel probability `μ` (every Borel probability is weakly regular for the Borel σ-algebra), and any
set `Y` with `μ Y ≠ 0`, the measure entropy is at most the lower covering growth of `Y`:
`h_μ(T) ≤ coverEntropyInf T Y`. -/
theorem measureEntropy_le_coverEntropyInf [CompactSpace X] [μ.WeaklyRegular] (hT : Ergodic T μ)
    {Y : Set X}
    (hY : μ Y ≠ 0) :
    (measureEntropy μ T : EReal) ≤ coverEntropyInf T Y := by
  have hpart (j : ℕ) := μ.exists_partition_diam_lt_null_frontier (Nat.one_div_pos_of_nat (n := j))
  choose m b hb hdiam hnull using hpart
  have hlim := hT.toMeasurePreserving.tendsto_partitionEntropyRate_of_diam_le hb
    tendsto_one_div_add_atTop_nhds_zero_nat fun j i ↦ (hdiam j i).le
  exact le_of_tendsto' ((continuous_coe_ennreal_ereal.tendsto _).comp hlim) fun j ↦
    partitionEntropyRate_le_coverEntropyInf hT (hb j) (hnull j) hY

end Main

end TauCeti
