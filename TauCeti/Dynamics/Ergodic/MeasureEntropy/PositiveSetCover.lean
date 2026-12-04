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

## Main definitions

* `TauCeti.nearLabelBoundary a η`: the points within distance `η` of a point with another label.

## Main results

* `TauCeti.measure_le_card_mul_pow_mul_of_isDynCoverOf`: the counting step.
* `TauCeti.exists_measure_nearLabelBoundary_lt`: boundary neighbourhoods of a partition with null
  frontiers have small measure.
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
    (hbad : ∀ x ∈ E, (Finset.univ.filter fun i : Fin n ↦ T^[i] x ∈ B).card ≤ m)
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
  set D := Finset.univ.filter fun i : Fin n ↦ T^[i] x₀ ∈ B
  have hagree (y : X) (hy : y ∈ E) (i : Fin n) (hi : i ∉ D) : w y i = w x₀ i := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [w, iteratedPartitionLabel_apply]
    exact hV _ _ hi (hE x₀ hx₀ y hy i i.isLt)
  have hinj : Set.InjOn (fun v : Fin n → ι ↦ fun i : D ↦ v i) S := by
    intro v hv v' hv' hvv'
    obtain ⟨y, hy, rfl⟩ := Set.mem_toFinset.1 hv
    obtain ⟨y', hy', rfl⟩ := Set.mem_toFinset.1 hv'
    funext i
    by_cases hi : i ∈ D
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
    (hbad : ∀ x ∈ E, (Finset.univ.filter fun i : Fin n ↦ T^[i] x ∈ B).card ≤ m)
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

section Boundary

variable [PseudoMetricSpace X] {a : X → ι}

/-- The points within distance `η` of a point with a different label under `a`. -/
def nearLabelBoundary (a : X → ι) (η : ℝ) : Set X :=
  {z | ∃ w, dist z w < η ∧ a w ≠ a z}

theorem nearLabelBoundary_def (a : X → ι) (η : ℝ) :
    nearLabelBoundary a η = {z | ∃ w, dist z w < η ∧ a w ≠ a z} :=
  (rfl)

/-- Outside `nearLabelBoundary a η`, points at distance less than `η` have the same label. -/
theorem eq_of_notMem_nearLabelBoundary {η : ℝ} {z w : X} (hz : z ∉ nearLabelBoundary a η)
    (hw : dist z w < η) : a w = a z := by
  by_contra h
  exact hz ⟨w, hw, h⟩

/-- `nearLabelBoundary a η` is the union over labels `i` of the points labelled `i` within `η` of
a point not labelled `i`. -/
theorem nearLabelBoundary_eq_iUnion (η : ℝ) :
    nearLabelBoundary a η = ⋃ i, a ⁻¹' {i} ∩ thickening η (a ⁻¹' {i})ᶜ := by
  ext z
  simp only [nearLabelBoundary_def, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
    mem_singleton_iff, mem_thickening_iff, mem_compl_iff]
  exact ⟨fun ⟨w, hw, hne⟩ ↦ ⟨a z, rfl, w, hne, hw⟩, fun ⟨_, hi, w, hw, hd⟩ ↦ ⟨w, hd, hi ▸ hw⟩⟩

theorem nearLabelBoundary_mono : Monotone (nearLabelBoundary a) :=
  fun _ _ hη _ ⟨w, hw, hne⟩ ↦ ⟨w, hw.trans_le hη, hne⟩

/-- A point within every distance of a point with a different label lies on the frontier of an
atom. -/
theorem iInter_nearLabelBoundary_subset :
    ⋂ j : ℕ, nearLabelBoundary a (1 / (j + 1)) ⊆ ⋃ i, frontier (a ⁻¹' {i}) := by
  intro z hz
  refine mem_iUnion.2 ⟨a z, subset_closure (mem_preimage.2 rfl), fun hint ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hint
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  obtain ⟨w, hw, hne⟩ := mem_iInter.1 hz j
  exact hne (interior_subset (hball (mem_ball'.2 (hw.trans hj))))

/-- For a measurable label with countably many values, `nearLabelBoundary a η` is measurable. -/
theorem measurableSet_nearLabelBoundary [MeasurableSpace X] [OpensMeasurableSpace X] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (ha : Measurable a) (η : ℝ) :
    MeasurableSet (nearLabelBoundary a η) := by
  rw [nearLabelBoundary_eq_iUnion]
  exact .iUnion fun i ↦ (ha (measurableSet_singleton i)).inter isOpen_thickening.measurableSet

/-- For a finite measure and a measurable label with countably many values whose atoms have null
frontiers, `nearLabelBoundary a η` has arbitrarily small measure for small `η > 0`. -/
theorem exists_measure_nearLabelBoundary_lt [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ha : Measurable a) (hnull : ∀ i, μ (frontier (a ⁻¹' {i})) = 0)
    {α : ℝ≥0∞} (hα : 0 < α) :
    ∃ η > 0, μ (nearLabelBoundary a η) < α := by
  have hmeas (j : ℕ) : NullMeasurableSet (nearLabelBoundary a (1 / (j + 1))) μ :=
    (measurableSet_nearLabelBoundary ha _).nullMeasurableSet
  have hanti : Antitone fun j : ℕ ↦ nearLabelBoundary a (1 / (j + 1)) := fun i j hij ↦
    nearLabelBoundary_mono (Nat.one_div_le_one_div hij)
  have hlim := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
  have h0 : μ (⋂ j : ℕ, nearLabelBoundary a (1 / (j + 1))) = 0 :=
    measure_mono_null iInter_nearLabelBoundary_subset (measure_iUnion_null hnull)
  rw [h0] at hlim
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim).2 α hα).exists
  exact ⟨1 / (j + 1), Nat.one_div_pos_of_nat, hj⟩

end Boundary

section Bound

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

omit [MeasurableSpace X] in
/-- The number of visits of the orbit of `x` to `B` before time `n` is the Birkhoff sum of the
indicator of `B`. -/
private theorem card_filter_eq_birkhoffSum (B : Set X) [DecidablePred (· ∈ B)] (n : ℕ) (x : X) :
    ((Finset.univ.filter fun i : Fin n ↦ T^[i] x ∈ B).card : ℝ) =
      birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n x := by
  rw [birkhoffSum, Finset.card_filter, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun i ↦ ((if T^[i] x ∈ B then 1 else 0 : ℕ) : ℝ)) n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : T^[i] x ∈ B <;> simp [h]

/-- **Birkhoff step.** For ergodic `T` and a measurable set `B` with `μ.real B < α`, almost every
orbit visits `B` at most `⌊α n⌋` times before `n`, for all large `n`. -/
private theorem ae_eventually_card_filter_le (hT : Ergodic T μ) {B : Set X}
    [DecidablePred (· ∈ B)] (hB : MeasurableSet B) {α : ℝ} (hα : μ.real B < α) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (Finset.univ.filter fun i : Fin n ↦ T^[i] x ∈ B).card ≤ ⌊α * n⌋₊ := by
  have hint : Integrable (B.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const 1).indicator hB
  filter_upwards [hT.ae_tendsto_birkhoffAverage_integral hint] with x hx
  rw [integral_indicator_const _ hB, smul_eq_mul, mul_one] at hx
  filter_upwards [(tendsto_order.1 hx).2 α hα, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  refine Nat.le_floor ?_
  rw [card_filter_eq_birkhoffSum]
  rw [birkhoffAverage, smul_eq_mul, inv_mul_lt_iff₀ hn'] at hn
  linarith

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

/-- If almost every point of `X` lies in `G n` for all large `n`, then for some `N` more than
half of a set `Y` with `μ Y ≠ 0` consists of points lying in `G n` for every `n ≥ N`. -/
private theorem exists_half_lt_measure_inter_forall_ge {Y : Set X}
    (hY : μ Y ≠ 0) {G : ℕ → Set X} (hev : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n) :
    ∃ N, μ Y / 2 < μ (Y ∩ {x | ∀ n ≥ N, x ∈ G n}) := by
  have hmono : Monotone fun N ↦ Y ∩ {x | ∀ n ≥ N, x ∈ G n} :=
    fun N N' hNN' x hx ↦ ⟨hx.1, fun n hn ↦ hx.2 n (hNN'.trans hn)⟩
  have hYF : μ Y ≤ μ (⋃ N, Y ∩ {x | ∀ n ≥ N, x ∈ G n}) := by
    refine measure_mono_ae ?_
    filter_upwards [hev] with x hx hxY
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx
    exact mem_iUnion.2 ⟨N, hxY, hN⟩
  exact ((tendsto_order.1 (tendsto_measure_iUnion_atTop hmono)).1 _
    ((ENNReal.half_lt_self hY (measure_ne_top μ Y)).trans_le hYF)).exists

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

/-- **Entropy rates are bounded by the covering growth of a set of positive measure.** For an
ergodic measure-preserving map `T` of a pseudometric space with an invariant Borel probability
`μ`, a measurable label `a` with finitely many values whose atoms have frontiers of measure zero,
and any set `Y` with `μ Y ≠ 0`, the entropy rate of `a` is at most `coverEntropyInf T Y`. -/
theorem partitionEntropyRate_le_coverEntropyInf [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hT : Ergodic T μ) {a : X → ι} (ha : Measurable a)
    (hnull : ∀ i, μ (frontier (a ⁻¹' {i})) = 0) {Y : Set X} (hY : μ Y ≠ 0) :
    (partitionEntropyRate μ T a : EReal) ≤ coverEntropyInf T Y := by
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
    exists_measure_nearLabelBoundary_lt (μ := μ) ha hnull (ENNReal.ofReal_pos.2 hα)
  set B := nearLabelBoundary a η
  have hBm : MeasurableSet B := measurableSet_nearLabelBoundary ha η
  have hBα : μ.real B < α := ENNReal.toReal_lt_of_lt_ofReal hbad
  set U : SetRel X X := {p | dist p.1 p.2 < η / 2}
  have hU : U ∈ 𝓤 X := dist_mem_uniformity (half_pos hη)
  refine le_trans ?_ (coverEntropyInfEntourage_le_coverEntropyInf T Y hU)
  -- the points that are good at every time from `N` on
  set G : ℕ → Set X := fun n ↦ {x | (Finset.univ.filter fun i : Fin n ↦ T^[i] x ∈ B).card ≤
      ⌊α * n⌋₊ ∧ μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≤
        ENNReal.ofReal (Real.exp (-(h - γ) * n))}
  have hev : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ G n := by
    filter_upwards [ae_eventually_card_filter_le hT hBm hBα, ae_eventually_measure_le hT ha hγ]
      with x h1 h2
    filter_upwards [h1, h2] with n hn1 hn2 using ⟨hn1, hn2⟩
  set F : ℕ → Set X := fun N ↦ Y ∩ {x | ∀ n ≥ N, x ∈ G n}
  obtain ⟨N, hN⟩ := exists_half_lt_measure_inter_forall_ge hY hev
  have hcover (n : ℕ) (hn : N ≤ n) :
      μ Y / 2 * EReal.exp (((h - 2 * γ : ℝ) : EReal) * n) ≤ coverMincard T Y U n := by
    rcases eq_top_or_lt_top (coverMincard T Y U n) with htop | hfin
    · simp [htop]
    obtain ⟨s, hs, hcard⟩ := (coverMincard_finite_iff T Y U n).1 hfin
    rw [← hcard, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
    have hE := measure_le_card_mul_pow_mul_of_isDynCoverOf (μ := μ) (a := a) (B := B)
      (V := {p | dist p.1 p.2 < η}) (fun z w hz hw ↦ eq_of_notMem_nearLabelBoundary hz hw)
      (fun x y z hx hy ↦ by
        have := dist_triangle_right x y z
        simp only [U, mem_ofPred_eq] at hx hy ⊢
        linarith)
      (SetRel.IsCover.anti (fun x hx ↦ hx.1) hs : IsDynCoverOf T (F N) U n s)
      (fun x hx ↦ (hx.2 n hn).1) fun x hx ↦ (hx.2 n hn).2
    have hk0 : 0 < k := Fintype.card_pos_iff.2 ⟨a (nonempty_of_isProbabilityMeasure μ).some⟩
    have hK := natCast_pow_floor_le_ofReal_exp hk0 hα.le hαk n
    have := mul_exp_le_of_le_mul hK (hN.le.trans hE)
    simpa using this
  rw [hz', ← expGrowthInf_exp (a := ((h - 2 * γ : ℝ) : EReal))]
  exact expGrowthInf_of_eventually_ge (ENNReal.half_pos hY).ne' (eventually_atTop.2 ⟨N, hcover⟩)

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
