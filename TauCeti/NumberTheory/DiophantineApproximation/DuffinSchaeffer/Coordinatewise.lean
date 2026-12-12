/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous coordinatewise reduced rational approximation

The numerators share a positive denominator and are each coprime to it. The convergence
direction of the simultaneous Duffin–Schaeffer theorem follows by covering each coordinate
with at most totient-many intervals and applying the first Borel–Cantelli lemma.

## References

* A. D. Pollington and R. C. Vaughan, *The k-dimensional Duffin and Schaeffer conjecture*,
  Mathematika 37 (1990), 190–200.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace DuffinSchaeffer

/-- The strict approximation neighborhood in the closed unit cube at denominator q. -/
@[expose] def coordinatewiseReducedSet (k : ℕ) (ψ : ℕ → ℝ) (q : ℕ) : Set (Fin k → ℝ) :=
  {x | x ∈ Icc 0 1 ∧ 0 < q ∧ ∃ a : Fin k → ℤ, ∀ i,
    (a i).natAbs.Coprime q ∧ |x i - (a i : ℝ) / q| < ψ q / q}

/-- Points admitting coordinatewise reduced strict approximations at unbounded denominators. -/
@[expose] def coordinatewiseReducedLimsup (k : ℕ) (ψ : ℕ → ℝ) : Set (Fin k → ℝ) :=
  limsup (coordinatewiseReducedSet k ψ) atTop

/-- Every lower bound on the denominator admits a common-denominator witness. -/
theorem mem_coordinatewiseReducedLimsup_iff {k : ℕ} {ψ : ℕ → ℝ} {x : Fin k → ℝ} :
    x ∈ coordinatewiseReducedLimsup k ψ ↔ ∀ N : ℕ, ∃ q ≥ N, x ∈ Icc 0 1 ∧ 0 < q ∧
      ∃ a : Fin k → ℤ, ∀ i, (a i).natAbs.Coprime q ∧ |x i - (a i : ℝ) / q| < ψ q / q :=
  mem_limsup_iff_frequently_mem.trans frequently_atTop

/-- The simultaneous limsup is contained in the closed unit cube. -/
theorem coordinatewiseReducedLimsup_subset_unitCube (k : ℕ) (ψ : ℕ → ℝ) :
    coordinatewiseReducedLimsup k ψ ⊆ Icc 0 1 := by
  exact Filter.limsup_le_of_le (h := Eventually.of_forall fun _ _ hx ↦ hx.1)

/-- Increasing the approximation function enlarges the limsup. -/
theorem coordinatewiseReducedLimsup_mono {k : ℕ} {ψ θ : ℕ → ℝ} (h : ψ ≤ θ) :
    coordinatewiseReducedLimsup k ψ ⊆ coordinatewiseReducedLimsup k θ := by
  refine Filter.limsup_le_limsup ?_
  exact Eventually.of_forall fun q _ ⟨hx, hp, a, ha⟩ ↦
    ⟨hx, hp, a, fun i ↦ ⟨(ha i).1, (ha i).2.trans_le
      (div_le_div_of_nonneg_right (h q) (Nat.cast_nonneg q))⟩⟩

/-- Canonical positive representatives coprime to the denominator. -/
@[expose] def reducedNumerators (q : ℕ) := (Finset.Ico 1 (1 + q)).filter (q.Coprime ·)

/-- Outside numerators can be replaced by an interior reduced numerator at least as close
to a point of the unit interval. The two endpoint numerators are excluded for q ≥ 2. -/
theorem exists_reducedNumerator_dist_le {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : x ∈ Icc 0 1)
    {a : ℤ} (ha : a.natAbs.Coprime q) :
    ∃ b ∈ reducedNumerators q, |x - (b : ℝ) / q| ≤ |x - (a : ℝ) / q| := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmem {b : ℕ} (hb : 1 ≤ b) (hbq : b ≤ q) (hc : b.Coprime q) :
      b ∈ reducedNumerators q := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb, by omega⟩, hc.symm⟩
  have hz : a ≠ 0 := by
    rintro rfl
    simp at ha
    omega
  by_cases hn : a < 0
  · refine ⟨1, hmem (by omega) (by omega) (by simp), ?_⟩
    have han : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have hc : (a : ℝ) / q ≤ -(1 / q) := by
      simpa only [neg_div] using div_le_div_of_nonneg_right han hp.le
    have ht := dist_triangle x (0 : ℝ) (1 / (q : ℝ))
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg,
      abs_of_nonneg hx.1, abs_of_nonneg (by positivity : 0 ≤ 1 / (q : ℝ))] at ht
    push_cast
    exact ht.trans ((by linarith : x + 1 / (q : ℝ) ≤ x - a / q).trans (le_abs_self _))
  by_cases hb : a ≤ q
  · refine ⟨a.toNat, hmem (by omega) (by omega) ?_, ?_⟩
    · rwa [show a.toNat = a.natAbs by omega]
    · rw [show (a.toNat : ℝ) = a by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ a by omega)]
  · refine ⟨q - 1, hmem (by omega) (by omega) ?_, ?_⟩
    · exact (Nat.coprime_self_sub_left (by omega : 1 ≤ q)).2 (by simp)
    · have han : (q : ℝ) + 1 ≤ a := by exact_mod_cast (show (q : ℤ) + 1 ≤ a by omega)
      have hc : 1 + 1 / (q : ℝ) ≤ a / q := by
        apply (le_div_iff₀ hp).mpr
        rwa [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
      have hb' : ((q - 1 : ℕ) : ℝ) / q = 1 - 1 / q := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, sub_div, div_self hp.ne']
      have ht := dist_triangle x (1 : ℝ) (1 - 1 / (q : ℝ))
      simp only [Real.dist_eq, sub_sub_cancel, abs_of_nonneg (by positivity : 0 ≤ 1 / (q : ℝ)),
        abs_of_nonpos (sub_nonpos.mpr hx.2)] at ht
      rw [hb']
      exact ht.trans ((by linarith : -(x - 1) + 1 / (q : ℝ) ≤ -(x - a / q)).trans
        (neg_le_abs _))

/-- The union of the strict intervals around the canonical reduced representatives. -/
@[expose] noncomputable def reducedIntervals (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  Metric.thickening (ψ q / q) ((fun a : ℕ ↦ (a : ℝ) / q) '' (reducedNumerators q : Set ℕ))

private theorem mem_reducedIntervals {ψ : ℕ → ℝ} {q : ℕ} {x : ℝ} :
    x ∈ reducedIntervals ψ q ↔ ∃ a ∈ reducedNumerators q, |x - (a : ℝ) / q| < ψ q / q := by
  simp only [reducedIntervals, Metric.mem_thickening_iff, Set.exists_mem_image, Real.dist_eq,
    Finset.mem_coe]

private theorem subset_intervals {k q : ℕ} {ψ : ℕ → ℝ} (hq : 2 ≤ q) :
    coordinatewiseReducedSet k ψ q ⊆ Set.pi univ (fun _ ↦ reducedIntervals ψ q) := by
  rintro x ⟨hx, _, a, ha⟩ i _
  obtain ⟨b, hb, hle⟩ := exists_reducedNumerator_dist_le hq ⟨hx.1 i, hx.2 i⟩ (ha i).1
  exact mem_reducedIntervals.mpr ⟨b, hb, hle.trans_lt (ha i).2⟩

/-- For q ≥ 2 the intersection of the unit cube with the coordinate product of canonical
interval unions gives exactly the integer-numerator approximation set. -/
theorem coordinatewiseReducedSet_eq_inter_pi {k q : ℕ} (ψ : ℕ → ℝ) (hq : 2 ≤ q) :
    coordinatewiseReducedSet k ψ q =
      Icc 0 1 ∩ Set.pi univ (fun _ ↦ reducedIntervals ψ q) := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, subset_intervals hq hx⟩
  · rintro ⟨hx, h⟩
    choose a ha hdist using fun i ↦ mem_reducedIntervals.mp (h i (mem_univ i))
    refine ⟨hx, by omega, fun i ↦ (a i : ℤ), fun i ↦ ⟨?_, ?_⟩⟩
    · simpa only [Int.natAbs_natCast] using (Finset.mem_filter.mp (ha i)).2.symm
    · simpa only [Int.cast_natCast] using hdist i

/-- All denominator neighborhoods are Borel sets, including the exceptional denominators. -/
theorem measurableSet_coordinatewiseReducedSet (k : ℕ) (ψ : ℕ → ℝ) (q : ℕ) :
    MeasurableSet (coordinatewiseReducedSet k ψ q) := by
  classical
  by_cases hp : 0 < q
  · let centers := (fun a : ℤ ↦ (a : ℝ) / q) '' {a : ℤ | a.natAbs.Coprime q}
    let U := Metric.thickening (ψ q / q) centers
    have hm (t : ℝ) : t ∈ U ↔ ∃ a : ℤ, a.natAbs.Coprime q ∧ |t - (a : ℝ) / q| < ψ q / q := by
      simp only [U, centers, Metric.mem_thickening_iff, Set.exists_mem_image, mem_ofPred_eq,
        Real.dist_eq]
    have he : coordinatewiseReducedSet k ψ q = Icc 0 1 ∩ Set.pi univ (fun _ ↦ U) := by
      ext x
      constructor
      · rintro ⟨hx, _, a, ha⟩
        exact ⟨hx, fun i _ ↦ (hm _).mpr ⟨a i, ha i⟩⟩
      · rintro ⟨hx, hh⟩
        choose a ha using fun i ↦ (hm _).mp (hh i (mem_univ i))
        exact ⟨hx, hp, a, ha⟩
    rw [he]
    exact measurableSet_Icc.inter
      (MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_thickening.measurableSet)
  · have he : coordinatewiseReducedSet k ψ q = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ h ↦ hp h.2.1
    rw [he]
    exact MeasurableSet.empty

private theorem volume_intervals_le (ψ : ℕ → ℝ) (q : ℕ) :
    volume (reducedIntervals ψ q) ≤ ENNReal.ofReal (2 * (q.totient : ℝ) * (ψ q / q)) := by
  have he : reducedIntervals ψ q =
      ⋃ a ∈ reducedNumerators q, Metric.ball ((a : ℝ) / q) (ψ q / q) := by
    ext x
    simp only [mem_reducedIntervals, mem_iUnion, exists_prop, Metric.mem_ball, Real.dist_eq]
  rw [he]
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [Real.volume_ball, Finset.sum_const, nsmul_eq_mul, reducedNumerators,
    Nat.filter_coprime_Ico_eq_totient]
  rw [← ENNReal.ofReal_natCast q.totient, ← ENNReal.ofReal_mul (Nat.cast_nonneg q.totient)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

private theorem volume_zero_of_nonneg {k : ℕ} {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q)
    (hs : Summable (fun q : ℕ ↦ ((q.totient : ℝ) * ψ q / q) ^ k)) :
    volume (coordinatewiseReducedLimsup k ψ) = 0 := by
  let S := fun q : ℕ ↦ Set.pi (univ : Set (Fin k)) (fun _ ↦ reducedIntervals ψ q)
  have hc : ∑' q, volume (S q) ≠ ∞ := by
    have H := (hs.mul_left ((2 : ℝ) ^ k)).tsum_ofReal_ne_top
    apply ne_top_of_le_ne_top H (tsum_le_tsum fun q ↦ ?_)
    rw [MeasureTheory.volume_pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply (pow_le_pow_left (volume_intervals_le ψ q) k).trans_eq
    rw [← ENNReal.ofReal_pow (by positivity [hψ q]), ← mul_pow]
    congr 2
    ring
  apply measure_mono_null _ (measure_limsup_atTop_eq_zero hc)
  exact Filter.limsup_le_limsup ((eventually_ge_atTop 2).mono fun _ hq ↦ subset_intervals hq)

/-- A convergent totient series forces the coordinatewise reduced limsup to have
volume zero. Negative values of the approximation function are allowed. -/
theorem coordinatewiseReducedLimsup_volume_zero {k : ℕ} {ψ : ℕ → ℝ}
    (hs : Summable (fun q : ℕ ↦ ((q.totient : ℝ) * ψ q / q) ^ k)) :
    volume (coordinatewiseReducedLimsup k ψ) = 0 := by
  refine measure_mono_null (coordinatewiseReducedLimsup_mono
    (θ := fun q ↦ |ψ q|) (fun q ↦ le_abs_self _)) (volume_zero_of_nonneg (fun _ ↦ abs_nonneg _) ?_)
  exact hs.abs.congr fun q ↦ by
    rw [abs_pow, abs_div, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _),
      abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ _)]

/-- A zero approximation function gives the empty limsup in every positive dimension. -/
theorem coordinatewiseReducedLimsup_zero {k : ℕ} (hk : 0 < k) :
    coordinatewiseReducedLimsup k 0 = ∅ := by
  apply (Filter.limsup_congr (v := fun _ : ℕ ↦ (⊥ : Set (Fin k → ℝ))) ?_).trans
    Filter.limsup_const_bot
  apply Eventually.of_forall
  intro q
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨_, _, a, ha⟩
  have hh := (ha ⟨0, hk⟩).2
  simp at hh
  exact hh.not_ge (abs_nonneg _)

/-- At denominator two there is only one canonical reduced numerator. For widths
at most one the strict product already lies in the unit cube. -/
theorem coordinatewiseReducedSet_two (k : ℕ) {ψ : ℕ → ℝ} (h : ψ 2 ≤ 1) :
    coordinatewiseReducedSet k ψ 2 =
      Set.pi univ (fun _ ↦ Ioo ((1 - ψ 2) / 2) ((1 + ψ 2) / 2)) := by
  have he : reducedIntervals ψ 2 = Ioo ((1 - ψ 2) / 2) ((1 + ψ 2) / 2) := by
    have hs : reducedNumerators 2 = {1} := by decide
    rw [reducedIntervals, hs]
    simp only [Finset.coe_singleton, Set.image_singleton, Metric.thickening_singleton,
      Real.ball_eq_Ioo, Nat.cast_one, Nat.cast_ofNat]
    congr 1 <;> ring
  rw [coordinatewiseReducedSet_eq_inter_pi ψ le_rfl, he]
  exact inter_eq_right.mpr fun x hx ↦
    ⟨fun i ↦ by change 0 ≤ x i; linarith [(hx i (mem_univ i)).1],
     fun i ↦ by change x i ≤ 1; linarith [(hx i (mem_univ i)).2]⟩

end DuffinSchaeffer
