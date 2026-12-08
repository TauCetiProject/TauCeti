/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.MetricSeparated
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Order.Filter.AtTopBot.Monoid

/-!
# Heavy windows of finite measures on the line

Let `ν` be a finite measure on `ℝ`, `δ > 0` and `ℓ > 0`. Call a window `(s, s + ℓ)` *heavy* if
`δ ≤ ν (s, s + ℓ)`. Windows starting at heights more than `ℓ` apart are disjoint, so at most
`ν ℝ / δ` of them are heavy at once. This file shows that the heavy windows are therefore
gathered around finitely many heights, and that along a sequence of such measures with a common
bound on their masses these heights can be taken to drift apart.

* **One measure.** There is a finite set `T` of starting points of heavy windows with
  `#T * δ ≤ ν ℝ` such that every heavy window starts within `ℓ` of a point of `T`
  (`MeasureTheory.Measure.exists_finset_forall_le_measure_Ioo_imp_exists_abs_sub_le`). It is a
  maximal `ℓ`-separated set of starting points of heavy windows
  (`Metric.maximalSeparatedSet`), whose packing number the bound on `ν` makes finite.
* **Finite sets clustering along a sequence.** If `T k` are finite subsets of `ℝ` of uniformly
  bounded cardinality, then along a subsequence there are finitely many heights `σ i n`, each a
  point of `T (φ n)`, whose mutual distances tend to infinity, such that every point of
  `T (φ n)` lies within a fixed distance `D` of one of them
  (`TauCeti.exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le`). The proof inducts on
  the bound: the least point of `T k` either stays within bounded distance of the least height
  of the others, or drifts away from it and becomes a new height.
* **Sequences of measures.** Combining the two, for measures `ν k` on `ℝ` of masses at most
  `E < ∞`, along a subsequence there are finitely many heights `σ i n` drifting apart, each the
  start of a heavy window of `ν (φ n)`, such that every heavy window of `ν (φ n)` starts within a
  fixed distance `D` of one of them
  (`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le`).

For the energy distributions of a sequence of Floer cylinders of bounded energy along the
`s`-axis (`TauCeti.stripMeasure`), these heights are where the levels of a breaking limit are read
off: away from them, every window of length `ℓ` carries energy less than `δ`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on choosing the levels of a breaking sequence.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- **Disjoint heavy windows.** If the windows `(τ, τ + ℓ)`, `τ ∈ t`, start at heights more than
`ℓ` apart and each has measure at least `δ`, then `#t * δ ≤ ν ℝ`. -/
theorem card_mul_le_measure_univ_of_isSeparated (ν : Measure ℝ) {δ : ℝ≥0∞} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) {t : Finset ℝ} (hsep : Metric.IsSeparated (ENNReal.ofReal ℓ) (t : Set ℝ))
    (ht : ∀ τ ∈ t, δ ≤ ν (Ioo τ (τ + ℓ))) :
    (t.card : ℝ≥0∞) * δ ≤ ν univ := by
  have hdisj : (t : Set ℝ).PairwiseDisjoint fun τ ↦ Ioo τ (τ + ℓ) := by
    intro τ hτ τ' hτ' hne
    have h := hsep hτ hτ' hne
    simp only at h
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hℓ] at h
    rcases le_total τ τ' with hle | hle
    · rw [abs_of_nonpos (by linarith)] at h
      exact Set.disjoint_left.2 fun x hx hx' ↦ by linarith [hx.2, hx'.1]
    · rw [abs_of_nonneg (by linarith)] at h
      exact Set.disjoint_left.2 fun x hx hx' ↦ by linarith [hx.1, hx'.2]
  calc (t.card : ℝ≥0∞) * δ = ∑ _τ ∈ t, δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ τ ∈ t, ν (Ioo τ (τ + ℓ)) := Finset.sum_le_sum ht
    _ = ν (⋃ τ ∈ t, Ioo τ (τ + ℓ)) :=
      (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo).symm
    _ ≤ ν univ := measure_mono (subset_univ _)

/-- **The heavy windows of a finite measure start near finitely many heights.** Let `ν` be a
measure on `ℝ` of finite total mass, `δ ≠ 0` and `ℓ > 0`. There is a finite set `T` of starting
points of windows `(τ, τ + ℓ)` of measure at least `δ`, with `#T * δ ≤ ν ℝ`, such that every
window `(s, s + ℓ)` of measure at least `δ` starts within `ℓ` of a point of `T`. -/
theorem exists_finset_forall_le_measure_Ioo_imp_exists_abs_sub_le (ν : Measure ℝ)
    (hν : ν univ ≠ ∞) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ T : Finset ℝ, (T.card : ℝ≥0∞) * δ ≤ ν univ ∧ (∀ τ ∈ T, δ ≤ ν (Ioo τ (τ + ℓ))) ∧
      ∀ s, δ ≤ ν (Ioo s (s + ℓ)) → ∃ τ ∈ T, |s - τ| ≤ ℓ := by
  set B := {s : ℝ | δ ≤ ν (Ioo s (s + ℓ))}
  set ε : ℝ≥0 := ⟨ℓ, hℓ.le⟩
  have hε : ((ε : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ℓ := (ENNReal.ofReal_eq_coe_nnreal hℓ.le).symm
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hδ hν
  -- An `ℓ`-separated set of starting points of heavy windows has fewer than `N` points.
  have hcard : ∀ C ⊆ B, Metric.IsSeparated ε C → C.encard < N := by
    intro C hCB hC
    by_contra! hle
    obtain ⟨t, htC, htN⟩ := Set.exists_subset_encard_eq hle
    have htfin : t.Finite := Set.finite_of_encard_eq_coe htN
    have hsep : Metric.IsSeparated (ENNReal.ofReal ℓ) (htfin.toFinset : Set ℝ) := by
      rw [Set.Finite.coe_toFinset, ← hε]
      exact hC.subset htC
    have h := card_mul_le_measure_univ_of_isSeparated ν hℓ.le hsep fun τ hτ ↦
      hCB (htC (htfin.mem_toFinset.1 hτ))
    rw [← Set.ncard_eq_toFinset_card t htfin, Set.ncard_def, htN] at h
    exact (h.trans_lt hN).false
  have hpack : Metric.packingNumber ε B ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top N) (iSup₂_le fun C hC ↦ iSup_le fun hsep ↦
      (hcard C hC hsep).le)
  set T := Metric.maximalSeparatedSet ε B
  have hTfin : T.Finite := Set.finite_of_encard_le_coe
    (hcard T Metric.maximalSeparatedSet_subset Metric.isSeparated_maximalSeparatedSet).le
  refine ⟨hTfin.toFinset, ?_, fun τ hτ ↦ Metric.maximalSeparatedSet_subset
    (hTfin.mem_toFinset.1 hτ), fun s hs ↦ ?_⟩
  · refine card_mul_le_measure_univ_of_isSeparated ν hℓ.le ?_ fun τ hτ ↦
      Metric.maximalSeparatedSet_subset (hTfin.mem_toFinset.1 hτ)
    rw [Set.Finite.coe_toFinset, ← hε]
    exact Metric.isSeparated_maximalSeparatedSet
  · -- A maximal separated set covers: every heavy window starts within `ℓ` of it.
    obtain ⟨τ, hτ, hsτ⟩ := Metric.isCover_maximalSeparatedSet hpack hs
    refine ⟨τ, hTfin.mem_toFinset.2 hτ, ?_⟩
    have hsτ' : edist s τ ≤ ε := hsτ
    rw [edist_dist, Real.dist_eq, hε] at hsτ'
    exact (ENNReal.ofReal_le_ofReal_iff hℓ.le).1 hsτ'

end MeasureTheory.Measure

namespace TauCeti

/-- **Drifting heights are eventually in order.** If `σ j n - σ i n → ∞` for all `i < j < m`, then
for all large `n` the heights `σ 0 n, …, σ (m - 1) n` are nondecreasing. -/
theorem eventually_forall_le_of_tendsto_sub_atTop {m : ℕ} {σ : ℕ → ℕ → ℝ}
    (hσ : ∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) :
    ∀ᶠ n in atTop, ∀ i j, i ≤ j → j < m → σ i n ≤ σ j n := by
  have : ∀ p ∈ Finset.range m ×ˢ Finset.range m, ∀ᶠ n in atTop,
      p.1 < p.2 → σ p.1 n ≤ σ p.2 n := fun p hp ↦ by
    by_cases h : p.1 < p.2
    · exact ((hσ p.1 p.2 h (Finset.mem_range.1 (Finset.mem_product.1 hp).2)).eventually_ge_atTop
        0).mono fun _ hn _ ↦ sub_nonneg.1 hn
    · exact Eventually.of_forall fun _ h' ↦ absurd h' h
  filter_upwards [(eventually_all_finset _).2 this] with n hn i j hij hj
  rcases hij.lt_or_eq with hij | rfl
  · exact hn (i, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_range.2 hj⟩) hij
  · exact le_rfl

/-- The inductive step of `exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le` when the
least point `μ n` of `T n` drifts away from the heights `σ' i n` of the other points, or there are
none: `μ` becomes a new lowest height. -/
private theorem exists_heights_cons {T : ℕ → Finset ℝ} {μ : ℕ → ℝ} (hμ : ∀ n, μ n ∈ T n)
    {m' : ℕ} {σ' : ℕ → ℕ → ℝ} {D' : ℝ}
    (hσ' : ∀ i j, i < j → j < m' → Tendsto (fun n ↦ σ' j n - σ' i n) atTop atTop)
    (hmem' : ∀ i < m', ∀ n, σ' i n ∈ (T n).erase (μ n))
    (hcov' : ∀ n, ∀ τ ∈ (T n).erase (μ n), ∃ i < m', |τ - σ' i n| ≤ D')
    (ha : 0 < m' → Tendsto (fun n ↦ σ' 0 n - μ n) atTop atTop) :
    ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, ∀ n, σ i n ∈ T n) ∧ ∀ n, ∀ τ ∈ T n, ∃ i < m, |τ - σ i n| ≤ D := by
  refine ⟨m' + 1, fun i n ↦ if i = 0 then μ n else σ' (i - 1) n, max D' 0, ?_, ?_, ?_⟩
  · intro i j hij hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [↓reduceIte]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact ha (by omega)
      · exact ((hσ' 0 j hj0 (by omega)).atTop_add_atTop (ha (by omega))).congr fun n ↦ by ring
    · simp only [hi.ne', ↓reduceIte]
      exact hσ' (i - 1) j (by omega) (by omega)
  · intro i hi n
    dsimp only
    split_ifs
    · exact hμ n
    · exact Finset.mem_of_mem_erase (hmem' (i - 1) (by omega) n)
  · intro n τ hτ
    by_cases h : τ = μ n
    · exact ⟨0, by omega, by simp [h]⟩
    · obtain ⟨i, hi, hiD⟩ := hcov' n τ (Finset.mem_erase.2 ⟨h, hτ⟩)
      refine ⟨i + 1, by omega, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right]
      exact hiD.trans (le_max_left _ _)

/-- The inductive step of `exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le` when the
least point `μ n` of `T n` stays within `C` of the lowest height `σ' 0 n` of the other points: the
heights are unchanged. -/
private theorem exists_forall_mem_exists_abs_sub_le_of_sub_le {T : ℕ → Finset ℝ} {μ : ℕ → ℝ}
    (hμle : ∀ n, ∀ τ ∈ T n, μ n ≤ τ) {m' : ℕ} (hm' : 0 < m') {σ' : ℕ → ℕ → ℝ} {D' C : ℝ}
    (hmem' : ∀ i < m', ∀ n, σ' i n ∈ (T n).erase (μ n))
    (hcov' : ∀ n, ∀ τ ∈ (T n).erase (μ n), ∃ i < m', |τ - σ' i n| ≤ D')
    (hC : ∀ n, σ' 0 n - μ n ≤ C) :
    ∀ n, ∀ τ ∈ T n, ∃ i < m', |τ - σ' i n| ≤ max D' C := by
  intro n τ hτ
  by_cases h : τ = μ n
  · refine ⟨0, hm', ?_⟩
    have h0 := hμle n _ (Finset.mem_of_mem_erase (hmem' 0 hm' n))
    rw [h, abs_of_nonpos (by linarith)]
    linarith [hC n, le_max_right D' C]
  · obtain ⟨i, hi, hiD⟩ := hcov' n τ (Finset.mem_erase.2 ⟨h, hτ⟩)
    exact ⟨i, hi, hiD.trans (le_max_left _ _)⟩

/-- **Finite sets of bounded cardinality cluster around drifting heights.** Let `T k` be finite
subsets of `ℝ` with at most `N` points each. Then there are a subsequence `φ`, a number `m` of
heights `σ i n` (`i < m`), each a point of `T (φ n)`, and a distance `D`, such that the heights
drift apart, `σ j n - σ i n → ∞` for `i < j < m`, and every point of `T (φ n)` lies within `D` of
one of the heights. -/
theorem exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le {N : ℕ} (T : ℕ → Finset ℝ)
    (hT : ∀ k, (T k).card ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, ∀ n, σ i n ∈ T (φ n)) ∧
      ∀ n, ∀ τ ∈ T (φ n), ∃ i < m, |τ - σ i n| ≤ D := by
  induction N generalizing T with
  | zero =>
    refine ⟨id, strictMono_id, 0, 0, 0, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _), fun n τ hτ ↦ ?_⟩
    have hT0 := Finset.card_eq_zero.1 (Nat.le_zero.1 (hT n))
    simp [id, hT0] at hτ
  | succ N ih =>
    by_cases hne : ∃ᶠ k in atTop, (T k).Nonempty
    swap
    · -- Eventually every `T k` is empty: no heights are needed.
      obtain ⟨K, hK⟩ := eventually_atTop.1 (not_frequently.1 hne)
      refine ⟨(· + K), strictMono_id.add_const K, 0, 0, 0,
        fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun n τ hτ ↦ absurd ⟨τ, hτ⟩ (hK (n + K) (Nat.le_add_left _ _))⟩
    obtain ⟨ψ, hψ, hψT⟩ := extraction_of_frequently_atTop hne
    -- Remove the least point `μ k` of each `T (ψ k)` and cluster the rest.
    set μ : ℕ → ℝ := fun k ↦ (T (ψ k)).min' (hψT k)
    obtain ⟨φ', hφ', m', σ', D', hσ', hmem', hcov'⟩ := ih (fun k ↦ (T (ψ k)).erase (μ k))
      fun k ↦ by
        rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]
        exact Nat.sub_le_of_le_add (hT (ψ k))
    by_cases ha : 0 < m' → Tendsto (fun n ↦ σ' 0 n - μ (φ' n)) atTop atTop
    · -- `μ` drifts away from the other heights, or there are none: it is a new height.
      obtain ⟨m, σ, D, h⟩ := exists_heights_cons (T := fun n ↦ T (ψ (φ' n)))
        (fun n ↦ Finset.min'_mem _ _) hσ' hmem' hcov' ha
      exact ⟨ψ ∘ φ', hψ.comp hφ', m, σ, D, h⟩
    · -- `μ` stays within bounded distance of the lowest height along a subsequence.
      obtain ⟨hm', ha⟩ := not_imp.1 ha
      rw [tendsto_atTop] at ha
      simp only [not_forall, not_eventually, not_le] at ha
      obtain ⟨C, hC⟩ := ha
      obtain ⟨χ, hχ, hχC⟩ := extraction_of_frequently_atTop hC
      exact ⟨ψ ∘ φ' ∘ χ, hψ.comp (hφ'.comp hχ), m', fun i n ↦ σ' i (χ n), max D' C,
        fun i j hij hj ↦ (hσ' i j hij hj).comp hχ.tendsto_atTop, fun i hi n ↦
          Finset.mem_of_mem_erase (hmem' i hi (χ n)),
        exists_forall_mem_exists_abs_sub_le_of_sub_le (T := fun n ↦ T (ψ (φ' (χ n))))
          (μ := fun n ↦ μ (φ' (χ n))) (fun n τ hτ ↦ Finset.min'_le _ _ hτ) hm'
          (fun i hi n ↦ hmem' i hi (χ n)) (fun n ↦ hcov' (χ n)) fun n ↦ (hχC n).le⟩

/-- **The heavy windows of a sequence of measures cluster around drifting heights.** Let `ν k` be
measures on `ℝ` of total masses at most `E < ∞`, and let `δ ≠ 0` and `ℓ > 0`. Then there are a
subsequence `φ`, a number `m` of heights `σ i n` (`i < m`) and a distance `D`, such that the
heights drift apart, `σ j n - σ i n → ∞` for `i < j < m`, each height starts a window
`(σ i n, σ i n + ℓ)` of `ν (φ n)`-measure at least `δ`, and every window `(s, s + ℓ)` of
`ν (φ n)`-measure at least `δ` starts within `D` of one of the heights. -/
theorem exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le
    (ν : ℕ → MeasureTheory.Measure ℝ) {E : ℝ≥0∞} (hE : E ≠ ∞) (hν : ∀ k, ν k univ ≤ E)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, ∀ n, δ ≤ ν (φ n) (Ioo (σ i n) (σ i n + ℓ))) ∧
      ∀ n s, δ ≤ ν (φ n) (Ioo s (s + ℓ)) → ∃ i < m, |s - σ i n| ≤ D := by
  choose T hTcard hTmem hTcov using fun k ↦
    (ν k).exists_finset_forall_le_measure_Ioo_imp_exists_abs_sub_le
      (ne_top_of_le_ne_top hE (hν k)) hδ hℓ
  -- The sets `T k` have uniformly bounded cardinality, since `#T k * δ ≤ E`.
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hδ hE
  have hcard : ∀ k, (T k).card ≤ N := fun k ↦ by
    by_contra! h
    have := (hTcard k).trans (hν k)
    exact (hN.trans_le ((mul_le_mul_left (by exact_mod_cast h.le) _).trans this)).false
  obtain ⟨φ, hφ, m, σ, D, hσ, hmem, hcov⟩ :=
    exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le T hcard
  refine ⟨φ, hφ, m, σ, D + ℓ, hσ, fun i hi n ↦ hTmem _ _ (hmem i hi n), fun n s hs ↦ ?_⟩
  obtain ⟨τ, hτ, hsτ⟩ := hTcov (φ n) s hs
  obtain ⟨i, hi, hiD⟩ := hcov n τ hτ
  refine ⟨i, hi, ?_⟩
  calc |s - σ i n| = |(s - τ) + (τ - σ i n)| := by ring_nf
    _ ≤ |s - τ| + |τ - σ i n| := abs_add_le _ _
    _ ≤ D + ℓ := by linarith

end TauCeti
