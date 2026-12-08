/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.MetricSeparated
import TauCeti.Order.Filter.AtTopBot.Cluster
import TauCeti.Topology.MetricSpace.CoveringNumbers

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
  finite maximal `ℓ`-separated set of starting points of heavy windows
  (`TauCeti.exists_finset_isCover_isSeparated_card_eq_packingNumber`), whose packing number the
  bound on `ν` makes finite (`TauCeti.packingNumber_le_of_forall_finset_card_le`).
* **Sequences of measures.** Combining this with the clustering of finite sets of reals of
  bounded cardinality around drifting heights
  (`TauCeti.exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le`), for measures `ν k` on
  `ℝ` of masses at most `E < ∞`, along a subsequence there are finitely many heights `σ i n`
  drifting apart, each the start of a heavy window of `ν (φ n)`, such that every heavy window of
  `ν (φ n)` starts within a fixed distance `D` of one of them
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
  set ε : ℝ≥0 := ⟨ℓ, hℓ.le⟩
  have hε : ((ε : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ℓ := (ENNReal.ofReal_eq_coe_nnreal hℓ.le).symm
  -- An `ℓ`-separated set of starting points of heavy windows has at most `ν ℝ / δ` points.
  set B := {s : ℝ | δ ≤ ν (Ioo s (s + ℓ))}
  have hpack : Metric.packingNumber ε B ≠ ⊤ := by
    have h := TauCeti.packingNumber_le_of_forall_finset_card_le (A := B)
      (ENNReal.div_ne_top hν hδ) fun t ht hsep ↦
        (ENNReal.le_div_iff_mul_le (Or.inl hδ) (Or.inr hν)).2 <|
          card_mul_le_measure_univ_of_isSeparated ν hℓ.le (hε ▸ hsep) fun τ hτ ↦ ht hτ
    exact fun h' ↦ ENNReal.div_ne_top hν hδ (top_le_iff.1 (by simpa [h'] using h))
  obtain ⟨T, hTB, hTcov, hTsep, -⟩ :=
    TauCeti.exists_finset_isCover_isSeparated_card_eq_packingNumber hpack
  refine ⟨T, card_mul_le_measure_univ_of_isSeparated ν hℓ.le (hε ▸ hTsep) fun τ hτ ↦ hTB hτ,
    fun τ hτ ↦ hTB hτ, fun s hs ↦ ?_⟩
  -- A maximal separated set covers: every heavy window starts within `ℓ` of it.
  obtain ⟨τ, hτ, hsτ⟩ := hTcov hs
  refine ⟨τ, hτ, ?_⟩
  have hsτ' : edist s τ ≤ ε := hsτ
  rw [edist_dist, Real.dist_eq, hε] at hsτ'
  exact (ENNReal.ofReal_le_ofReal_iff hℓ.le).1 hsτ'

end MeasureTheory.Measure

namespace TauCeti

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
  exact (abs_sub_le s τ (σ i n)).trans (by linarith)

end TauCeti
