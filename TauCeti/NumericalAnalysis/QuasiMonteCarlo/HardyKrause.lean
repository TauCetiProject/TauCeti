/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Piecewise
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.HlawkaZaremba
public import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.Order.Interval.Set.Pi
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.EMetricSpace.PartitionVariation
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# Vitali and Hardy–Krause variation

The variation factor in the Koksma–Hlawka inequality can be defined without derivatives.
On each upper face we sum the absolute mixed increments over a product grid and take
the supremum over grids. The Hardy–Krause variation adds these suprema, counting each
positive-dimensional face once. All variations here are extended nonnegative reals.

In one variable this recovers Mathlib's `eVariationOn`, even at discontinuities.
The comparison uses `eVariationOn.eq_iSup_fin` for the upper bound and the endpoint
partitions of `TauCeti.exists_nested_grids_tendsto_sum_edist` for the reverse bound.
More generally, `hardyKrauseVariation_comp_eval` recovers the variation of a function
of one coordinate in arbitrary dimension. Only its singleton face contributes.

## References

* J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo
  way*, Acta Numerica 22 (2013), §3.5, p. 176.
-/

public section

open Finset Filter
open Set (Icc)
open scoped ENNReal

namespace TauCeti

noncomputable section

variable {ι : Type*} [Fintype ι] {s : ℕ}

open Classical in
/-- Alternating vertex sum on the box from `a` to `b`. The subset indexes the coordinates
taken from the upper endpoint, so the upper vertex has positive sign. -/
def mixedIncrement (g : (ι → ℝ) → ℝ) (a b : ι → ℝ) : ℝ :=
  ∑ v : Finset ι, (-1 : ℝ) ^ (Fintype.card ι - v.card) *
    g (v.piecewise b a)

theorem mixedIncrement_def [d : DecidableEq ι] (g : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    mixedIncrement g a b =
      ∑ v : Finset ι, (-1 : ℝ) ^ (Fintype.card ι - v.card) *
        g (v.piecewise b a) := by
  obtain rfl : d = fun i j ↦ Classical.propDecidable (i = j) := Subsingleton.elim _ _
  rfl

open Classical in
/-- Sum of absolute mixed increments over all cells of a product grid with `m j`
subintervals in coordinate `j`. -/
def gridVariation (g : (ι → ℝ) → ℝ) {m : ι → ℕ} (p : ∀ j, Fin (m j + 1) → ℝ) : ℝ≥0∞ :=
  ∑ c : (∀ j, Fin (m j)),
    ‖mixedIncrement g (fun j ↦ p j (c j).castSucc) (fun j ↦ p j (c j).succ)‖ₑ

theorem gridVariation_def [d : DecidableEq ι] (g : (ι → ℝ) → ℝ) {m : ι → ℕ}
    (p : ∀ j, Fin (m j + 1) → ℝ) :
    gridVariation g p = ∑ c : (∀ j, Fin (m j)),
      ‖mixedIncrement g (fun j ↦ p j (c j).castSucc) (fun j ↦ p j (c j).succ)‖ₑ := by
  obtain rfl : d = fun i j ↦ Classical.propDecidable (i = j) := Subsingleton.elim _ _
  rfl

/-- Vitali variation on the closed unit cube. Grids include both endpoints and may repeat
nodes. No regularity is required of the integrand. -/
def vitaliVariation (g : (ι → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (m : ι → ℕ) (p : ∀ j, Fin (m j + 1) → ℝ)
    (_ : ∀ j, Monotone (p j) ∧ p j 0 = 0 ∧ p j (Fin.last (m j)) = 1), gridVariation g p

theorem vitaliVariation_def (g : (ι → ℝ) → ℝ) :
    vitaliVariation g = ⨆ (m : ι → ℕ) (p : ∀ j, Fin (m j + 1) → ℝ)
      (_ : ∀ j, Monotone (p j) ∧ p j 0 = 0 ∧ p j (Fin.last (m j)) = 1), gridVariation g p :=
  (rfl)

/-- Every admissible grid gives a lower bound for Vitali variation. -/
theorem gridVariation_le_vitaliVariation (g : (ι → ℝ) → ℝ) {m : ι → ℕ}
    {p : ∀ j, Fin (m j + 1) → ℝ}
    (hp : ∀ j, Monotone (p j) ∧ p j 0 = 0 ∧ p j (Fin.last (m j)) = 1) :
    gridVariation g p ≤ vitaliVariation g := by
  rw [vitaliVariation_def]
  exact le_iSup_of_le m (le_iSup₂_of_le p hp le_rfl)

/-- A uniform upper bound on admissible grid sums bounds Vitali variation. -/
theorem vitaliVariation_le {g : (ι → ℝ) → ℝ} {C : ℝ≥0∞}
    (h : ∀ (m : ι → ℕ) (p : ∀ j, Fin (m j + 1) → ℝ),
      (∀ j, Monotone (p j) ∧ p j 0 = 0 ∧ p j (Fin.last (m j)) = 1) → gridVariation g p ≤ C) :
    vitaliVariation g ≤ C := by
  rw [vitaliVariation_def]
  exact iSup_le fun m ↦ iSup₂_le (h m)

/-- Hardy–Krause variation anchored at the all-ones corner of the unit cube. -/
def hardyKrauseVariation (f : (Fin s → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑ u ∈ (univ : Finset (Finset (Fin s))).erase ∅, vitaliVariation (fun y ↦ f (u.facePoint y))

theorem hardyKrauseVariation_def (f : (Fin s → ℝ) → ℝ) :
    hardyKrauseVariation f = ∑ u ∈ (univ : Finset (Finset (Fin s))).erase ∅,
      vitaliVariation (fun y ↦ f (u.facePoint y)) := (rfl)

section Unique

variable [Unique ι]

/-- With one coordinate the mixed increment is the ordinary signed difference. -/
@[simp] theorem mixedIncrement_unique (g : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    mixedIncrement g a b = g b - g a := by
  classical
  rw [mixedIncrement_def, ← powerset_univ, ← card_univ, univ_unique]
  -- Split the vertex sum according to whether the sole coordinate is taken from `b`.
  rw [← insert_empty, sum_powerset_insert_neg_one_pow_mul (notMem_empty _)
    (fun v : Finset ι ↦ g (v.piecewise b a))]
  simp
  congr 2

/-- A one-coordinate grid sum is the sum of successive extended distances. -/
theorem gridVariation_unique (g : (ι → ℝ) → ℝ) {m : ι → ℕ}
    (p : ∀ j, Fin (m j + 1) → ℝ) :
    gridVariation g p = ∑ i : Fin (m default),
      edist (g (fun _ ↦ p default i.succ)) (g (fun _ ↦ p default i.castSucc)) := by
  classical
  rw [gridVariation_def]
  apply Fintype.sum_equiv (Equiv.piUnique fun j ↦ Fin (m j))
  intro c
  rw [mixedIncrement_unique, eDist_eq_eNorm_sub]
  -- Evaluation at the unique coordinate is the forward map of `Equiv.piUnique`.
  rw [eq_const_of_unique (fun j ↦ p j (c j).succ),
    eq_const_of_unique (fun j ↦ p j (c j).castSucc)]
  rfl

/-- On any singleton coordinate type Vitali variation equals ordinary total variation. -/
theorem vitaliVariation_unique (g : (ι → ℝ) → ℝ) :
    vitaliVariation g = eVariationOn (fun t : ℝ ↦ g (fun _ ↦ t)) (Icc 0 1) := by
  refine le_antisymm ?_ ?_
  · rw [eVariationOn.eq_iSup_fin]
    refine vitaliVariation_le fun m p hp ↦ ?_
    rw [gridVariation_unique]
    obtain ⟨hm, h0, h1⟩ := hp default
    have hmem (i : Fin (m default + 1)) : p default i ∈ Icc (0 : ℝ) 1 :=
      hm.mem_Icc_of_map_zero_of_map_last h0 h1 i
    exact le_iSup₂_of_le (m default)
      ⟨fun i ↦ ⟨p default i, hmem i⟩, fun _ _ h ↦ hm h⟩ le_rfl
  · obtain ⟨k, u, hm, _, he, _, _, _, hlim⟩ :=
      exists_nested_grids_tendsto_sum_edist (fun t : ℝ ↦ g (fun _ ↦ t))
        zero_le_one (fun _ ↦ 1) (fun _ ↦ one_pos)
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    let p : ι → Fin (k n + 1) → ℝ := fun _ i ↦ u n i
    have hp := gridVariation_le_vitaliVariation g (m := fun _ ↦ k n) (p := p)
      (fun _ ↦ ⟨fun _ _ h ↦ hm n h, (he n).1, (he n).2⟩)
    rw [gridVariation_unique] at hp
    rw [← Fin.sum_univ_eq_sum_range]
    exact hp

end Unique

/-- The mixed increment vanishes if the integrand ignores one coordinate on a set
containing all vertices of the box. -/
theorem mixedIncrement_eq_zero_of_independent [DecidableEq ι] {g : (ι → ℝ) → ℝ} (i : ι)
    {D : Set (ι → ℝ)} (hg : ∀ x ∈ D, ∀ y ∈ D, Set.EqOn x y {i}ᶜ → g x = g y)
    (a b : ι → ℝ) (hv : ∀ v : Finset ι, v.piecewise b a ∈ D) :
    mixedIncrement g a b = 0 := by
  rw [mixedIncrement_def, ← powerset_univ, ← card_univ, ← insert_erase (mem_univ i)]
  rw [sum_powerset_insert_neg_one_pow_mul (notMem_erase i _)
    (fun v : Finset ι ↦ g (v.piecewise b a))]
  refine sum_eq_zero fun v _ ↦ mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
  exact hg _ (hv _) _ (hv _) fun _ hj ↦ Finset.piecewise_insert_of_ne _ _ _ hj

/-- Vitali variation vanishes if the integrand ignores a coordinate on the unit cube. -/
theorem vitaliVariation_eq_zero_of_independent {g : (ι → ℝ) → ℝ} (i : ι)
    (hg : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∀ y ∈ Set.Icc (0 : ι → ℝ) 1,
      Set.EqOn x y {i}ᶜ → g x = g y) :
    vitaliVariation g = 0 := by
  classical
  refine le_antisymm (vitaliVariation_le fun m p hp ↦ ?_) bot_le
  rw [gridVariation_def]
  refine le_of_eq (sum_eq_zero fun c _ ↦ ?_)
  rw [mixedIncrement_eq_zero_of_independent i hg _ _ ?_, eNorm_zero]
  intro v
  rw [← Finset.piecewise_coe]
  have hmem (j : ι) := (hp j).1.mem_Icc_of_map_zero_of_map_last (hp j).2.1 (hp j).2.2
  exact Set.piecewise_mem_Icc (fun j _ ↦ hmem j _) (fun j _ ↦ hmem j _)

@[simp] theorem vitaliVariation_const [Nonempty ι] (c : ℝ) :
    vitaliVariation (fun _ : ι → ℝ ↦ c) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact vitaliVariation_eq_zero_of_independent i fun _ _ _ _ _ ↦ rfl

@[simp] theorem hardyKrauseVariation_const (c : ℝ) :
    hardyKrauseVariation (fun _ : Fin s → ℝ ↦ c) = 0 := by
  rw [hardyKrauseVariation_def]
  refine sum_eq_zero fun u hu ↦ ?_
  have : Nonempty u := nonempty_coe_sort.mpr (ne_empty_iff_nonempty.mp (mem_erase.mp hu).1)
  exact vitaliVariation_const c

@[simp] theorem hardyKrauseVariation_fin_zero (f : (Fin 0 → ℝ) → ℝ) :
    hardyKrauseVariation f = 0 := by
  rw [hardyKrauseVariation_def, show (univ : Finset (Finset (Fin 0))).erase ∅ = ∅ by decide,
    sum_empty]

/-- On a singleton upper face the contribution to Hardy–Krause variation is the total
variation of the section through the upper corner in the indicated direction. -/
theorem vitaliVariation_facePoint_singleton (f : (Fin s → ℝ) → ℝ) (i : Fin s) :
    vitaliVariation (fun y ↦ f (({i} : Finset (Fin s)).facePoint y)) =
      eVariationOn (fun t : ℝ ↦ f (Function.update 1 i t)) (Icc 0 1) := by
  rw [vitaliVariation_unique]
  simp only [Finset.facePoint_def, Function.updateFinset_singleton]

/-- For a function of one coordinate, only the singleton face in that direction contributes,
even when the full-dimensional Vitali variation vanishes. -/
theorem hardyKrauseVariation_comp_eval (g : ℝ → ℝ) (i : Fin s) :
    hardyKrauseVariation (fun x ↦ g (x i)) = eVariationOn g (Icc 0 1) := by
  rw [hardyKrauseVariation_def, sum_eq_single_of_mem {i} (by simp)]
  · rw [vitaliVariation_facePoint_singleton (fun x ↦ g (x i))]
    simp
  intro u hu hne
  have hex : ∃ j ∈ u, j ≠ i := by
    by_contra! h
    exact hne ((subset_singleton_iff.mp (subset_singleton_iff'.mpr h)).resolve_left
      (mem_erase.mp hu).1)
  obtain ⟨j, hj, hji⟩ := hex
  apply vitaliVariation_eq_zero_of_independent (⟨j, hj⟩ : u)
  intro x _ y _ h
  by_cases hi : i ∈ u
  · rw [facePoint_apply_of_mem hi, facePoint_apply_of_mem hi]
    exact congrArg g (h (x := ⟨i, hi⟩) (fun e ↦ hji (congrArg Subtype.val e.symm)))
  · rw [facePoint_apply_of_notMem hi, facePoint_apply_of_notMem hi]

/-- In dimension one Hardy–Krause variation agrees with total variation on the closed
interval, without any boundedness or continuity assumption. -/
theorem hardyKrauseVariation_fin_one (f : (Fin 1 → ℝ) → ℝ) :
    hardyKrauseVariation f = eVariationOn (fun t : ℝ ↦ f (fun _ ↦ t)) (Icc 0 1) := by
  have h (x : Fin 1 → ℝ) : (fun _ : Fin 1 ↦ x 0) = x :=
    (eq_const_of_subsingleton x 0).symm
  simpa only [h] using hardyKrauseVariation_comp_eval (fun t ↦ f (fun _ ↦ t)) (0 : Fin 1)

end

end TauCeti
