/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Finset.Powerset
import TauCeti.Data.Finset.Equiv
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Order-statistics symmetry for finite i.i.d. products

Under a finite product `Measure.pi (fun _ : ι => ν)` of copies of a probability (or zero) measure
`ν` on a preorder whose strict order relation is null measurable under `ν.prod ν`, coordinate
permutations preserve the product measure. Consequently, the events that a chosen `k`-element
subset `B` of coordinates strictly exceeds all remaining coordinates are pairwise disjoint and
equally probable across all `k`-element subsets of `ι`, so each has probability at most
`((Fintype.card ι).choose k)⁻¹`.

When `α` is a semilattice with bottom, splitting `Fin (j + m)` via `Fin.append` yields the
corresponding integral bound on the `j`-th power of the upper tail above the maximum of finitely
many independent draws.

## Main statements

* `MeasureTheory.measure_pi_forall_lt_le_inv_choose`: under a finite i.i.d. product on a preorder
  with null-measurable strict order relation, the probability that every coordinate in `A` strictly
  exceeds every coordinate outside `A` is at most `((Fintype.card ι).choose A.card)⁻¹`.
* `MeasureTheory.lintegral_measure_setOf_sup_lt_pow_le_inv_choose`: for i.i.d. draws
  `z : ι → α`, the lower integral of `ν {t | Finset.univ.sup z < t} ^ j` is at most
  `((j + Fintype.card ι).choose j)⁻¹`.
-/

public section

open Finset
open scoped ENNReal

namespace MeasureTheory

/-- The events that a `k`-element subset of coordinates strictly exceeds all other coordinates
are pairwise disjoint over `k`-element subsets of a finite index type. -/
private theorem pairwiseDisjoint_forall_lt {α ι : Type*} [Preorder α] [Fintype ι] {k : ℕ} :
    ((Finset.powersetCard k (Finset.univ : Finset ι) : Set (Finset ι))).PairwiseDisjoint
      fun B => {x : ι → α | ∀ a ∈ B, ∀ b ∉ B, x b < x a} := by
  classical
  intro B hB C hC hBC
  have hcardB : B.card = k := (Finset.mem_powersetCard.mp hB).right
  have hcardC : C.card = k := (Finset.mem_powersetCard.mp hC).right
  have hnotBC : ¬ B ⊆ C := fun h => hBC (Finset.eq_of_subset_of_card_le h (by omega))
  have hnotCB : ¬ C ⊆ B := fun h => hBC.symm (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨a, haB, haC⟩ := Finset.not_subset.mp hnotBC
  obtain ⟨b, hbC, hbB⟩ := Finset.not_subset.mp hnotCB
  exact Set.disjoint_left.mpr fun x hxB hxC => lt_asymm (hxB a haB b hbB) (hxC b hbC a haC)

/-- If the strict order relation is null measurable under `ν.prod ν`, then the event that every
coordinate in `B` strictly exceeds every coordinate outside `B` is null measurable under
`Measure.pi (fun _ : ι => ν)`. -/
private theorem nullMeasurableSet_forall_lt {α ι : Type*} [LT α] [MeasurableSpace α] [Fintype ι]
    (ν : Measure α) [SigmaFinite ν]
    (hlt : NullMeasurableSet {p : α × α | p.fst < p.snd} (ν.prod ν)) (B : Finset ι) :
    NullMeasurableSet {x : ι → α | ∀ a ∈ B, ∀ b ∉ B, x b < x a} (Measure.pi fun _ : ι => ν) := by
  classical
  have hEq : {x : ι → α | ∀ a ∈ B, ∀ b ∉ B, x b < x a} =
      ⋂ a ∈ B, ⋂ b ∈ Bᶜ,
        (fun x : ι → α => (x b, x a)) ⁻¹' {p : α × α | p.fst < p.snd} := by
    ext x
    simp
  rw [hEq]
  refine NullMeasurableSet.biInter B.countable_toSet fun a ha =>
    NullMeasurableSet.biInter Bᶜ.countable_toSet fun b hb => ?_
  have hba : b ≠ a := fun h => (Finset.mem_compl.mp hb) (h ▸ ha)
  exact hlt.preimage (Measure.quasiMeasurePreserving_eval_pair (fun _ : ι => ν) hba)

/-- **Order-statistics symmetry bound.** Under the product of copies of a probability (or zero)
measure `ν` on a preorder whose strict order relation is null measurable under `ν.prod ν`, the
event that every coordinate in a subset `A` strictly exceeds every coordinate outside `A` has
probability at most `((Fintype.card ι).choose A.card)⁻¹`. -/
theorem measure_pi_forall_lt_le_inv_choose {α ι : Type*} [Preorder α] [MeasurableSpace α]
    [Fintype ι] (ν : Measure α) [IsZeroOrProbabilityMeasure ν]
    (hlt : NullMeasurableSet {p : α × α | p.fst < p.snd} (ν.prod ν)) (A : Finset ι) :
    Measure.pi (fun _ : ι => ν) {x | ∀ a ∈ A, ∀ b ∉ A, x b < x a} ≤
      ((Fintype.card ι).choose A.card : ℝ≥0∞)⁻¹ := by
  classical
  let μ : Measure (ι → α) := Measure.pi fun _ : ι => ν
  let E (B : Finset ι) : Set (ι → α) := {x | ∀ a ∈ B, ∀ b ∉ B, x b < x a}
  let Q : Finset (Finset ι) := Finset.powersetCard A.card Finset.univ
  have heq (B : Finset ι) (hcard : B.card = A.card) : μ (E B) = μ (E A) := by
    obtain ⟨σ, hσ, -⟩ :=
      Finset.exists_perm_map_eq_and_map_eq (t := ∅) (t' := ∅) hcard rfl (by simp)
    have hmem (i : ι) : σ i ∈ A ↔ i ∈ B := by rw [← hσ]; simp
    have hpre : (fun (x : ι → α) i => x (σ i)) ⁻¹' E B = E A := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, ← hmem]
      exact σ.forall_congr fun _ => imp_congr_right fun _ => σ.forall_congr fun _ => Iff.rfl
    rw [← (TauCeti.measurePreserving_pi_comp_equiv (fun _ : ι => ν) σ).measure_preimage
      (nullMeasurableSet_forall_lt ν hlt B), hpre]
  have hsum : ((Fintype.card ι).choose A.card : ℝ≥0∞) * μ (E A) ≤ 1 := by
    calc ((Fintype.card ι).choose A.card : ℝ≥0∞) * μ (E A)
        = ∑ B ∈ Q, μ (E B) := by
            rw [Finset.sum_congr rfl fun B hB => heq B (Finset.mem_powersetCard.mp hB).right,
              Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
      _ = μ (⋃ B ∈ Q, E B) :=
            (measure_biUnion_finset₀ pairwiseDisjoint_forall_lt.aedisjoint fun B _ =>
              nullMeasurableSet_forall_lt ν hlt B).symm
      _ ≤ 1 := prob_le_one
  have hpos : ((Fintype.card ι).choose A.card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.card_le_univ A)).ne'
  rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]
  exact hsum

/-- `Fin m` form of `MeasureTheory.lintegral_measure_setOf_sup_lt_pow_le_inv_choose`. -/
private theorem lintegral_measure_setOf_sup_lt_pow_le_inv_choose_fin {α : Type*}
    [SemilatticeSup α] [OrderBot α] [MeasurableSpace α] (ν : Measure α)
    [IsZeroOrProbabilityMeasure ν]
    (hlt : NullMeasurableSet {p : α × α | p.fst < p.snd} (ν.prod ν)) (m j : ℕ) :
    ∫⁻ z : Fin m → α, ν {t | Finset.univ.sup z < t} ^ j ∂Measure.pi (fun _ : Fin m => ν) ≤
      ((j + m).choose j : ℝ≥0∞)⁻¹ := by
  let μj : Measure (Fin j → α) := Measure.pi fun _ : Fin j => ν
  let μm : Measure (Fin m → α) := Measure.pi fun _ : Fin m => ν
  let S : Set ((Fin j → α) × (Fin m → α)) := {p | ∀ a : Fin j, ∀ b : Fin m, p.snd b < p.fst a}
  have hpow (z : Fin m → α) :
      ν {t | Finset.univ.sup z < t} ^ j ≤ μj ((fun w => (w, z)) ⁻¹' S) := by
    have hsub : Set.univ.pi (fun _ : Fin j => {t | Finset.univ.sup z < t}) ⊆
        (fun w => (w, z)) ⁻¹' S := fun w hw a b =>
      (Finset.le_sup (Finset.mem_univ b)).trans_lt (hw a (Set.mem_univ a))
    calc ν {t | Finset.univ.sup z < t} ^ j
        = μj (Set.univ.pi fun _ : Fin j => {t | Finset.univ.sup z < t}) := by
            rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ μj ((fun w => (w, z)) ⁻¹' S) := measure_mono hsub
  let A : Finset (Fin (j + m)) := Finset.univ.map (Fin.castAddEmb m)
  let E : Set (Fin (j + m) → α) := {x | ∀ a ∈ A, ∀ b ∉ A, x b < x a}
  have hne (a : Fin j) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd j b := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have hpre : (fun p : (Fin j → α) × (Fin m → α) => Fin.append p.fst p.snd) ⁻¹' E = S := by
    ext ⟨w, z⟩
    simp [E, S, A, Fin.forall_fin_add, Fin.append_left, Fin.append_right, hne]
  calc ∫⁻ z : Fin m → α, ν {t | Finset.univ.sup z < t} ^ j ∂μm
      ≤ ∫⁻ z : Fin m → α, μj ((fun w => (w, z)) ⁻¹' toMeasurable (μj.prod μm) S) ∂μm :=
        lintegral_mono fun z => (hpow z).trans (measure_mono fun w hw => subset_toMeasurable _ _ hw)
    _ = (μj.prod μm) (toMeasurable (μj.prod μm) S) :=
        (Measure.prod_apply_symm (measurableSet_toMeasurable _ _)).symm
    _ = (μj.prod μm) S := measure_toMeasurable S
    _ = Measure.pi (fun _ : Fin (j + m) => ν) E := by
        rw [← hpre, (measurePreserving_finAppend fun _ : Fin (j + m) => ν).measure_preimage
          (nullMeasurableSet_forall_lt ν hlt A)]
    _ ≤ ((j + m).choose j : ℝ≥0∞)⁻¹ := by
        simpa [E, A] using measure_pi_forall_lt_le_inv_choose ν hlt A

/-- For i.i.d. draws `z : ι → α` of a probability (or zero) measure `ν` on a semilattice with
bottom whose strict order relation is null measurable under `ν.prod ν`, the lower integral of
`ν {t | Finset.univ.sup z < t} ^ j` is at most `((j + Fintype.card ι).choose j)⁻¹`. -/
theorem lintegral_measure_setOf_sup_lt_pow_le_inv_choose {α ι : Type*} [SemilatticeSup α]
    [OrderBot α] [MeasurableSpace α] [Fintype ι] (ν : Measure α) [IsZeroOrProbabilityMeasure ν]
    (hlt : NullMeasurableSet {p : α × α | p.fst < p.snd} (ν.prod ν)) (j : ℕ) :
    ∫⁻ z : ι → α, ν {t | Finset.univ.sup z < t} ^ j ∂Measure.pi (fun _ : ι => ν) ≤
      ((j + Fintype.card ι).choose j : ℝ≥0∞)⁻¹ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hsup (z : ι → α) : Finset.univ.sup (fun i => z (e i)) = Finset.univ.sup z := by
    refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ (e i)))
      (Finset.sup_le fun a _ => ?_)
    simpa only [Equiv.apply_symm_apply] using
      Finset.le_sup (f := fun i => z (e i)) (Finset.mem_univ (e.symm a))
  calc ∫⁻ z : ι → α, ν {t | Finset.univ.sup z < t} ^ j ∂Measure.pi (fun _ : ι => ν)
      = ∫⁻ z : ι → α, ν {t | Finset.univ.sup (fun i => z (e i)) < t} ^ j
          ∂Measure.pi (fun _ : ι => ν) :=
        lintegral_congr fun z => by rw [hsup z]
    _ = ∫⁻ z : Fin (Fintype.card ι) → α, ν {t | Finset.univ.sup z < t} ^ j
          ∂Measure.pi (fun _ : Fin (Fintype.card ι) => ν) :=
        TauCeti.lintegral_pi_comp_equiv (fun _ : ι => ν) e
          fun z => ν {t | Finset.univ.sup z < t} ^ j
    _ ≤ ((j + Fintype.card ι).choose j : ℝ≥0∞)⁻¹ :=
        lintegral_measure_setOf_sup_lt_pow_le_inv_choose_fin ν hlt (Fintype.card ι) j

end MeasureTheory
