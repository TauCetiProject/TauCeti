/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Approximate domination passes to product measures

Let `R x y` be a relation between two spaces, open in `y`. A measure `μ` on the first space is
dominated by a measure `ν` on the second one along `R`, up to an error `ε`, when
`μ A ≤ ν {y | ∃ x ∈ A, R x y} + ε` for every open set `A`. For `R x y = (edist x y < ε)` this is
the restriction to open sets of one half of the condition defining the Lévy–Prokhorov distance; for
`R x y = (f x y < ε)`, with `f` the cross distances of a metric coupling, the same holds for the
Gromov–Prokhorov distance.

For probability measures, such bounds hold for finite products as soon as they hold for the factors,
when open sets are measurable and the spaces of the dominated measures have countable bases. The
product relation relates two points when all their coordinates are related, and the errors add up.
This is proved by exchanging the factors one at a time, and needs no coupling of the measures.

## Main results

* `MeasureTheory.Measure.prod_le_prod_setOf_exists_add`: the product of two measures.
* `MeasureTheory.Measure.pi_le_pi_setOf_exists_add_sum`: a finite product of probability measures.
-/

public section

open Set TauCeti.MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

/-- If `μ` is dominated by `ν` along `R` up to `ε`, and `ρ` by `σ` along `S` up to `δ`, on open
sets, then `μ.prod ρ` is dominated by `ν.prod σ` along the product relation up to `ε + δ`. The
measures `ν` and `ρ`, against which the two errors are integrated, are probability measures. Only
`R` need be open in its second variable. -/
theorem prod_le_prod_setOf_exists_add {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] [OpensMeasurableSpace (X × Z)] [OpensMeasurableSpace (Y × Z)]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {σ : Measure W} [SFinite μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [SFinite σ] {R : X → Y → Prop}
    {S : Z → W → Prop} (hR : ∀ x, IsOpen {y | R x y}) {ε δ : ℝ≥0∞}
    (hμ : ∀ A, IsOpen A → μ A ≤ ν {y | ∃ x ∈ A, R x y} + ε)
    (hρ : ∀ A, IsOpen A → ρ A ≤ σ {w | ∃ z ∈ A, S z w} + δ) {A : Set (X × Z)} (hA : IsOpen A) :
    μ.prod ρ A ≤ ν.prod σ {q | ∃ p ∈ A, R p.1 q.1 ∧ S p.2 q.2} + (ε + δ) := by
  -- the set obtained from `A` by moving the first coordinate only
  set B : Set (Y × Z) := {q | ∃ x, (x, q.2) ∈ A ∧ R x q.1} with hB
  set C : Set (Y × W) := {q | ∃ p ∈ A, R p.1 q.1 ∧ S p.2 q.2}
  have hBo : IsOpen B := by
    simp only [hB, ofPred_exists]
    exact isOpen_iUnion fun x ↦ (hA.preimage (by fun_prop)).inter ((hR x).preimage continuous_fst)
  have hAB : μ.prod ρ A ≤ ν.prod ρ B + ε :=
    calc μ.prod ρ A = ∫⁻ z, μ ((fun x ↦ (x, z)) ⁻¹' A) ∂ρ := prod_apply_symm hA.measurableSet
      _ ≤ ∫⁻ z, (ν ((fun y ↦ (y, z)) ⁻¹' B) + ε) ∂ρ :=
        lintegral_mono fun z ↦ hμ _ (hA.preimage (by fun_prop))
      _ = ν.prod ρ B + ε := by
        rw [lintegral_add_right _ measurable_const, prod_apply_symm hBo.measurableSet]
        simp
  have hBC : ν.prod ρ B ≤ ν.prod σ C + δ :=
    calc ν.prod ρ B = ∫⁻ y, ρ (Prod.mk y ⁻¹' B) ∂ν := prod_apply hBo.measurableSet
      _ ≤ ∫⁻ y, (σ (Prod.mk y ⁻¹' C) + δ) ∂ν := by
        refine lintegral_mono fun y ↦ (hρ _ (hBo.preimage (by fun_prop))).trans ?_
        gcongr
        rintro w ⟨z, ⟨x, hx, hxy⟩, hzw⟩
        exact ⟨(x, z), hx, hxy, hzw⟩
      _ = ∫⁻ y, σ (Prod.mk y ⁻¹' C) ∂ν + δ := by
        rw [lintegral_add_right _ measurable_const]
        simp
      _ ≤ ν.prod σ C + δ := by
        -- `C` need not be measurable: compare it with a measurable hull
        rw [← measure_toMeasurable C, prod_apply (measurableSet_toMeasurable _ _)]
        gcongr
        exact subset_toMeasurable _ _
  calc μ.prod ρ A ≤ ν.prod σ C + δ + ε := hAB.trans (by gcongr)
    _ = ν.prod σ C + (ε + δ) := by rw [add_assoc, add_comm δ]

/-- The case of coordinates indexed by `Fin n`, by splitting off the first coordinate. -/
private theorem pi_fin_le_pi_setOf_exists_add_sum {n : ℕ} {X Y : Fin n → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, OpensMeasurableSpace (Y i)]
    {μ : ∀ i, Measure (X i)} {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {R : ∀ i, X i → Y i → Prop}
    (hR : ∀ i x, IsOpen {y | R i x y}) {ε : Fin n → ℝ≥0∞}
    (h : ∀ i A, IsOpen A → μ i A ≤ ν i {y | ∃ x ∈ A, R i x y} + ε i) {A : Set (∀ i, X i)}
    (hA : IsOpen A) :
    Measure.pi μ A ≤ Measure.pi ν {y | ∃ x ∈ A, ∀ i, R i (x i) (y i)} + ∑ i, ε i := by
  induction n with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have : {y : ∀ i, Y i | ∃ x ∈ A, ∀ i, R i (x i) (y i)} = univ :=
        eq_univ_of_forall fun y ↦ ⟨x, hx, fun i ↦ i.elim0⟩
      rw [this, measure_univ]
      exact prob_le_one.trans le_self_add
  | succ n ih =>
    -- `Fin.cons` identifies the product with the product of the first factor and of the others
    rw [← (measurePreserving_finCons_succ μ).measure_preimage_emb measurableEmbedding_finCons,
      ← (measurePreserving_finCons_succ ν).measure_preimage_emb measurableEmbedding_finCons,
      Fin.sum_univ_succ]
    have : IsProbabilityMeasure (Measure.pi fun i : Fin n ↦ μ i.succ) := inferInstance
    refine (prod_le_prod_setOf_exists_add (R := R 0)
      (S := fun (x : ∀ i : Fin n, X i.succ) (y : ∀ i : Fin n, Y i.succ) ↦
        ∀ i, R i.succ (x i) (y i)) (hR 0)
      (h 0) (fun B hB ↦ ih (fun i ↦ hR i.succ) (fun i ↦ h i.succ) hB)
      (hA.preimage (continuous_fst.finCons continuous_snd))).trans ?_
    gcongr
    rintro q ⟨p, hp, h₁, h₂⟩
    exact ⟨_, hp, Fin.cases h₁ h₂⟩

/-- **Approximate domination of product measures.** If each `μ i` is dominated by `ν i` along
`R i` up to `ε i` on open sets, then the product of the `μ i` is dominated by the product of the
`ν i` along the relation `∀ i, R i (x i) (y i)` up to `∑ i, ε i` on open sets. -/
theorem pi_le_pi_setOf_exists_add_sum {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, OpensMeasurableSpace (Y i)]
    {μ : ∀ i, Measure (X i)} {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {R : ∀ i, X i → Y i → Prop}
    (hR : ∀ i x, IsOpen {y | R i x y}) {ε : ι → ℝ≥0∞}
    (h : ∀ i A, IsOpen A → μ i A ≤ ν i {y | ∃ x ∈ A, R i x y} + ε i) {A : Set (∀ i, X i)}
    (hA : IsOpen A) :
    Measure.pi μ A ≤ Measure.pi ν {y | ∃ x ∈ A, ∀ i, R i (x i) (y i)} + ∑ i, ε i := by
  -- enumerate the coordinates
  let e := (Fintype.equivFin ι).symm
  have hc : Continuous (MeasurableEquiv.piCongrLeft X e) := (Homeomorph.piCongrLeft e).continuous
  rw [← (measurePreserving_piCongrLeft μ e).measure_preimage_equiv,
    ← (measurePreserving_piCongrLeft ν e).measure_preimage_equiv, ← e.sum_comp]
  refine (pi_fin_le_pi_setOf_exists_add_sum (fun i ↦ hR (e i)) (fun i ↦ h (e i))
    (hA.preimage hc)).trans ?_
  gcongr
  rintro y ⟨x, hx, hxy⟩
  refine ⟨_, hx, e.forall_congr_right.1 fun i ↦ ?_⟩
  simpa [MeasurableEquiv.coe_piCongrLeft] using hxy i

end MeasureTheory.Measure
