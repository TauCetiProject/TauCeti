/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Algebra.BigOperators.Finset.Fiber.Average
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Discrete

/-!
# The conditional expectation for a finite partition

On a finite discrete space with counting measure, the σ-algebra pulled back along a map
`q : α → β` is the σ-algebra of the partition of `α` into the fibres of `q`. The conditional
expectation with respect to it averages over each fibre.

More generally, let `a` be a sub-σ-algebra containing finitely many disjoint cells `D i` such
that every set of `a` agrees almost everywhere with a union of cells, for instance the levels of
a dyadic filtration (`TauCeti.DyadicLevel`). For a finite measure, the conditional expectation
with respect to `a` is almost everywhere the function equal on each cell to the average over it.
In particular it has a version with finitely many values. The σ-algebra `a` may contain further
null sets, so it need not be the σ-algebra pulled back along the index of the cells.

## Main declarations

* `TauCeti.measurable_fiberAverage`: the fibre average `Function.fiberAverage q g` is
  measurable for the σ-algebra of the fibres of `q`.
* `TauCeti.condExp_comap_count`: on a finite discrete space with counting measure, the
  conditional expectation `μ[g | comap q ⊤]` of any function `g` is `fiberAverage q g`.
* `TauCeti.condExp_ae_eq_sum_indicator_setAverage`: for a finite measure and cells generating
  `a` up to null sets, `μ[f | a]` is almost everywhere the sum over the cells of the indicator of
  the average of `f` over each cell.
* `TauCeti.exists_finite_range_ae_eq_condExp`: in the same situation, `μ[f | a]` has an
  `a`-strongly measurable version with finitely many values.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

section Partition

variable {α β E : Type*} [Fintype α] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  (q : α → β)

open Function

/-- The fibre average of `g` is measurable for the σ-algebra of the fibres of `q`. -/
theorem measurable_fiberAverage [MeasurableSpace E] (g : α → E) :
    Measurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
  rw [fiberAverage_eq_comp]
  exact measurable_from_top.comp (comap_measurable q)

variable [MeasurableSpace α] [DiscreteMeasurableSpace α]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The conditional expectation for the partition into the fibres of `q`.** On a finite
discrete space with counting measure, the conditional expectation with respect to the σ-algebra
pulled back along `q` averages over each fibre. -/
@[simp]
theorem condExp_comap_count (g : α → F) :
    (Measure.count : Measure α)[g | MeasurableSpace.comap q ⊤] = fiberAverage q g := by
  have hm : StronglyMeasurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
    borelize F
    exact stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_fiberAverage q g, (Set.finite_range _).isSeparable⟩
  refine funext (Measure.ae_count_iff.1 (ae_eq_condExp_of_forall_setIntegral_eq
    (MeasurableSpace.le_of_discrete _) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hm.aestronglyMeasurable).symm)
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  simp only [setIntegral_count_eq_sum, Finset.sum_indicator_preimage, sum_filter_fiberAverage]

end Partition

section AePartition

open Function Set

variable {Ω ι E : Type*} {a m : MeasurableSpace Ω} {μ : Measure Ω} {D : ι → Set Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The conditional expectation for cells generating a σ-algebra up to null sets.** Let the
disjoint cells `D i` of a sub-σ-algebra `a` generate `a` up to `μ`-null sets: every set of `a`
agrees almost everywhere with a union of cells. For a finite measure, the conditional expectation
of an integrable `f` is almost everywhere equal on each cell to the average of `f` over it. -/
theorem condExp_ae_eq_sum_indicator_setAverage [Fintype ι] [IsFiniteMeasure μ] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) {f : Ω → E}
    (hf : Integrable f μ) :
    μ[f | a] =ᵐ[μ] fun ω ↦ ∑ i, (D i).indicator (fun _ ↦ ⨍ x in D i, f x ∂μ) ω := by
  classical
  set g : Ω → E := fun ω ↦ ∑ i, (D i).indicator (fun _ ↦ ⨍ x in D i, f x ∂μ) ω
  have hg : Integrable g μ :=
    integrable_finsetSum _ fun i _ ↦ (integrable_const _).indicator (ha _ (hD i))
  -- On a cell, `g` and `f` have the same integral.
  have hcell (i : ι) : ∫ x in D i, g x ∂μ = ∫ x in D i, f x ∂μ := by
    rw [setIntegral_congr_fun (ha _ (hD i)) fun ω hω ↦ Finset.sum_indicator_apply_of_mem
        (hdisj.set_pairwise _) (Finset.mem_univ i) hω _, setIntegral_const,
      measure_smul_setAverage f (measure_ne_top μ _)]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (g := g) ha hf
    (fun _ _ _ ↦ hg.integrableOn) (fun s hs _ ↦ ?_) (Finset.stronglyMeasurable_fun_sum (m := a)
      _ fun i _ ↦ stronglyMeasurable_const.indicator (hD i)).aestronglyMeasurable).symm
  -- A set of `a` is almost everywhere a union of cells, so its integrals split along the cells.
  obtain ⟨I, hI⟩ := hae s hs
  have hsplit (u : Ω → E) (hu : Integrable u μ) :
      ∫ x in s, u x ∂μ = ∑ i ∈ I.toFinset, ∫ x in D i, u x ∂μ := by
    rw [setIntegral_congr_set hI, ← integral_biUnion_finset _ (fun i _ ↦ ha _ (hD i))
      (fun i _ j _ hij ↦ hdisj hij) fun i _ ↦ hu.integrableOn]
    simp
  rw [hsplit g hg, hsplit f hf]
  exact Finset.sum_congr rfl fun i _ ↦ hcell i

/-- In the situation of `TauCeti.condExp_ae_eq_sum_indicator_setAverage`, the conditional
expectation of any function has an `a`-strongly measurable version with finitely many values. -/
theorem exists_finite_range_ae_eq_condExp [Finite ι] [IsFiniteMeasure μ] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) (f : Ω → E) :
    ∃ g : Ω → E, StronglyMeasurable[a] g ∧ (range g).Finite ∧ g =ᵐ[μ] μ[f | a] := by
  classical
  have := Fintype.ofFinite ι
  by_cases hf : Integrable f μ
  swap
  · exact ⟨0, stronglyMeasurable_zero, finite_range_const, by rw [condExp_of_not_integrable hf]⟩
  refine ⟨_, Finset.stronglyMeasurable_fun_sum (m := a) _
      fun i _ ↦ stronglyMeasurable_const.indicator (hD i),
    ((finite_range fun i ↦ ⨍ x in D i, f x ∂μ).insert 0).subset ?_,
    (condExp_ae_eq_sum_indicator_setAverage ha hD hdisj hae hf).symm⟩
  -- Each value is the average over the cell of the point, or zero off the cells.
  rintro _ ⟨ω, rfl⟩
  by_cases hω : ∃ i, ω ∈ D i
  · obtain ⟨i, hi⟩ := hω
    exact mem_insert_of_mem _ ⟨i, (Finset.sum_indicator_apply_of_mem (hdisj.set_pairwise _)
      (Finset.mem_univ i) hi fun j _ ↦ ⨍ x in D j, f x ∂μ).symm⟩
  · exact mem_insert_iff.2 (Or.inl (Finset.sum_eq_zero fun j _ ↦
      indicator_of_notMem (fun hj ↦ hω ⟨j, hj⟩) _))

end AePartition

end TauCeti
