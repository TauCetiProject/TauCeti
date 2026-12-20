/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FactorialMeasure.Basic
public import TauCeti.Probability.RandomMeasure.Intensity
import TauCeti.Probability.Kernel.Finite
import TauCeti.MeasureTheory.Measure.Sub
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Measurability of factorial powers

Factorial powers of counting measures must depend measurably on the measure before their
expectations can define factorial moment measures or Janossy measures. On a countably generated
measurable space we prove measurability for finite counting measures, extend it through a common
countable cover of finite-mass windows, and obtain almost everywhere measurability for
random counting measures with sigma-finite intensity.

The finite case uses the recursion for factorial powers and the domination of the repeated
extensions. The infinite case uses restriction to increasing finite windows. No uniform
bound on the window masses or finite-total-mass assumption is required.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Lemma 4.2 and Proposition 4.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.MeasureTheory
open scoped ENNReal

variable {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]

/-- The factorial powers of a measurable family of finite counting measures on a countably
generated space form a measurable family. The total masses need not be uniformly bounded. -/
theorem Measurable.factorialMeasure_of_isFiniteMeasure [MeasurableSpace.CountablyGenerated X]
    {μ : α → Measure X} (hμ : Measurable μ) (hfin : ∀ a, IsFiniteMeasure (μ a))
    (hint : ∀ a, (μ a).IsIntegerValued) (n : ℕ) :
    Measurable fun a ↦ (μ a).factorialMeasure n := by
  classical
  let (a : α) : IsFiniteMeasure (μ a) := hfin a
  induction n with
  | zero => simpa only [Measure.factorialMeasure_zero] using measurable_const
  | succ n ih =>
    let κ : Kernel α (Fin n → X) := ⟨_, ih⟩
    let η : Kernel α X := ⟨μ, hμ⟩
    have : ∀ a, IsFiniteMeasure (κ a) := fun a ↦ inferInstanceAs
      (IsFiniteMeasure ((μ a).factorialMeasure n))
    have : ∀ a, IsFiniteMeasure (η a) := hfin
    have : IsSFiniteKernel κ := Kernel.isSFiniteKernel_of_isFiniteMeasure κ
    have : IsSFiniteKernel η := Kernel.isSFiniteKernel_of_isFiniteMeasure η
    have hprod : Measurable fun a ↦ ((μ a).factorialMeasure n).prod (μ a) := by
      have heq : (fun a ↦ ((μ a).factorialMeasure n).prod (μ a)) =
          fun a ↦ (κ ×ₖ η) a := funext fun a ↦ (Kernel.prod_apply κ η a).symm
      rw [heq]
      exact (κ ×ₖ η).measurable
    simp_rw [Measure.factorialMeasure_succ]
    exact ((Measure.measurable_map _ (measurable_finSnoc _)).comp hprod).measure_sub
      (Finset.measurable_sum _ fun j _ ↦ (Measure.measurable_map _
        (measurable_finSnoc_apply_self j)).comp ih)
      (fun a ↦ inferInstance) (fun a ↦ (hint a).sum_map_factorialMeasure_le n)

/-- Factorial powers depend measurably on a counting measure whenever a common countable
measurable cover has finite mass for every member of the family. The cover need not be
increasing or disjoint. -/
theorem Measurable.factorialMeasure_of_cover [MeasurableSpace.CountablyGenerated X]
    {μ : α → Measure X} (hμ : Measurable μ) (hint : ∀ a, (μ a).IsIntegerValued)
    (s : ℕ → Set X) (hs : ∀ k, MeasurableSet (s k)) (hcover : ⋃ k, s k = univ)
    (hfin : ∀ a k, μ a (s k) ≠ ∞) (n : ℕ) :
    Measurable fun a ↦ (μ a).factorialMeasure n := by
  let W := accumulate s
  have hW (k : ℕ) : MeasurableSet (W k) := .iUnion fun j ↦ .iUnion fun _ ↦ hs j
  have hWfin (a : α) (k : ℕ) : μ a (W k) < ∞ :=
    measure_biUnion_lt_top (finite_Iic k) fun j _ ↦ (hfin a j).lt_top
  have hWcover : ⋃ k, univ.pi (fun _ : Fin n ↦ W k) = univ := by
    rw [iUnion_univ_pi_of_monotone (fun _ ↦ monotone_accumulate),
      iUnion_accumulate, hcover, pi_univ]
  have hrestrict (k : ℕ) : Measurable fun a ↦ ((μ a).restrict (W k)).factorialMeasure n :=
    ((Kernel.restrict ⟨μ, hμ⟩ (hW k)).measurable).factorialMeasure_of_isFiniteMeasure
      (fun a ↦ isFiniteMeasure_restrict.2 (hWfin a k).ne)
      (fun a ↦ (hint a).restrict) n
  have (a : α) : SigmaFinite (μ a) :=
    ⟨⟨s, fun _ ↦ mem_univ _, fun k ↦ (hfin a k).lt_top, hcover⟩⟩
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq (a : α) : (μ a).factorialMeasure n A =
      ⨆ k, ((μ a).restrict (W k)).factorialMeasure n A := by
    simp_rw [Measure.factorialMeasure_restrict _ (hW _), Measure.restrict_apply hA]
    rw [← Monotone.measure_iUnion (fun i j hij ↦ inter_subset_inter_right _
      (pi_mono fun _ _ ↦ monotone_accumulate hij)), ← inter_iUnion, hWcover, inter_univ]
  simp_rw [heq]
  exact Measurable.iSup fun k ↦ (Measure.measurable_coe hA).comp (hrestrict k)

/-- A random counting measure that is almost surely finite on each set of a common
countable measurable cover has almost everywhere measurable factorial powers. -/
theorem AEMeasurable.factorialMeasure_of_cover [MeasurableSpace.CountablyGenerated X]
    {P : Measure α} {μ : α → Measure X} (hμ : AEMeasurable μ P)
    (hint : ∀ᵐ a ∂P, (μ a).IsIntegerValued) (s : ℕ → Set X)
    (hs : ∀ k, MeasurableSet (s k)) (hcover : ⋃ k, s k = univ)
    (hfin : ∀ k, ∀ᵐ a ∂P, μ a (s k) ≠ ∞) (n : ℕ) :
    AEMeasurable (fun a ↦ (μ a).factorialMeasure n) P := by
  obtain ⟨ν, hν, hrange, hae⟩ := hμ.exists_ae_eq_range_subset
    (t := {ν : Measure X | ν.IsIntegerValued ∧ ∀ k, ν (s k) ≠ ∞})
    (hint.and (ae_all_iff.2 hfin)) ⟨0, by simp⟩
  exact (hν.factorialMeasure_of_cover (fun a ↦ (hrange (mem_range_self a)).1)
    s hs hcover (fun a ↦ (hrange (mem_range_self a)).2) n).aemeasurable.congr
      (hae.mono fun a ha ↦ congrArg (fun ν : Measure X ↦ ν.factorialMeasure n) ha.symm)

/-- On a countably generated measurable space, a random counting measure with sigma-finite
intensity has almost everywhere measurable factorial powers. Consequently their mixtures are
well-defined as expectations, even when individual realizations have infinitely many points. -/
theorem AEMeasurable.factorialMeasure [MeasurableSpace.CountablyGenerated X]
    {P : Measure α} {μ : α → Measure X} (hμ : AEMeasurable μ P)
    [SigmaFinite (Measure.intensity P μ)] (hint : ∀ᵐ a ∂P, (μ a).IsIntegerValued) (n : ℕ) :
    AEMeasurable (fun a ↦ (μ a).factorialMeasure n) P := by
  obtain ⟨s, hs, -, hcover, -, hfin⟩ := Measure.exists_partition_intensity_ne_top hμ
  exact hμ.factorialMeasure_of_cover hint s hs hcover
    (fun k ↦ hfin.mono fun a ha ↦ ha k) n
