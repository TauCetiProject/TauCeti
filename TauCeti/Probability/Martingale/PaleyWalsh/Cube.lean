/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import Mathlib.Probability.HasLawExists

/-!
# Finite cubes for Paley–Walsh processes

`paleyWalshCube x v n` evaluates a Paley–Walsh path at time `n` on its finite bit prefix.
Its Lᵖ seminorm under the uniform probability on the cube is the terminal seminorm of the
same process driven by any independent fair bits. Thus finite cube estimates apply on
arbitrary realizations of the signs, with the same constant and normalization.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 281–285.
* The Tau Ceti contributors, [Finite Paley–Walsh cube formalization]
  (https://github.com/TauCetiProject/TauCeti/pull/58452), source of the cube evaluation and
  finite-bound construction.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

/-- Independent measurable fair bits can be realized on an auxiliary probability space,
with any index type. -/
theorem exists_independent_fair_bits (ι : Type u) :
    ∃ Ω : Type u, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ r : ι → Ω → Bool,
      (∀ i, Measurable (r i)) ∧ iIndepFun r μ ∧
        (∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) ∧ IsProbabilityMeasure μ := by
  obtain ⟨Ω, m, μ, r, hr, hlaw, hind, hμ⟩ :=
    exists_iid ι (uniformOn (Set.univ : Set Bool))
  refine ⟨Ω, m, μ, r, hr, hind, ?_, hμ⟩
  intro i b
  have h := (hlaw i).measure_eq (measurableSet_singleton b)
  rw [uniformOn_univ] at h
  simpa only [Set.preimage, Set.mem_singleton_iff] using h.trans (by simp)

/-- A uniform finite prefix law identifies the terminal Lᵖ seminorm with the cube seminorm.
No independence outside this prefix is required. -/
theorem eLpNorm_paleyWalshProcess_eq_cube {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Neg E] [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure Ω} {r : ℕ → Ω → Bool}
    (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) (p : ℝ≥0∞)
    (hr : AEMeasurable (bitPrefix r n) μ)
    (hlaw : μ.map (bitPrefix r n) = uniformOn Set.univ) :
    eLpNorm (paleyWalshProcess r x v n) p μ =
      eLpNorm (paleyWalshCube x v n) p (uniformOn Set.univ) := by
  rw [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast,
    ← eLpNorm_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable hr, hlaw]

/-- Independent fair bits give the same terminal Lᵖ seminorm as the uniform finite cube. -/
theorem eLpNorm_paleyWalshProcess_eq_cube_of_independent {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Neg E] [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure Ω} {r : ℕ → Ω → Bool}
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹)
    (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) (p : ℝ≥0∞) :
    eLpNorm (paleyWalshProcess r x v n) p μ =
      eLpNorm (paleyWalshCube x v n) p (uniformOn Set.univ) :=
  eLpNorm_paleyWalshProcess_eq_cube x v n p
    (measurable_bitPrefix (n := n) fun i ↦ hr i).aemeasurable
    (map_bitPrefix_eq_uniformOn hr hind hfair n)

end TauCeti
