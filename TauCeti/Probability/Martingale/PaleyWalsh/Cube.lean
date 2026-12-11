/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic

/-!
# Finite cubes for Paley–Walsh processes

`paleyWalshCube x v n` evaluates a Paley–Walsh path at time `n` on its finite bit prefix.
Its Lᵖ seminorm under the uniform probability on the cube is the terminal seminorm of the
same process driven by any independent fair bits. Thus finite cube estimates apply on
arbitrary realizations of the signs, with the same constant and normalization. Dropping the
first coordinate also preserves the uniform cube measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 281–285.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

/-- Dropping the first coordinate preserves uniform probability on finite Boolean cubes. -/
theorem measurePreserving_tail_uniformOn (n : ℕ) :
    MeasurePreserving (Fin.tail : (Fin (n + 1) → Bool) → (Fin n → Bool))
      (uniformOn Set.univ) (uniformOn Set.univ) := by
  have hpi (k : ℕ) : uniformOn (Set.univ : Set (Fin k → Bool)) =
      Measure.pi (fun _ : Fin k ↦ uniformOn (Set.univ : Set Bool)) := by
    simpa only [Set.pi_univ] using
      (uniformOn_pi (f := fun _ : Fin k ↦ (Set.univ : Set Bool)))
  simp only [hpi]
  have htail :
      (Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0) =
        Fin.tail := by
    funext e
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero]
  rw [← htail]
  exact
    (measurePreserving_snd (μ := uniformOn (Set.univ : Set Bool))
      (ν := Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set Bool))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦
        uniformOn (Set.univ : Set Bool)) 0)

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
  eLpNorm_paleyWalshProcess_eq_cube x v n p (measurable_bitPrefix hr n).aemeasurable
    (map_bitPrefix_eq_uniformOn hr hind hfair n)

end TauCeti
