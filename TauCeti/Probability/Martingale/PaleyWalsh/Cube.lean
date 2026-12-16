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

/-- A uniform finite prefix law identifies integrals of functions of two terminal
Paley–Walsh values with their cube integrals. No regularity of the function or independence
outside the prefix is required. -/
theorem integral_paleyWalshProcess_eq_cube {Ω E F : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Neg E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {r : ℕ → Ω → Bool} (V : E → E → F) (x y : E)
    (v w : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ)
    (hr : AEMeasurable (bitPrefix r n) μ)
    (hlaw : μ.map (bitPrefix r n) = uniformOn Set.univ) :
    (∫ ω, V (paleyWalshProcess r x v n ω) (paleyWalshProcess r y w n ω) ∂μ) =
      ∫ e, V (paleyWalshCube x v n e) (paleyWalshCube y w n e) ∂uniformOn Set.univ := by
  simp only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast, Function.comp_apply]
  rw [← hlaw, integral_map hr StronglyMeasurable.of_discrete.aestronglyMeasurable]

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
