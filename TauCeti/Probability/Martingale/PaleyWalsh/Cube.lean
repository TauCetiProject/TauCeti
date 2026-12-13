/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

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

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace TauCeti

/-- The full prefix of a uniformly sampled finite word has the uniform cube law. -/
@[simp]
theorem map_bitPrefix_finiteWordBits (n : ℕ) :
    (uniformOn univ : Measure (Fin n → Bool)).map (bitPrefix (finiteWordBits n) n) =
      uniformOn univ := by
  simp [funext (bitPrefix_finiteWordBits n)]

/-- Each full-prefix atom of a uniformly sampled finite word has mass `2⁻¹ ^ n`. -/
theorem measure_bitPrefix_finiteWordBits_preimage_singleton (n : ℕ) (e : Fin n → Bool) :
    (uniformOn univ : Measure (Fin n → Bool))
      (bitPrefix (finiteWordBits n) n ⁻¹' {e}) = 2⁻¹ ^ n := by
  rw [← Measure.map_apply (measurable_of_finite _) (measurableSet_singleton e),
    map_bitPrefix_finiteWordBits, uniformOn_univ]
  simp [ENNReal.inv_pow]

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

/-- A uniform finite prefix law identifies the expected payoff of two paths with its
finite-cube average. No regularity of the payoff function is required. -/
theorem expect_paleyWalshProcess_pair_eq_cube {E Ω : Type*} [AddCommMonoid E] [Neg E]
    [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (r : ℕ → Ω → Bool) (n : ℕ)
    (hlaw : (uniformOn univ : Measure Ω).map (bitPrefix r n) = uniformOn univ)
    (φ : E → E → ℝ) (x y : E) (v w : (k : ℕ) → (Fin k → Bool) → E) :
    (𝔼 ω, φ (paleyWalshProcess r x v n ω) (paleyWalshProcess r y w n ω)) =
      𝔼 e : Fin n → Bool, φ (paleyWalshCube x v n e) (paleyWalshCube y w n e) := by
  rw [← TauCeti.Probability.integral_uniformOn_univ_eq_expect,
    ← TauCeti.Probability.integral_uniformOn_univ_eq_expect]
  simp_rw [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast, Function.comp_apply]
  exact (integral_map (measurable_of_finite _).aemeasurable
    (f := fun e ↦ φ (paleyWalshCube x v n e) (paleyWalshCube y w n e))
    (StronglyMeasurable.of_discrete.aestronglyMeasurable)).symm.trans
      (by rw [hlaw])

end TauCeti
