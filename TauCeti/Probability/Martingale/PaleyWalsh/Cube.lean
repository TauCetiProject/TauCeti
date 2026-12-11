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
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

/-- The terminal value of a length-`n` Paley–Walsh path on its finite sign cube.
The amplitude of difference `k` depends only on the preceding `k` coordinates. -/
def paleyWalshCube {E : Type*} [AddCommMonoid E] [Neg E] (x : E)
    (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) (e : Fin n → Bool) : E :=
  x + ∑ k : Fin n, if e k then v k (fun i ↦ e (Fin.castLE k.isLt.le i))
    else -v k (fun i ↦ e (Fin.castLE k.isLt.le i))

/-- Evaluation of the finite cube path as a sum of signed predictable amplitudes. -/
theorem paleyWalshCube_apply {E : Type*} [AddCommMonoid E] [Neg E] (x : E)
    (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) (e : Fin n → Bool) :
    paleyWalshCube x v n e =
      x + ∑ k : Fin n, if e k then v k (fun i ↦ e (Fin.castLE k.isLt.le i))
        else -v k (fun i ↦ e (Fin.castLE k.isLt.le i)) := (rfl)

/-- A path of length zero consists of its initial value. -/
@[simp]
theorem paleyWalshCube_zero {E : Type*} [AddCommMonoid E] [Neg E] (x : E)
    (v : (k : ℕ) → (Fin k → Bool) → E) (e : Fin 0 → Bool) :
    paleyWalshCube x v 0 e = x := by
  simp [paleyWalshCube_apply]

/-- A cube path with vanishing amplitudes is constant at its initial value. -/
@[simp]
theorem paleyWalshCube_zero_amplitudes {E : Type*} [AddCommGroup E]
    (x : E) (n : ℕ) (e : Fin n → Bool) :
    paleyWalshCube x (fun _ _ ↦ 0) n e = x := by
  simp [paleyWalshCube_apply]

/-- Additive maps commute with finite Paley–Walsh evaluation. -/
@[simp]
theorem map_paleyWalshCube {E G F : Type*} [AddCommGroup E] [AddCommGroup G]
    [FunLike F E G] [AddMonoidHomClass F E G] (f : F) (x : E)
    (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) (e : Fin n → Bool) :
    f (paleyWalshCube x v n e) = paleyWalshCube (f x) (fun k a ↦ f (v k a)) n e := by
  simp only [paleyWalshCube_apply, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp_all

/-- Evaluating a process at time `n` factors through its finite cube path. -/
theorem paleyWalshProcess_natCast_eq_cube_comp {Ω E : Type*} [AddCommMonoid E] [Neg E]
    (r : ℕ → Ω → Bool) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) :
    paleyWalshProcess r x v n = paleyWalshCube x v n ∘ bitPrefix r n := by
  rw [paleyWalshProcess_eq_comp_bitPrefix]
  simp only [Int.toNat_natCast]
  rfl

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
  rw [paleyWalshProcess_natCast_eq_cube_comp,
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
