/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Invariant measures on the group of upper-unitriangular matrices

Let `R` be a second countable topological ring and `Uₙ(R)` the group of upper-unitriangular matrices
of size `n`. Splitting off the last column (`TauCeti.UpperUnitriangularGroup.lastColumnHomeomorph`)
identifies `Uₙ₊₁(R)` with `Uₙ(R) × Rⁿ`. In these coordinates, the product of a right invariant
measure on `Uₙ(R)` and a translation invariant measure on `Rⁿ` is a right invariant measure on
`Uₙ₊₁(R)`, so that an integral over `Uₙ₊₁(R)` is an iterated integral over the last column and
`Uₙ(R)`.

The group `U₂(R)` of the matrices `!![1, x; 0, 1]` is the additive group of `R`, so a measure on `R`
gives a measure on `U₂(R)`, which is a Haar measure if the measure on `R` is one.

## Main definitions

* `TauCeti.UpperUnitriangularGroup.finTwoMeasure`: the measure on `U₂(R)` corresponding to a measure
  on `R`.

## Main results

* `TauCeti.UpperUnitriangularGroup.isMulRightInvariant_map_lastColumnHomeomorph`: the image of the
  product measure is right invariant.
* `TauCeti.UpperUnitriangularGroup.isHaarMeasure_finTwoMeasure`: an additive Haar measure on `R`
  corresponds to a Haar measure on `U₂(R)`.
* `TauCeti.UpperUnitriangularGroup.lintegral_finTwoMeasure`,
  `TauCeti.UpperUnitriangularGroup.integral_finTwoMeasure`: integrals over `U₂(R)` as integrals over
  `R`; the forms with suffix `_coe` are for functions on `GL₂(R)`.
* `TauCeti.UpperUnitriangularGroup.setAverage_finTwoMeasure`: averages over subsets of `U₂(R)` as
  averages over subsets of `R`; the form with suffix `_coe` is for functions on `GL₂(R)`.
-/

public section

open Matrix MeasureTheory MeasureTheory.Measure
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped ENNReal

namespace TauCeti.UpperUnitriangularGroup

section LastColumn

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] {n : ℕ}
  [MeasurableSpace (upperUnitriangularGroup (Fin n) R)]
  [BorelSpace (upperUnitriangularGroup (Fin n) R)]
  [MeasurableSpace (upperUnitriangularGroup (Fin (n + 1)) R)]
  [BorelSpace (upperUnitriangularGroup (Fin (n + 1)) R)]

/-- Splitting off the last column maps the product of a right invariant measure on `Uₙ(R)` and a
translation invariant measure on `Rⁿ` to a right invariant measure on `Uₙ₊₁(R)`: right
multiplication by `L(w, z)` multiplies `v` by `w` and, for fixed `v`, translates the last column by
`v z`. -/
theorem isMulRightInvariant_map_lastColumnHomeomorph
    (ν : Measure (upperUnitriangularGroup (Fin n) R)) [ν.IsMulRightInvariant]
    (lam : Measure (Fin n → R)) [lam.IsAddLeftInvariant] :
    ((ν.prod lam).map lastColumnHomeomorph).IsMulRightInvariant := by
  by_cases hlam : SFinite lam
  swap
  · rw [prod_eq_zero_of_not_sfinite hlam, Measure.map_zero]
    exact ⟨fun _ ↦ Measure.map_zero _⟩
  refine ⟨fun u ↦ ?_⟩
  obtain ⟨⟨w, z⟩, rfl⟩ := lastColumnEquiv.surjective u
  set Φ := lastColumnHomeomorph (R := R) (n := n)
  let T (p : upperUnitriangularGroup (Fin n) R × (Fin n → R)) :=
    (p.1 * w, ((p.1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ z + p.2)
  have hT : Measurable T := Continuous.measurable <|
    (continuous_fst.mul continuous_const).prodMk
      ((((Units.continuous_val.comp continuous_subtypeVal).comp
        continuous_fst).matrix_mulVec continuous_const).add continuous_snd)
  -- `MeasurePreserving.skew_product` would need `ν` to be s-finite
  have hTmap : (ν.prod lam).map T = ν.prod lam := by
    ext S hS
    rw [Measure.map_apply hT hS, prod_apply (hT hS), prod_apply hS,
      ← lintegral_mul_right_eq_self (fun v ↦ lam (Prod.mk v ⁻¹' S)) w]
    refine lintegral_congr fun v ↦ ?_
    rw [← measure_preimage_add lam (((v : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ z)
      (Prod.mk (v * w) ⁻¹' S)]
    simp only [T, Set.preimage_preimage]
  have hcomp : (· * lastColumnEquiv (w, z)) ∘ Φ = Φ ∘ T := funext fun p ↦ by
    simp only [Φ, T, Function.comp_apply, coe_lastColumnHomeomorph,
      lastColumnEquiv_mul_lastColumnEquiv]
  rw [map_map (measurable_mul_const _) Φ.measurable, hcomp, ← map_map Φ.measurable hT, hTmap]

end LastColumn

/-! ### The unipotent group of `GL₂` -/

section FinTwo

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R]
  [MeasurableSpace (GL (Fin 2) R)]

/-- The measure on the group of the matrices `!![1, x; 0, 1]` that corresponds to the measure `μ` on
the ring of the entries `x`. -/
noncomputable def finTwoMeasure (μ : Measure R) : Measure (upperUnitriangularGroup (Fin 2) R) :=
  μ.map fun x ↦ finTwoContinuousMulEquiv (Multiplicative.ofAdd x)

theorem finTwoMeasure_def (μ : Measure R) : finTwoMeasure μ =
    μ.map fun x ↦ (finTwoContinuousMulEquiv (Multiplicative.ofAdd x) :
      upperUnitriangularGroup (Fin 2) R) :=
  (rfl)

variable [BorelSpace R] [BorelSpace (GL (Fin 2) R)] (μ : Measure R)

/-- An additive Haar measure on the ring corresponds to a Haar measure. -/
instance isHaarMeasure_finTwoMeasure [μ.IsAddHaarMeasure] : (finTwoMeasure μ).IsHaarMeasure :=
  -- `Multiplicative R` has the topology and the σ-algebra of `R`, and `μ` is a Haar measure on it
  -- by `TauCeti.instIsHaarMeasureMultiplicative`; `ofAdd` is the identity map.
  finTwoContinuousMulEquiv.isHaarMeasure_map (G := Multiplicative R) μ

private theorem measurableEmbedding_finTwo : MeasurableEmbedding fun x : R ↦
    (finTwoContinuousMulEquiv (Multiplicative.ofAdd x) : upperUnitriangularGroup (Fin 2) R) :=
  (finTwoContinuousMulEquiv (R := R)).toHomeomorph.measurableEmbedding.comp
    (.of_measurable_inverse measurable_ofAdd (by simp) measurable_toAdd toAdd_ofAdd)

/-- Integrals over the group of the matrices `!![1, x; 0, 1]` are integrals over `x`. -/
theorem lintegral_finTwoMeasure (f : upperUnitriangularGroup (Fin 2) R → ℝ≥0∞) :
    ∫⁻ n, f n ∂finTwoMeasure μ =
      ∫⁻ x, f (finTwoContinuousMulEquiv (Multiplicative.ofAdd x)) ∂μ := by
  rw [finTwoMeasure, measurableEmbedding_finTwo.lintegral_map]

/-- The integral of a function on `GL₂` over the group of the matrices `!![1, x; 0, 1]` is an
integral over `x`. -/
theorem lintegral_finTwoMeasure_coe (f : GL (Fin 2) R → ℝ≥0∞) :
    ∫⁻ n, f n ∂finTwoMeasure μ = ∫⁻ x, f (upperRightHom x) ∂μ := by
  simp [lintegral_finTwoMeasure μ fun n ↦ f n]

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrals over the group of the matrices `!![1, x; 0, 1]` are integrals over `x`. -/
theorem integral_finTwoMeasure (f : upperUnitriangularGroup (Fin 2) R → E) :
    ∫ n, f n ∂finTwoMeasure μ =
      ∫ x, f (finTwoContinuousMulEquiv (Multiplicative.ofAdd x)) ∂μ := by
  rw [finTwoMeasure, measurableEmbedding_finTwo.integral_map]

/-- The integral of a function on `GL₂` over the group of the matrices `!![1, x; 0, 1]` is an
integral over `x`. -/
theorem integral_finTwoMeasure_coe (f : GL (Fin 2) R → E) :
    ∫ n, f n ∂finTwoMeasure μ = ∫ x, f (upperRightHom x) ∂μ := by
  simp [integral_finTwoMeasure μ fun n ↦ f n]

end Integral

theorem finTwoMeasure_apply (s : Set (upperUnitriangularGroup (Fin 2) R)) :
    finTwoMeasure μ s = μ {x | finTwoContinuousMulEquiv (Multiplicative.ofAdd x) ∈ s} := by
  rw [finTwoMeasure, measurableEmbedding_finTwo.map_apply, Set.preimage]

/-- The average over a set of matrices `!![1, x; 0, 1]` is the average over the set of their entries
`x`. Neither the set nor the function is assumed to be measurable. -/
theorem setAverage_finTwoMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : upperUnitriangularGroup (Fin 2) R → E)
    (s : Set (upperUnitriangularGroup (Fin 2) R)) :
    ⨍ n in s, f n ∂finTwoMeasure μ =
      ⨍ x in {x | finTwoContinuousMulEquiv (Multiplicative.ofAdd x) ∈ s},
        f (finTwoContinuousMulEquiv (Multiplicative.ofAdd x)) ∂μ := by
  rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, finTwoMeasure_apply,
    finTwoMeasure, measurableEmbedding_finTwo.setIntegral_map, Set.preimage]

/-- The average of a function on `GL₂` over a set of matrices `!![1, x; 0, 1]` is the average over
the set of their entries `x`. Neither the set nor the function is assumed to be measurable. -/
theorem setAverage_finTwoMeasure_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : GL (Fin 2) R → E) (s : Set (upperUnitriangularGroup (Fin 2) R)) :
    ⨍ n in s, f n ∂finTwoMeasure μ =
      ⨍ x in {x | finTwoContinuousMulEquiv (Multiplicative.ofAdd x) ∈ s},
        f (upperRightHom x) ∂μ := by
  simp [setAverage_finTwoMeasure μ fun n ↦ f n]

end FinTwo

end TauCeti.UpperUnitriangularGroup
