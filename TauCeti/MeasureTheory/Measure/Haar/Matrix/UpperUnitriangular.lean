/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular

/-!
# Invariant measures on the group of upper-unitriangular matrices

Let `R` be a second countable topological ring and `Uₙ(R)` the group of upper-unitriangular matrices
of size `n`. Splitting off the last column (`TauCeti.UpperUnitriangularGroup.lastColumnHomeomorph`)
identifies `Uₙ₊₁(R)` with `Uₙ(R) × Rⁿ`. In these coordinates, the product of a right invariant
measure on `Uₙ(R)` and a translation invariant measure on `Rⁿ` is a right invariant measure on
`Uₙ₊₁(R)`, so that an integral over `Uₙ₊₁(R)` is an iterated integral over the last column and
`Uₙ(R)`.

## Main results

* `TauCeti.UpperUnitriangularGroup.isMulRightInvariant_map_lastColumnHomeomorph`: the image of the
  product measure is right invariant.
-/

public section

open Matrix MeasureTheory MeasureTheory.Measure

namespace TauCeti.UpperUnitriangularGroup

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

end TauCeti.UpperUnitriangularGroup
