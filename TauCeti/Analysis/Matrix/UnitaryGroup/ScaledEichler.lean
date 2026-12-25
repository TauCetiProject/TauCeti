/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.ScaledEichler
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.MetricSpace.Polish.Matrix
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Measurability of the scaled Eichler map

Over a commutative Polish ring with continuous involution, the scaled Eichler map
`Matrix.unitaryGroupOf.scaledEichler` is a measurable function of the source vector `e`: its matrix
is the identity plus the inverse of `h(u, e)` times a matrix whose entries are polynomials in the
coordinates of `e` and their conjugates, and inversion on a Polish ring is measurable.

## Main results

* `Matrix.unitaryGroupOf.measurable_scaledEichler`: the scaled Eichler map is measurable in `e`.

## Attribution

Adapted from `New.measurable_topEichler` in
`src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Matrix.unitaryGroupOf

variable {A n : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousStar A] [MeasurableSpace A] [PolishSpace A] [BorelSpace A] [Fintype n] [DecidableEq n]
  {J : Matrix n n A} {u z : n → A} {τ : A}

/-- The scaled Eichler map is measurable in its source vector `e`. -/
theorem measurable_scaledEichler (hJ : J.IsHermitian) (hJu : IsUnit J)
    (hu : star u ⬝ᵥ J *ᵥ u = 0) (huz : star u ⬝ᵥ J *ᵥ z = 1) (hτ : τ + star τ = 1) :
    Measurable (scaledEichler hJ hJu hu huz hτ) := by
  refine (isClosedEmbedding_val hJu).measurableEmbedding.measurable_comp_iff.1 ?_
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  have h_inv : Measurable fun e : n → A ↦ Ring.inverse (star u ⬝ᵥ J *ᵥ e) :=
    Ring.measurable_inverse.comp (by fun_prop : Continuous fun e ↦ star u ⬝ᵥ J *ᵥ e).measurable
  have h_poly : Continuous fun e : n → A ↦
      (vecMulVec ((star u ⬝ᵥ J *ᵥ e) • u) (star (e - z) ᵥ* J) -
        vecMulVec (e - z + (star (e - z) ⬝ᵥ J *ᵥ e -
          τ * (star e ⬝ᵥ J *ᵥ e - star z ⬝ᵥ J *ᵥ z)) • u) (star u ᵥ* J)) i j := by
    simp only [Matrix.sub_apply, vecMulVec_apply]
    fun_prop
  have h := (h_inv.mul h_poly.measurable).const_add ((1 : Matrix n n A) i j)
  simpa only [Function.comp_def, val_scaledEichler, scaledEichlerMatrix_def,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.mul_apply] using h

end Matrix.unitaryGroupOf
