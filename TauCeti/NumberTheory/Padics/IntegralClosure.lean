/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Topology.Algebra.Algebra
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.NumberTheory.Padics.Basic

/-!
# Norms on the integers of an intermediate field over `ℚ_p`

Let `Ω` be a normed field which is a normed `ℚ_p`-algebra, with a compatible `ℤ_p`-algebra
structure, and let `ℚ_p ⊆ K ⊆ Ω` be an intermediate field, for instance a level of the local
cyclotomic tower. Its ring of integers `integralClosure ℤ_p K` carries the norm inherited from
`Ω`. Such a norm is ultrametric, because it is bounded on the natural numbers.

This file records the basic metric structure of `integralClosure ℤ_p K`:

* the scalar map `ℤ_p → integralClosure ℤ_p K` preserves norms, so it is an isometry and
  `integralClosure ℤ_p K` is a topological `ℤ_p`-module;
* every element has norm at most one, so every unit has norm one;
* the norm topology is linear: the open balls about zero are ideals.

## Main results

* `TauCeti.norm_algebraMap_integralClosure`: `‖(a : integralClosure ℤ_p K)‖ = ‖a‖` for
  `a : ℤ_p`.
* `TauCeti.norm_integralClosure_le_one`: `‖x‖ ≤ 1` for `x : integralClosure ℤ_p K`.
* `TauCeti.norm_integralClosure_eq_one_of_isUnit`: units of `integralClosure ℤ_p K` have norm one.
* The instances `ContinuousSMul ℤ_p (integralClosure ℤ_p K)` and
  `IsLinearTopology (integralClosure ℤ_p K) (integralClosure ℤ_p K)`.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- The norm of a `p`-adic integer in the integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω` is its
`p`-adic norm. -/
theorem norm_algebraMap_integralClosure (K : IntermediateField ℚ_[p] Ω) (a : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (integralClosure ℤ_[p] K) a‖ = ‖a‖ := by
  have h : ((algebraMap ℤ_[p] (integralClosure ℤ_[p] K) a : K) : Ω) = algebraMap ℤ_[p] Ω a := by
    simp [IsScalarTower.algebraMap_apply ℤ_[p] K Ω]
  rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm, h, PadicInt.norm_algebraMap]

/-- The scalar map `ℤ_p → integralClosure ℤ_p K` into the integers of an intermediate field
`ℚ_p ⊆ K ⊆ Ω` is an isometry. -/
theorem isometry_algebraMap_integralClosure (K : IntermediateField ℚ_[p] Ω) :
    Isometry (algebraMap ℤ_[p] (integralClosure ℤ_[p] K)) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap_integralClosure p Ω K)

/-- The integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω` are a topological `ℤ_p`-module. -/
instance continuousSMul_integralClosure (K : IntermediateField ℚ_[p] Ω) :
    ContinuousSMul ℤ_[p] (integralClosure ℤ_[p] K) :=
  continuousSMul_of_algebraMap _ _ (isometry_algebraMap_integralClosure p Ω K).continuous

/-- Every element of the integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω` has norm at most one. -/
theorem norm_integralClosure_le_one {K : IntermediateField ℚ_[p] Ω}
    (x : integralClosure ℤ_[p] K) : ‖x‖ ≤ 1 := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := Ω)
  have hx : IsIntegral ℤ_[p] (x : Ω) := x.property.algebraMap
  rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm]
  exact IsUltrametricDist.isNonarchimedean_norm.apply_le_one_of_isIntegral_of_isPowMul_of_mul_le
    norm_nonneg norm_mul_le (fun x n _ ↦ norm_pow x n)
    (fun a ↦ (PadicInt.norm_algebraMap a).trans_le (PadicInt.norm_le_one a)) hx

/-- Every unit of the integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω` has norm one. -/
theorem norm_integralClosure_eq_one_of_isUnit {K : IntermediateField ℚ_[p] Ω}
    {x : integralClosure ℤ_[p] K} (hx : IsUnit x) : ‖x‖ = 1 :=
  norm_map_eq_one_of_isUnit (φ := (integralClosure ℤ_[p] _).val.toRingHom)
    (norm_integralClosure_le_one p Ω) hx

/-- The norm topology on the integers of an intermediate field `ℚ_p ⊆ K ⊆ Ω` is linear: the open
balls about zero are ideals, since every element has norm at most one. -/
instance isLinearTopology_integralClosure (K : IntermediateField ℚ_[p] Ω) :
    IsLinearTopology (integralClosure ℤ_[p] K) (integralClosure ℤ_[p] K) :=
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := Ω)
  isLinearTopology_of_norm_le_one (norm_integralClosure_le_one p Ω)

end TauCeti
