/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.Module.LinearMap.Defs
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Chow groups with rational coefficients

The rational Chow group is the scalar extension of the integral Chow group to `ℚ`.
We put `ℚ` first so that the scalar extension carries Mathlib's usual module structure.
The classes of integral cycles span this space. A cycle has zero rational class exactly
when a positive multiple is rationally equivalent to zero. Proper pushforward extends
linearly and remains functorial.

The class map and proper pushforward are adapted from the GromovWitten contributors'
[`ChowGroup.lean`](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/ChowGroup.lean#L1547-L1561)
and [`ProperPushforwardChow.lean`](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/ProperPushforwardChow.lean#L238-L258)
under Apache 2.0. Scalar extension of the quotient need not agree with taking locally finite
rational cycles modulo relations. A family of coefficients with unbounded denominators need
not come from any finite sum of rational multiples of integral cycles.
-/

public section

open AlgebraicGeometry CategoryTheory TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X Y Z : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  [IsLocallyNoetherian Z] {n : ℤ}

/-- The Chow group of dimension `n` with rational coefficients. -/
abbrev RationalChowGroup (X : Scheme.{u}) [IsLocallyNoetherian X] (n : ℤ) :=
  ℚ ⊗[ℤ] ChowGroup X n

/-- The canonical map from integral to rational Chow classes. -/
noncomputable def ChowGroup.toRational : ChowGroup X n →ₗ[ℤ] RationalChowGroup X n :=
  TensorProduct.mk ℤ ℚ (ChowGroup X n) 1

/-- Rationalization tensors an integral Chow class with one. -/
theorem ChowGroup.toRational_apply (x : ChowGroup X n) :
    toRational x = (1 : ℚ) ⊗ₜ[ℤ] x := by
  rw [toRational, TensorProduct.mk_apply]

namespace RationalChowGroup

/-- The rational class of an integral cycle. -/
noncomputable def cycleClass : cyclesOfDimension X n →ₗ[ℤ] RationalChowGroup X n :=
  ChowGroup.toRational.comp Chow.cycleClass.toIntLinearMap

/-- Taking the integral class and then rationalizing gives the rational class of a cycle. -/
@[simp]
theorem _root_.TauCeti.AlgebraicGeometry.Chow.ChowGroup.toRational_cycleClass
    (α : cyclesOfDimension X n) :
    ChowGroup.toRational (Chow.cycleClass α) = RationalChowGroup.cycleClass α := by
  rw [RationalChowGroup.cycleClass, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap]

/-- An integral cycle has zero rational class exactly when some positive multiple
is rationally equivalent to zero. -/
theorem cycleClass_eq_zero_iff (α : cyclesOfDimension X n) :
    cycleClass α = 0 ↔ ∃ d : ℕ, 0 < d ∧ d • α ∈ RatEquiv X n := by
  rw [← ChowGroup.toRational_cycleClass, ChowGroup.toRational_apply,
    one_tmul_eq_zero_iff_isOfFinAddOrder, isOfFinAddOrder_iff_nsmul_eq_zero]
  simp only [← map_nsmul, Chow.cycleClass_eq_zero_iff]

/-- Integral cycle classes span the rational Chow group. -/
theorem span_range_cycleClass :
    Submodule.span ℚ (Set.range (cycleClass : cyclesOfDimension X n → RationalChowGroup X n)) =
      ⊤ := by
  rw [show (cycleClass : cyclesOfDimension X n → RationalChowGroup X n) =
    fun α ↦ (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass α from funext fun α ↦ by
      rw [← ChowGroup.toRational_cycleClass, ChowGroup.toRational_apply]]
  exact span_one_tmul_eq_top (R := ℤ) (X := Chow.cycleClass) (by
    rw [Set.range_eq_univ.mpr Chow.cycleClass_surjective, Submodule.span_univ])

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [Z.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]

/-- Proper pushforward on rational Chow groups is the scalar extension of the integral map. -/
noncomputable def properPushforward (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f] :
    RationalChowGroup X n →ₗ[ℚ] RationalChowGroup Y n :=
  (ChowGroup.properPushforward k f).toIntLinearMap.baseChange ℚ

/-- Proper pushforward commutes with rationalization of an arbitrary integral class. -/
@[simp]
theorem properPushforward_toRational (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f]
    (x : ChowGroup X n) :
    properPushforward k f (ChowGroup.toRational x) =
      ChowGroup.toRational (ChowGroup.properPushforward k f x) := by
  rw [properPushforward, ChowGroup.toRational_apply, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap, ChowGroup.toRational_apply]

/-- Proper pushforward sends the rational class of a cycle to the rational class of its
residue-degree-weighted pushforward. -/
@[simp]
theorem properPushforward_cycleClass (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f]
    (α : cyclesOfDimension X n) :
    properPushforward k f (cycleClass α) = cycleClass (cyclesMap k f α) := by
  rw [← ChowGroup.toRational_cycleClass, properPushforward_toRational,
    ChowGroup.properPushforward_cycleClass, ChowGroup.toRational_cycleClass]

/-- Proper pushforward along the identity fixes every rational class. -/
@[simp]
theorem properPushforward_id :
    properPushforward k (𝟙 X) (n := n) = LinearMap.id := by
  rw [properPushforward, ChowGroup.properPushforward_id, AddMonoidHom.toIntLinearMap_id,
    LinearMap.baseChange_id]

/-- Proper pushforward on rational Chow groups respects composition. -/
theorem properPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] [IsProper f] [IsProper g] :
    properPushforward k (f ≫ g) (n := n) =
      (properPushforward k g).comp (properPushforward k f) := by
  rw [properPushforward, ChowGroup.properPushforward_comp, AddMonoidHom.toIntLinearMap_comp,
    LinearMap.baseChange_comp, properPushforward, properPushforward]

end RationalChowGroup

end TauCeti.AlgebraicGeometry.Chow
