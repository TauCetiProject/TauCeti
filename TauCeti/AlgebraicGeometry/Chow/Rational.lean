/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward
public import Mathlib.LinearAlgebra.TensorProduct.Tower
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
under Apache 2.0. Here we extend scalars on the quotient, so the construction also applies
when locally finite families of coefficients have no common denominator.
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

namespace RationalChowGroup

/-- The rational class of an integral cycle. -/
noncomputable def cycleClass : cyclesOfDimension X n →ₗ[ℤ] RationalChowGroup X n :=
  ChowGroup.toRational.comp Chow.cycleClass.toIntLinearMap

/-- An integral cycle has zero rational class exactly when some positive multiple
is rationally equivalent to zero. -/
theorem cycleClass_eq_zero_iff (α : cyclesOfDimension X n) :
    cycleClass α = 0 ↔ ∃ d : ℕ, 0 < d ∧ d • α ∈ RatEquiv X n := by
  change (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass α = 0 ↔ _
  rw [one_tmul_eq_zero_iff_isOfFinAddOrder, isOfFinAddOrder_iff_nsmul_eq_zero]
  simp only [← map_nsmul, Chow.cycleClass_eq_zero_iff]

/-- Integral cycle classes span the rational Chow group. -/
theorem span_range_cycleClass :
    Submodule.span ℚ (Set.range (cycleClass : cyclesOfDimension X n → RationalChowGroup X n)) =
      ⊤ := by
  exact span_one_tmul_eq_top (R := ℤ) (X := Chow.cycleClass) (by
    rw [Set.range_eq_univ.mpr Chow.cycleClass_surjective, Submodule.span_univ])

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [Z.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]

/-- Proper pushforward on rational Chow groups is the scalar extension of the integral map. -/
noncomputable def properPushforward (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f] :
    RationalChowGroup X n →ₗ[ℚ] RationalChowGroup Y n :=
  (ChowGroup.properPushforward k f).toIntLinearMap.baseChange ℚ

/-- Proper pushforward sends the rational class of a cycle to the rational class of its
residue-degree-weighted pushforward. -/
@[simp]
theorem properPushforward_cycleClass (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f]
    (α : cyclesOfDimension X n) :
    properPushforward k f (cycleClass α) = cycleClass (cyclesMap k f α) := by
  change (1 : ℚ) ⊗ₜ[ℤ] ChowGroup.properPushforward k f (Chow.cycleClass α) =
    (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass (cyclesMap k f α)
  rw [ChowGroup.properPushforward_cycleClass]

/-- Proper pushforward on rational Chow groups respects composition. -/
theorem properPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] [IsProper f] [IsProper g] :
    properPushforward k (f ≫ g) (n := n) =
      (properPushforward k g).comp (properPushforward k f) := by
  let F := (ChowGroup.properPushforward k f (n := n)).toIntLinearMap
  let G := (ChowGroup.properPushforward k g (n := n)).toIntLinearMap
  rw [properPushforward, ChowGroup.properPushforward_comp]
  exact LinearMap.baseChange_comp (A := ℚ) F G

end RationalChowGroup

end TauCeti.AlgebraicGeometry.Chow
