/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight

/-!
# The stabilizer of a line in the standard representation of `GL₂`

Let `μ(t) = diag(1, t)` in `GL₂`, with basis `e₀, e₁` of the standard representation. For the
opposite cocharacter `μ⁻¹` the weights are `0` and `-1`, so the step `F⁰` of its weight filtration
is the line spanned by `e₀`. The dynamic parabolic `P(μ⁻¹)` is the stabilizer of this filtration,
the group of upper triangular matrices. The upper unipotent matrix `u = [[1, 1], [0, 1]]` lies in
`P(μ⁻¹)`, since `μ(t)⁻¹ u μ(t) = [[1, t], [0, 1]]`, and not in `P(μ)`.

This fixes the signs in the parabolic of a Hodge filtration. If `μ` acts on the Hodge pieces of
index `p` with weight `-p`, then the Hodge filtration is the weight filtration of `μ⁻¹`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Flag varieties*, pp. 23–24, for the
  stabilizer of a flag as a parabolic subgroup of `GL(V)`.
-/

public section

open Matrix WithConv
open TauCeti.Cocharacter TauCeti.GeneralLinear

namespace TauCeti.Examples

universe u

variable {R : Type u} [CommRing R]

attribute [local instance] standardComodule

private theorem oppositeCocharacter_weightCocharacter_zero_one :
    (weightCocharacter (R := R) ![0, 1]).oppositeCocharacter = weightCocharacter ![0, -1] := by
  simp

/-- The step `F⁰` of the weight filtration of `μ⁻¹` is the line spanned by the first basis
vector. -/
theorem weightFiltration_oppositeCocharacter_weightCocharacter_zero :
    (weightCocharacter (R := R) ![0, 1]).oppositeCocharacter.weightFiltration (Fin 2 → R) 0 =
      Submodule.span R {Pi.single 0 1} := by
  have h : {i : Fin 2 | (0 : ℤ) ≤ ![0, -1] i} = {0} := by
    ext i
    fin_cases i <;> simp
  rw [oppositeCocharacter_weightCocharacter_zero_one, weightFiltration_weightCocharacter, h,
    Set.image_singleton]

variable {A : Type*} [CommRing A] [Algebra R A]

/-- A point of `GL₂` preserves the weight filtration of `μ⁻¹` on the standard representation
exactly when its matrix is upper triangular. -/
theorem forall_mapsTo_baseChange_weightFiltration_oppositeCocharacter_weightCocharacter_iff
    (g : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] A)) :
    (∀ a, Set.MapsTo (Comodule.endOfPoint (Fin 2 → R) g.ofConv)
      (((weightCocharacter (R := R) ![0, 1]).oppositeCocharacter.weightFiltration
        (Fin 2 → R) a).baseChange A)
      (((weightCocharacter (R := R) ![0, 1]).oppositeCocharacter.weightFiltration
        (Fin 2 → R) a).baseChange A)) ↔
      (pointsMulEquiv 2 g).val 1 0 = 0 := by
  rw [← (isFaithful_standardComodule R 2).mem_parabolic_iff_mapsTo_baseChange_weightFiltration,
    oppositeCocharacter_weightCocharacter_zero_one, Dynamic.mem_parabolic_weightCocharacter_iff]
  simp [Matrix.BlockTriangular, Fin.forall_fin_two, -pointsMulEquiv_apply]

/-- The matrix `u = [[1, 1], [0, 1]]` lies in `P(μ⁻¹)` and not in `P(μ)`. -/
theorem mem_parabolic_oppositeCocharacter_and_notMem_parabolic [Nontrivial A]
    (u : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] A))
    (hu : (pointsMulEquiv 2 u).val = !![1, 1; 0, 1]) :
    u ∈ parabolic A (weightCocharacter (R := R) ![0, 1]).oppositeCocharacter ∧
      u ∉ parabolic A (weightCocharacter (R := R) ![0, 1]) := by
  rw [oppositeCocharacter_weightCocharacter_zero_one, Dynamic.mem_parabolic_weightCocharacter_iff,
    Dynamic.mem_parabolic_weightCocharacter_iff, hu]
  simp [Matrix.BlockTriangular, Fin.forall_fin_two]

end TauCeti.Examples
