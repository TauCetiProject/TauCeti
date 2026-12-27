/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace

/-!
# Tests for the tangent space of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ` with exponential map `exp : T₀A → A(ℂ)` and period
lattice `Λ ⊆ T₀A`.

* The isomorphism `T₀A / Λ ≃ A(ℂ)` sends the class of `v` to `exp v`, and the double of that class
  to the square of the point `exp v`.
* The tangent map of the endomorphism `[2]` of `A` is `v ↦ 2v`.
* In relative dimension zero, `T₀A = 0` and `Λ = 0`.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.Examples.AbelianScheme

variable (A : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of ℂ)))

/-- The isomorphism `T₀A / Λ ≃ A(ℂ)` sends the class of `v` to `exp v`. -/
example (v : A.toAbelianVariety.TangentSpace) :
    A.tangentSpaceQuotientEquiv (QuotientAddGroup.mk v) = A.tangentExp v := by
  simp

/-- Doubling on `T₀A / Λ` is squaring on `A(ℂ)`. -/
example (v : A.toAbelianVariety.TangentSpace) :
    (A.tangentSpaceQuotientEquiv (QuotientAddGroup.mk ((2 : ℤ) • v))).toMul =
      (A.tangentExp v).toMul ^ (2 : ℤ) := by
  simp only [AbelianScheme.tangentSpaceQuotientEquiv_mk, map_zsmul, toMul_zsmul]

/-- The tangent map of the endomorphism `[2]` of `A` is multiplication by two. -/
example (v : A.toAbelianVariety.TangentSpace) :
    haveI : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
    AbelianVariety.tangentSpaceMap (AbelianScheme.toAbelianVarietyHom
        ((AbelianScheme.homEquivIsMonHom A A).symm ⟨A.mulBy 2, inferInstance⟩)) v =
      (2 : ℤ) • v := by
  have : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
  refine DFunLike.congr_fun (g := (2 : ℤ) • LinearMap.id)
    (AbelianScheme.linearMap_ext_tangentExp fun w ↦ ?_) v
  rw [AbelianScheme.tangentExp_tangentSpaceMap]
  simp

/-- In relative dimension zero the tangent space vanishes. -/
example (hA : A.relativeDimension (IsLocalRing.closedPoint ℂ) = 0) :
    Subsingleton A.toAbelianVariety.TangentSpace :=
  Module.finrank_zero_iff.1 (A.finrank_tangentSpace_toAbelianVariety.trans hA)

/-- In relative dimension zero the period lattice vanishes. -/
example (hA : A.relativeDimension (IsLocalRing.closedPoint ℂ) = 0) :
    A.tangentPeriodLattice = ⊥ :=
  AbelianScheme.tangentPeriodLattice_eq_bot_iff.2 hA

end TauCeti.Examples.AbelianScheme
