/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.TateModule

/-!
# Tests for the torsion and the Tate module of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ` with period lattice `Λ`.

* For `n = 1` the group `A(ℂ)[1] ≃ Λ / Λ` is zero.
* Multiplication by `ℓ` from `A(ℂ)[ℓʳ⁺¹]` to `A(ℂ)[ℓʳ]` is the reduction of lattice classes modulo
  `ℓʳ`: if `x` is the point of the period `l`, so is `ℓ x`.
* Multiplication by two on `A` acts on `ℤ_ℓ ⊗ Λ` as multiplication by two.
* In relative dimension zero, `Λ = 0` and the Tate module vanishes.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry
open scoped TensorProduct Pointwise

namespace TauCeti.Examples.AbelianScheme

variable (A : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of ℂ)))

/-- The group of points killed by `1` is zero. -/
example : Subsingleton (AddSubgroup.torsionBy (A.toAbelianVariety.Points ℂ) 1) :=
  have : Subsingleton (QuotSMulTop (1 : ℤ) A.periodLattice) :=
    Submodule.Quotient.subsingleton_iff.2 (one_smul _ _)
  (A.torsionPointsEquiv one_ne_zero).toEquiv.subsingleton

/-- Multiplication by `ℓ` from `A(ℂ)[ℓʳ⁺¹]` to `A(ℂ)[ℓʳ]` reduces lattice classes modulo `ℓʳ`. -/
example {ℓ : ℤ} (hℓ : ℓ ≠ 0) (r : ℕ)
    (x : AddSubgroup.torsionBy (A.toAbelianVariety.Points ℂ) (ℓ * ℓ ^ r))
    (y : AddSubgroup.torsionBy (A.toAbelianVariety.Points ℂ) (ℓ ^ r))
    (hy : (y : A.toAbelianVariety.Points ℂ) = ℓ • (x : A.toAbelianVariety.Points ℂ))
    {l : A.periodLattice}
    (hx : A.torsionPointsEquiv (mul_ne_zero hℓ (pow_ne_zero r hℓ)) x = Submodule.Quotient.mk l) :
    A.torsionPointsEquiv (pow_ne_zero r hℓ) y = Submodule.Quotient.mk l := by
  rw [AbelianScheme.torsionPointsEquiv_eq_factor (mul_ne_zero hℓ (pow_ne_zero r hℓ)) x y hy, hx]
  exact Submodule.factor_mk _ l

/-- The endomorphism `[2]` of `A` acts on `ℤ_ℓ ⊗ Λ` as multiplication by two. -/
example (ℓ : ℕ) [Fact ℓ.Prime] (x : A.toAbelianVariety.tateModule ℓ) :
    haveI : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
    A.tateModuleEquiv ℓ (AbelianVariety.tateMap ℓ (AbelianScheme.toAbelianVarietyHom
        ((AbelianScheme.homEquivIsMonHom A A).symm ⟨A.mulBy 2, inferInstance⟩)) x) =
      (2 : ℤ) • A.tateModuleEquiv ℓ x := by
  rw [AbelianScheme.tateModuleEquiv_tateMap, AbelianScheme.periodLatticeMap_mulBy,
    LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply]

/-- In relative dimension zero the Tate module vanishes. -/
example (ℓ : ℕ) [Fact ℓ.Prime] (hA : A.relativeDimension (IsLocalRing.closedPoint ℂ) = 0) :
    Subsingleton (A.toAbelianVariety.tateModule ℓ) :=
  have : Subsingleton A.periodLattice :=
    (Submodule.subsingleton_iff_eq_bot).2 (A.periodLattice_eq_bot_iff.2 hA)
  (A.tateModuleEquiv ℓ).toEquiv.subsingleton

end TauCeti.Examples.AbelianScheme
