/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic

/-!
# The Tate module over a separably closed field

The Tate module `T_ℓ A` of an abelian variety `A` over a field `K` is formed from the points of
`A` over the separable closure of `K`. When `K` is separably closed, for instance `K = ℂ`, the
separable closure is `K` itself, so `A(K) ≃ A(K^sep)` and `T_ℓ A` is the Tate module of the group
`A(K)` of rational points. Both identifications are natural in `A`.

## Main definitions

* `AbelianVariety.geometricPointsEquiv`: the isomorphism `A(K) ≃ A(K^sep)`.
* `AbelianVariety.tateModulePointsEquiv`: the `ℤ_ℓ`-linear isomorphism `T_ℓ (A(K)) ≃ T_ℓ A`.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] [IsSepClosed K] (A : AbelianVariety K) {B : AbelianVariety K}

/-- **The geometric points over a separably closed field** `K` are the rational points: the
isomorphism `A(K) ≃ A(K^sep)` given by extension of scalars. -/
noncomputable def geometricPointsEquiv : A.Points K ≃+ A.Points (SeparableClosure K) :=
  Points.mapEquiv (AlgEquiv.ofBijective (Algebra.ofId K (SeparableClosure K))
    (IsSepClosed.algebraMap_bijective K (SeparableClosure K)))

/-- The identification of rational and geometric points is extension of scalars. -/
@[simp]
theorem geometricPointsEquiv_apply (P : A.Points K) :
    A.geometricPointsEquiv P = Points.map (Algebra.ofId K (SeparableClosure K)) P :=
  (Points.mapEquiv_apply _ P).trans (Points.map_congr (fun _ ↦ rfl) P)

/-- The identification of rational and geometric points is natural in the abelian variety. -/
theorem geometricPointsEquiv_mapHom (f : A ⟶ B) (P : A.Points K) :
    B.geometricPointsEquiv (Points.mapHom K f P) =
      Points.mapHom (SeparableClosure K) f (A.geometricPointsEquiv P) := by
  rw [geometricPointsEquiv_apply, geometricPointsEquiv_apply, Points.map_mapHom]

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The Tate module over a separably closed field** `K` is that of the group of rational points:
the `ℤ_ℓ`-linear isomorphism `T_ℓ (A(K)) ≃ T_ℓ A`. -/
noncomputable def tateModulePointsEquiv : TateModule ℓ (A.Points K) ≃ₗ[ℤ_[ℓ]] A.tateModule ℓ :=
  TateModule.mapLinearEquiv A.geometricPointsEquiv

/-- On the `n`-th torsion level, `tateModulePointsEquiv` is the identification of rational and
geometric points. -/
@[simp]
theorem coe_proj_tateModulePointsEquiv (x : TateModule ℓ (A.Points K)) (n : ℕ) :
    (TateModule.proj n (A.tateModulePointsEquiv ℓ x) : A.Points (SeparableClosure K)) =
      A.geometricPointsEquiv (TateModule.proj n x : A.Points K) := by
  rw [tateModulePointsEquiv, TateModule.mapLinearEquiv_apply, TateModule.proj_map,
    TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom]

/-- The identification `T_ℓ (A(K)) ≃ T_ℓ A` is natural in the abelian variety. -/
theorem tateModulePointsEquiv_mapLinearMap (f : A ⟶ B) (x : TateModule ℓ (A.Points K)) :
    B.tateModulePointsEquiv ℓ (TateModule.mapLinearMap (Points.mapHom K f) x) =
      tateMap ℓ f (A.tateModulePointsEquiv ℓ x) :=
  TateModule.ext fun n ↦ Subtype.ext <| Additive.toMul.injective <| by
    rw [coe_proj_tateMap, coe_proj_tateModulePointsEquiv, coe_proj_tateModulePointsEquiv,
      TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
      geometricPointsEquiv_mapHom, Points.toMul_mapHom]

end TauCeti.AlgebraicGeometry.AbelianVariety
