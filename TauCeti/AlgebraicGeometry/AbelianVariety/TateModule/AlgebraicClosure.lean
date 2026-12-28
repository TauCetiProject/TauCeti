/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Galois

/-!
# Tate modules computed over the algebraic closure

Over a perfect field the geometric points in the definition of the Tate module can be
taken over the algebraic closure. The linear equivalence `tateModuleAlgebraicClosureEquiv`
commutes with homomorphisms and takes the absolute Galois action to the action of the
unique extension of each automorphism. It compares the actual inverse limits, with no
choice of bases and no condition on the characteristic.

As in `AbelianVariety.tateModulePointsEquiv` for separably closed fields, the construction
uses `TateModule.mapLinearEquiv`. Here the map on each torsion level is precisely the
restriction of `AbelianVariety.algebraicClosurePointsEquiv`.
-/

public section

open CategoryTheory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] [PerfectField K] (A : AbelianVariety K)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The integral Tate module computed using algebraic-closure points. -/
noncomputable def tateModuleAlgebraicClosureEquiv :
    A.tateModule ℓ ≃ₗ[ℤ_[ℓ]] TateModule ℓ (A.Points (AlgebraicClosure K)) :=
  TateModule.mapLinearEquiv A.algebraicClosurePointsEquiv

variable {A} {B : AbelianVariety K}

/-- At level `n` the comparison is restriction to `ℓ ^ n`-torsion. -/
@[simp]
theorem proj_tateModuleAlgebraicClosureEquiv (x : A.tateModule ℓ) (n : ℕ) :
    TateModule.proj n (A.tateModuleAlgebraicClosureEquiv ℓ x) =
      A.algebraicClosurePointsEquiv.torsionByCongr (↑(ℓ ^ n : ℕ)) (TateModule.proj n x) := by
  apply Subtype.ext
  rw [tateModuleAlgebraicClosureEquiv, TateModule.mapLinearEquiv_apply, TateModule.proj_map,
    TateModule.levelMap_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.torsionByCongr_apply_coe]

/-- The inverse comparison restricts to the inverse on each torsion level. -/
@[simp]
theorem proj_tateModuleAlgebraicClosureEquiv_symm
    (x : TateModule ℓ (A.Points (AlgebraicClosure K))) (n : ℕ) :
    TateModule.proj n ((A.tateModuleAlgebraicClosureEquiv ℓ).symm x) =
      (A.algebraicClosurePointsEquiv.torsionByCongr (↑(ℓ ^ n : ℕ))).symm
        (TateModule.proj n x) := by
  rw [AddEquiv.eq_symm_apply, ← proj_tateModuleAlgebraicClosureEquiv,
    LinearEquiv.apply_symm_apply]

/-- The change of closure commutes with the Tate map of any homomorphism. -/
theorem tateModuleAlgebraicClosureEquiv_tateMap (f : A ⟶ B) (x : A.tateModule ℓ) :
    B.tateModuleAlgebraicClosureEquiv ℓ (tateMap ℓ f x) =
      TateModule.mapLinearMap (Points.mapHom (AlgebraicClosure K) f)
        (A.tateModuleAlgebraicClosureEquiv ℓ x) := by
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  have h : (TateModule.proj n (tateMap ℓ f x) : B.Points (SeparableClosure K)) =
      Points.mapHom (SeparableClosure K) f (TateModule.proj n x) :=
    Additive.toMul.injective ((coe_proj_tateMap ℓ f x n).trans (Points.toMul_mapHom f _).symm)
  simp only [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
    proj_tateModuleAlgebraicClosureEquiv, AddEquiv.torsionByCongr_apply_coe, h,
    algebraicClosurePointsEquiv_mapHom]

/-- The action on algebraic-closure points is through the unique extension of the
automorphism of the separable closure. -/
theorem tateModuleAlgebraicClosureEquiv_galois (σ : AbsoluteGaloisGroup K) (x : A.tateModule ℓ) :
    A.tateModuleAlgebraicClosureEquiv ℓ (A.tateModuleGaloisRepresentation ℓ σ x) =
      TateModule.mapLinearMap (Points.map (AlgEquiv.toAlgHom (A₁ := AlgebraicClosure K)
        ((absoluteGaloisGroupRestrictEquiv K).symm σ)))
        (A.tateModuleAlgebraicClosureEquiv ℓ x) := by
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  have h : (TateModule.proj n (A.tateModuleGaloisRepresentation ℓ σ x) :
      A.Points (SeparableClosure K)) = Points.map σ.toAlgHom (TateModule.proj n x) :=
    Additive.toMul.injective ((coe_proj_tateModuleGaloisRepresentation ℓ σ x n).trans
      (Points.toMul_map_algEquiv σ _).symm)
  simp only [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
    proj_tateModuleAlgebraicClosureEquiv, AddEquiv.torsionByCongr_apply_coe, h,
    algebraicClosurePointsEquiv_apply, Points.map_separableClosure_val_map]

end TauCeti.AlgebraicGeometry.AbelianVariety
