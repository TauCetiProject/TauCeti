/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Galois
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic

/-!
# Galois action on the Tate module of an abelian variety

The absolute Galois group acts on each level of the integral Tate module by precomposition
with the spectrum of an automorphism of the separable closure. The action is jointly continuous
for the Krull and inverse-limit topologies, so it is a continuous representation
(`AbelianVariety.tateModuleContinuousRep`), and homomorphisms of abelian varieties intertwine it.

## References

* J. S. Milne, *Abelian Varieties* (2022), Remark 8.4.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Over

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

variable (A) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The absolute Galois representation on the integral `ℓ`-adic Tate module. -/
noncomputable def tateModuleGaloisRepresentation :
    Representation ℤ_[ℓ] (AbsoluteGaloisGroup K) (A.tateModule ℓ) where
  toFun σ := TateModule.mapLinearMap (Points.map σ.toAlgHom)
  map_one' := LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext <| by
    apply Additive.toMul.injective
    simp only [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
      Points.toMul_map_algEquiv, one_smul, one_apply_eq_self]
  map_mul' σ τ := LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext <| by
    apply Additive.toMul.injective
    simp only [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
      mul_apply_eq_comp, Points.toMul_map_algEquiv, mul_smul]

variable {A}

/-- The Galois representation acts by the induced map on separable-closure points. -/
theorem tateModuleGaloisRepresentation_apply (σ : AbsoluteGaloisGroup K) (x : A.tateModule ℓ) :
    A.tateModuleGaloisRepresentation ℓ σ x = TateModule.map (Points.map σ.toAlgHom) x :=
  TateModule.mapLinearMap_apply _ x

/-- On the `n`-th torsion level the Galois representation acts on the geometric point. -/
@[simp]
theorem coe_proj_tateModuleGaloisRepresentation
    (σ : AbsoluteGaloisGroup K) (x : A.tateModule ℓ) (n : ℕ) :
    (TateModule.proj n (A.tateModuleGaloisRepresentation ℓ σ x) :
        A.Points (SeparableClosure K)).toMul =
      σ • (TateModule.proj n x : A.Points (SeparableClosure K)).toMul := by
  simp only [tateModuleGaloisRepresentation_apply, TateModule.proj_map, TateModule.levelMap_apply,
    Points.toMul_map_algEquiv]

/-- The Galois action on the Tate module is jointly continuous. -/
theorem continuous_tateModuleGaloisRepresentation_apply (A : AbelianVariety K) :
    Continuous fun q : AbsoluteGaloisGroup K × A.tateModule ℓ ↦
      A.tateModuleGaloisRepresentation ℓ q.1 q.2 := by
  refine (TateModule.continuous_map_apply (p := ℓ) (f := fun σ : AbsoluteGaloisGroup K ↦
    Points.map (A := A) σ.toAlgHom) ?_).congr ?_
  · intro n x
    refine IsLocallyConstant.desc _ Additive.toMul ?_ Additive.toMul.injective
    simp only [Function.comp_def, Points.toMul_map_algEquiv]
    exact Over.isLocallyConstant_pointGaloisAction A.toOver
      (x : A.Points (SeparableClosure K)).toMul
  · intro q
    exact (TateModule.mapLinearMap_apply (p := ℓ) (Points.map q.1.toAlgHom) q.2).symm

/-- The absolute Galois representation on the integral `ℓ`-adic Tate module, as a continuous
representation. -/
noncomputable def tateModuleContinuousRep (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] :
    ContinuousRep (AbsoluteGaloisGroup K) ℤ_[ℓ] (A.tateModule ℓ) where
  toRepresentation := A.tateModuleGaloisRepresentation ℓ
  continuous_action := continuous_tateModuleGaloisRepresentation_apply ℓ A

/-- Forgetting continuity recovers the Galois representation on the Tate module. -/
@[simp]
theorem toRepresentation_tateModuleContinuousRep (A : AbelianVariety K) :
    (A.tateModuleContinuousRep ℓ).toRepresentation = A.tateModuleGaloisRepresentation ℓ :=
  (rfl)

/-- The operators of the continuous representation are those of the Galois representation. -/
@[simp]
theorem tateModuleContinuousRep_apply (A : AbelianVariety K) (σ : AbsoluteGaloisGroup K) :
    A.tateModuleContinuousRep ℓ σ = A.tateModuleGaloisRepresentation ℓ σ := by
  rw [← toRepresentation_tateModuleContinuousRep, ContinuousRep.coe_toRepresentation]

/-- The map induced by a homomorphism of abelian varieties is Galois-equivariant. -/
theorem tateMap_tateModuleGaloisRepresentation (f : A ⟶ B)
    (σ : AbsoluteGaloisGroup K) (x : A.tateModule ℓ) :
    tateMap ℓ f (A.tateModuleGaloisRepresentation ℓ σ x) =
      B.tateModuleGaloisRepresentation ℓ σ (tateMap ℓ f x) := by
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  apply Additive.toMul.injective
  simp only [coe_proj_tateMap, coe_proj_tateModuleGaloisRepresentation,
    Over.pointGaloisAction_smul_comp]

/-- The Galois action commutes with the endomorphisms of the Tate module defined over `K`. -/
theorem commute_tateModuleGaloisRepresentation_tateMap (f : A ⟶ A) (σ : AbsoluteGaloisGroup K) :
    Commute (A.tateModuleGaloisRepresentation ℓ σ) (tateMap ℓ f) :=
  LinearMap.ext fun x ↦ (tateMap_tateModuleGaloisRepresentation ℓ f σ x).symm

end TauCeti.AlgebraicGeometry.AbelianVariety
