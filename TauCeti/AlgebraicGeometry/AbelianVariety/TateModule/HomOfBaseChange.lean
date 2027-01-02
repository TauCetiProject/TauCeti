/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.HomOfBaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Galois

/-!
# Homomorphisms defined over an extension, on Tate modules

Let `A` and `B` be abelian varieties over a field `K`, and let `L / K` be an extension with an
embedding of `L` in the separable closure of `K`. A homomorphism `f : A_L ⟶ B_L`, which need not be
defined over `K`, induces a `ℤ_ℓ`-linear map `T_ℓ A → T_ℓ B`
(`AbelianVariety.tateMapOfBaseChange`). It is functorial in `f`. For `L / K` normal it intertwines
the action of `σ ∈ G_K` up to conjugation: `σ ∘ T_ℓ f = T_ℓ (σ|_L • f) ∘ σ`
(`AbelianVariety.tateModuleGaloisRepresentation_tateMapOfBaseChange`).

## Main definitions

* `AbelianVariety.tateMapOfBaseChange`: the map of Tate modules of a homomorphism over `L`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter III, §1.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] {A B C : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
  [Algebra L (SeparableClosure K)] [IsScalarTower K L (SeparableClosure K)]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The map of Tate modules of a homomorphism defined over `L`**, for an extension `L / K`
embedded in the separable closure of `K`. -/
noncomputable def tateMapOfBaseChange (f : A.baseChange L ⟶ B.baseChange L) :
    A.tateModule ℓ →ₗ[ℤ_[ℓ]] B.tateModule ℓ :=
  TateModule.mapLinearMap (Points.mapHomOfBaseChange _ f)

/-- On the `n`-th torsion level, `tateMapOfBaseChange f` is the map of `f` on points. -/
@[simp]
theorem coe_proj_tateMapOfBaseChange (f : A.baseChange L ⟶ B.baseChange L) (x : A.tateModule ℓ)
    (n : ℕ) :
    (TateModule.proj n (tateMapOfBaseChange ℓ f x) : B.Points (SeparableClosure K)) =
      Points.mapHomOfBaseChange _ f (TateModule.proj n x : A.Points (SeparableClosure K)) := by
  rw [tateMapOfBaseChange, TateModule.mapLinearMap_apply, TateModule.proj_map,
    TateModule.levelMap_apply]

/-- The identity induces the identity of the Tate module. -/
@[simp]
theorem tateMapOfBaseChange_id :
    tateMapOfBaseChange ℓ (𝟙 (A.baseChange L)) = LinearMap.id := by
  rw [tateMapOfBaseChange, Points.mapHomOfBaseChange_id, TateModule.mapLinearMap_id]

/-- The map of Tate modules is functorial in the homomorphism over `L`. -/
@[simp]
theorem tateMapOfBaseChange_comp (f : A.baseChange L ⟶ B.baseChange L)
    (g : B.baseChange L ⟶ C.baseChange L) :
    tateMapOfBaseChange ℓ (f ≫ g) = tateMapOfBaseChange ℓ g ∘ₗ tateMapOfBaseChange ℓ f := by
  rw [tateMapOfBaseChange, Points.mapHomOfBaseChange_comp,
    AddMonoidHom.tateModuleMapLinearMap_comp, tateMapOfBaseChange, tateMapOfBaseChange]

/-- For a homomorphism defined over `K`, the map of Tate modules is the usual one. -/
@[simp]
theorem tateMapOfBaseChange_baseChange (f : A ⟶ B) :
    tateMapOfBaseChange ℓ (Hom.baseChange f L) = tateMap ℓ f :=
  LinearMap.ext fun x ↦ by
    rw [tateMapOfBaseChange, Points.mapHomOfBaseChange_baseChange, TateModule.mapLinearMap_apply,
      tateMap_apply]

/-- **The Galois action and homomorphisms defined over `L`.** For `L / K` normal and `σ ∈ G_K` with
restriction `g` to `L`, the action of `σ` carries `T_ℓ f` to `T_ℓ (g • f)`. -/
theorem tateModuleGaloisRepresentation_tateMapOfBaseChange [Normal K L]
    (σ : AbsoluteGaloisGroup K) (f : A.baseChange L ⟶ B.baseChange L) (x : A.tateModule ℓ) :
    B.tateModuleGaloisRepresentation ℓ σ (tateMapOfBaseChange ℓ f x) =
      tateMapOfBaseChange ℓ (AlgEquiv.restrictNormalHom L σ • f)
        (A.tateModuleGaloisRepresentation ℓ σ x) := by
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  simp only [tateModuleGaloisRepresentation_apply, TateModule.proj_map, TateModule.levelMap_apply,
    coe_proj_tateMapOfBaseChange]
  exact Points.map_mapHomOfBaseChange _ _ (fun a ↦ (σ.restrictNormal_commutes L a).symm) f _

end TauCeti.AlgebraicGeometry.AbelianVariety
