/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.HomOfBaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Galois
public import TauCeti.RepresentationTheory.QuadraticTwist.Basic

/-!
# The Tate module of a quadratic twist of an abelian variety

Let `A` and `B` be abelian varieties over a field `K`, and let `L / K` be a normal extension with an
embedding of `L` in the separable closure of `K`. A homomorphism `f : A_L ⟶ B_L`, which need not be
defined over `K`, induces a `ℤ_ℓ`-linear map `T_ℓ A → T_ℓ B`
(`AbelianVariety.tateMapOfBaseChange`). It is functorial in `f`, and it intertwines the action of
`σ ∈ G_K` up to conjugation: `σ ∘ T_ℓ f = T_ℓ (σ|_L • f) ∘ σ`
(`AbelianVariety.tateModuleGaloisRepresentation_tateMapOfBaseChange`).

Suppose that `B` is the twist of `A` by an involution `w` of `A` along a sign character `δ` of
`Gal(L / K)`: there is an isomorphism `φ : B_L ≅ A_L` with `g • φ = φ` if `δ g = 1`, and
`g • φ = w ∘ φ` otherwise. Then `T_ℓ φ` identifies `T_ℓ B` with the quadratic twist of the
Galois representation `T_ℓ A` by the involution `T_ℓ w` along `δ`, in which `σ` acts by
`(T_ℓ w) ^ e(σ) ∘ σ` with `δ (σ|_L) = (-1) ^ e(σ)`
(`AbelianVariety.tateModuleQuadraticTwistEquiv`).

There is no condition on the prime `ℓ`.

## Main definitions

* `AbelianVariety.tateMapOfBaseChange`: the map of Tate modules of a homomorphism over `L`.
* `AbelianVariety.tateModuleQuadraticTwistEquiv`: the Tate module of a quadratic twist.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter III, §1.
* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] {A B C : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
  [Algebra L (SeparableClosure K)] [IsScalarTower K L (SeparableClosure K)]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-! ### Homomorphisms defined over an extension -/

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

/-! ### Quadratic twists -/

section QuadraticTwist

variable {w : A ⟶ A} (hw : w ≫ w = 𝟙 A)

include hw in
/-- An involution of an abelian variety induces an involution of its Tate module. -/
theorem tateMap_mul_self_of_comp_self : tateMap ℓ w * tateMap ℓ w = 1 := by
  rw [Module.End.mul_eq_comp, ← tateMap_comp, hw, tateMap_id, Module.End.one_eq_id]

/-- The Galois action commutes with the endomorphisms of the Tate module defined over `K`. -/
theorem commute_tateModuleGaloisRepresentation_tateMap (w : A ⟶ A) (σ : AbsoluteGaloisGroup K) :
    Commute (A.tateModuleGaloisRepresentation ℓ σ) (tateMap ℓ w) :=
  LinearMap.ext fun x ↦ (tateMap_tateModuleGaloisRepresentation ℓ w σ x).symm

variable [Normal K L] (δ : Gal(L/K) →* ℤˣ) (φ : B.baseChange L ≅ A.baseChange L)
  (hφ : ∀ g : Gal(L/K), g • φ.hom = φ.hom ≫ Hom.baseChange (if δ g = 1 then 𝟙 A else w) L)

/-- **The Tate module of a quadratic twist of an abelian variety.** Let `w` be an involution of `A`
and `δ` a sign character of `Gal(L / K)`, and let `φ : B_L ≅ A_L` satisfy `g • φ = φ` if `δ g = 1`
and `g • φ = w ∘ φ` otherwise. Then `T_ℓ φ` identifies the Galois representation `T_ℓ B` with the
quadratic twist of `T_ℓ A` by `T_ℓ w` along `δ`. -/
noncomputable def tateModuleQuadraticTwistEquiv :
    (B.tateModuleGaloisRepresentation ℓ).Equiv
      ((A.tateModuleGaloisRepresentation ℓ).quadraticTwist (tateMap ℓ w)
        (tateMap_mul_self_of_comp_self ℓ hw) (δ.comp (AlgEquiv.restrictNormalHom L))
        (commute_tateModuleGaloisRepresentation_tateMap ℓ w)) :=
  .mk (.ofLinearMap (tateMapOfBaseChange ℓ φ.hom) (tateMapOfBaseChange ℓ φ.inv)
    (by rw [← tateMapOfBaseChange_comp, Iso.inv_hom_id, tateMapOfBaseChange_id])
    (by rw [← tateMapOfBaseChange_comp, Iso.hom_inv_id, tateMapOfBaseChange_id])) fun σ ↦ by
    have hww (y : A.tateModule ℓ) : tateMap ℓ w (tateMap ℓ w y) = y :=
      DFunLike.congr_fun (tateMap_mul_self_of_comp_self ℓ hw) y
    refine LinearMap.ext fun x ↦ ?_
    have h := tateModuleGaloisRepresentation_tateMapOfBaseChange ℓ σ φ.hom x
    rw [hφ, tateMapOfBaseChange_comp, tateMapOfBaseChange_baseChange] at h
    rw [Representation.quadraticTwist_apply]
    split_ifs at h ⊢ with hσ <;> simp_all

/-- The equivalence `tateModuleQuadraticTwistEquiv` is the map `T_ℓ φ`. -/
@[simp]
theorem tateModuleQuadraticTwistEquiv_apply (x : B.tateModule ℓ) :
    tateModuleQuadraticTwistEquiv ℓ hw δ φ hφ x = tateMapOfBaseChange ℓ φ.hom x :=
  (rfl)

/-- The inverse of `tateModuleQuadraticTwistEquiv` is the map `T_ℓ φ⁻¹`. -/
@[simp]
theorem tateModuleQuadraticTwistEquiv_symm_apply (x : A.tateModule ℓ) :
    (tateModuleQuadraticTwistEquiv ℓ hw δ φ hφ).symm x = tateMapOfBaseChange ℓ φ.inv x :=
  (rfl)

end QuadraticTwist

end TauCeti.AlgebraicGeometry.AbelianVariety
