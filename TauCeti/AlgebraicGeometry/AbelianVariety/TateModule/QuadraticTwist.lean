/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.HomOfBaseChange
public import TauCeti.RepresentationTheory.QuadraticTwist.Basic

/-!
# The Tate module of a quadratic twist of an abelian variety

Let `A` and `B` be abelian varieties over a field `K`, and let `L / K` be a normal extension with an
embedding of `L` in the separable closure of `K`. Suppose that `B` is the twist of `A` by an
involution `w` of `A` along a sign character `δ` of `Gal(L / K)`: there is an isomorphism
`φ : B_L ≅ A_L` with `g • φ = φ` if `δ g = 1`, and `g • φ = w ∘ φ` otherwise. Then `T_ℓ φ`
(`AbelianVariety.tateMapOfBaseChange`) identifies `T_ℓ B` with the quadratic twist of the Galois
representation `T_ℓ A` by the involution `T_ℓ w` along `δ`, in which `σ` acts by
`(T_ℓ w) ^ e(σ) ∘ σ` with `δ (σ|_L) = (-1) ^ e(σ)`
(`AbelianVariety.tateModuleQuadraticTwistEquiv`).

There is no condition on the prime `ℓ`.

## Main definitions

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

variable {K : Type u} [Field K] {A B : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
  [Algebra L (SeparableClosure K)] [IsScalarTower K L (SeparableClosure K)]
  (ℓ : ℕ) [Fact ℓ.Prime]

variable [Normal K L] {w : A ⟶ A} (hw : w ≫ w = 𝟙 A) (δ : Gal(L/K) →* ℤˣ)
  (φ : B.baseChange L ≅ A.baseChange L)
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

end TauCeti.AlgebraicGeometry.AbelianVariety
