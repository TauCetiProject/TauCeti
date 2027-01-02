/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PointsHom
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Hom.Diagonalizable
import TauCeti.Algebra.MonoidAlgebra.MapDomain.Lift

/-!
# Galois twists of homomorphisms from a diagonalizable group

Let `L` be an algebra over `k`, let `X` be an abelian group on which `Gal(L/k)` acts through `rho`,
and let `D_X` be the diagonalizable group with character group `X`. A homomorphism
`ν : D_X → G_L` over `L` to an affine group over `k` is given by its coordinate map
`L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X`. For `X = ℤ` these are the cocharacters of `G_L`.

An automorphism `σ` of `L` over `k` twists `ν`: it acts on the coefficients and, through `rho`, on
the characters. A homomorphism `ν` also has a value `ν(d)` at each point
`d : Multiplicative X →* Lˣ` of `D_X`. The two are compatible: `σ (ν d) = (σ ν) (σ d)`. These are
the two ingredients of the conditions that define an algebraic 1-cocycle of a gerb bound by `D_X`.

If `H` is commutative, `G(L)` acts on the homomorphisms `ν` by conjugation. Both the twist and the
values are compatible with this action.

## Main definitions

* `BialgHom.galoisTwist`: the twist `σ ν` of `ν`.
* `TauCeti.GaloisPoints.ofDiagonalizable`: the homomorphism `D_X(L) → G(L)`, `d ↦ ν(d)`.

## Main results

* `BialgHom.galoisTwist_one`, `BialgHom.galoisTwist_mul`: the twists form an action.
* `BialgHom.galoisTwist_trivial`: for the trivial action on the characters this is
  `BialgHom.scalarConjCoeff`, so for a cocharacter it is `BialgHom.scalarConjCocharacter`.
* `TauCeti.GaloisPoints.smul_ofDiagonalizable`: evaluation is equivariant.
* `TauCeti.GaloisPoints.ofDiagonalizable_zpowersMulHom`: for a cocharacter, `ν(d)` is its usual
  value.
* `TauCeti.GaloisPoints.galoisTwist_smul`: the twist of a conjugate, `σ(g • ν) = σ(g) • σν`.
* `TauCeti.GaloisPoints.ofDiagonalizable_smul`: the values of a conjugate,
  `(g • ν)(d) = g ν(d) g⁻¹`.
* `TauCeti.GaloisPoints.ofDiagonalizable_smul_self`: the values of `ν` centralize `ν`.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §2.3.
-/

public section

open WithConv
open scoped TensorProduct

namespace BialgHom

variable {k L H X : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [Semiring H]
  [Bialgebra k H] [AddCommGroup X] (ν : L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X)

/-- The twist `σ ν` of a homomorphism `ν : D_X → G_L`: the automorphism `σ` acts on the
coefficients and, through `rho`, on the characters. -/
noncomputable def galoisTwist (σ : L ≃ₐ[k] L) (rho : Representation ℤ (L ≃ₐ[k] L) X) :
    L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X :=
  (AddMonoidAlgebra.domCongrBialgEquiv L L
      (AddEquiv.toMultiplicative.symm (rho.toMulAut σ))).toBialgHom.comp <|
    ν.scalarConjCoeff σ

/-- The value of the twist on the coordinate ring of `G`. -/
theorem galoisTwist_one_tmul (σ : L ≃ₐ[k] L) (rho : Representation ℤ (L ≃ₐ[k] L) X) (h : H) :
    ν.galoisTwist σ rho (1 ⊗ₜ h) =
      AddMonoidAlgebra.domCongr L L (AddEquiv.toMultiplicative.symm (rho.toMulAut σ))
        (AddMonoidAlgebra.mapRingEquiv X σ.toRingEquiv (ν (1 ⊗ₜ h))) := by
  -- The bialgebra equivalence and the algebra equivalence are the same map of the weights.
  have key (e : X ≃+ X) (y : AddMonoidAlgebra L X) :
      AddMonoidAlgebra.domCongrBialgEquiv L L e y = AddMonoidAlgebra.domCongr L L e y :=
    DFunLike.congr_fun (AddMonoidAlgebra.domCongrBialgEquiv_toAlgHom e) y
  simp [galoisTwist, key]

/-- The coefficient of the twist at a character `x` is `σ` applied to the coefficient of `ν` at
`σ⁻¹ x`. -/
@[simp]
theorem coeff_galoisTwist_one_tmul (σ : L ≃ₐ[k] L) (rho : Representation ℤ (L ≃ₐ[k] L) X)
    (h : H) (x : X) :
    (ν.galoisTwist σ rho (1 ⊗ₜ h)).coeff x = σ ((ν (1 ⊗ₜ h)).coeff (rho σ⁻¹ x)) := by
  rw [galoisTwist_one_tmul]
  simp

/-- The identity automorphism does not change `ν`. -/
@[simp]
theorem galoisTwist_one (rho : Representation ℤ (L ≃ₐ[k] L) X) : ν.galoisTwist 1 rho = ν := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  ext x
  simp

/-- A product of automorphisms twists successively. -/
theorem galoisTwist_mul (σ τ : L ≃ₐ[k] L) (rho : Representation ℤ (L ≃ₐ[k] L) X) :
    ν.galoisTwist (σ * τ) rho = (ν.galoisTwist τ rho).galoisTwist σ rho := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  ext x
  simp [mul_inv_rev]

/-- For the trivial action on the characters, the twist only acts on the coefficients. -/
@[simp]
theorem galoisTwist_trivial (σ : L ≃ₐ[k] L) :
    ν.galoisTwist σ (Representation.trivial ℤ (L ≃ₐ[k] L) X) = ν.scalarConjCoeff σ := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  ext x
  simp

/-- The twist of a composite with a homomorphism of groups over `L` is the composite of the
twists. -/
theorem galoisTwist_comp {H' : Type*} [Semiring H'] [Bialgebra k H'] (σ : L ≃ₐ[k] L)
    (rho : Representation ℤ (L ≃ₐ[k] L) X) (f : L ⊗[k] H' →ₐc[L] L ⊗[k] H) :
    (ν.comp f).galoisTwist σ rho = (ν.galoisTwist σ rho).comp (f.scalarConj σ) := by
  simp only [galoisTwist, BialgHom.scalarConjCoeff_comp, BialgHom.comp_assoc]

end BialgHom

namespace TauCeti.GaloisPoints

variable {k L H X : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [Semiring H]
  [HopfAlgebra k H] [AddCommGroup X] (ν : L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X)

/-- The homomorphism `D_X(L) → G(L)`, `d ↦ ν(d)`, of a homomorphism `ν : D_X → G_L`. -/
noncomputable def ofDiagonalizable : (Multiplicative X →* Lˣ) →* GaloisPoints k H L :=
  (equiv k H L).toMonoidHom.comp <|
    (DiagonalizableGroup.pointsHomOfBaseChange
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv L L X).toBialgHom.comp ν)
        (AlgHom.id k L)).comp
      (DiagonalizableGroup.pointsMulEquiv (R := k) (A := L)
        (G := Multiplicative X)).symm.toMonoidHom

/-- The value of the point `ν(d)` at a function `h` on `G`: evaluate `ν(1 ⊗ h)` at `d`. -/
@[simp]
theorem equiv_symm_ofDiagonalizable_apply (d : Multiplicative X →* Lˣ) (h : H) :
    ((equiv k H L).symm (ofDiagonalizable ν d)).ofConv h =
      AddMonoidAlgebra.lift L L X ((Units.coeHom L).comp d) (ν (1 ⊗ₜ h)) := by
  rw [ofDiagonalizable, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, MonoidHom.comp_apply,
    DiagonalizableGroup.pointsHomOfBaseChange_apply]
  trans MonoidAlgebra.lift L L (Multiplicative X) ((Units.coeHom L).comp d)
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv L L X (ν (1 ⊗ₜ h)))
  · rw [MonoidAlgebra.lift_apply']
    simp
  exact AddMonoidAlgebra.lift_toMultiplicative _ _

/-- **Evaluation is equivariant**: `σ (ν d) = (σ ν) (σ d)`. -/
theorem smul_ofDiagonalizable (σ : L ≃ₐ[k] L) (rho : Representation ℤ (L ≃ₐ[k] L) X)
    (d : Multiplicative X →* Lˣ) :
    σ • ofDiagonalizable ν d =
      ofDiagonalizable (ν.galoisTwist σ rho) (rho.diagonalizablePointsAction σ d) := by
  refine GaloisPoints.ext fun h ↦ ?_
  rw [equiv_symm_smul_apply, equiv_symm_ofDiagonalizable_apply,
    equiv_symm_ofDiagonalizable_apply, BialgHom.galoisTwist_one_tmul]
  generalize ν (1 ⊗ₜ h) = y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single x a => simp

/-- For a cocharacter `ν`, the value at the point of `D_ℤ` given by `z : Lˣ` is `ν(z)`. -/
@[simp]
theorem ofDiagonalizable_zpowersMulHom (l : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (z : Lˣ) :
    ofDiagonalizable l (zpowersMulHom Lˣ z) = ofCocharacter l z := by
  have hid := (TauCeti.IsScalarTower.toAlgHom_self k L).symm
  have hz : zpowersMulHom Lˣ z = zpowersHom Lˣ z := MonoidHom.ext_mint (by simp)
  rw [ofDiagonalizable, MonoidHom.comp_apply, MonoidHom.comp_apply, hid,
    DiagonalizableGroup.pointsHomOfBaseChange_toAlgHom]
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply]
  rw [hz, BialgHom.mapDomain_toMultiplicativeBialgEquiv_comp_pointsMulEquiv_symm,
    ofCocharacter_apply, baseChangeEquiv_symm_apply]

/-- A homomorphism `f : G → G'` over `k` carries the values of `ν` to those of `f ∘ ν`. -/
@[simp]
theorem map_ofDiagonalizable {H' : Type*} [Semiring H'] [HopfAlgebra k H'] (φ : H' →ₐc[k] H)
    (ν : L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X) (d : Multiplicative X →* Lˣ) :
    map L φ (ofDiagonalizable ν d) =
      ofDiagonalizable (ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ)) d := by
  ext a
  simp

/-! ### Conjugation by `G(L)` -/

section Conj

variable {k L H X : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H] [AddCommGroup X]

/-- **The Galois twist of a conjugate homomorphism**: `σ(g • ν) = σ(g) • σν`. -/
theorem galoisTwist_smul (σ : L ≃ₐ[k] L) (rho : Representation ℤ (L ≃ₐ[k] L) X)
    (g : GaloisPoints k H L) (ν : L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X) :
    (g • ν).galoisTwist σ rho = (σ • g) • ν.galoisTwist σ rho := by
  rw [BialgHom.galoisTwist, scalarConjCoeff_smul_bialgHom, comp_smul_bialgHom,
    BialgHom.galoisTwist]

/-- The point of `G_L` given by the value `ν(d)` is the image of the point `d` of `D_X` under the
homomorphism `ν`. -/
theorem baseChangeEquiv_ofDiagonalizable (ν : L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X)
    (d : Multiplicative X →* Lˣ) :
    baseChangeEquiv k L H (ofDiagonalizable ν d) =
      BialgHom.mapDomain ν (toConv (AddMonoidAlgebra.lift L L X ((Units.coeHom L).comp d))) := by
  apply WithConv.ext
  refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_)
  simp [BialgHom.mapDomain_apply]

/-- **The values of a conjugate homomorphism**: `(g • ν)(d) = g ν(d) g⁻¹`. -/
@[simp]
theorem ofDiagonalizable_smul (g : GaloisPoints k H L)
    (ν : L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X) (d : Multiplicative X →* Lˣ) :
    ofDiagonalizable (g • ν) d = g * ofDiagonalizable ν d * g⁻¹ := by
  apply (baseChangeEquiv k L H).injective
  rw [baseChangeEquiv_ofDiagonalizable, smul_bialgHom_def, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self, map_mul, map_mul,
    map_inv, baseChangeEquiv_ofDiagonalizable]

/-- The values of a homomorphism `ν : D_X → G_L` centralize it, because `D_X` is commutative. -/
@[simp]
theorem ofDiagonalizable_smul_self (ν : L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X)
    (d : Multiplicative X →* Lˣ) : ofDiagonalizable ν d • ν = ν := by
  refine BialgHom.coe_toAlgHom_injective (toConv_injective ?_)
  have h : toConv ν.toAlgHom =
      BialgHom.mapDomain ν (toConv (AlgHom.id L (AddMonoidAlgebra L X))) := by
    rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]
  rw [smul_bialgHom_def, HopfAlgebra.toConv_comp_pointConjugationBialgEquiv,
    baseChangeEquiv_ofDiagonalizable, ← BialgHom.mapDomain_mapValue_apply, h, ← map_inv, ← map_mul,
    ← map_mul, mul_comm (AlgHom.mapValue _ _), mul_inv_cancel_right]

end Conj

end TauCeti.GaloisPoints
