/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.RepresentationTheory.ToMultiplicative

/-!
# Automorphism actions on group algebras

Let `L` be a `k`-algebra and let its group of `k`-algebra automorphisms act linearly on an
abelian group `M` through a representation `rho`. The coordinate algebra `L[Multiplicative M]`
of the diagonalizable group `D(M)` admits a simultaneous action on coefficients and exponents:

```text
σ ⬝ (a X^m) = σ(a) X^(ρ(σ) m).
```

This file constructs that action by `k`-algebra automorphisms and records both its coefficient
formula and its semilinearity over `L`, together with its compatibility with the counit,
comultiplication, and antipode. The construction needs no Galois hypothesis. For a finite Galois
extension `L/k`, it supplies the semilinear descent datum used to descend `D(M)`; when `M` is a
finite-rank free lattice, `D(M)` is a split torus.

## Main declarations

* `TauCeti.GaloisDescent.groupAlgebraAction`: the automorphism action on the group algebra by
  `k`-algebra automorphisms.
* `TauCeti.GaloisDescent.groupAlgebraAction_single`: its value on a monomial.
* `TauCeti.GaloisDescent.coeff_groupAlgebraAction`: its coefficient formula.
* `TauCeti.GaloisDescent.groupAlgebraAction_smul`: semilinearity over the coefficient algebra.
* `Representation.diagonalizablePointsAction`: the induced action on the `L`-points
  `Multiplicative M →* Lˣ` of `D(M)`, with `Representation.coe_diagonalizablePointsAction_apply`
  and `Representation.coe_inv_diagonalizablePointsAction_apply`.
* `Representation.IntertwiningMap.groupAlgebraAction_mapDomainBialgHom`: compatibility with
  equivariant exponent maps.
* `TauCeti.GaloisDescent.groupAlgebraActionSemilinearEquiv`: the semilinear action.
* `TauCeti.GaloisDescent.groupAlgebraTensorActionSemilinearEquiv`: its tensor-square action.
* `TauCeti.GaloisDescent.counit_groupAlgebraAction`: compatibility with the counit.
* `TauCeti.GaloisDescent.comul_groupAlgebraAction`: compatibility with comultiplication.
* `TauCeti.GaloisDescent.antipode_groupAlgebraAction`: compatibility with the antipode.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Appendix A.64.

Taking invariants of this action and identifying their scalar extension with the original
split coordinate Hopf algebra recovers the descended group.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

scoped[TauCeti.GaloisDescent] attribute [instance]
  RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open scoped TauCeti.GaloisDescent

variable {k L M : Type*} [CommSemiring k]
variable [AddCommGroup M]

section Semiring

variable [Semiring L] [Algebra k L]

/-- Coefficient and exponent changes commute on a monoid algebra. -/
private theorem coefficientAction_commute_exponentAction (rho : Representation ℤ (L ≃ₐ[k] L) M)
    (sigma tau : L ≃ₐ[k] L) :
    Commute
      (MonoidAlgebra.mapRangeAlgAut k (Multiplicative M) sigma)
      (MonoidAlgebra.domCongrAut (R := k) (A := L) (rho.toMulAut tau)) := by
  apply AlgEquiv.ext
  intro x
  ext m
  simp

/-- The simultaneous coefficient and exponent action, bundled as a homomorphism to the group of
`k`-algebra automorphisms. For finite Galois `L/k`, this is a semilinear descent datum. -/
noncomputable def groupAlgebraAction
    (rho : Representation ℤ (L ≃ₐ[k] L) M) :
    (L ≃ₐ[k] L) →* (MonoidAlgebra L (Multiplicative M) ≃ₐ[k]
      MonoidAlgebra L (Multiplicative M)) :=
  ((MonoidAlgebra.mapRangeAlgAut k (Multiplicative M)).noncommCoprod
      ((MonoidAlgebra.domCongrAut (R := k) (A := L)).comp rho.toMulAut)
      (coefficientAction_commute_exponentAction rho)).comp
    { toFun := fun sigma ↦ (sigma, sigma)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- The bundled automorphism action sends a monomial by acting on its coefficient and exponent. -/
@[simp]
theorem groupAlgebraAction_single
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (m : Multiplicative M) (a : L) :
    groupAlgebraAction rho sigma (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (Multiplicative.ofAdd (rho sigma m.toAdd)) (sigma a) := by
  simp [groupAlgebraAction]

/-- The coefficient formula for the bundled automorphism action. -/
@[simp]
theorem coeff_groupAlgebraAction
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (x : MonoidAlgebra L (Multiplicative M)) (m : Multiplicative M) :
    (groupAlgebraAction rho sigma x).coeff m =
      sigma (x.coeff (Multiplicative.ofAdd (rho sigma⁻¹ m.toAdd))) := by
  simp [groupAlgebraAction]

/-- The automorphism action is semilinear over `L`: scalars are twisted by the same
automorphism. -/
@[simp]
theorem groupAlgebraAction_smul
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (a : L) (x : MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraAction rho sigma (a • x) =
      sigma a • groupAlgebraAction rho sigma x := by
  ext m
  simp

/-- The automorphism action packaged as a semilinear equivalence over its automorphism of `L`.

Consumers stating this type should use `open scoped TauCeti.GaloisDescent` to activate the
inverse-pair instances associated to a ring equivalence. -/
noncomputable def groupAlgebraActionSemilinearEquiv
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L) :
    MonoidAlgebra L (Multiplicative M) ≃ₛₗ[(sigma.toRingEquiv : L →+* L)]
      MonoidAlgebra L (Multiplicative M) :=
  { (groupAlgebraAction rho sigma).toAddEquiv with
    map_smul' := groupAlgebraAction_smul rho sigma }

/-- The underlying map of the semilinear equivalence is the bundled automorphism action. -/
@[simp]
theorem groupAlgebraActionSemilinearEquiv_apply
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (x : MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraActionSemilinearEquiv rho sigma x = groupAlgebraAction rho sigma x := by
  rfl

/-- The inverse semilinear equivalence is the action of the inverse automorphism. -/
@[simp]
theorem groupAlgebraActionSemilinearEquiv_symm_apply
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (x : MonoidAlgebra L (Multiplicative M)) :
    (groupAlgebraActionSemilinearEquiv rho sigma).symm x =
      groupAlgebraAction rho sigma⁻¹ x := by
  -- The semilinear wrapper inherits its inverse function from the action's `toAddEquiv`.
  -- `map_inv` applies to the `AlgEquiv`-valued homomorphism, not this wrapper whose scalar
  -- twist depends on `sigma`; expose that inherited inverse before using the homomorphism law.
  change (groupAlgebraAction rho sigma).symm x = _
  rw [map_inv]
  rfl

end Semiring

variable [CommSemiring L] [Algebra k L]

/-- The action of `L ≃ₐ[k] L` on the `L`-points `Multiplicative M →* Lˣ` of the diagonalizable
group `D(M)`: `(σ • t)(m) = σ (t (σ⁻¹ m))`, with `σ⁻¹` acting on `m` through `rho`. -/
noncomputable def _root_.Representation.diagonalizablePointsAction
    (rho : Representation ℤ (L ≃ₐ[k] L) M) :
    (L ≃ₐ[k] L) →* MulAut (Multiplicative M →* Lˣ) where
  toFun σ := (rho.toMulAut.dualAction Lˣ σ).trans
    (MulEquiv.monoidHomCongrRight (Units.mapEquiv σ.toMulEquiv))
  map_one' := by ext t m; simp [MulAut.one_def]
  map_mul' σ τ := by ext t m; simp [MulAut.mul_def]

/-- The value of `σ • t` at `m` is `σ (t (σ⁻¹ m))`. -/
@[simp]
theorem _root_.Representation.coe_diagonalizablePointsAction_apply
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (σ : L ≃ₐ[k] L) (t : Multiplicative M →* Lˣ)
    (m : Multiplicative M) :
    (rho.diagonalizablePointsAction σ t m : L) = σ (t (.ofAdd (rho σ⁻¹ m.toAdd)) : L) := by
  simp [Representation.diagonalizablePointsAction]

/-- The inverse of `σ • t` at `m` is `σ` applied to the inverse of `t` at `σ⁻¹ m`. -/
@[simp]
theorem _root_.Representation.coe_inv_diagonalizablePointsAction_apply
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (σ : L ≃ₐ[k] L) (t : Multiplicative M →* Lˣ)
    (m : Multiplicative M) :
    (↑(rho.diagonalizablePointsAction σ t m)⁻¹ : L) = σ ↑(t (.ofAdd (rho σ⁻¹ m.toAdd)))⁻¹ := by
  have h := Representation.coe_diagonalizablePointsAction_apply rho σ t⁻¹ m
  rwa [map_inv (rho.diagonalizablePointsAction σ) t,
    inv_apply (rho.diagonalizablePointsAction σ t) m, inv_apply t] at h

section Action

variable {N : Type*} [AddCommGroup N]
variable {rho : Representation ℤ (L ≃ₐ[k] L) M}
variable {tau : Representation ℤ (L ≃ₐ[k] L) N}

/-- Precomposition on points commutes with the action of a single automorphism
when the exponent map intertwines the inverse actions of that automorphism. -/
theorem _root_.Representation.diagonalizablePointsAction_comp_of_apply
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (tau : Representation ℤ (L ≃ₐ[k] L) N)
    (f : M →ₗ[ℤ] N) (σ : L ≃ₐ[k] L) (h : ∀ m, f (rho σ⁻¹ m) = tau σ⁻¹ (f m))
    (t : Multiplicative N →* Lˣ) :
    rho.diagonalizablePointsAction σ (t.comp f.toAddMonoidHom.toMultiplicative) =
      (tau.diagonalizablePointsAction σ t).comp f.toAddMonoidHom.toMultiplicative := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  simp only [Representation.coe_diagonalizablePointsAction_apply, MonoidHom.comp_apply,
    AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd,
    LinearMap.toAddMonoidHom_coe, h]

/-- Precomposition by an intertwiner commutes with the Galois action on points. -/
@[simp] theorem _root_.Representation.IntertwiningMap.diagonalizablePointsAction_comp
    (f : Representation.IntertwiningMap rho tau)
    (σ : L ≃ₐ[k] L) (t : Multiplicative N →* Lˣ) :
    rho.diagonalizablePointsAction σ (t.comp f.toLinearMap.toAddMonoidHom.toMultiplicative) =
      (tau.diagonalizablePointsAction σ t).comp f.toLinearMap.toAddMonoidHom.toMultiplicative :=
  rho.diagonalizablePointsAction_comp_of_apply tau f.toLinearMap σ
    (Representation.IntertwiningMap.isIntertwining rho tau f σ⁻¹) t

/-- The map of split group algebras induced by an equivariant exponent map commutes with
the simultaneous Galois action on coefficients and exponents. -/
@[simp]
theorem _root_.Representation.IntertwiningMap.groupAlgebraAction_mapDomainBialgHom
    (f : Representation.IntertwiningMap rho tau)
    (sigma : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraAction tau sigma
        (MonoidAlgebra.mapDomainBialgHom L f.toLinearMap.toAddMonoidHom.toMultiplicative x) =
      MonoidAlgebra.mapDomainBialgHom L f.toLinearMap.toAddMonoidHom.toMultiplicative
        (groupAlgebraAction rho sigma x) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainBialgHom_single,
        groupAlgebraAction_single, AddMonoidHom.coe_toMultiplicative,
        Function.comp_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
        Representation.IntertwiningMap.coe_toLinearMap]
      rw [Representation.IntertwiningMap.isIntertwining rho tau f sigma]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul a x hx =>
      simp only [map_smul, groupAlgebraAction_smul, hx]

end Action

/-- On the tensor square of the coordinate algebra, the automorphism acts on both tensor
factors. -/
noncomputable def groupAlgebraTensorActionSemilinearEquiv
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L) :
    ((MonoidAlgebra L (Multiplicative M)) ⊗[L]
        (MonoidAlgebra L (Multiplicative M))) ≃ₛₗ[(sigma.toRingEquiv : L →+* L)]
      ((MonoidAlgebra L (Multiplicative M)) ⊗[L]
        (MonoidAlgebra L (Multiplicative M))) :=
  TensorProduct.congr (groupAlgebraActionSemilinearEquiv rho sigma)
    (groupAlgebraActionSemilinearEquiv rho sigma)

/-- The semilinear tensor action evaluates on a pure tensor by acting on both factors. -/
@[simp]
theorem groupAlgebraTensorActionSemilinearEquiv_tmul
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (x y : MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraTensorActionSemilinearEquiv rho sigma (x ⊗ₜ[L] y) =
      groupAlgebraAction rho sigma x ⊗ₜ[L] groupAlgebraAction rho sigma y := by
  rw [groupAlgebraTensorActionSemilinearEquiv, TensorProduct.congr_tmul]
  simp only [groupAlgebraActionSemilinearEquiv_apply]

/-- The tensor-square action is semilinear over the coefficient algebra. -/
@[simp]
theorem groupAlgebraTensorActionSemilinearEquiv_smul
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (a : L)
    (t : MonoidAlgebra L (Multiplicative M) ⊗[L]
      MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraTensorActionSemilinearEquiv rho sigma (a • t) =
      sigma a • groupAlgebraTensorActionSemilinearEquiv rho sigma t :=
  (groupAlgebraTensorActionSemilinearEquiv rho sigma).map_smulₛₗ a t

/-- The tensor-square action preserves the multiplicative identity. -/
@[simp]
theorem groupAlgebraTensorActionSemilinearEquiv_map_one
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L) :
    groupAlgebraTensorActionSemilinearEquiv rho sigma 1 = 1 := by
  rw [Algebra.TensorProduct.one_def,
    groupAlgebraTensorActionSemilinearEquiv_tmul]
  simp

/-- The tensor-square action preserves multiplication. -/
@[simp]
theorem groupAlgebraTensorActionSemilinearEquiv_map_mul
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (x y : MonoidAlgebra L (Multiplicative M) ⊗[L]
      MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraTensorActionSemilinearEquiv rho sigma (x * y) =
      groupAlgebraTensorActionSemilinearEquiv rho sigma x *
        groupAlgebraTensorActionSemilinearEquiv rho sigma y := by
  induction x using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul,
            groupAlgebraTensorActionSemilinearEquiv_tmul, map_mul]
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]

/-- The tensor-square action of the identity automorphism is the identity. -/
@[simp]
theorem groupAlgebraTensorActionSemilinearEquiv_one
    (rho : Representation ℤ (L ≃ₐ[k] L) M)
    (t : MonoidAlgebra L (Multiplicative M) ⊗[L] MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraTensorActionSemilinearEquiv rho 1 t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      rw [groupAlgebraTensorActionSemilinearEquiv_tmul]
      simp
  | add x y hx hy => rw [map_add, hx, hy]

/-- The tensor-square action of a product is the composite of the two actions. -/
@[simp]
theorem groupAlgebraTensorActionSemilinearEquiv_mul
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma tau : L ≃ₐ[k] L)
    (t : MonoidAlgebra L (Multiplicative M) ⊗[L] MonoidAlgebra L (Multiplicative M)) :
    groupAlgebraTensorActionSemilinearEquiv rho (sigma * tau) t =
      groupAlgebraTensorActionSemilinearEquiv rho sigma
        (groupAlgebraTensorActionSemilinearEquiv rho tau t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      rw [groupAlgebraTensorActionSemilinearEquiv_tmul,
        groupAlgebraTensorActionSemilinearEquiv_tmul,
        groupAlgebraTensorActionSemilinearEquiv_tmul]
      simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The automorphism action commutes with the counit, with the scalar output acted on by the
automorphism. -/
@[simp]
theorem counit_groupAlgebraAction
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (x : MonoidAlgebra L (Multiplicative M)) :
    Coalgebra.counit (R := L) (groupAlgebraAction rho sigma x) =
      sigma (Coalgebra.counit (R := L) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a => simp

/-- The automorphism action commutes with the antipode. -/
@[simp]
theorem antipode_groupAlgebraAction
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (x : MonoidAlgebra L (Multiplicative M)) :
    HopfAlgebra.antipode L (groupAlgebraAction rho sigma x) =
      groupAlgebraAction rho sigma (HopfAlgebra.antipode L x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a => simp

/-- The semilinear automorphism action commutes with comultiplication after acting on both tensor
factors. -/
@[simp]
theorem comul_groupAlgebraAction
    (rho : Representation ℤ (L ≃ₐ[k] L) M) (sigma : L ≃ₐ[k] L)
    (x : MonoidAlgebra L (Multiplicative M)) :
    Coalgebra.comul (R := L) (groupAlgebraAction rho sigma x) =
      groupAlgebraTensorActionSemilinearEquiv rho sigma
        (Coalgebra.comul (R := L) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a =>
      simp only [MonoidAlgebra.comul_single, CommSemiring.comul_apply,
        TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply, groupAlgebraAction_single]
      rw [groupAlgebraTensorActionSemilinearEquiv_tmul]
      simp

end TauCeti.GaloisDescent

/-! ### Change of coefficients on diagonalizable points

For the map of bands in Kottwitz (2014), §2.10, p. 10, postcompose with the map on units.
The equivariance proof uses the evaluation formula as in the exponent change above.
-/

namespace Representation

variable {M L L' : Type*} [AddCommGroup M] [CommSemiring L] [CommSemiring L']

variable {k k' : Type*} [CommSemiring k] [CommSemiring k'] [Algebra k L] [Algebra k' L']

/-- Postcomposition is equivariant for a pair of automorphisms that agree on coefficients
through `φ` and induce the same action on the characters. For a change of Galois extension,
take `σ` to be the restriction of `σ'`. -/
theorem comp_diagonalizablePointsAction
    (ρ : Representation ℤ (L ≃ₐ[k] L) M) (ρ' : Representation ℤ (L' ≃ₐ[k'] L') M)
    (φ : L →* L') (σ : L ≃ₐ[k] L) (σ' : L' ≃ₐ[k'] L')
    (hφ : ∀ a, φ (σ a) = σ' (φ a)) (hρ : ρ σ⁻¹ = ρ' σ'⁻¹)
    (t : Multiplicative M →* Lˣ) :
    (Units.map φ).comp (ρ.diagonalizablePointsAction σ t) =
      ρ'.diagonalizablePointsAction σ' ((Units.map φ).comp t) := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  simp only [MonoidHom.comp_apply, Units.coe_map, coe_diagonalizablePointsAction_apply, hφ, hρ]

end Representation
