/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import Mathlib.RepresentationTheory.Basic
import TauCeti.Algebra.DualNumber.Convolution
import TauCeti.Algebra.Group.Semiconj

/-!
# The adjoint action on the tangent space

The points of a Hopf algebra act on the counit-valued derivations — the tangent
vectors at the identity — by convolution conjugation: `Ad g d = g ⋆ d ⋆ g⁻¹` in the
convolution semiring of linear maps, the differential of the conjugation
`c_g x = g ⋆ x ⋆ g⁻¹` of the group of points. Conjugation is a semiring automorphism of
the whole convolution semiring; this file shows it restricts to the derivations, and
packages the restriction, one coefficient algebra `B` at a time, as a representation of
the `B`-points on the `B`-valued tangent vectors (`adRepresentation`). For commutative
`A` these are the coefficientwise layers of the adjoint action of the corresponding
affine group scheme on its Lie functor; their compatibility as `B` varies
(postcomposition naturality) is later infrastructure, not packaged here.

Closure is composition-level, by the exterior-product calculus of `Tangent.Basic`: an
algebra-map point satisfies `g ∘ mul = g ⊠ g`, a derivation satisfies
`d ∘ mul = e ⊠ d + d ⊠ e` for the convolution unit `e`, and the conjugates collapse
by `g ⋆ e ⋆ g⁻¹ = e`, leaving the Leibniz form for `g ⋆ d ⋆ g⁻¹`. No antipode
computation appears; inverses come from the group of points.

## Main declarations

* `Derivation.adDerivation`: the conjugate of a tangent vector by a point.
* `Derivation.toConv_coe_adDerivation`: that conjugate as the convolution product
  `g ⋆ d ⋆ g⁻¹`, the form the algebraic manipulations use.
* `Derivation.snd_conjugate_tangentPoint`: conjugation on dual-number tangent points
  induces the adjoint action on their infinitesimal coefficients.
* `Derivation.dualNumberConstantPoint_mul_tangentPoint`: the result above, restated as an identity
  between dual-number points, `g * (1 + ε d) = (1 + ε (Ad g d)) * g`.
* `Derivation.fstHom_comp_tangentPoint_mul` and `Derivation.sndHom_comp_tangentPoint_mul`: the two
  coefficients of the dual-number point `(1 + ε d) * g`, which are `g` and `d ⋆ g`.
* `Derivation.tangentPoint_mul_dualNumberConstantPoint_mul`: the product of two dual-number points.
* `Derivation.adDerivation_eq_self_iff_commute_tangentPoint`: a point fixes a tangent
  vector exactly when its constant lift commutes with the tangent point.
* `Derivation.adDerivation_eq_self_of_isCentralPoint`: universally central points
  act trivially on tangent vectors.
* `Derivation.adDerivation_eq_self_of_isCocomm`: over a cocommutative Hopf algebra every point
  acts trivially on tangent vectors.
* `Derivation.adRepresentation`: the adjoint action, as a representation of
  the convolution group of points on the tangent space.

Compatibility of the action with the Lie bracket needs the Lie structure and so lives in
`Tangent.Lie.Adjoint.Basic`, keeping this module free of it.

The action stays on the Lie functor `B ↦ Derivation R A (CounitAlgebra R A B)`; at
each `B` it is a genuine representation. Identifying the functor's value at `B` with
`B ⊗ Lie(G)(R)` — the classical fixed-module `G → GL(Lie G)` — needs a
finite-projectivity hypothesis on the conormal module and is not attempted here.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10 (Lie algebras) and §14
  (the adjoint representation).
* J. C. Jantzen, *Representations of Algebraic Groups*, I.7, especially I.7.18.
-/

public section

namespace Derivation

open TauCeti _root_.Coalgebra WithConv TensorProduct

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [HopfAlgebra R A]
  [CommSemiring B] [Algebra R B]

private lemma conj_comp_mul'
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    toConv ((toConv g.ofConv.toLinearMap *
        toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
        toConv ((g⁻¹).ofConv.toLinearMap)).ofConv ∘ₗ LinearMap.mul' R A) =
      WithConv.mulTensor 1 (toConv g.ofConv.toLinearMap *
          toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
          toConv ((g⁻¹).ofConv.toLinearMap)) +
        WithConv.mulTensor (toConv g.ofConv.toLinearMap *
          toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
          toConv ((g⁻¹).ofConv.toLinearMap)) 1 := by
  have h := LinearMap.convMul_comp_coalgHom_distrib
    (toConv g.ofConv.toLinearMap * toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B))
    (toConv ((g⁻¹).ofConv.toLinearMap)) (_root_.Bialgebra.mulCoalgHom R A)
  have h2 := LinearMap.convMul_comp_coalgHom_distrib
    (toConv g.ofConv.toLinearMap) (toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B))
    (_root_.Bialgebra.mulCoalgHom R A)
  -- The `toLinearMap` field of `mulCoalgHom` is definitionally `mul'`; the library
  -- states this only for the coercion, whose pattern does not match the field
  -- projection, so the identification is by `rfl`.
  rw [show (_root_.Bialgebra.mulCoalgHom R A).toLinearMap = LinearMap.mul' R A from rfl] at h h2
  rw [h, toConv_ofConv]
  rw [h2, toConv_ofConv]
  rw [AlgHom.toConv_toLinearMap_comp_mul' g.ofConv, toConv_coe_comp_mul' d,
    AlgHom.toConv_toLinearMap_comp_mul' (g⁻¹).ofConv]
  rw [mul_add, add_mul, WithConv.mulTensor_convMul, WithConv.mulTensor_convMul,
    WithConv.mulTensor_convMul, WithConv.mulTensor_convMul, mul_one,
    WithConv.algHom_toConv_mul_toConv_inv]

/-- The Leibniz rule for a conjugated derivation, in scalar-action form. -/
private lemma conj_ofConv_mul
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a b : A) :
    (toConv g.ofConv.toLinearMap *
        toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
        toConv ((g⁻¹).ofConv.toLinearMap)).ofConv (a * b) =
      a • (toConv g.ofConv.toLinearMap *
          toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
          toConv ((g⁻¹).ofConv.toLinearMap)).ofConv b +
        b • (toConv g.ofConv.toLinearMap *
          toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
          toConv ((g⁻¹).ofConv.toLinearMap)).ofConv a := by
  have h := congrArg (fun F => F.ofConv (a ⊗ₜ[R] b)) (conj_comp_mul' g d)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
    ofConv_add, LinearMap.add_apply, WithConv.mulTensor_apply_tmul,
    LinearMap.convOne_apply, Bialgebra.CounitAlgebra.algebraMap_base] at h
  rw [h, ← Bialgebra.CounitAlgebra.algebraMap_apply R A B a,
    ← Bialgebra.CounitAlgebra.algebraMap_apply R A B b, ← Algebra.commutes,
    ← Algebra.smul_def, ← Algebra.smul_def]

variable (B) in
/-- The conjugate of a tangent vector by a point: the adjoint action
`Ad g d = g ⋆ d ⋆ g⁻¹`, the differential of conjugation on the group of points. -/
noncomputable def adDerivation (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) where
  toLinearMap :=
    (toConv g.ofConv.toLinearMap *
        toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
        toConv ((g⁻¹).ofConv.toLinearMap)).ofConv
  map_one_eq_zero' := by
    -- The middle factor kills `1`: `d 1 = 0`, and both convolution products
    -- evaluate at `1` factorwise since `comul 1 = 1 ⊗ 1`.
    simp [Algebra.TensorProduct.one_def, Derivation.coeFn_coe]
  leibniz' a b := conj_ofConv_mul g d a b

/-- The adjoint action is the convolution conjugate, on underlying linear maps. -/
@[simp]
theorem coe_adDerivation_linearMap (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    ↑(adDerivation B g d) =
      (toConv g.ofConv.toLinearMap *
        toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
        toConv ((g⁻¹).ofConv.toLinearMap)).ofConv := by
  -- `adDerivation` has no equation lemma to rewrite with; `change` spells out its
  -- definitional unfolding once, explicitly.
  change (toConv g.ofConv.toLinearMap *
      toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
      toConv ((g⁻¹).ofConv.toLinearMap)).ofConv = _
  rfl

/-- The adjoint action, valuewise: the conjugate evaluated at an element of the
bialgebra. -/
@[simp]
theorem adDerivation_apply (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A) :
    adDerivation B g d a =
      (toConv g.ofConv.toLinearMap *
        toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
        toConv ((g⁻¹).ofConv.toLinearMap)).ofConv a := by
  have h := DFunLike.congr_fun (coe_adDerivation_linearMap g d) a
  simpa only [Derivation.coeFn_coe] using h

/-- **The conjugate of a tangent vector, in convolution form**: `Ad g d` is the product
`g ⋆ d ⋆ g⁻¹` in the convolution algebra of linear maps.  This is the form in which the
adjoint action is manipulated algebraically, and the bracket compatibility in
`Tangent.Lie.Adjoint.Basic` is proved from it. -/
lemma toConv_coe_adDerivation
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    toConv (↑(adDerivation B g d) : A →ₗ[R] Bialgebra.CounitAlgebra R A B) =
      toConv g.ofConv.toLinearMap *
        toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
        toConv ((g⁻¹).ofConv.toLinearMap) := by
  rw [coe_adDerivation_linearMap, toConv_ofConv]

/-- Over a cocommutative Hopf algebra the adjoint action is trivial: the convolution semiring is
commutative, so the conjugate `g ⋆ d ⋆ g⁻¹` collapses to `d`. -/
theorem adDerivation_eq_self_of_isCocomm [IsCocomm R A]
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) : adDerivation B g d = d := by
  ext a
  rw [adDerivation_apply, mul_comm (toConv g.ofConv.toLinearMap), mul_assoc,
    WithConv.algHom_toConv_mul_toConv_inv, mul_one, ofConv_toConv, Derivation.coeFn_coe]

variable (B) in
/-- The adjoint action of the group of points on the tangent space, as a
`B`-linear representation: conjugation is a semiring automorphism of the convolution
semiring, it restricts to the derivations, and scalars of the coefficient algebra pass
through the conjugation because `B` is commutative. -/
noncomputable def adRepresentation :
    Representation B (WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
      (Derivation R A (Bialgebra.CounitAlgebra R A B)) where
  toFun g :=
    { toFun := adDerivation B g
      map_add' := fun d₁ d₂ => Derivation.ext fun a => by
        simp only [_root_.add_apply]
        rw [adDerivation_apply, adDerivation_apply, adDerivation_apply,
          Derivation.coe_add_linearMap, toConv_add, mul_add, add_mul,
          ofConv_add, LinearMap.add_apply]
      map_smul' := fun b d => Derivation.ext fun a => by
        simp only [_root_.smul_apply, RingHom.id_apply]
        rw [adDerivation_apply, adDerivation_apply, Derivation.coe_smul_linearMap,
          toConv_smul, mul_smul_comm, smul_mul_assoc, ofConv_smul,
          LinearMap.smul_apply] }
  map_one' := by
    ext d a
    simp only [LinearMap.coe_mk, AddHom.coe_mk, _root_.one_apply_eq_self]
    rw [adDerivation_apply, AlgHom.toLinearMap_convOne, inv_one,
      AlgHom.toLinearMap_convOne, one_mul, mul_one, ofConv_toConv,
      Derivation.coeFn_coe]
  map_mul' g h := by
    ext d a
    simp only [LinearMap.coe_mk, AddHom.coe_mk, _root_.mul_apply_eq_comp]
    rw [adDerivation_apply, adDerivation_apply, toConv_coe_adDerivation, mul_inv_rev,
      AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convMul]
    exact DFunLike.congr_fun (congrArg ofConv (by simp [mul_assoc])) a

@[simp]
lemma adRepresentation_apply (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    adRepresentation B g d = adDerivation B g d := by
  -- `adRepresentation` has no equation lemma to rewrite with; `change` spells out its
  -- definitional unfolding once, explicitly.
  change adDerivation B g d = _
  rfl

open TrivSqZeroExt in
/-- Conjugating a tangent point by a constant dual-number point induces the adjoint
action on its infinitesimal coefficient. -/
@[simp↓]
theorem snd_conjugate_tangentPoint
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) (a : A) :
    snd ((dualNumberConstantPoint R A B g *
      (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val *
      (dualNumberConstantPoint R A B g)⁻¹).ofConv a) =
      Derivation.adDerivation B g d a := by
  let C := Bialgebra.CounitAlgebra R A B
  let q := dualNumberConstantPoint R A B
  let p := (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val
  let F := (fstHom R C C).toLinearMap
  let S := (sndHom C C).restrictScalars R
  have hF (g : WithConv (A →ₐ[R] C)) :
      F ∘ₗ (q g).ofConv.toLinearMap = g.ofConv.toLinearMap :=
    fstHom_comp_dualNumberConstantPoint R A B g
  have hS (g : WithConv (A →ₐ[R] C)) :
      S ∘ₗ (q g).ofConv.toLinearMap = 0 :=
    sndHom_comp_dualNumberConstantPoint R A B g
  have hp : S ∘ₗ p.ofConv.toLinearMap = d.toLinearMap := by
    ext x
    exact derivationMulEquivTangentKer_apply_snd (Multiplicative.ofAdd d) x
  have hc : S ∘ₗ (q g * p * q g⁻¹).ofConv.toLinearMap =
      (Derivation.adDerivation B g d).toLinearMap := by
    rw [← ofConv_toConv ((q g * p * q g⁻¹).ofConv.toLinearMap),
      AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convMul]
    dsimp only [S]
    rw [WithConv.snd_comp_convMul, WithConv.snd_comp_convMul]
    rw [hS, hS, hp, hF, hF]
    simp only [toConv_zero, mul_zero, zero_mul, add_zero, zero_add, toConv_ofConv,
      Derivation.coe_adDerivation_linearMap]
  have ha := LinearMap.congr_fun hc a
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, sndHom_apply,
    AlgHom.toLinearMap_apply, Derivation.coeFn_coe, S, q, p, map_inv] using ha

open TrivSqZeroExt in
/-- Conjugation of the tangent point of `d` by the constant point of `g` gives the tangent point of
`Ad g d`. -/
theorem dualNumberConstantPoint_mul_tangentPoint
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    dualNumberConstantPoint R A B g *
        (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val =
      (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd (adDerivation B g d))).val *
        dualNumberConstantPoint R A B g := by
  refine (mul_inv_eq_iff_eq_mul (G := WithConv (A →ₐ[R] DualNumber
    (Bialgebra.CounitAlgebra R A B)))).1 ?_
  have hmem := (inferInstance : (tangentKer R A B).Normal).conj_mem _
    (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).property
    (dualNumberConstantPoint R A B g)
  refine ofConv_injective (AlgHom.ext fun a ↦ TrivSqZeroExt.ext ?_ ?_)
  · exact (fst_apply_of_mem_tangentKer hmem a).trans
      (fst_apply_of_mem_tangentKer (derivationMulEquivTangentKer R A B _).property a).symm
  · exact (snd_conjugate_tangentPoint d g a).trans
      (derivationMulEquivTangentKer_apply_snd (Multiplicative.ofAdd (adDerivation B g d)) a).symm

open TrivSqZeroExt in
/-- The constant coefficient of the product `(1 + ε d) * g` is the point `g`. -/
theorem fstHom_comp_tangentPoint_mul
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    (fstHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).toLinearMap ∘ₗ
      ((derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val *
        dualNumberConstantPoint R A B g).ofConv.toLinearMap =
      g.ofConv.toLinearMap := by
  let q := dualNumberConstantPoint R A B g
  let p := (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val
  let F := (fstHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).toLinearMap
  have hqF : F ∘ₗ q.ofConv.toLinearMap = g.ofConv.toLinearMap :=
    fstHom_comp_dualNumberConstantPoint R A B g
  have hpF := Derivation.fstHom_comp_derivationMulEquivTangentKer (R := R) (A := A) (B := B) d
  change F ∘ₗ (p * q).ofConv.toLinearMap = _
  rw [← ofConv_toConv ((p * q).ofConv.toLinearMap), AlgHom.toLinearMap_convMul]
  dsimp only [F]
  rw [LinearMap.algHom_comp_convMul_distrib, hpF, hqF]
  simp only [toConv_ofConv, one_mul, ofConv_toConv]

open TrivSqZeroExt in
/-- The infinitesimal coefficient of the product `(1 + ε d) * g` is the convolution product of
the tangent vector `d` and the point `g`. -/
theorem sndHom_comp_tangentPoint_mul
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    (sndHom (Bialgebra.CounitAlgebra R A B)
        (Bialgebra.CounitAlgebra R A B)).restrictScalars R ∘ₗ
      ((derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val *
        dualNumberConstantPoint R A B g).ofConv.toLinearMap =
      (toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
        toConv g.ofConv.toLinearMap).ofConv := by
  let q := dualNumberConstantPoint R A B g
  let p := (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val
  let F := (fstHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).toLinearMap
  let S := (sndHom (Bialgebra.CounitAlgebra R A B)
    (Bialgebra.CounitAlgebra R A B)).restrictScalars R
  let D := toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B)
  let G := toConv g.ofConv.toLinearMap
  have hqF : F ∘ₗ q.ofConv.toLinearMap = g.ofConv.toLinearMap :=
    fstHom_comp_dualNumberConstantPoint R A B g
  have hqS : S ∘ₗ q.ofConv.toLinearMap = 0 :=
    sndHom_comp_dualNumberConstantPoint R A B g
  have hpF := Derivation.fstHom_comp_derivationMulEquivTangentKer (R := R) (A := A) (B := B) d
  have hpS := Derivation.sndHom_comp_derivationMulEquivTangentKer (R := R) (A := A) (B := B) d
  change S ∘ₗ (p * q).ofConv.toLinearMap = (D * G).ofConv
  rw [← ofConv_toConv ((p * q).ofConv.toLinearMap), AlgHom.toLinearMap_convMul]
  dsimp only [S]
  rw [WithConv.snd_comp_convMul, hpF, hqS, hpS, hqF]
  simp only [toConv_ofConv, toConv_zero, mul_zero, zero_add]
  rfl

/-- The product of two points `(1 + ε x) g` and `(1 + ε y) h` is `(1 + ε (Ad(g) y + x)) (g h)`. -/
theorem tangentPoint_mul_dualNumberConstantPoint_mul
    (x y : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (g h : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    (derivationMulEquivTangentKer R A B (.ofAdd x)).val * dualNumberConstantPoint R A B g *
        ((derivationMulEquivTangentKer R A B (.ofAdd y)).val * dualNumberConstantPoint R A B h) =
      (derivationMulEquivTangentKer R A B (.ofAdd (y.adDerivation B g + x))).val *
        dualNumberConstantPoint R A B (g * h) := by
  rw [add_comm, ofAdd_add, map_mul, map_mul, Subgroup.coe_mul]
  exact SemiconjBy.mul_mul_mul_comm
    (S := WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B)))
    (by simpa only [SemiconjBy] using Derivation.dualNumberConstantPoint_mul_tangentPoint y g) _ _

end Derivation

open TauCeti WithConv TrivSqZeroExt

namespace Derivation

universe u v w

section Fixed

variable {R : Type u} {H : Type v} {B : Type w}
  [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommSemiring B] [Algebra R B]

/-- A point fixes a tangent vector under the adjoint action exactly when its constant
dual-number lift commutes with the vector's tangent point. -/
theorem adDerivation_eq_self_iff_commute_tangentPoint
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (g : WithConv (H →ₐ[R] Bialgebra.CounitAlgebra R H B)) :
    adDerivation B g d = d ↔
      Commute (dualNumberConstantPoint R H B g)
        (derivationMulEquivTangentKer R H B (Multiplicative.ofAdd d)).val := by
  have h := dualNumberConstantPoint_mul_tangentPoint d g
  constructor
  · intro hd
    rwa [hd] at h
  · intro hc
    exact WithConv.tangentPoint_mul_dualNumberConstantPoint_injective g (h.symm.trans hc.eq)

end Fixed

variable {R : Type u} {H : Type v} {B : Type (max v w)} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B]

/-- A universally central point acts trivially on tangent vectors over its value algebra. -/
theorem adDerivation_eq_self_of_isCentralPoint
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B))
    {g : WithConv (H →ₐ[R] Bialgebra.CounitAlgebra R H B)}
    (hg : HopfAlgebra.IsCentralPoint g) : adDerivation B g d = d := by
  let C := Bialgebra.CounitAlgebra R H B
  let p := (derivationMulEquivTangentKer R H B (Multiplicative.ofAdd d)).val
  rw [HopfAlgebra.isCentralPoint_def] at hg
  rw [adDerivation_eq_self_iff_commute_tangentPoint, dualNumberConstantPoint_def]
  exact hg (inlAlgHom R C C) p

end Derivation
