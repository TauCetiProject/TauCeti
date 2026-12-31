/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.RingTheory.Derivation.DualNumber
public import TauCeti.RingTheory.Derivation.FirstOrderAut
public import Mathlib.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.DualNumber.Convolution

/-!
# The infinitesimal gauge action

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, and
let `D` be an `R`-derivation of a commutative `R`-algebra `B`. Tangent vectors `x` in
`Lie(G)(B)`, the derivations of `H` at the counit with values in `B`, can be differentiated
along `D` coefficientwise, giving the tangent vector `x′ = D ∘ x`
(`Derivation.tangentDeriv`). For a connection `D + A` on the trivial `G`-torsor over `B`, the
**adjoint connection** is the operator

`∇_ad x = x′ + [A, x]`

on `Lie(G)(B)` (`Derivation.adConnection`), the connection induced by `D + A` on the adjoint
bundle. It satisfies the Leibniz rule `∇_ad (b • x) = D b • x + b • ∇_ad x`. The derivative
`x ↦ x′` and the adjoint connection use no inverses in `G`: they are defined for an affine monoid,
with `H` a commutative bialgebra.

The gauge action of `G(B)` on connections (`Derivation.pointGauge`) differentiates to `-∇_ad`.
Over the dual numbers `B[ε]`, with `D` extended coefficientwise
(`Derivation.mapCoeffsToDualNumber`), a tangent vector `x` gives the point `1 + ε x` of
`G(B[ε])` over the identity (`Derivation.dualNumberPoint`), and

`gauge (1 + ε x) A = A + ε ([x, A] - x′) = A - ε ∇_ad x`

(`Derivation.pointGauge_dualNumberPoint`). More generally `1 + ε x` carries a first-order
deformation `A + ε C` of `A` to `A + ε (C - ∇_ad x)`
(`Derivation.pointGauge_dualNumberPoint_dualNumberTangentEquiv`). Consequently `1 + ε x` is an
automorphism of the connection `D + A` over `B[ε]` exactly when `∇_ad x = 0`, and the points of
the gauge stabilizer of `A` over `B[ε]` lying over the identity form a group isomorphic to the
horizontal sections `ker ∇_ad` (`Derivation.kerAdConnectionMulEquivStabilizer`). This is a group
isomorphism over `B[ε]`; it does not construct a Lie bracket on the stabilizer, and its intended
reading, that the Lie algebra of the automorphism group of a connection is the kernel of its
adjoint connection, is not formalized here. For the trivial connection `A = 0`, or for a
commutative group, `∇_ad` is the derivative `x ↦ x′`.

For `B = R⸨t⸩` and `D = d/dt` this is the infinitesimal gauge action `A ↦ [x, A] - x′` of
the loop algebra `𝔤⸨t⸩` on connections `d + A dt` on the punctured formal disc, computed with
coefficients in `R⸨t⸩[ε]`.

The derivative `x ↦ x′` is a derivation of the Lie algebra `Lie(G)(B)`
(`Derivation.tangentLieDerivation`). When the cotangent space of `G` at the identity is finite
projective, so that `Lie(G)(B) = B ⊗ 𝔤`, it is `D ⊗ 1`
(`Derivation.tangentScalarExtensionEquiv_ofDerivation`).

The adjoint connection is covariant for the gauge action: `Ad g` carries the adjoint connection
of `D + A` to that of `D + g · A`, `∇_{g · A} (Ad g x) = Ad g (∇_A x)`
(`Derivation.adConnection_pointGauge_adDerivation`). For `A = 0` this measures the failure of
`Ad g` to commute with `D`: `(Ad g x)′ = Ad g x′ + [dlog g, Ad g x]`
(`Derivation.tangentDeriv_adDerivation`). For loops this is the Maurer–Cartan equation behind the
action of the loop group on the affine Kac–Moody algebra.

## Main definitions

* `Derivation.tangentDeriv D`: the derivative `x ↦ D ∘ x` of tangent vectors along `D`.
* `Derivation.tangentLieDerivation D`: the same map as a derivation of the Lie algebra `Lie(G)(B)`.
* `Derivation.tangentLieHom R H B`: the action of the Lie algebra `Der_R(B)` on `Lie(G)(B)` by
  derivations.
* `Derivation.adConnection D A`: the adjoint connection `∇_ad x = x′ + [A, x]` of `D + A`.
* `Derivation.kerAdConnectionMulEquivStabilizer D A`: the horizontal sections of `∇_ad` form
  a group isomorphic to the automorphisms of `D + A` over `B[ε]` lying over the identity.

## Main results

* `Derivation.tangentDeriv_smul`, `Derivation.adConnection_smul`: the Leibniz rules.
* `Derivation.tangentDeriv_lie`: the Leibniz rule for the bracket.
* `Derivation.lie_tangentDeriv`: the derivative along a commutator of derivations.
* `Derivation.mapValue_tangentDeriv`: naturality in the coefficient algebra.
* `Derivation.mapValue_firstOrderAlgEquiv`: the automorphism `1 + s D` of `B` acts on tangent
  vectors by `x ↦ x + s x′`.
* `Derivation.toConv_algEquivSelf_comp_tangentDeriv` and
  `Derivation.toConv_algEquivSelf_comp_adConnection`: the derivative of tangent vectors and the
  adjoint connection, read in the convolution algebra of maps `H → B`.
* `Derivation.toConvLieHom_tangentDeriv`: the same for the derivative of tangent vectors, as a
  statement about derivations of Lie algebras.
* `Derivation.leftInvariantDerivation_rTensor`: the commutator of `D ⊗ 1` and an invariant vector
  field.
* `Derivation.tangentScalarExtensionEquiv_ofDerivation`: on `B ⊗ 𝔤` the derivative of tangent
  vectors is `D ⊗ 1`.
* `Derivation.pointGauge_dualNumberPoint`: the infinitesimal gauge action is `-∇_ad`.
* `Derivation.pointGauge_dualNumberPoint_dualNumberTangentEquiv`: `1 + ε x` moves the
  first-order part `C` of `A + ε C` by `-∇_ad x`.
* `Derivation.dualNumberPoint_mem_pointGaugeStabilizer_iff`: `1 + ε x` fixes `A` exactly when
  `∇_ad x = 0`.
* `Derivation.mapValue_adConnection`: the adjoint connection is natural in the coefficient algebra.
* `Derivation.adConnection_pointGauge_adDerivation`: gauge covariance of the adjoint connection.
* `Derivation.tangentDeriv_adDerivation_of_pointGauge_eq_zero`: `(Ad g x)′ = Ad g (∇_ad x)` when `g`
  carries `D + A` to the trivial connection.
* `Derivation.pointRightLogDeriv_lie`: the logarithmic derivative is flat, the Maurer–Cartan
  equation for `(dg) g⁻¹`.
* `Derivation.tangentDeriv_adDerivation`: `(Ad g x)′ = Ad g x′ + [dlog g, Ad g x]`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.4, (1.2-4), and §1.2.6, (1.2-7).
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §1.1, (1.2), and §4.3.
-/

public section

open TauCeti WithConv TrivSqZeroExt DualNumber
open scoped TensorProduct

namespace Derivation

section TangentDeriv

variable {R H B : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- A derivation `D` of `B` is linear over `H` on the counit algebra, where `H` acts through
its counit by scalars of `R`. -/
private noncomputable def counitAlgebraLinearMap :
    Bialgebra.CounitAlgebra R H B →ₗ[H] Bialgebra.CounitAlgebra R H B where
  toFun c := (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm
    (D (Bialgebra.CounitAlgebra.algEquivSelf R H B c))
  map_add' c c' := by simp only [map_add]
  map_smul' h c := by
    apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
    simp only [AlgEquiv.apply_symm_apply, Bialgebra.CounitAlgebra.algEquivSelf_smul,
      RingHom.id_apply, ← Algebra.smul_def, D.map_smul]

private lemma counitAlgebraLinearMap_apply (c : Bialgebra.CounitAlgebra R H B) :
    counitAlgebraLinearMap (H := H) D c = (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm
      (D (Bialgebra.CounitAlgebra.algEquivSelf R H B c)) :=
  (rfl)

/-- **The derivative of tangent vectors** along `D`: a tangent vector `x` in `Lie(G)(B)`, a
derivation of `H` at the counit, is sent to `x′ = D ∘ x`, again a tangent vector because
`D` kills the scalars through which `H` acts. -/
noncomputable def tangentDeriv :
    Derivation R H (Bialgebra.CounitAlgebra R H B) →ₗ[R]
      Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  ((counitAlgebraLinearMap (H := H) D).compDer (R := R)).restrictScalars R

/-- The derivative of a tangent vector is `D` applied to its values. -/
theorem algEquivSelf_tangentDeriv_apply (x : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H B (D.tangentDeriv x a) =
      D (Bialgebra.CounitAlgebra.algEquivSelf R H B (x a)) := by
  simp only [tangentDeriv, LinearMap.coe_restrictScalars, Derivation.coe_comp,
    LinearMap.comp_apply, Derivation.coeFn_coe,
    counitAlgebraLinearMap_apply, AlgEquiv.apply_symm_apply]

/-- **The Leibniz rule** for the derivative of tangent vectors over the coefficient ring:
`(b • x)′ = D b • x + b • x′`. -/
theorem tangentDeriv_smul (b : B) (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.tangentDeriv (b • x) = D b • x + b • D.tangentDeriv x := by
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  simp only [algEquivSelf_tangentDeriv_apply, algEquivSelf_derivation_smul_apply, add_apply,
    map_add, D.leibniz, smul_eq_mul]
  ring

/-- Rescaling the derivation rescales the derivative of tangent vectors. -/
@[simp]
theorem smul_tangentDeriv (b : B) (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (b • D).tangentDeriv x = b • D.tangentDeriv x := by
  refine Derivation.ext fun a ↦ (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective ?_
  rw [algEquivSelf_tangentDeriv_apply, algEquivSelf_derivation_smul_apply,
    algEquivSelf_tangentDeriv_apply, smul_apply, smul_eq_mul]

/-- The derivative of tangent vectors along the zero derivation vanishes. -/
@[simp]
theorem zero_tangentDeriv : (0 : Derivation R B B).tangentDeriv (H := H) = 0 := by
  refine LinearMap.ext fun x ↦ Derivation.ext fun a ↦
    (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective ?_
  rw [algEquivSelf_tangentDeriv_apply]
  simp only [_root_.zero_apply, LinearMap.zero_apply, map_zero]

/-- The derivative of tangent vectors is additive in the derivation. -/
@[simp]
theorem add_tangentDeriv (D' : Derivation R B B) :
    (D + D').tangentDeriv (H := H) = D.tangentDeriv + D'.tangentDeriv := by
  refine LinearMap.ext fun x ↦ Derivation.ext fun a ↦
    (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective ?_
  simp only [algEquivSelf_tangentDeriv_apply, LinearMap.add_apply, add_apply, map_add]

/-- The derivative of tangent vectors along `⁅D, D'⁆` is the commutator of the derivatives along `D`
and `D'`. -/
@[simp]
theorem lie_tangentDeriv (D' : Derivation R B B)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    ⁅D, D'⁆.tangentDeriv x =
      D.tangentDeriv (D'.tangentDeriv x) - D'.tangentDeriv (D.tangentDeriv x) := by
  refine Derivation.ext fun a ↦ (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective ?_
  simp only [algEquivSelf_tangentDeriv_apply, sub_apply, map_sub, commutator_apply]

/-- **Naturality of the derivative of tangent vectors** in the coefficient algebra, along an algebra
map `f : B → C` intertwining the derivations `D` of `B` and `D'` of `C`. -/
theorem mapValue_tangentDeriv {C : Type*} [CommRing C] [Algebra R C] (f : B →ₐ[R] C)
    (D' : Derivation R C C) (hf : ∀ b, D' (f b) = f (D b))
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    mapValue f (D.tangentDeriv x) = D'.tangentDeriv (mapValue f x) := by
  refine Derivation.ext fun a ↦ (Bialgebra.CounitAlgebra.algEquivSelf R H C).injective ?_
  simp only [mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map,
    algEquivSelf_tangentDeriv_apply, hf]

/-- **Naturality of the derivative of tangent vectors** in the group: the differential of a
homomorphism of affine monoids commutes with the derivative along `D`. -/
@[simp]
theorem derivationComp_tangentDeriv {H' : Type*} [CommRing H'] [Bialgebra R H'] (φ : H' →ₐc[R] H)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    derivationComp φ (D.tangentDeriv x) = D.tangentDeriv (derivationComp φ x) := by
  refine Derivation.ext fun a ↦ (Bialgebra.CounitAlgebra.algEquivSelf R H' B).injective ?_
  rw [algEquivSelf_derivationComp_apply, algEquivSelf_tangentDeriv_apply,
    algEquivSelf_tangentDeriv_apply, algEquivSelf_derivationComp_apply]

/-- **First-order automorphisms on tangent vectors**: the automorphism `1 + s D` of the coefficient
algebra sends `x` to `x + s x′`, for the derivative `x′` along `D`. -/
theorem mapValue_firstOrderAlgEquiv {s : B} (hs : s * s = 0) (hd : s * D s = 0)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    mapValue (firstOrderAlgEquiv s hs D hd : B →ₐ[R] B) x = x + s • D.tangentDeriv x := by
  refine Derivation.ext fun a ↦ (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective ?_
  rw [mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map, add_apply, map_add,
    algEquivSelf_derivation_smul_apply, algEquivSelf_tangentDeriv_apply]
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The infinitesimal automorphism `1 + ε D` of `B[ε]` sends a constant tangent vector `x` to
`x + ε x′`. -/
theorem mapValue_toDualNumberAut_mapValue_inlAlgHom
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    mapValue (D.toDualNumberAut : B[ε] →ₐ[R] B[ε]) (mapValue (inlAlgHom R B B) x) =
      dualNumberTangentEquiv (x, D.tangentDeriv x) := by
  rw [← firstOrderAlgEquiv_eps_mapCoeffsToDualNumber, mapValue_firstOrderAlgEquiv,
    dualNumberTangentEquiv_apply, mapValue_tangentDeriv D (inlAlgHom R B B) D.mapCoeffsToDualNumber
      (by simp)]

/-- The derivative of a tangent vector, read in the coefficient algebra, is the composite with
`D`. -/
theorem toConv_algEquivSelf_comp_tangentDeriv
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (D.tangentDeriv x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) =
      toConv ((D : B →ₗ[R] B) ∘ₗ
        (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
          (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) :=
  congrArg toConv (LinearMap.ext (D.algEquivSelf_tangentDeriv_apply x))

/-- **Differentiating coefficients and invariant vector fields.** The commutator of the invariant
vector field `X_d` of a tangent vector `d` in `Lie(G)(B)` with the derivation `D ⊗ 1` of `B ⊗ H` is
`-X_(d′)`, where `d′` is the derivative of `d` along `D`. -/
theorem leftInvariantDerivation_rTensor (d : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (x : B ⊗[R] H) :
    Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d)
        (D.toLinearMap.rTensor H x) =
      D.toLinearMap.rTensor H (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d) x) -
        Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv (D.tangentDeriv d)) x := by
  -- `D ⊗ 1` satisfies the Leibniz rule for scalars in `B`. Mathlib states it for a Lie algebra, and
  -- `H` is one for the commutator bracket.
  let := LieRing.ofAssociativeRing (A := H)
  let := LieAlgebra.ofAssociativeAlgebra (R := R) (A := H)
  have hsmul (b : B) (y : B ⊗[R] H) :
      D.toLinearMap.rTensor H (b • y) = b • D.toLinearMap.rTensor H y + D b • y := by
    simpa only [Lie.Derivation.ofDerivation_apply] using Lie.Derivation.ofDerivation_leibniz D b y
  -- Differentiating the coefficients of `∑ d(h₍₂₎) ⊗ h₍₁₎` differentiates `d`.
  have hone (h : H) : D.toLinearMap.rTensor H
      (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv d) (1 ⊗ₜ[R] h)) =
        Bialgebra.leftInvariantDerivation
          (tangentBaseChangeLieEquiv (D.tangentDeriv d)) (1 ⊗ₜ[R] h) := by
    rw [Bialgebra.leftInvariantDerivation_tangentBaseChangeLieEquiv_tmul,
      Bialgebra.leftInvariantDerivation_tangentBaseChangeLieEquiv_tmul, one_smul, one_smul,
      LinearMap.rTensor_comm, ← LinearMap.lTensor_comp_apply,
      toConv_injective (D.toConv_algEquivSelf_comp_tangentDeriv d)]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul b h =>
    have hb : b ⊗ₜ[R] h = b • (1 : B) ⊗ₜ[R] h := by simp [TensorProduct.smul_tmul']
    rw [hb, hsmul, LinearMap.rTensor_tmul, coeFn_coe, D.map_one_eq_zero, TensorProduct.zero_tmul,
      smul_zero, zero_add, map_smul, map_smul, map_smul, hsmul, hone, add_sub_cancel_left]

/-- **The Leibniz rule for the bracket**: the derivative of tangent vectors along `D` satisfies
`⁅x, y⁆′ = ⁅x, y′⁆ - ⁅y, x′⁆`. -/
theorem tangentDeriv_lie (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.tangentDeriv ⁅x, y⁆ = ⁅x, D.tangentDeriv y⁆ - ⁅y, D.tangentDeriv x⁆ := by
  have key : toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (D.tangentDeriv ⁅x, y⁆).toLinearMap) =
      toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (⁅x, D.tangentDeriv y⁆ - ⁅y, D.tangentDeriv x⁆).toLinearMap) := by
    -- Both sides are sums of convolution products of `x`, `y` and their derivatives.
    have hlie := congrArg ofConv (toConv_algEquivSelf_comp_lie x y)
    rw [ofConv_toConv] at hlie
    simp only [toConv_algEquivSelf_comp_tangentDeriv, toConv_algEquivSelf_comp_lie, hlie,
      Derivation.coe_sub_linearMap, LinearMap.comp_sub, toConv_sub, ofConv_sub,
      Derivation.toConv_comp_convMul]
    abel
  exact toConv_algEquivSelf_comp_injective key

/-- The derivative of tangent vectors along `D`, as a derivation of the Lie algebra
`Lie(G)(B)`. -/
noncomputable def tangentLieDerivation :
    LieDerivation R (Derivation R H (Bialgebra.CounitAlgebra R H B))
      (Derivation R H (Bialgebra.CounitAlgebra R H B)) where
  toLinearMap := D.tangentDeriv
  leibniz' := D.tangentDeriv_lie

/-- The Lie derivation `D.tangentLieDerivation` is the derivative of tangent vectors. -/
@[simp]
theorem tangentLieDerivation_apply (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.tangentLieDerivation x = D.tangentDeriv x :=
  (rfl)

variable (R H B) in
/-- **The action of the derivations of the coefficient algebra on tangent vectors**: the Lie algebra
`Der_R(B)` acts on the Lie algebra `Lie(G)(B)` by derivations, `D` acting by `x ↦ x′ = D ∘ x`. -/
noncomputable def tangentLieHom :
    Derivation R B B →ₗ⁅R⁆ LieDerivation R (Derivation R H (Bialgebra.CounitAlgebra R H B))
      (Derivation R H (Bialgebra.CounitAlgebra R H B)) where
  toFun D := D.tangentLieDerivation
  map_add' D D' := LieDerivation.ext fun x ↦ by simp
  map_smul' r D := LieDerivation.ext fun x ↦ by
    simpa using D.smul_tangentDeriv (algebraMap R B r) x
  map_lie' {D D'} := LieDerivation.ext fun x ↦ by simp

@[simp]
theorem tangentLieHom_apply : tangentLieHom R H B D = D.tangentLieDerivation :=
  (rfl)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The convolution element of the derivative of a tangent vector along `D` is the derivative of its
convolution element: `Derivation.toConvLieHom` intertwines `D.tangentLieDerivation` and
`D.convLieDerivation H`. -/
theorem toConvLieHom_tangentDeriv (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConvLieHom (D.tangentDeriv x) = D.convLieDerivation H (toConvLieHom x) := by
  rw [toConvLieHom_apply, toConvLieHom_apply, toConv_algEquivSelf_comp_tangentDeriv,
    convLieDerivation_apply, ofConv_toConv]

/-- The derivative along `D` kills constant tangent vectors, those with values in `R`. -/
@[simp]
theorem tangentDeriv_mapValue_ofId (x : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    D.tangentDeriv (mapValue (A := H) (Algebra.ofId R B) x) = 0 := by
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  rw [algEquivSelf_tangentDeriv_apply, ← mapValueLinear_toLinearMap,
    algEquivSelf_mapValueLinear_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply,
    D.map_algebraMap, zero_apply, map_zero]

/-- **The derivative of tangent vectors in coordinates.** When `B ⊗ 𝔤` is identified with
`Lie(G)(B)` by `Derivation.tangentScalarExtensionEquiv`, the derivation `D ⊗ 1` becomes the
derivative of tangent vectors along `D`. -/
theorem tangentScalarExtensionEquiv_ofDerivation
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (u : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentScalarExtensionEquiv (R := R) (A := H) (B := B) (Lie.Derivation.ofDerivation _ D u) =
      D.tangentDeriv (tangentScalarExtensionEquiv u) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul b x =>
    rw [Lie.Derivation.ofDerivation_apply, LinearMap.rTensor_tmul, coeFn_coe,
      tangentScalarExtensionEquiv_tmul, tangentScalarExtensionEquiv_tmul, tangentDeriv_smul,
      tangentDeriv_mapValue_ofId, smul_zero, add_zero]

end TangentDeriv

section AdConnection

variable {R H B : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- **The adjoint connection** `∇_ad x = x′ + [A, x]` of the connection `D + A`: the connection
it induces on the tangent vectors `Lie(G)(B)`, the sections of the adjoint bundle. -/
noncomputable def adConnection (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Derivation R H (Bialgebra.CounitAlgebra R H B) →ₗ[R]
      Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  D.tangentDeriv + LieAlgebra.ad R _ A

theorem adConnection_apply (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.adConnection A x = D.tangentDeriv x + ⁅A, x⁆ :=
  (rfl)

/-- The adjoint connection of the trivial connection `D` is the derivative of tangent vectors. -/
@[simp]
theorem adConnection_zero : D.adConnection (H := H) 0 = D.tangentDeriv := by
  ext x : 1
  simp [adConnection_apply]

/-- **Naturality of the adjoint connection** in the coefficient algebra, along an algebra map
`f : B → C` intertwining the derivations `D` of `B` and `D'` of `C`. -/
theorem mapValue_adConnection {C : Type*} [CommRing C] [Algebra R C] (f : B →ₐ[R] C)
    (D' : Derivation R C C) (hf : ∀ b, D' (f b) = f (D b))
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    mapValue f (D.adConnection A x) = D'.adConnection (mapValue f A) (mapValue f x) := by
  rw [adConnection_apply, adConnection_apply, map_add, D.mapValue_tangentDeriv f D' hf,
    mapValue_lie]

/-- For a commutative group the bracket vanishes, so the adjoint connection of every connection
is the derivative of tangent vectors. -/
theorem adConnection_of_isCocomm [_root_.Coalgebra.IsCocomm R H]
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.adConnection A = D.tangentDeriv := by
  ext x : 1
  rw [adConnection_apply, trivial_lie_zero, add_zero]

/-- **The Leibniz rule** for the adjoint connection over the coefficient ring:
`∇_ad (b • x) = D b • x + b • ∇_ad x`. -/
theorem adConnection_smul (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) (b : B)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.adConnection A (b • x) = D b • x + b • D.adConnection A x := by
  rw [adConnection_apply, adConnection_apply, tangentDeriv_smul, lie_smul, smul_add, add_assoc]

/-- **Naturality of the adjoint connection** in the group: the differential of a homomorphism of
affine monoids intertwines the adjoint connections of `D + A` and of its image. -/
@[simp]
theorem derivationComp_adConnection {H' : Type*} [CommRing H'] [Bialgebra R H'] (φ : H' →ₐc[R] H)
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    derivationComp φ (D.adConnection A x) =
      D.adConnection (derivationComp φ A) (derivationComp φ x) := by
  rw [adConnection_apply, adConnection_apply, ← derivationComp_tangentDeriv]
  simp only [← derivationCompLieHom_apply, map_add, LieHom.map_lie]

/-- The adjoint connection, read in the coefficient algebra, is
`∇_ad x = x′ + A ⋆ x - x ⋆ A` in the convolution algebra. -/
theorem toConv_algEquivSelf_comp_adConnection
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (D.adConnection A x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) =
      toConv ((D : B →ₗ[R] B) ∘ₗ
          (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) +
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (A : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) *
          toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) -
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) *
          toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (A : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) := by
  rw [adConnection_apply, Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add,
    toConv_algEquivSelf_comp_tangentDeriv, toConv_algEquivSelf_comp_lie, add_sub_assoc]

end AdConnection

section InfinitesimalGauge

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

/- As in `TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints`, the `simp` calls below remove
`Bialgebra.CounitAlgebra.algEquivSelf_apply`: it would erase the identification of the counit
algebra with `B` inside dual-number coordinates, after which the component lemmas such as
`TrivSqZeroExt.fst_inr` no longer match. -/

/-- The classical part of `A + ε C` is `A`. -/
private lemma fstHom_comp_dualNumberTangentEquiv
    (A C : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (fstHom R B B).toLinearMap ∘ₗ
      (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]).toLinearMap ∘ₗ
        (dualNumberTangentEquiv (A, C)).toLinearMap =
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ A.toLinearMap := by
  ext a
  simp [algEquivSelf_dualNumberTangentEquiv_apply, -Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The infinitesimal part of `A + ε C` is `C`. -/
private lemma sndHom_comp_dualNumberTangentEquiv
    (A C : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (sndHom B B).restrictScalars R ∘ₗ
        (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]).toLinearMap ∘ₗ
          (dualNumberTangentEquiv (A, C)).toLinearMap =
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ C.toLinearMap := by
  ext a
  simp [algEquivSelf_dualNumberTangentEquiv_apply, -Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **The infinitesimal gauge action on first-order deformations.** Over the dual numbers `B[ε]`,
with `D` extended coefficientwise, the point `1 + ε x` carries the connection `D + A + ε C` to
`D + A + ε (C - ∇_ad x)`: it moves the first-order part `C` by `-∇_ad x` and fixes the classical
part `A`. -/
@[simp]
theorem pointGauge_dualNumberPoint_dualNumberTangentEquiv
    (A C x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.mapCoeffsToDualNumber.pointGauge x.dualNumberPoint (dualNumberTangentEquiv (A, C)) =
      dualNumberTangentEquiv (A, C - D.adConnection A x) := by
  rw [pointGauge_eq_iff]
  -- `D` kills the identity point, whose values are scalars.
  have hD1 : (D : B →ₗ[R] B) ∘ₗ (1 : WithConv (H →ₗ[R] B)).ofConv = 0 := by
    ext a
    simp [LinearMap.convOne_apply]
  -- Compare the classical and the infinitesimal components of both sides of the gauge equation.
  refine ofConv_injective (DualNumber.linearMap_ext_fstHom_sndHom ?_ ?_)
  · rw [ofConv_toConv, fstHom_comp_mapCoeffsToDualNumber_comp, fstHom_comp_dualNumberPoint,
      ofConv_sub, LinearMap.comp_sub, LinearMap.algHom_comp_convMul_distrib,
      LinearMap.algHom_comp_convMul_distrib]
    simp only [fstHom_comp_dualNumberPoint, fstHom_comp_dualNumberTangentEquiv, hD1,
      toConv_ofConv, one_mul, mul_one, sub_self]
  · rw [ofConv_toConv, sndHom_comp_mapCoeffsToDualNumber_comp, sndHom_comp_dualNumberPoint,
      ofConv_sub, LinearMap.comp_sub, WithConv.snd_comp_convMul, WithConv.snd_comp_convMul]
    simp only [fstHom_comp_dualNumberPoint, sndHom_comp_dualNumberPoint,
      fstHom_comp_dualNumberTangentEquiv, sndHom_comp_dualNumberTangentEquiv, toConv_ofConv,
      Derivation.coe_sub_linearMap, LinearMap.comp_sub, toConv_sub,
      toConv_algEquivSelf_comp_adConnection, mul_one, one_mul, ← ofConv_sub]
    rw [← ofConv_toConv ((D : B →ₗ[R] B) ∘ₗ _)]
    congr 1
    abel

/-- **The infinitesimal gauge action.** Over the dual numbers `B[ε]`, with `D` extended
coefficientwise, the point `1 + ε x` carries the connection `D + A` to
`D + A + ε ([x, A] - x′) = D + A - ε ∇_ad x`. -/
theorem pointGauge_dualNumberPoint (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.mapCoeffsToDualNumber.pointGauge x.dualNumberPoint (mapValue (inlAlgHom R B B) A) =
      mapValue (inlAlgHom R B B) A -
        (ε : B[ε]) • mapValue (inlAlgHom R B B) (D.adConnection A x) := by
  simpa [dualNumberTangentEquiv_apply, ← sub_eq_add_neg] using
    D.pointGauge_dualNumberPoint_dualNumberTangentEquiv A 0 x

/-- **Infinitesimal automorphisms of a connection.** The point `1 + ε x` fixes the connection
`D + A` over `B[ε]` exactly when `x` is horizontal for the adjoint connection: `∇_ad x = 0`. -/
theorem dualNumberPoint_mem_pointGaugeStabilizer_iff
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    x.dualNumberPoint ∈
        D.mapCoeffsToDualNumber.pointGaugeStabilizer (mapValue (inlAlgHom R B B) A) ↔
      D.adConnection A x = 0 := by
  rw [mem_pointGaugeStabilizer_iff, pointGauge_dualNumberPoint, sub_eq_self]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, smul_zero]⟩
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  have := congrArg (fun d : Derivation R H (Bialgebra.CounitAlgebra R H B[ε]) =>
    (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε] (d a)).snd) h
  rw [algEquivSelf_derivation_smul_apply] at this
  simpa [-Bialgebra.CounitAlgebra.algEquivSelf_apply] using this

/-- **Infinitesimal automorphisms of a connection.** The automorphisms of `D + A` over `B[ε]`
lying over the identity of `G(B)` are the points `1 + ε x` with `∇_ad x = 0`, and their product
corresponds to the sum of the `x`: they form a group isomorphic to the additive group
`ker ∇_ad`. This is the group-level content of the statement that the Lie algebra of the
automorphism group of a connection is the kernel of its adjoint connection; no Lie bracket is
involved here. -/
noncomputable def kerAdConnectionMulEquivStabilizer
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Multiplicative (LinearMap.ker (D.adConnection A)) ≃*
      ↥(D.mapCoeffsToDualNumber.pointGaugeStabilizer (mapValue (inlAlgHom R B B) A) ⊓
        (AlgHom.mapValue (H := H) (fstHom R B B)).ker) :=
  MulEquiv.ofBijective
    ({ toFun x := ⟨x.toAdd.val.dualNumberPoint, Subgroup.mem_inf.mpr
        ⟨(D.dualNumberPoint_mem_pointGaugeStabilizer_iff A _).mpr x.toAdd.property,
          mapValue_fstHom_dualNumberPoint _⟩⟩
       map_one' := Subtype.ext dualNumberPoint_zero
       map_mul' x y := Subtype.ext (dualNumberPoint_add _ _) } :
      Multiplicative (LinearMap.ker (D.adConnection A)) →*
        ↥(D.mapCoeffsToDualNumber.pointGaugeStabilizer (mapValue (inlAlgHom R B B) A) ⊓
          (AlgHom.mapValue (H := H) (fstHom R B B)).ker))
    ⟨fun x y h => Multiplicative.toAdd.injective
        (Subtype.ext (dualNumberPoint_injective (congrArg Subtype.val h))),
      fun ⟨g, hg⟩ => by
        obtain ⟨hstab, hker⟩ := Subgroup.mem_inf.mp hg
        obtain ⟨x, rfl⟩ := mem_ker_mapValue_fstHom_iff.mp hker
        exact ⟨Multiplicative.ofAdd
          ⟨x, (D.dualNumberPoint_mem_pointGaugeStabilizer_iff A x).mp hstab⟩, rfl⟩⟩

@[simp]
theorem coe_kerAdConnectionMulEquivStabilizer_apply
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (x : Multiplicative (LinearMap.ker (D.adConnection A))) :
    (D.kerAdConnectionMulEquivStabilizer A x : WithConv (H →ₐ[R] B[ε])) =
      x.toAdd.val.dualNumberPoint :=
  (rfl)

end InfinitesimalGauge

section GaugeCovariance

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- Differentiating the inverse of a point: `D ∘ g⁻¹ = -(g⁻¹ ⋆ (D ∘ g) ⋆ g⁻¹)`. -/
theorem toConv_comp_toLinearMap_inv (g : WithConv (H →ₐ[R] B)) :
    toConv ((D : B →ₗ[R] B) ∘ₗ (g⁻¹).ofConv.toLinearMap) =
      -(toConv (g⁻¹).ofConv.toLinearMap * (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap)) := by
  -- `D` kills the identity point, whose values are scalars.
  have hD1 : toConv ((D : B →ₗ[R] B) ∘ₗ (1 : WithConv (H →ₗ[R] B)).ofConv) = 0 := by
    refine ofConv_injective (LinearMap.ext fun a => ?_)
    simp [LinearMap.convOne_apply]
  -- Differentiate `g ⋆ g⁻¹ = 1` and multiply by `g⁻¹` on the left.
  have h := Derivation.toConv_comp_convMul D (toConv g.ofConv.toLinearMap)
    (toConv (g⁻¹).ofConv.toLinearMap)
  rw [WithConv.algHom_toConv_mul_toConv_inv, hD1, ofConv_toConv, ofConv_toConv] at h
  rw [← one_mul (toConv ((D : B →ₗ[R] B) ∘ₗ (g⁻¹).ofConv.toLinearMap)),
    ← WithConv.algHom_toConv_inv_mul_toConv g, mul_assoc, eq_neg_of_add_eq_zero_right h.symm,
    mul_neg]

/-- **Gauge covariance of the adjoint connection.** The adjoint action of `g ∈ G(B)` carries the
adjoint connection of `D + A` to that of its gauge transform `g · A = Ad g A - dlog g`:
`∇_{g · A} (Ad g x) = Ad g (∇_A x)`. -/
theorem adConnection_pointGauge_adDerivation (g : WithConv (H →ₐ[R] B))
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.adConnection (D.pointGauge g A)
        (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x) =
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
        (D.adConnection A x) := by
  have hGiG (y : WithConv (H →ₗ[R] B)) :
      toConv (g⁻¹).ofConv.toLinearMap * (toConv g.ofConv.toLinearMap * y) = y := by
    rw [← mul_assoc, WithConv.algHom_toConv_inv_mul_toConv g, one_mul]
  have hAd (y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
          ↑(adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) y) =
        (toConv g.ofConv.toLinearMap *
          toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (y : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) *
          toConv (g⁻¹).ofConv.toLinearMap).ofConv := by
    rw [← toConv_algEquivSelf_comp_adDerivation, ofConv_toConv]
  have key : toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (D.adConnection (D.pointGauge g A)
          (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x) :
            H →ₗ[R] Bialgebra.CounitAlgebra R H B)) =
      toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
          (D.adConnection A x) : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) := by
    conv_rhs => rw [toConv_algEquivSelf_comp_adDerivation, toConv_algEquivSelf_comp_adConnection]
    rw [toConv_algEquivSelf_comp_adConnection, pointGauge_def, Derivation.coe_sub_linearMap,
      LinearMap.comp_sub, toConv_sub, toConv_algEquivSelf_comp_pointRightLogDeriv, hAd, hAd,
      ofConv_toConv, Derivation.toConv_comp_convMul, ofConv_toConv,
      Derivation.toConv_comp_convMul, toConv_comp_toLinearMap_inv]
    -- Both sides are now words in `g`, `g⁻¹`, `D ∘ g` and the coefficients of `A` and `x`.
    simp only [toConv_ofConv, mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, hGiG]
    abel
  exact toConv_algEquivSelf_comp_injective key

/-- When `g ∈ G(B)` carries the connection `D + A` to the trivial connection `D`, the adjoint action
of `g` carries the adjoint connection `∇_ad` of `D + A` to the derivative of tangent vectors:
`(Ad g x)′ = Ad g (∇_ad x)`. -/
theorem tangentDeriv_adDerivation_of_pointGauge_eq_zero {g : WithConv (H →ₐ[R] B)}
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} (hg : D.pointGauge g A = 0)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.tangentDeriv (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x) =
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
        (D.adConnection A x) := by
  rw [← D.adConnection_pointGauge_adDerivation, hg, D.adConnection_zero]

/-- **The derivative of an adjoint transform.** For a point `g ∈ G(B)` and a tangent vector `x`,
`(Ad g x)′ = Ad g x′ + [dlog g, Ad g x]`: the adjoint action fails to commute with `D` by the
adjoint action of the logarithmic derivative `dlog g = (D g) g⁻¹`. This is the case `A = 0` of the
gauge covariance `Derivation.adConnection_pointGauge_adDerivation`. -/
theorem tangentDeriv_adDerivation (g : WithConv (H →ₐ[R] B))
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.tangentDeriv (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x) =
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
          (D.tangentDeriv x) +
        ⁅D.pointRightLogDeriv g,
          adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x⁆ := by
  have h := D.adConnection_pointGauge_adDerivation g 0 x
  rw [pointGauge_zero, adConnection_zero, adConnection_apply, neg_lie] at h
  rw [← h, neg_add_cancel_right]

/-- **The logarithmic derivative is flat**: for two derivations `D` and `D'` of `B`,
`dlog_⁅D, D'⁆ g = (dlog_D' g)′ᴰ - (dlog_D g)′ᴰ' - ⁅dlog_D g, dlog_D' g⁆`, where `x′ᴰ` is the
derivative of `x` along `D`. This is the Maurer–Cartan equation `dω = ω ∧ ω` for the
right-invariant form `ω = (dg) g⁻¹`. -/
theorem pointRightLogDeriv_lie (D' : Derivation R B B) (g : WithConv (H →ₐ[R] B)) :
    ⁅D, D'⁆.pointRightLogDeriv g =
      D.tangentDeriv (D'.pointRightLogDeriv g) - D'.tangentDeriv (D.pointRightLogDeriv g) -
        ⁅D.pointRightLogDeriv g, D'.pointRightLogDeriv g⁆ := by
  have hDD : toConv (((⁅D, D'⁆ : Derivation R B B) : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) =
      toConv ((D : B →ₗ[R] B) ∘ₗ (D' : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) -
        toConv ((D' : B →ₗ[R] B) ∘ₗ (D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) :=
    ofConv_injective (LinearMap.ext fun a ↦ commutator_apply (D1 := D) (D2 := D') _)
  have hω (E : Derivation R B B) : (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
      (E.pointRightLogDeriv g : H →ₗ[R] Bialgebra.CounitAlgebra R H B) =
        (toConv ((E : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
          toConv (g⁻¹).ofConv.toLinearMap).ofConv := by
    rw [← toConv_algEquivSelf_comp_pointRightLogDeriv, ofConv_toConv]
  refine toConv_algEquivSelf_comp_injective ?_
  beta_reduce
  rw [toConv_algEquivSelf_comp_pointRightLogDeriv, hDD]
  simp only [Derivation.coe_sub_linearMap, LinearMap.comp_sub, toConv_sub,
    toConv_algEquivSelf_comp_tangentDeriv, toConv_algEquivSelf_comp_lie, hω, toConv_ofConv,
    Derivation.toConv_comp_convMul, toConv_comp_toLinearMap_inv]
  -- Both sides are now words in `g⁻¹`, `D ∘ g`, `D' ∘ g` and their second derivatives.
  simp only [sub_mul, mul_neg, mul_assoc]
  abel

end GaugeCovariance

end Derivation
