/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Naturality of base-changed points

This file records the two naturality properties of
`TauCeti.AlgHom.baseChangePointsMulEquiv`. Base-changing a bialgebra from `k` to `K`
identifies `K`-algebra maps out of `K ⊗[k] A` with `k`-algebra maps out of `A`; this
identification is compatible with post-composition in the value algebra and with
pre-composition by morphisms of coordinate bialgebras.

After establishing the convolution group structure on points, the functor-of-points
dictionary requires base change to behave naturally in both the value algebra and the
coordinate Hopf algebra.

Worked examples of base-changed groups can combine these generic lemmas with the corresponding
unbased points naturality calculation, avoiding duplicate example-specific wrappers around the
same base-change argument.

## Main declarations

* `AlgHom.mapValue_baseChangePointsMulEquiv`: base change of points commutes with
  post-composition in the value algebra.
* `BialgHom.baseChangePointsMulEquiv_mapDomain`: base change of points commutes with
  pre-composition in the coordinate bialgebra.
* `BialgHom.mapDomain_pointsBaseChange`: the same for base change of base-valued points.
* `AlgHom.pointsLTensor_mapValue` and `BialgHom.mapDomain_pointsLTensor`: both properties for the
  base change `f ↦ K ⊗[k] f` of points.
* `BialgHom.mapDomain_comp_pointsBaseChange_comp`: base change of base-valued points
  preserves a commuting square of monoid homomorphisms into points.
* `BialgHom.mapDomain_baseChangeTowerBialgEquiv_symm_pointsBaseChange`: base change of points is
  compatible with a tower of scalar extensions `k → S → S'`.

## See also

This builds on Mathlib's tensor-product bialgebra map
`Bialgebra.TensorProduct.map`, Mathlib's algebra base-change adjunction
`AlgHom.liftEquiv`, and the Tau Ceti convolution-points API in
`TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic` and
`TauCeti.Algebra.AlgebraicGroup.Hopf.Map`.
-/

public section

open TensorProduct WithConv BialgHom

namespace TauCeti

namespace AlgHom

section MapValue

variable {k K A R S : Type*} [CommSemiring k] [CommSemiring K] [Semiring A]
variable [CommSemiring R] [CommSemiring S] [Algebra k K] [_root_.Bialgebra k A]
variable [Algebra K R] [Algebra k R] [IsScalarTower k K R]
variable [Algebra K S] [Algebra k S] [IsScalarTower k K S]

/-- Base change of points is natural in the value algebra.

Post-composing an `R`-valued point by a `K`-algebra homomorphism `φ : R →ₐ[K] S` and then
base-changing agrees with first base-changing the point and then post-composing by `φ`. -/
lemma _root_.AlgHom.mapValue_baseChangePointsMulEquiv (φ : R →ₐ[K] S)
    (f : WithConv (A →ₐ[k] R)) :
    AlgHom.mapValue (H := K ⊗[k] A) φ
        (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R) f) =
      baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := S)
        (AlgHom.mapValue (H := A) (φ.restrictScalars k) f) := by
  ext a
  simp [AlgHom.mapValue_apply]

/-- The inverse direction of base change is natural in the value algebra.

Restricting a post-composed base-changed point along `a ↦ 1 ⊗ a` agrees with
post-composing the restricted point. -/
lemma _root_.AlgHom.baseChangePointsMulEquiv_symm_mapValue (φ : R →ₐ[K] S)
    (f : WithConv (K ⊗[k] A →ₐ[K] R)) :
    (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := S)).symm
        (AlgHom.mapValue (H := K ⊗[k] A) φ f) =
      AlgHom.mapValue (H := A) (φ.restrictScalars k)
        ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm f) := by
  ext a
  simp only [baseChangePointsMulEquiv_symm_apply, AlgHom.mapValue_apply, AlgHom.coe_comp,
    Function.comp_apply]
  rfl

/-- Base change of points `f ↦ K ⊗[k] f` is natural in the value algebra. -/
lemma _root_.AlgHom.pointsLTensor_mapValue {T T' : Type*} [CommSemiring T] [Algebra k T]
    [CommSemiring T'] [Algebra k T'] (φ : T →ₐ[k] T') (f : WithConv (A →ₐ[k] T)) :
    pointsLTensor K (AlgHom.mapValue φ f) =
      AlgHom.mapValue (Algebra.TensorProduct.lTensor K φ) (pointsLTensor K f) := by
  ext a
  simp

end MapValue

section MapDomain

variable {k K A B R : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
variable [Semiring A] [Semiring B] [_root_.Bialgebra k A] [_root_.Bialgebra k B]
variable [CommSemiring R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]

/-- Base change of points is natural in the coordinate bialgebra.

Pre-composing a `B`-point by a bialgebra morphism `φ : A →ₐc[k] B` and then base-changing
agrees with first base-changing the point and then pre-composing by the scalar extension
`K ⊗[k] A →ₐc[K] K ⊗[k] B`. -/
lemma _root_.BialgHom.baseChangePointsMulEquiv_mapDomain (φ : A →ₐc[k] B)
    (f : WithConv (B →ₐ[k] R)) :
    baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)
        (BialgHom.mapDomain (A := R) φ f) =
      BialgHom.mapDomain (A := R)
        (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ)
        (baseChangePointsMulEquiv (k := k) (K := K) (A := B) (R := R) f) := by
  ext a
  simp [BialgHom.mapDomain_apply]

variable (K R) in
/-- `BialgHom.baseChangePointsMulEquiv_mapDomain` as an equality of monoid homomorphisms. -/
lemma _root_.BialgHom.baseChangePointsMulEquiv_comp_mapDomain (φ : A →ₐc[k] B) :
    (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).toMonoidHom.comp
        (BialgHom.mapDomain (A := R) φ) =
      (BialgHom.mapDomain (A := R)
        (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ)).comp
        (baseChangePointsMulEquiv (k := k) (K := K) (A := B) (R := R)).toMonoidHom :=
  MonoidHom.ext (BialgHom.baseChangePointsMulEquiv_mapDomain φ)

/-- Pointwise form of `BialgHom.baseChangePointsMulEquiv_mapDomain` on pure tensors. -/
lemma _root_.BialgHom.baseChangePointsMulEquiv_mapDomain_apply_tmul (φ : A →ₐc[k] B)
    (f : WithConv (B →ₐ[k] R)) (s : K) (a : A) :
    baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)
        (BialgHom.mapDomain (A := R) φ f) (s ⊗ₜ[k] a) =
      s • f.ofConv (φ a) := by
  rw [baseChangePointsMulEquiv_apply_tmul, BialgHom.mapDomain_apply_apply]

/-- The inverse direction of base change is natural in the coordinate bialgebra.

Restricting along `a ↦ 1 ⊗ a` after pre-composing with the scalar extension of `φ` agrees
with first restricting and then pre-composing by `φ`. -/
lemma _root_.BialgHom.baseChangePointsMulEquiv_symm_mapDomain (φ : A →ₐc[k] B)
    (f : WithConv (K ⊗[k] B →ₐ[K] R)) :
    (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm
        (BialgHom.mapDomain (A := R)
          (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ) f) =
      BialgHom.mapDomain (A := R) φ
        ((baseChangePointsMulEquiv (k := k) (K := K) (A := B) (R := R)).symm f) := by
  ext a
  simp only [baseChangePointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply,
    _root_.Bialgebra.TensorProduct.map_tmul, _root_.BialgHom.id_apply]

/-- Pointwise form of `BialgHom.baseChangePointsMulEquiv_symm_mapDomain`. -/
lemma _root_.BialgHom.baseChangePointsMulEquiv_symm_mapDomain_apply (φ : A →ₐc[k] B)
    (f : WithConv (K ⊗[k] B →ₐ[K] R)) (a : A) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm
        (BialgHom.mapDomain (A := R)
          (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ) f)).ofConv a =
      f.ofConv (1 ⊗ₜ[k] φ a) := by
  simp only [baseChangePointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply,
    _root_.Bialgebra.TensorProduct.map_tmul, _root_.BialgHom.id_apply]

variable (K) in
/-- Base change of base-valued points is natural in the coordinate bialgebra: pre-composing the
base change of a point `f` of `B` by the scalar extension of `φ : A →ₐc[k] B` gives the base change
of `f ∘ φ`. -/
lemma _root_.BialgHom.mapDomain_pointsBaseChange (φ : A →ₐc[k] B) (f : WithConv (B →ₐ[k] k)) :
    BialgHom.mapDomain (A := K) (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ)
        (pointsBaseChange K f) =
      pointsBaseChange K (BialgHom.mapDomain φ f) := by
  ext a
  simp

/-- Base change of points `f ↦ K ⊗[k] f` is natural in the coordinate bialgebra: pre-composing the
base change of a point `f` of `B` by the scalar extension of `φ : A →ₐc[k] B` gives the base change
of `f ∘ φ`. -/
lemma _root_.BialgHom.mapDomain_pointsLTensor {T : Type*} [CommSemiring T] [Algebra k T]
    (φ : A →ₐc[k] B) (f : WithConv (B →ₐ[k] T)) :
    BialgHom.mapDomain (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ)
        (pointsLTensor K f) = pointsLTensor K (BialgHom.mapDomain φ f) := by
  ext a
  simp

variable (K) in
/-- Base change of base-valued points preserves a commuting square: if families of points
`ψ : M →* B(k)` and `ψ' : N →* A(k)` satisfy `mapDomain φ ∘ ψ = ψ' ∘ g`, then so do their base
changes along `k → K`, with `φ` replaced by its scalar extension. Only multiplication and a
distinguished unit are required on the parameter types `M` and `N`. -/
lemma _root_.BialgHom.mapDomain_comp_pointsBaseChange_comp {M N : Type*} [MulOne M] [MulOne N]
    (φ : A →ₐc[k] B) {ψ : M →* WithConv (B →ₐ[k] k)} {ψ' : N →* WithConv (A →ₐ[k] k)}
    {g : M →* N} (h : (BialgHom.mapDomain φ).comp ψ = ψ'.comp g) :
    (BialgHom.mapDomain (A := K)
        (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ)).comp
        ((pointsBaseChange K).comp ψ) = ((pointsBaseChange K).comp ψ').comp g := by
  ext1 m
  simp only [MonoidHom.comp_apply, mapDomain_pointsBaseChange]
  rw [← MonoidHom.comp_apply (BialgHom.mapDomain φ), h, MonoidHom.comp_apply]

end MapDomain

section Tower

variable {k S A : Type*} (S' : Type*) [CommSemiring k] [CommSemiring S] [CommSemiring S']
variable [Semiring A] [_root_.Bialgebra k A] [Algebra k S] [Algebra k S'] [Algebra S S']
variable [IsScalarTower k S S']

/-- Base change of points is compatible with a tower `k → S → S'`: under the inverse tower
comparison, the base change to `S'` of the point of `S ⊗[k] A` given by `g : A →ₐ[k] S` is the point
of `S' ⊗[k] A` given by the composite of `g` with `S → S'`. -/
lemma _root_.BialgHom.mapDomain_baseChangeTowerBialgEquiv_symm_pointsBaseChange
    (g : WithConv (A →ₐ[k] S)) :
    BialgHom.mapDomain (A := S')
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k S A S').symm.toBialgHom
        (pointsBaseChange S' (baseChangePointsMulEquiv g)) =
      baseChangePointsMulEquiv (AlgHom.mapValue (IsScalarTower.toAlgHom k S S') g) := by
  ext a
  simp

end Tower

end AlgHom

end TauCeti
