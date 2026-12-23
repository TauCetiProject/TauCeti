/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation

/-!
# The adjoint action on the kernel of reduction modulo an ideal of square zero

Let `G = Spec H` be an affine group over a commutative ring `k`, and let `I` be an ideal of a
commutative `k`-algebra `R` with `I * I = ⊥`. By
`TauCeti.HopfAlgebra.congruenceSubgroupEquivCotangentHom`, the kernel `G(R)_I` of `G(R) → G(R ⧸ I)`
is the group of `k`-linear maps from the cotangent space at the identity to `I`. This file regards
such a map as an `R`-valued tangent vector and proves that conjugation by a point of `G(R)` on
`G(R)_I` is the adjoint action on tangent vectors.

## Main declarations

* `TauCeti.HopfAlgebra.congruenceTangentVector`: the tangent vector `h ↦ x(h) - ε(h)` of a point `x`
  of `G(R)_I`.
* `TauCeti.HopfAlgebra.congruenceTangentVector_conjNormal`: the tangent vector of `g x g⁻¹` is
  `Ad(g)` of the tangent vector of `x`.
* `TauCeti.HopfAlgebra.congruenceSubgroupMapOfCotangent`: the homomorphism `G'(R)_I → G(R)_I` given
  by a linear map from the cotangent space of `G` to that of `G'`.
* `TauCeti.HopfAlgebra.congruenceSubgroupEquivCotangentHom_congruenceSubgroupMapOfCotangent`: on
  linear maps of cotangent spaces, this homomorphism is composition with the given map.
* `TauCeti.HopfAlgebra.congruenceSubgroupMapOfCotangent_mapValue`: this homomorphism is natural in
  `R`.
* `TauCeti.HopfAlgebra.congruenceSubgroupMapOfCotangent_mapDomain`: for a section of the cotangent
  map of `G → G'`, it is a retraction of the map of points.
* `TauCeti.HopfAlgebra.congruenceSubgroupMapOfCotangent_conjNormal`: it is equivariant for
  conjugation if the linear map is equivariant for the adjoint actions.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.7.
-/

public section

open Coalgebra Derivation WithConv

namespace TauCeti.HopfAlgebra

open TauCeti.Bialgebra

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing R]
  [Algebra k R] {I : Ideal R} (hI : I * I ≤ ⊥)

/-- For `I * I = ⊥`, the `R`-valued tangent vector `h ↦ x(h) - ε(h)` of a point `x` of `G(R)` over
the identity of `G(R ⧸ I)`. -/
noncomputable def congruenceTangentVector (x : congruenceSubgroup k H I) :
    Derivation k H (CounitAlgebra k H R) :=
  cotangentLinearEquiv
    ((I.subtype.restrictScalars k) ∘ₗ (congruenceSubgroupEquivCotangentHom k H hI x).toAdd)

/-- The tangent vector of `x` corresponds to the linear map of `x` on the cotangent space. -/
theorem congruenceTangentVector_def (x : congruenceSubgroup k H I) :
    congruenceTangentVector hI x = cotangentLinearEquiv
      ((I.subtype.restrictScalars k) ∘ₗ (congruenceSubgroupEquivCotangentHom k H hI x).toAdd) :=
  (rfl)

/-- The tangent vector of a point `x` has the value `x(h) - ε(h)` at `h`. -/
@[simp]
theorem congruenceTangentVector_apply (x : congruenceSubgroup k H I) (h : H) :
    congruenceTangentVector hI x h = x.val.ofConv h - algebraMap k R (counit h) := by
  rw [congruenceTangentVector_def, cotangentLinearEquiv_apply_apply]
  exact coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap hI x h

/-- A point over the identity is determined by its tangent vector. -/
theorem congruenceTangentVector_injective :
    Function.Injective (congruenceTangentVector (k := k) (H := H) hI) := by
  intro x y hxy
  refine Subtype.ext (ofConv_injective (AlgHom.ext fun h ↦ ?_))
  have h' := DFunLike.congr_fun hxy h
  rw [congruenceTangentVector_apply, congruenceTangentVector_apply] at h'
  exact sub_left_injective h'

/-- In the convolution algebra, the tangent vector of a point `x` is `x - 1`. -/
theorem toConv_congruenceTangentVector (x : congruenceSubgroup k H I) :
    toConv (congruenceTangentVector hI x : H →ₗ[k] CounitAlgebra k H R) =
      toConv (pointInCounitAlgebra R x.val).ofConv.toLinearMap - 1 := by
  refine ofConv_injective (LinearMap.ext fun h ↦ ?_)
  rw [ofConv_sub, LinearMap.sub_apply, LinearMap.convOne_apply, CounitAlgebra.algebraMap_base,
    ofConv_toConv, ofConv_toConv, AlgHom.toLinearMap_apply, pointInCounitAlgebra_apply]
  exact congruenceTangentVector_apply hI x h

/-- The point `g x g⁻¹`, as a linear map with values in the counit coefficients, is the convolution
product of `g`, `x` and `g⁻¹`. -/
private theorem toConv_pointInCounitAlgebra_conj (g x : WithConv (H →ₐ[k] R)) :
    toConv (pointInCounitAlgebra R (g * x * g⁻¹)).ofConv.toLinearMap =
      toConv (pointInCounitAlgebra R g).ofConv.toLinearMap *
        toConv (pointInCounitAlgebra R x).ofConv.toLinearMap *
        toConv (pointInCounitAlgebra R g)⁻¹.ofConv.toLinearMap := by
  simp only [map_mul, map_inv, AlgHom.toLinearMap_convMul]

/-- **Conjugation on the kernel of reduction is the adjoint action.** For `I * I = ⊥`, the tangent
vector of the conjugate `g x g⁻¹` of a point `x` over the identity of `G(R ⧸ I)` is `Ad(g)` of the
tangent vector of `x`. -/
theorem congruenceTangentVector_conjNormal (g : WithConv (H →ₐ[k] R))
    (x : congruenceSubgroup k H I) :
    congruenceTangentVector hI (MulAut.conjNormal g x) =
      adDerivation R (pointInCounitAlgebra R g) (congruenceTangentVector hI x) := by
  have hg : toConv (pointInCounitAlgebra R g).ofConv.toLinearMap *
      toConv (pointInCounitAlgebra R g)⁻¹.ofConv.toLinearMap = 1 := by
    rw [← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne]
  refine toConv_coe_inj.mp ?_
  rw [toConv_coe_adDerivation, toConv_congruenceTangentVector, toConv_congruenceTangentVector,
    MulAut.conjNormal_apply, toConv_pointInCounitAlgebra_conj]
  simp only [mul_sub, sub_mul, mul_one, hg]

section Pullback

variable {H' : Type*} [CommRing H'] [_root_.HopfAlgebra k H']
  (s : CotangentSpace k H →ₗ[k] CotangentSpace k H')

/-- For `I * I = ⊥`, a linear map `s` from the cotangent space of `G` to that of `G'` gives a
homomorphism `G'(R)_I → G(R)_I` between the kernels of reduction. On the linear maps from the
cotangent spaces to `I`, it is composition with `s`. -/
noncomputable def congruenceSubgroupMapOfCotangent :
    congruenceSubgroup k H' I →* congruenceSubgroup k H I :=
  (congruenceSubgroupEquivCotangentHom k H hI).symm.toMonoidHom.comp <|
    (LinearMap.lcomp k I s).toAddMonoidHom.toMultiplicative.comp
      (congruenceSubgroupEquivCotangentHom k H' hI).toMonoidHom

/-- On the linear maps from the cotangent spaces to `I`, the homomorphism
`congruenceSubgroupMapOfCotangent` is composition with `s`. -/
@[simp]
theorem congruenceSubgroupEquivCotangentHom_congruenceSubgroupMapOfCotangent
    (x : congruenceSubgroup k H' I) :
    congruenceSubgroupEquivCotangentHom k H hI (congruenceSubgroupMapOfCotangent hI s x) =
      .ofAdd ((congruenceSubgroupEquivCotangentHom k H' hI x).toAdd ∘ₗ s) :=
  (congruenceSubgroupEquivCotangentHom k H hI).apply_symm_apply _

/-- The tangent vector of the image is the composition of the linear map of `x` with `s`. -/
theorem congruenceTangentVector_congruenceSubgroupMapOfCotangent (x : congruenceSubgroup k H' I) :
    congruenceTangentVector hI (congruenceSubgroupMapOfCotangent hI s x) =
      cotangentLinearEquiv
        (cotangentLinearEquiv.symm (congruenceTangentVector hI x) ∘ₗ s) := by
  rw [congruenceTangentVector_def, congruenceTangentVector_def, LinearEquiv.symm_apply_apply,
    congruenceSubgroupEquivCotangentHom_congruenceSubgroupMapOfCotangent, toAdd_ofAdd,
    LinearMap.comp_assoc]

/-- The value of the image at `h`, if `s` sends the class of `h` to the class of `h'`. -/
theorem congruenceSubgroupMapOfCotangent_apply (x : congruenceSubgroup k H' I) (h : H) (h' : H')
    (hs : s (cotangentMap k H h) = cotangentMap k H' h') :
    (congruenceSubgroupMapOfCotangent hI s x).val.ofConv h - algebraMap k R (Coalgebra.counit h) =
      x.val.ofConv h' - algebraMap k R (Coalgebra.counit h') := by
  rw [← congruenceTangentVector_apply hI, congruenceTangentVector_congruenceSubgroupMapOfCotangent,
    cotangentLinearEquiv_apply_apply, LinearMap.comp_apply, hs, congruenceTangentVector_def,
    LinearEquiv.symm_apply_apply]
  exact coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap hI x h'

/-- The homomorphism is natural in the ring of values. -/
theorem congruenceSubgroupMapOfCotangent_mapValue {B : Type*} [CommRing B] [Algebra k B]
    {J : Ideal B} (hJ : J * J ≤ ⊥) (f : R →ₐ[k] B) (x : congruenceSubgroup k H' I)
    (y : congruenceSubgroup k H' J) (hxy : y.val = AlgHom.mapValue f x.val) :
    (congruenceSubgroupMapOfCotangent hJ s y).val =
      AlgHom.mapValue f (congruenceSubgroupMapOfCotangent hI s x).val := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  obtain ⟨h', hh'⟩ := cotangentMap_surjective k H' (s (cotangentMap k H h))
  have hx := congrArg f (congruenceSubgroupMapOfCotangent_apply hI s x h h' hh'.symm)
  have hy := congruenceSubgroupMapOfCotangent_apply hJ s y h h' hh'.symm
  rw [hxy] at hy
  simp only [map_sub, AlgHom.commutes, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply] at hx hy ⊢
  exact sub_left_injective (hy.trans hx.symm)

/-- If `s` is a section of the cotangent map of `φ`, then the homomorphism is a retraction of the
map of points of `φ`. -/
theorem congruenceSubgroupMapOfCotangent_mapDomain (φ : H' →ₐc[k] H)
    (hs : cotangentSpaceMap φ ∘ₗ s = LinearMap.id) (x : congruenceSubgroup k H I)
    (y : congruenceSubgroup k H' I) (hxy : y.val = BialgHom.mapDomain φ x.val) :
    congruenceSubgroupMapOfCotangent hI s y = x := by
  refine Subtype.ext (ofConv_injective (AlgHom.ext fun h ↦ ?_))
  obtain ⟨h', hh'⟩ := cotangentMap_surjective k H' (s (cotangentMap k H h))
  have hy := congruenceSubgroupMapOfCotangent_apply hI s y h h' hh'.symm
  have hφ : cotangentMap k H (φ h') = cotangentMap k H h := by
    rw [← cotangentSpaceMap_cotangentMap, hh']
    exact LinearMap.congr_fun hs _
  have hx (a : H) := coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap hI x a
  have h₂ := (hx (φ h')).symm.trans ((congrArg (fun c ↦
    (((congruenceSubgroupEquivCotangentHom k H hI x).toAdd c : I) : R)) hφ).trans (hx h))
  rw [hxy, BialgHom.mapDomain_apply, ofConv_toConv] at hy
  have hc : (Coalgebra.counit (φ h') : k) = Coalgebra.counit h' :=
    CoalgHomClass.counit_comp_apply φ h'
  rw [hc] at h₂
  exact sub_left_injective (hy.trans h₂)

variable [Module.Finite k (CotangentSpace k H')] [Module.Projective k (CotangentSpace k H')]
  [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]

attribute [local instance] adjointComodule

/-- If the transpose of `s` intertwines the adjoint actions of the points `g'` and `g`, then the
homomorphism intertwines the conjugations by `g'` and `g`. -/
theorem congruenceSubgroupMapOfCotangent_conjNormal (g' : WithConv (H' →ₐ[k] R))
    (g : WithConv (H →ₐ[k] R))
    (hs : ∀ z, s.dualMap.baseChange R
      (Comodule.endOfPoint (Module.Dual k (CotangentSpace k H')) g'.ofConv z) =
        Comodule.endOfPoint (Module.Dual k (CotangentSpace k H)) g.ofConv
          (s.dualMap.baseChange R z))
    (x : congruenceSubgroup k H' I) :
    congruenceSubgroupMapOfCotangent hI s (MulAut.conjNormal g' x) =
      MulAut.conjNormal g (congruenceSubgroupMapOfCotangent hI s x) := by
  apply congruenceTangentVector_injective hI
  obtain ⟨z, hz⟩ := (tangentScalarExtensionEquiv (R := k) (A := H') (B := R)).surjective
    (congruenceTangentVector hI x)
  -- On tensors, pulling back along `s` is `s.dualMap`, and `Ad` is the action of the point.
  have hpull (w : TensorProduct k R (Module.Dual k (CotangentSpace k H'))) :
      cotangentLinearEquiv
          (cotangentLinearEquiv.symm (tangentScalarExtensionEquiv w) ∘ₗ s) =
        tangentScalarExtensionEquiv (s.dualMap.baseChange R w) := by
    rw [tangentScalarExtensionEquiv_baseChange_dualMap]
  have had' : adDerivation R (pointInCounitAlgebra R g') (tangentScalarExtensionEquiv z) =
      tangentScalarExtensionEquiv
        (Comodule.endOfPoint (Module.Dual k (CotangentSpace k H')) g'.ofConv z) := by
    rw [← tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of k R)]
  have had (w : TensorProduct k R (Module.Dual k (CotangentSpace k H))) :
      adDerivation R (pointInCounitAlgebra R g) (tangentScalarExtensionEquiv w) =
        tangentScalarExtensionEquiv
          (Comodule.endOfPoint (Module.Dual k (CotangentSpace k H)) g.ofConv w) := by
    rw [← tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of k R)]
  rw [congruenceTangentVector_conjNormal, congruenceTangentVector_congruenceSubgroupMapOfCotangent,
    congruenceTangentVector_congruenceSubgroupMapOfCotangent, congruenceTangentVector_conjNormal,
    ← hz, had', hpull, hpull, had, hs]

end Pullback

end TauCeti.HopfAlgebra
