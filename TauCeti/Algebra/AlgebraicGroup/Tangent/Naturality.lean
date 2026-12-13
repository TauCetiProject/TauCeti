/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
import TauCeti.Algebra.DualNumber.Basic

/-!
# Naturality of the tangent and adjoint actions in the coefficient algebra

For a bialgebra `A` over `R`, the tangent space is naturally a functor of the
coefficient algebra:

`B ↦ Derivation R A (Bialgebra.CounitAlgebra R A B)`.

An `R`-algebra homomorphism `φ : B →ₐ[R] C` postcomposes a counit-valued
derivation. The underlying maps of counit algebras are defined in `Tangent.Basic`;
this file packages postcomposition as `Derivation.mapValue`, proves its
functoriality, and, when `A` is a Hopf algebra, shows that it intertwines the adjoint
actions at `B` and `C`.
Together, these statements make the valuewise representations in
`Tangent.Adjoint` into a natural action on the Lie functor.

## Main declarations

* `TauCeti.Bialgebra.CounitAlgebra.mapAlgHom`: the coefficient algebra map.
* `TauCeti.Bialgebra.CounitAlgebra.map`: the same map, linear over the bialgebra
  through the counit actions.
* `Derivation.mapValue`: postcomposition of counit-valued derivations.
* `Derivation.mapValue_adDerivation`: the adjoint action commutes with
  change of coefficient algebra.

The Lie-bracket compatibility, which requires additive inverses, is in
`Tangent.Lie.Naturality`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §14.
-/

public section

namespace Derivation

open TauCeti _root_.Coalgebra WithConv

variable {R A B C : Type*} [CommSemiring R] [CommSemiring A]

section Bialgebra

variable [Bialgebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- Postcomposition of a counit-valued derivation along an algebra homomorphism of
coefficients. This is the functorial map on tangent vectors. -/
noncomputable def mapValue (phi : B →ₐ[R] C) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) →ₗ[R]
      Derivation R A (Bialgebra.CounitAlgebra R A C) :=
  (Bialgebra.CounitAlgebra.map
    (R := R) (A := A) (B := B) (C := C) phi).compDer |>.restrictScalars R

/-- Postcomposition of a counit-valued derivation acts pointwise. -/
@[simp]
lemma mapValue_apply (phi : B →ₐ[R] C)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (a : A) :
    mapValue phi d a = phi (d a) := by
  simp only [mapValue, LinearMap.coe_restrictScalars, Derivation.coe_comp,
    LinearMap.comp_apply, Derivation.coeFn_coe, Bialgebra.CounitAlgebra.map_apply]
  rfl

/-- On underlying linear maps, change of coefficients is postcomposition by the
coefficient algebra map. -/
@[simp]
lemma coe_mapValue_linearMap (phi : B →ₐ[R] C)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    ↑(mapValue phi d) =
      (Bialgebra.CounitAlgebra.mapAlgHom (A := A) phi).toLinearMap.comp
        (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) := by
  ext a
  -- Extensionality presents the left side through its underlying linear map;
  -- `mapValue_apply` is stated through the derivation coercion.
  change mapValue phi d a = _
  rw [mapValue_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Bialgebra.CounitAlgebra.mapAlgHom_apply]
  rfl

/-- Postcomposition by the identity is the identity on counit-valued derivations. -/
@[simp]
theorem mapValue_id :
    mapValue (A := A) (AlgHom.id R B) =
      LinearMap.id (R := R)
        (M := Derivation R A (Bialgebra.CounitAlgebra R A B)) := by
  ext d a
  simp [mapValue]

/-- Postcomposition of counit-valued derivations preserves composition. -/
@[simp]
theorem mapValue_comp {D : Type*} [Semiring D] [Algebra R D]
    (psi : C →ₐ[R] D) (phi : B →ₐ[R] C) :
    mapValue (A := A) (psi.comp phi) =
      (mapValue (A := A) psi).comp (mapValue (A := A) phi) := by
  ext d a
  simp [mapValue]

/-- Counit-valued derivations are determined by their changes of coefficients along a jointly
injective family of algebra homomorphisms. -/
theorem eq_of_forall_mapValue_eq {ι : Type*} {C : ι → Type*} [∀ i, Semiring (C i)]
    [∀ i, Algebra R (C i)] (phi : ∀ i, B →ₐ[R] C i)
    (hphi : ∀ x y, (∀ i, phi i x = phi i y) → x = y)
    {d d' : Derivation R A (Bialgebra.CounitAlgebra R A B)}
    (h : ∀ i, mapValue (phi i) d = mapValue (phi i) d') : d = d' := by
  ext a
  refine hphi _ _ fun i => ?_
  have hi := congr($(h i) a)
  rw [mapValue_apply, mapValue_apply] at hi
  -- `hi` is stated in the counit-algebra synonym of `C i`, the codomain of `phi i`.
  exact hi

open TrivSqZeroExt in
/-- The counit coefficient of the constant dual-number lift of `e` is `e`. -/
theorem fstHom_comp_mapValue_inlAlgHom (e : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    (fstHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).toLinearMap ∘ₗ
        ((Bialgebra.CounitAlgebra.algEquivSelf R A
          (DualNumber (Bialgebra.CounitAlgebra R A B))).toAlgHom.toLinearMap ∘ₗ
          (mapValue ((inlAlgHom R (Bialgebra.CounitAlgebra R A B)
            (Bialgebra.CounitAlgebra R A B)).comp
              (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toAlgHom) e).toLinearMap) =
      e.toLinearMap := by
  ext x
  dsimp
  -- The evaluation lemmas identify the exported counit-algebra type synonyms.
  erw [mapValue_apply, AlgHom.comp_apply, inlAlgHom_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_apply, fstHom_apply, fst_inl,
    Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]

open TrivSqZeroExt in
/-- The infinitesimal coefficient of the constant dual-number lift of `e` vanishes. -/
theorem sndHom_comp_mapValue_inlAlgHom (e : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    ((sndHom (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B)).restrictScalars
        R) ∘ₗ
        ((Bialgebra.CounitAlgebra.algEquivSelf R A
          (DualNumber (Bialgebra.CounitAlgebra R A B))).toAlgHom.toLinearMap ∘ₗ
          (mapValue ((inlAlgHom R (Bialgebra.CounitAlgebra R A B)
            (Bialgebra.CounitAlgebra R A B)).comp
              (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toAlgHom) e).toLinearMap) =
      0 := by
  ext x
  dsimp
  -- As above, evaluate through the counit coefficient identification.
  erw [mapValue_apply, AlgHom.comp_apply, inlAlgHom_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_apply, sndHom_apply, snd_inl]

end Bialgebra

section Adjoint

variable [HopfAlgebra R A] [CommSemiring B] [Algebra R B]
  [CommSemiring C] [Algebra R C]

open TrivSqZeroExt in
/-- Specializing a coefficient-extended tangent point by `DualNumber.lift` agrees with
mapping the original tangent point along the corresponding dual-number algebra map. -/
theorem mapValue_lift_tangentPoint
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (χ : DualNumber (Bialgebra.CounitAlgebra R A B) →ₐ[R] C) :
    let D := Bialgebra.CounitAlgebra R A C
    let φ := (χ.comp (inlAlgHom R (Bialgebra.CounitAlgebra R A B)
      (Bialgebra.CounitAlgebra R A B))).comp
        (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toAlgHom
    let e : DualNumber D →ₐ[R] C := DualNumber.lift
      ⟨((Bialgebra.CounitAlgebra.algEquivSelf R A C).toAlgHom, χ DualNumber.eps),
        by rw [← map_mul, DualNumber.eps_mul_eps, map_zero], fun _ ↦ Commute.all _ _⟩
    AlgHom.mapValue (H := A) e
        (derivationMulEquivTangentKer R A C (Multiplicative.ofAdd (mapValue φ d))).val =
      AlgHom.mapValue χ
        (derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val := by
  intro D φ e
  apply ofConv_injective
  apply AlgHom.ext
  intro x
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  have hscalar (r : R) :
      χ (inl (algebraMap R (Bialgebra.CounitAlgebra R A B) r)) = algebraMap R C r := by
    rw [← inlAlgHom_apply R _ _, (inlAlgHom R _ _).commutes, χ.commutes]
  have hdval : Bialgebra.CounitAlgebra.algEquivSelf R A C (mapValue φ d x) =
      χ (inl (d x)) := by
    rw [mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map]
    simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      inlAlgHom_apply]
  dsimp only [e]
  rw [DualNumber.lift_apply_apply,
    χ.apply_dualNumber
      ((derivationMulEquivTangentKer R A B (Multiplicative.ofAdd d)).val.ofConv x)]
  rw [fst_apply_of_mem_tangentKer (SetLike.coe_mem _),
    fst_apply_of_mem_tangentKer (SetLike.coe_mem _),
    derivationMulEquivTangentKer_apply_snd, derivationMulEquivTangentKer_apply_snd]
  simp only [toAdd_ofAdd, AlgEquiv.coe_toAlgHom]
  rw [hdval, hscalar]
  congr 1
  exact (Bialgebra.CounitAlgebra.algEquivSelf R A C).commutes _

/-- **The adjoint action is natural in the coefficient algebra.** Mapping a point and
a tangent vector along `phi` and then applying the adjoint action gives the same
result as applying the action first and postcomposing the resulting derivation. -/
@[simp]
theorem mapValue_adDerivation (phi : B →ₐ[R] C)
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValue phi (adDerivation B g d) =
      adDerivation C
        (AlgHom.mapValue (R := R) (H := A)
          (Bialgebra.CounitAlgebra.mapAlgHom
            (R := R) (A := A) (B := B) (C := C) phi) g)
        (mapValue phi d) := by
  ext a
  rw [mapValue_apply, adDerivation_apply, adDerivation_apply]
  rw [← Bialgebra.CounitAlgebra.mapAlgHom_apply (A := A) phi]
  -- The algebra-hom coercion and its underlying linear map agree pointwise; the
  -- convolution distribution lemma is stated for the latter.
  change (Bialgebra.CounitAlgebra.mapAlgHom (A := A) phi).toLinearMap
      ((toConv g.ofConv.toLinearMap *
          toConv (↑d : A →ₗ[R] Bialgebra.CounitAlgebra R A B) *
          toConv ((g⁻¹).ofConv.toLinearMap)).ofConv a) = _
  rw [← LinearMap.comp_apply
    (Bialgebra.CounitAlgebra.mapAlgHom (A := A) phi).toLinearMap]
  rw [LinearMap.algHom_comp_convMul_distrib, LinearMap.algHom_comp_convMul_distrib]
  simp only [AlgHom.mapValue_apply, coe_mapValue_linearMap, AlgHom.comp_toLinearMap,
    toConv_ofConv, WithConv.algHom_inv_def, AlgHom.toLinearMap_antipodeComp,
    LinearMap.comp_assoc]

end Adjoint

end Derivation
