/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.BaseTensor
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Stabilizer

/-!
# The fibres of a tensor product of relative Hopf modules

Let `G = Spec H` act on `X = Spec A`, and let `M` and `N` be relative Hopf modules over `A`, that
is, `G`-equivariant quasi-coherent modules on `X`. The fibre of `M ⊗[A] N` at a point `A → T` is the
tensor product over `T` of the two fibres. This file proves that the arrows
(`TauCeti.ComoduleAlgebra.PointHom`) act on it by the tensor product of their actions.

For the stabilizer of a point this is an equivalence of representations. So the passage from
equivariant modules to representations of the stabilizer on the fibre respects tensor products. In
particular the characters of a stabilizer multiply: if it acts on the fibre of a line bundle by a
sign, then it acts trivially on the fibre of the square. The statement for the unit `A` is
`TauCeti.IsRelativeHopfModule.fiberRepresentationSelfEquiv`.

## Main definitions

* `TauCeti.IsRelativeHopfModule.fiberRepresentationBaseTensorEquiv`: the representation of the
  stabilizer on the fibre of `M ⊗[A] N` is the tensor product of the representations on the fibres.

## Main results

* `TauCeti.IsRelativeHopfModule.distribBaseChange_fiberMap`: an arrow acts on the fibre of
  `M ⊗[A] N` by the tensor product of its actions.
* `TauCeti.IsRelativeHopfModule.fiberRepresentation_baseTensor_eq_smul_one`: scalar actions
  multiply.

## References

* P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift II, 1990, §1.7, for the tensor
  product of representations of a groupoid.
* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*,
  Automorphic Forms, Shimura Varieties and L-functions I, 1990, III §8, for the role of the
  stabilizers in the descent of equivariant bundles.
-/

public section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange distribBaseChange_tmul)

namespace TauCeti.IsRelativeHopfModule

open ComoduleAlgebra (PointHom stabilizer)

variable {R H A S T M N : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring S] [Algebra R S] [Algebra A S]
  [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

variable [Comodule R H M] [IsRelativeHopfModule R H A M]
  [Comodule R H N] [IsRelativeHopfModule R H A N]

attribute [local instance] baseTensor isRelativeHopfModule_baseTensor

/-- **The action on the fibres respects tensor products.** Under the isomorphism
`T ⊗[A] (M ⊗[A] N) ≃ (T ⊗[A] M) ⊗[T] (T ⊗[A] N)`, an arrow acts on the fibre of `M ⊗[A] N` by the
tensor product of its actions on the fibres of `M` and `N`. -/
theorem distribBaseChange_fiberMap (x : PointHom R H A S T) (z : S ⊗[A] (M ⊗[A] N)) :
    distribBaseChange A T M N (fiberMap (M ⊗[A] N) x z) =
      TensorProduct.map (fiberMap M x) (fiberMap N x) (distribBaseChange A S M N z) := by
  let e := distribBaseChange A T M N
  let e' := distribBaseChange A S M N
  have h : e.toLinearMap.comp (fiberMap (M ⊗[A] N) x) =
      (TensorProduct.map (fiberMap M x) (fiberMap N x)).comp e'.toLinearMap := by
    refine LinearMap.ext_one_tmul_tmul fun m n ↦ ?_
    simp only [e, e', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fiberMap_tmul, map_one,
      one_smul, baseTensor_coact, baseTensorCoact_tmul, distribBaseChange_tmul,
      TensorProduct.map_tmul, AlgHom.distribBaseChange_evalBaseChange_tensorCombine]
  exact LinearMap.congr_fun h z

variable (R H A T M N) in
/-- **The representations on the fibres respect tensor products.** The stabilizer of a point acts on
the fibre of `M ⊗[A] N` by the tensor product of its actions on the fibres of `M` and `N`. -/
noncomputable def fiberRepresentationBaseTensorEquiv :
    (fiberRepresentation R H A T (M ⊗[A] N)).Equiv
      ((fiberRepresentation R H A T M).tprod (fiberRepresentation R H A T N)) :=
  .mk (distribBaseChange A T M N) fun g ↦ LinearMap.ext_one_tmul_tmul fun m n ↦ by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fiberRepresentation_apply,
      distribBaseChange_tmul, Representation.tprod_apply, TensorProduct.map_tmul] using
      distribBaseChange_fiberMap (PointHom.ofStabilizer g) (1 ⊗ₜ (m ⊗ₜ n))

variable (R H A T M N) in
/-- The equivalence for a tensor product is `t ⊗ (m ⊗ n) ↦ (t ⊗ m) ⊗ (1 ⊗ n)`. -/
@[simp]
theorem fiberRepresentationBaseTensorEquiv_apply (z : T ⊗[A] (M ⊗[A] N)) :
    fiberRepresentationBaseTensorEquiv R H A T M N z = distribBaseChange A T M N z :=
  (rfl)

variable (R H A T M N) in
/-- The inverse of the equivalence for a tensor product is
`(t ⊗ m) ⊗ (t' ⊗ n) ↦ (t * t') ⊗ (m ⊗ n)`. -/
@[simp]
theorem fiberRepresentationBaseTensorEquiv_symm_apply
    (z : (T ⊗[A] M) ⊗[T] (T ⊗[A] N)) :
    (fiberRepresentationBaseTensorEquiv R H A T M N).symm z = (distribBaseChange A T M N).symm z :=
  (rfl)

/-- **Characters of the stabilizer multiply.** If `g` acts on the fibres of `M` and `N` by the
scalars `u` and `v`, then it acts on the fibre of `M ⊗[A] N` by `u * v`. For `M = N` and
`u * u = 1` the action on the fibre of the square is trivial. -/
theorem fiberRepresentation_baseTensor_eq_smul_one {g : stabilizer R H A T} {u v : T}
    (hu : fiberRepresentation R H A T M g = u • 1) (hv : fiberRepresentation R H A T N g = v • 1) :
    fiberRepresentation R H A T (M ⊗[A] N) g = (u * v) • 1 := by
  have h : TensorProduct.map (u • (1 : Module.End T (T ⊗[A] M)))
      (v • (1 : Module.End T (T ⊗[A] N))) = (u * v) • 1 := by
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_one, smul_smul]
  let e := fiberRepresentationBaseTensorEquiv R H A T M N
  refine e.toLinearEquiv.conj.injective ?_
  rw [e.conj_apply_self, Representation.tprod_apply, hu, hv, h, map_smul, Module.End.one_eq_id,
    Module.End.one_eq_id, LinearEquiv.conj_id]

end TauCeti.IsRelativeHopfModule
