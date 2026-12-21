/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.BaseTensor
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Stabilizer

/-!
# The fibres of a tensor product of relative Hopf modules

Let `G = Spec H` act on `X = Spec A`, and let `M` and `N` be relative Hopf modules over `A`, that
is, `G`-equivariant quasi-coherent modules on `X`. The fibre of `M ⊗[A] N` at a point `A → T` is the
tensor product over `T` of the two fibres. This file proves that the arrows
(`TauCeti.ComoduleAlgebra.PointHom`) act on it by the tensor product of their actions, and that they
act on the fibres `T` of the unit `A` by their algebra morphisms.

For the stabilizer of a point these are equivalences of representations. So the passage from
equivariant modules to representations of the stabilizer on the fibre respects tensor products and
the unit. In particular the characters of a stabilizer multiply: if it acts on the fibre of a line
bundle by a sign, then it acts trivially on the fibre of the square.

## Main definitions

* `TauCeti.IsRelativeHopfModule.fiberRepresentationBaseTensorEquiv`: the representation of the
  stabilizer on the fibre of `M ⊗[A] N` is the tensor product of the representations on the fibres.
* `TauCeti.IsRelativeHopfModule.fiberRepresentationSelfEquiv`: the representation on the fibre of
  the unit `A` is the trivial representation.

## Main results

* `TauCeti.IsRelativeHopfModule.distribBaseChange_fiberMap`: an arrow acts on the fibre of
  `M ⊗[A] N` by the tensor product of its actions.
* `TauCeti.IsRelativeHopfModule.rid_fiberMap`: an arrow acts on the fibre of `A` by its algebra
  morphism.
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

open Comodule (distribBaseChange_evalBaseChange_tensorCombine)
open ComoduleAlgebra (PointHom stabilizer)

section Bialgebra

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
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s w =>
    induction w with
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | tmul m n =>
      rw [fiberMap_tmul, map_smul, baseTensor_coact, baseTensorCoact_tmul,
        distribBaseChange_evalBaseChange_tensorCombine, distribBaseChange_tmul,
        TensorProduct.map_tmul, fiberMap_tmul, fiberMap_tmul, map_one, one_smul,
        TensorProduct.smul_tmul']

/-- **The action on the fibres respects the unit.** Under the isomorphism `T ⊗[A] A ≃ T`, an arrow
acts on the fibre of `A` by its algebra morphism. -/
theorem rid_fiberMap (x : PointHom R H A S T) (z : S ⊗[A] A) :
    TensorProduct.AlgebraTensorModule.rid A T T (fiberMap A x z) =
      x.toAlgHom (TensorProduct.AlgebraTensorModule.rid A S S z) := by
  have h1 : (1 : A) ∈ Comodule.fixedSubcomodule R H A :=
    Comodule.mem_fixedSubcomodule.2 ComoduleAlgebra.coact_one
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s a =>
    obtain ⟨t, ht⟩ : ∃ t : S, s ⊗ₜ[A] a = t ⊗ₜ 1 :=
      ⟨a • s, by rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]⟩
    rw [ht, fiberMap_tmul_of_mem_fixedSubcomodule x t h1]
    simp

variable (R H A T M N) in
/-- **The representations on the fibres respect tensor products.** The stabilizer of a point acts on
the fibre of `M ⊗[A] N` by the tensor product of its actions on the fibres of `M` and `N`. -/
noncomputable def fiberRepresentationBaseTensorEquiv :
    (fiberRepresentation R H A T (M ⊗[A] N)).Equiv
      ((fiberRepresentation R H A T M).tprod (fiberRepresentation R H A T N)) :=
  .mk (distribBaseChange A T M N) fun g ↦ LinearMap.ext fun z ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      fiberRepresentation_apply, distribBaseChange_fiberMap, Representation.tprod_apply]
    induction distribBaseChange A T M N z with
    | add v w hv hw => rw [map_add, map_add, hv, hw]
    | tmul v w =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, fiberRepresentation_apply,
        fiberRepresentation_apply]

@[simp]
theorem fiberRepresentationBaseTensorEquiv_apply (z : T ⊗[A] (M ⊗[A] N)) :
    fiberRepresentationBaseTensorEquiv R H A T M N z = distribBaseChange A T M N z :=
  (rfl)

variable (R H A T) in
/-- **The representation on the fibre of the unit is trivial.** The stabilizer of a point `A → T`
acts trivially on the fibre `T ⊗[A] A ≃ T` of `A`. -/
noncomputable def fiberRepresentationSelfEquiv :
    (fiberRepresentation R H A T A).Equiv (Representation.trivial T (stabilizer R H A T) T) :=
  .mk (TensorProduct.AlgebraTensorModule.rid A T T) fun g ↦ LinearMap.ext fun z ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      fiberRepresentation_apply, rid_fiberMap, PointHom.ofStabilizer_toAlgHom, AlgHom.id_apply,
      Representation.trivial_apply]

@[simp]
theorem fiberRepresentationSelfEquiv_apply (z : T ⊗[A] A) :
    fiberRepresentationSelfEquiv R H A T z = TensorProduct.AlgebraTensorModule.rid A T T z :=
  (rfl)

/-- **Characters of the stabilizer multiply.** If `g` acts on the fibres of `M` and `N` by the
scalars `u` and `v`, then it acts on the fibre of `M ⊗[A] N` by `u * v`. For `M = N` and
`u * u = 1` the action on the fibre of the square is trivial. -/
theorem fiberRepresentation_baseTensor_eq_smul_one {g : stabilizer R H A T} {u v : T}
    (hu : fiberRepresentation R H A T M g = u • 1) (hv : fiberRepresentation R H A T N g = v • 1) :
    fiberRepresentation R H A T (M ⊗[A] N) g = (u * v) • 1 := by
  refine LinearMap.ext fun z ↦ (distribBaseChange A T M N).injective ?_
  rw [← fiberRepresentationBaseTensorEquiv_apply (R := R) (H := H),
    ← Representation.Equiv.coe_toIntertwiningMap, Representation.IntertwiningMap.isIntertwining,
    Representation.tprod_apply, hu, hv, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    TensorProduct.map_one, smul_smul, Representation.Equiv.coe_toIntertwiningMap,
    fiberRepresentationBaseTensorEquiv_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    one_apply_eq_self, one_apply_eq_self]

end Bialgebra

end TauCeti.IsRelativeHopfModule
