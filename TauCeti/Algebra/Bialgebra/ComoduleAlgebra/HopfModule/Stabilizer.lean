/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Fiber

/-!
# The action of a stabilizer on the fibre of a relative Hopf module

Let `G = Spec H` act on `X = Spec A`, and let `N` be a relative Hopf module over `A`, that is, a
`G`-equivariant quasi-coherent module on `X`. The stabilizer of a point `A → T` acts `T`-linearly
on the fibre `T ⊗[A] N`. This file defines the representation and proves one half of the
criterion for descent to the quotient: if the coinvariants of `N` generate `N`, then each
stabilizer acts trivially on the fibre.

A morphism `ψ : S → T` of `A`-algebras changes the ring of a point. Its arrow acts on the fibres by
`s ⊗ n ↦ ψ (s) ⊗ n` (`TauCeti.IsRelativeHopfModule.fiberMap_ofAlgHom_tmul`).

## Main definitions

* `TauCeti.IsRelativeHopfModule.fiberRepresentation`: the representation of the stabilizer of a
  point on the fibre.
* `TauCeti.IsRelativeHopfModule.fiberRepresentationSelfEquiv`: the representation on the fibre of
  the unit `A` is the trivial representation.

## Main results

* `TauCeti.IsRelativeHopfModule.fiberMap_tmul_of_mem_fixedSubcomodule`: every arrow fixes the
  coinvariants.
* `TauCeti.IsRelativeHopfModule.rid_fiberMap`: an arrow acts on the fibre of `A` by its algebra
  morphism.
* `TauCeti.IsRelativeHopfModule.fiberRepresentation_eq_one_of_span_fiber_eq_top`: if the
  coinvariants generate the fibre, then the stabilizer acts trivially on it.
* `TauCeti.IsRelativeHopfModule.fiberRepresentation_eq_one_of_span_eq_top`: if the coinvariants
  generate the module, then all stabilizers act trivially on the fibres.

## References

* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*,
  Automorphic Forms, Shimura Varieties and L-functions I, 1990, III §8, for the role of the
  stabilizers in the descent of equivariant bundles.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact evalBaseChange_one_coact)
open ComoduleAlgebra (PointHom stabilizer)
open _root_.TensorProduct (evalBaseChange evalBaseChange_tmul)

variable {R H A S T N : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring S] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
  [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N]

/-- The arrow of a morphism `ψ` of `A`-algebras acts by `s ⊗ n ↦ ψ (s) ⊗ n`. -/
theorem fiberMap_ofAlgHom_tmul (ψ : S →ₐ[A] T) (s : S) (n : N) :
    fiberMap N (PointHom.ofAlgHom R H ψ) (s ⊗ₜ n) = ψ s ⊗ₜ n := by
  rw [fiberMap_tmul, PointHom.ofAlgHom_point, evalBaseChange_one_coact,
    PointHom.ofAlgHom_toAlgHom, AlgHom.restrictScalars_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

omit [IsScalarTower R A S] in
/-- Every arrow fixes the coinvariants: `s ⊗ n ↦ φ (s) ⊗ n` if `coact n = n ⊗ 1`. -/
theorem fiberMap_tmul_of_mem_fixedSubcomodule (x : PointHom R H A S T) (s : S) {n : N}
    (hn : n ∈ Comodule.fixedSubcomodule R H N) :
    fiberMap N x (s ⊗ₜ n) = x.toAlgHom s ⊗ₜ n := by
  rw [fiberMap_tmul, Comodule.mem_fixedSubcomodule.1 hn, evalBaseChange_tmul,
    AlgHom.toLinearMap_apply, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

omit [IsScalarTower R A S] in
/-- **The action on the fibres respects the unit.** Under the isomorphism `T ⊗[A] A ≃ T`, an arrow
acts on the fibre of `A` by its algebra morphism. -/
theorem rid_fiberMap (x : PointHom R H A S T) (z : S ⊗[A] A) :
    TensorProduct.AlgebraTensorModule.rid A T T (fiberMap A x z) =
      x.toAlgHom (TensorProduct.AlgebraTensorModule.rid A S S z) := by
  obtain ⟨t, rfl⟩ := (TensorProduct.AlgebraTensorModule.rid A S S).symm.surjective z
  rw [TensorProduct.AlgebraTensorModule.rid_symm_apply, fiberMap_tmul_of_mem_fixedSubcomodule x t
    (Comodule.mem_fixedSubcomodule.2 ComoduleAlgebra.coact_one)]
  simp

variable (R H A T N) in
/-- **The action of the stabilizer on the fibre.** The stabilizer of a point `A → T` acts
`T`-linearly on the fibre `T ⊗[A] N` by `g • (t ⊗ n) = ∑ t * g (n₁) ⊗ n₀`. -/
noncomputable def fiberRepresentation : Representation T (stabilizer R H A T) (T ⊗[A] N) where
  toFun g :=
    { toFun := fiberMap N (PointHom.ofStabilizer g)
      map_add' := map_add _
      map_smul' := fun t z ↦ by
        simp only [map_smulₛₗ, RingHom.coe_coe, PointHom.ofStabilizer_toAlgHom, AlgHom.id_apply,
          RingHom.id_apply] }
  map_one' := LinearMap.ext fun z ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk, PointHom.ofStabilizer_one, fiberMap_refl,
      one_apply_eq_self]
  map_mul' g k := LinearMap.ext fun z ↦ by
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [PointHom.ofStabilizer_mul, fiberMap_trans]

/-- The action of the stabilizer is the action of its arrows. -/
theorem fiberRepresentation_apply (g : stabilizer R H A T) (z : T ⊗[A] N) :
    fiberRepresentation R H A T N g z = fiberMap N (PointHom.ofStabilizer g) z :=
  (rfl)

/-- The action of the stabilizer on a pure tensor. -/
@[simp]
theorem fiberRepresentation_tmul (g : stabilizer R H A T) (t : T) (n : N) :
    fiberRepresentation R H A T N g (t ⊗ₜ n) =
      t • evalBaseChange A N g.val.ofConv.toLinearMap (coact (R := R) (C := H) n) := by
  rw [fiberRepresentation_apply, fiberMap_tmul, PointHom.ofStabilizer_toAlgHom,
    PointHom.ofStabilizer_point, AlgHom.id_apply]

variable (R H A T) in
/-- **The representation on the fibre of the unit is trivial.** The stabilizer of a point `A → T`
acts trivially on the fibre `T ⊗[A] A ≃ T` of `A`. -/
noncomputable def fiberRepresentationSelfEquiv :
    (fiberRepresentation R H A T A).Equiv (Representation.trivial T (stabilizer R H A T) T) :=
  .mk (TensorProduct.AlgebraTensorModule.rid A T T) fun g ↦ LinearMap.ext fun z ↦ by
    simpa [fiberRepresentation_apply] using rid_fiberMap (PointHom.ofStabilizer g) z

variable (R H A T) in
/-- The equivalence for the unit is `t ⊗ a ↦ a • t`. -/
@[simp]
theorem fiberRepresentationSelfEquiv_apply (z : T ⊗[A] A) :
    fiberRepresentationSelfEquiv R H A T z = TensorProduct.AlgebraTensorModule.rid A T T z :=
  (rfl)

variable (R H A T) in
/-- The inverse of the equivalence for the unit is `t ↦ t ⊗ 1`. -/
@[simp]
theorem fiberRepresentationSelfEquiv_symm_apply (t : T) :
    (fiberRepresentationSelfEquiv R H A T).symm t =
      (TensorProduct.AlgebraTensorModule.rid A T T).symm t :=
  (rfl)

/-- If the coinvariants of `N` generate the fibre of `N` at a point, then the stabilizer of the
point acts trivially on the fibre. -/
theorem fiberRepresentation_eq_one_of_span_fiber_eq_top
    (h : Submodule.span T
      (TensorProduct.mk A T N 1 '' (Comodule.fixedSubcomodule R H N : Set N)) = ⊤)
    (g : stabilizer R H A T) : fiberRepresentation R H A T N g = 1 := by
  refine LinearMap.ext_on h ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [TensorProduct.mk_apply, fiberRepresentation_apply,
    fiberMap_tmul_of_mem_fixedSubcomodule _ _ hn,
    PointHom.ofStabilizer_toAlgHom, AlgHom.id_apply, one_apply_eq_self]

/-- **Modules that descend have trivial stabilizer actions.** If the coinvariants of `N` generate
`N` over `A`, then the stabilizer of every point acts trivially on the fibre. -/
theorem fiberRepresentation_eq_one_of_span_eq_top
    (h : Submodule.span A (Comodule.fixedSubcomodule R H N : Set N) = ⊤)
    (g : stabilizer R H A T) : fiberRepresentation R H A T N g = 1 :=
  fiberRepresentation_eq_one_of_span_fiber_eq_top
    (by rw [← Submodule.baseChange_span, h, Submodule.baseChange_top]) g

end TauCeti.IsRelativeHopfModule
