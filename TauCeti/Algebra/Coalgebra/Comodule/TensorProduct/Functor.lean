/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Left tensoring of comodules

For comodules over a flat bialgebra, left tensoring by a comodule with flat underlying module
is exact (`TauCeti.ComoduleCat.shortExact_map_tensorLeftFunctor`). Over a commutative bialgebra, the
tensor products `M ⊗ N` and `N ⊗ M` are isomorphic
(`TauCeti.ComoduleCat.tensorLeftFunctorObjComm`). Over a field with a commutative Hopf algebra, left
tensoring also preserves injective comodules.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u v w

section Semiring

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Bialgebra R C]

attribute [local instance] Comodule.tensor

/-- Left tensoring by a comodule. -/
-- Consumers use the underlying tensor-product type in the existing tensor comparison maps.
@[expose]
noncomputable def tensorLeftFunctor (M : ComoduleCat.{u, v, w} R C) :
    ComoduleCat.{u, v, w} R C ⥤ ComoduleCat.{u, v, w} R C where
  obj N := of R C (M ⊗[R] N)
  map g := Comodule.Hom.tensorMap (𝟙 M) g
  map_id _ := Comodule.Hom.tensorMap_id
  map_comp g h := by
    -- The categorical composites are composition of the underlying comodule homomorphisms.
    change Comodule.Hom.tensorMap (Comodule.Hom.id R C M) (h.comp g) =
      (Comodule.Hom.tensorMap (Comodule.Hom.id R C M) h).comp
        (Comodule.Hom.tensorMap (Comodule.Hom.id R C M) g)
    rw [← Comodule.Hom.tensorMap_comp, Comodule.Hom.id_comp]

/-- The object of left tensoring is the tensor product with diagonal coaction. -/
@[simp]
theorem tensorLeftFunctor_obj (M N : ComoduleCat.{u, v, w} R C) :
    (tensorLeftFunctor M).obj N = of R C (M ⊗[R] N) := (rfl)

/-- On morphisms, left tensoring tensors the map with the identity of the fixed factor. -/
@[simp]
theorem tensorLeftFunctor_map (M : ComoduleCat.{u, v, w} R C)
    {V W : ComoduleCat.{u, v, w} R C} (g : V ⟶ W) :
    (tensorLeftFunctor M).map g = Comodule.Hom.tensorMap (𝟙 M) g := (rfl)

end Semiring

section CommSemiring

variable {R : Type u} [CommSemiring R] {C : Type v} [CommSemiring C] [Bialgebra R C]

attribute [local instance] Comodule.tensor

/-- Over a commutative bialgebra, the swap `m ⊗ n ↦ n ⊗ m` is an isomorphism of comodules
`M ⊗ N ≅ N ⊗ M`. -/
noncomputable def tensorLeftFunctorObjComm (M N : ComoduleCat.{u, v, w} R C) :
    (tensorLeftFunctor M).obj N ≅ (tensorLeftFunctor N).obj M :=
  isoOfLinearEquiv R C (M := .of R C (M ⊗[R] N)) (N := .of R C (N ⊗[R] M))
    (TensorProduct.comm R M N)
    (Comodule.tensorCoact_comm (R := R) (C := C) (M := M) (N := N))

/-- The isomorphism `M ⊗ N ≅ N ⊗ M` sends `m ⊗ n` to `n ⊗ m`. -/
@[simp]
theorem tensorLeftFunctorObjComm_hom_apply (M N : ComoduleCat.{u, v, w} R C) (m : M) (n : N) :
    dsimp% (tensorLeftFunctorObjComm M N).hom (m ⊗ₜ[R] n) = n ⊗ₜ[R] m := by
  rw [tensorLeftFunctorObjComm]
  exact (isoOfLinearEquiv_hom_apply R C (M := .of R C (M ⊗[R] N))
    (N := .of R C (N ⊗[R] M)) _ _ _).trans (TensorProduct.comm_tmul R M N m n)

/-- The inverse tensor swap sends `n ⊗ m` to `m ⊗ n`. -/
@[simp]
theorem tensorLeftFunctorObjComm_inv_apply (M N : ComoduleCat.{u, v, w} R C) (n : N) (m : M) :
    dsimp% (tensorLeftFunctorObjComm M N).inv (n ⊗ₜ[R] m) = m ⊗ₜ[R] n := by
  rw [tensorLeftFunctorObjComm]
  exact (isoOfLinearEquiv_inv_apply R C (M := .of R C (M ⊗[R] N))
    (N := .of R C (N ⊗[R] M)) _ _ _).trans (TensorProduct.comm_symm_tmul R M N m n)

/-- The inverse of the swap `M ⊗ N ≅ N ⊗ M` is the swap `N ⊗ M ≅ M ⊗ N`. -/
@[simp]
theorem tensorLeftFunctorObjComm_symm (M N : ComoduleCat.{u, v, w} R C) :
    (tensorLeftFunctorObjComm M N).symm = tensorLeftFunctorObjComm N M := by
  apply Iso.ext
  rw [Iso.symm_hom]
  apply Comodule.Hom.toLinearMap_injective
  exact TensorProduct.ext' fun n m ↦
    (tensorLeftFunctorObjComm_inv_apply M N n m).trans
      (tensorLeftFunctorObjComm_hom_apply N M n m).symm

/-- The tensor swap carries a map on the second factor to the same map on the first factor. -/
@[reassoc]
theorem tensorLeftFunctorObjComm_naturality (M : ComoduleCat.{u, v, w} R C)
    {N N' : ComoduleCat.{u, v, w} R C} (g : N ⟶ N') :
    (tensorLeftFunctor M).map g ≫ (tensorLeftFunctorObjComm M N').hom =
      (tensorLeftFunctorObjComm M N).hom ≫ Comodule.Hom.tensorMap g (𝟙 M) := by
  apply Comodule.Hom.toLinearMap_injective
  rw [tensorLeftFunctor_map, tensorLeftFunctorObjComm, tensorLeftFunctorObjComm]
  -- The composition uses the functor's object types, so the bundled-to-linear rewrite lemmas
  -- do not match the unfolded swap. The underlying composite reduces to tensor maps and comm.
  exact (TensorProduct.map_comp_comm_eq g.toLinearMap (LinearMap.id : M →ₗ[R] M)).symm

end CommSemiring

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C]

instance (M : ComoduleCat.{u, v, w} R C) : (tensorLeftFunctor M).Additive where
  map_add := by
    intro V W g h
    apply Comodule.Hom.toLinearMap_injective
    rw [toLinearMap_add]
    simp only [tensorLeftFunctor_map, Comodule.Hom.tensorMap_toLinearMap, toLinearMap_add]
    exact TensorProduct.map_add_right _ _ _

/-- Tensoring by a flat comodule preserves homology. -/
instance [Module.Flat R C] (M : ComoduleCat.{u, v, w} R C) [Module.Flat R M] :
    (tensorLeftFunctor M).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  exact (ShortComplex.comoduleCat_exact_iff_function_exact _).2 <|
    Module.Flat.lTensor_exact M ((ShortComplex.comoduleCat_exact_iff_function_exact S).1 hS)

/-- Tensoring on the left by a flat comodule preserves short exact sequences. -/
theorem shortExact_map_tensorLeftFunctor [Module.Flat R C]
    {S : ShortComplex (ComoduleCat.{u, v, w} R C)} (hS : S.ShortExact)
    (M : ComoduleCat.{u, v, w} R C)
    [Module.Flat R M] : (S.map (tensorLeftFunctor M)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact hS.map (tensorLeftFunctor M)

/-- Over a field, left tensoring over a commutative Hopf algebra preserves injective comodules. -/
instance instPreservesInjectiveObjectsTensorLeftFunctor {k : Type u} [Field k]
    {H : Type v} [CommSemiring H] [HopfAlgebra k H]
    (M : ComoduleCat.{u, v, max v w} k H) : (tensorLeftFunctor M).PreservesInjectiveObjects where
  injective_obj {X} _ := injective_tensor.{u, v, w} M X

end TauCeti.ComoduleCat
