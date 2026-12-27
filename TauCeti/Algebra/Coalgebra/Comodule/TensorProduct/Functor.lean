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
is exact (`shortExact_map_tensorLeftFunctor`). Over a field with a
commutative Hopf algebra, it also preserves injective comodules. For a commutative
bialgebra, `tensorCommIso` exchanges the two factors.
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

section CommSemiring

variable {A : Type v} [CommSemiring A] [Bialgebra R A]

private noncomputable def tensorCommHom (M N : ComoduleCat.{u, v, w} R A) :
    (tensorLeftFunctor M).obj N ⟶ (tensorLeftFunctor N).obj M where
  toLinearMap := (TensorProduct.comm R M N).toLinearMap
  map_coact := by
    change TensorProduct.map (TensorProduct.comm R M N).toLinearMap LinearMap.id ∘ₗ
      Comodule.tensorCoact (R := R) (C := A) (M := M) (N := N) =
        Comodule.tensorCoact (R := R) (C := A) (M := N) (N := M) ∘ₗ
          (TensorProduct.comm R M N).toLinearMap
    apply TensorProduct.ext'
    intro m n
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul, Comodule.tensorCoact_tmul, Comodule.tensorCoact_tmul]
    exact Comodule.tensorCombine_comm _ _

/-- Over a commutative bialgebra, exchanging the tensor factors respects the diagonal
coaction. The inverse exchanges the factors again. -/
noncomputable def tensorCommIso (M N : ComoduleCat.{u, v, w} R A) :
    (tensorLeftFunctor M).obj N ≅ (tensorLeftFunctor N).obj M where
  hom := tensorCommHom M N
  inv := tensorCommHom N M
  hom_inv_id := by
    apply Comodule.Hom.ext
    intro x
    exact (TensorProduct.comm R M N).symm_apply_apply x
  inv_hom_id := by
    apply Comodule.Hom.ext
    intro x
    exact (TensorProduct.comm R N M).symm_apply_apply x

end CommSemiring

end Semiring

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
