/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.Algebra.Lie.Pi.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Slot.Sum

/-!
# The product Lie algebra on the tensor product of its modules

For a finite family of Lie algebras `L i` and modules `V i`, the product Lie algebra
acts on their tensor product by the sum of the individual actions. Restricting to one
factor recovers its action in the corresponding slot. Tensor products of intertwiners
respect the action. For the archimedean part of an automorphic representation, each
factor comes from an infinite place of the ground field.
-/

public section

noncomputable section

open TauCeti.PiTensorProduct
open scoped TensorProduct

namespace LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R]
  (L V : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, LieRingModule (L i) (V i)] [∀ i, LieModule R (L i) (V i)]

/-- The action of the product Lie algebra on the tensor product of its modules,
given by the sum of the actions in the individual slots. -/
def piTensorProduct : (∀ i, L i) →ₗ⁅R⁆ Module.End R (⨂[R] i, V i) where
  toFun X := slotSum ι fun i ↦ toEnd R (L i) (V i) (X i)
  map_add' X Y := by
    simp only [Pi.add_apply, map_add]
    exact slotSum_add (fun i ↦ toEnd R (L i) (V i) (X i))
      (fun i ↦ toEnd R (L i) (V i) (Y i))
  map_smul' c X := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact slotSum_smul c (fun i ↦ toEnd R (L i) (V i) (X i))
  map_lie' {X Y} := by
    simp only [LieAlgebra.Pi.bracket_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      Module.End.mul_eq_comp]
    exact slotSum_commutator (fun i ↦ toEnd R (L i) (V i) (X i))
      (fun i ↦ toEnd R (L i) (V i) (Y i))

/-- The endomorphism of the tensor product associated to `X` is the slot sum of the
endomorphisms given by its components. -/
theorem piTensorProduct_apply (X : ∀ i, L i) :
    piTensorProduct R L V X = slotSum ι (fun i ↦ toEnd R (L i) (V i) (X i)) :=
  (rfl)

/-- On a pure tensor, sum the tensors obtained by replacing `v i` by `⁅X i, v i⁆` in turn. -/
@[simp]
theorem piTensorProduct_tprod (X : ∀ i, L i) (v : ∀ i, V i) :
    piTensorProduct R L V X (PiTensorProduct.tprod R v) =
      ∑ i, PiTensorProduct.tprod R (Function.update v i ⁅X i, v i⁆) := by
  simp only [piTensorProduct_apply, slotSum_tprod, LieModule.toEnd_apply_apply]

/-- Restricting to the Lie algebra at `i` applies its action in the corresponding factor
and the identity everywhere else. -/
theorem piTensorProduct_single (i : ι) (x : L i) :
    piTensorProduct R L V (Pi.single i x) =
      PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i (toEnd R (L i) (V i) x)) := by
  rw [piTensorProduct_apply, ← slotSum_single]
  exact congrArg (slotSum ι)
    (Pi.single_op (fun k ↦ ⇑(toEnd R (L k) (V k))) (fun _ ↦ map_zero _) i x).symm

/-- The action of the `i`th Lie algebra changes just the `i`th entry of a pure tensor. -/
@[simp high] theorem piTensorProduct_single_tprod (i : ι) (x : L i) (v : ∀ i, V i) :
    piTensorProduct R L V (Pi.single i x) (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R (Function.update v i ⁅x, v i⁆) := by
  rw [piTensorProduct_single, PiTensorProduct.map_tprod]
  refine congrArg _ (funext fun j ↦ ?_)
  simpa only [LinearMap.id_apply, LieModule.toEnd_apply_apply] using
    Function.apply_update (fun k (e : Module.End R (V k)) ↦ e (v k))
      (fun _ ↦ LinearMap.id) i (toEnd R (L i) (V i) x) j

variable {L V} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  [∀ i, LieRingModule (L i) (W i)] [∀ i, LieModule R (L i) (W i)]

/-- A tensor product of intertwiners intertwines the two product Lie algebra actions. -/
theorem piTensorProduct_comp_map (f : ∀ i, V i →ₗ⁅R,L i⁆ W i) (X : ∀ i, L i) :
    piTensorProduct R L W X ∘ₗ PiTensorProduct.map (fun i ↦ (f i).toLinearMap) =
      PiTensorProduct.map (fun i ↦ (f i).toLinearMap) ∘ₗ piTensorProduct R L V X := by
  rw [piTensorProduct_apply, piTensorProduct_apply]
  refine slotSum_comp_map _ fun i ↦ ?_
  ext v
  simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, LieModuleHom.coe_toLinearMap,
    LieModuleHom.map_lie]

end LieModule
