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

The differential acts by the sum of the actions on the individual tensor
factors. In the archimedean part of an automorphic representation each factor
comes from an infinite place of the ground field.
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

/-- The Lie algebra of a product acts on the tensor product by differentiating
one factor at a time. -/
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
    simp only [LieAlgebra.Pi.bracket_apply, LieHom.map_lie]
    exact slotSum_commutator (fun i ↦ toEnd R (L i) (V i) (X i))
      (fun i ↦ toEnd R (L i) (V i) (Y i))

theorem piTensorProduct_apply (X : ∀ i, L i) :
    piTensorProduct R L V X = slotSum ι (fun i ↦ toEnd R (L i) (V i) (X i)) :=
  (rfl)

@[simp]
theorem piTensorProduct_tprod (X : ∀ i, L i) (v : ∀ i, V i) :
    piTensorProduct R L V X (PiTensorProduct.tprod R v) =
      ∑ i, PiTensorProduct.tprod R (Function.update v i ⁅X i, v i⁆) := by
  rw [piTensorProduct_apply, slotSum_tprod]
  rfl

/-- Restriction to one factor differentiates just that factor of a pure tensor. -/
theorem piTensorProduct_single_tprod (i : ι) (x : L i) (v : ∀ i, V i) :
    piTensorProduct R L V (Pi.single i x) (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R (Function.update v i ⁅x, v i⁆) := by
  rw [piTensorProduct_tprod, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_lie]
    exact (PiTensorProduct.tprod R).map_coord_zero j (Function.update_self ..)

variable {L V} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  [∀ i, LieRingModule (L i) (W i)] [∀ i, LieModule R (L i) (W i)]

/-- A tensor product of intertwiners intertwines the two product Lie algebra actions. -/
theorem piTensorProduct_comp_map (f : ∀ i, V i →ₗ⁅R,L i⁆ W i) (X : ∀ i, L i) :
    piTensorProduct R L W X ∘ₗ PiTensorProduct.map (fun i ↦ (f i).toLinearMap) =
      PiTensorProduct.map (fun i ↦ (f i).toLinearMap) ∘ₗ piTensorProduct R L V X := by
  rw [piTensorProduct_apply, piTensorProduct_apply]
  exact slotSum_comp_map _ fun i ↦ LinearMap.ext fun v ↦ ((f i).map_lie (X i) v).symm

end LieModule
