/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Congr
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual.Transport
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Dual.Basic

/-!
# Transport of the right quadratic dual along isomorphisms of presentations

The ordered pairing commutes with transport on the letters and their duals.
As a result, transport identifies the right orthogonals of corresponding relation
bimodules and induces an isomorphism of their right quadratic duals.

## Source

Adapted from the unpublished `RelativeRightDualTransport.lean` by The Tau Ceti
contributors (Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open MulOpposite BalancedTensorProduct
open scoped BimoduleRightDual

universe v
variable {k : Type v} {S B V W : Type*} [CommRing k] [Ring S] [Ring B] [Algebra k S]
  [Algebra k B] [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
  [Module S V] [Module Sᵐᵒᵖ V] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]
  (R : Relations k S V) (Q : Relations k B W)
  (b : S ≃ₐ[k] B) (e : V ≃ₗ[k] W)
  (hl : ∀ (s : S) v, e (s • v) = b s • e v)
  (hr : ∀ (s : S) v, e (op s • v) = op (b s) • e v)

local notation "D" => BimoduleRightDual

local notation "d" => b.bimoduleRightDualCongr e.toAddEquiv hr
local notation "C" => BalancedTensorProduct.congrAlong b.toEquiv e e hr hl
local notation "E" => BalancedTensorProduct.congrAlong b.toEquiv d d
  (b.bimoduleRightDualCongr_op_smul e.toAddEquiv hr hl)
  (b.bimoduleRightDualCongr_smul e.toAddEquiv hr)

/-- Transport identifies the right orthogonals of corresponding relation bimodules. -/
theorem congrAlong_bimoduleRightDualCongr_mem_orthogonal_iff (h : ∀ r, C r ∈ Q ↔ r ∈ R)
    (z : BalancedTensorProduct k S (D S V) (D S V)) :
    E z ∈ orthogonal Q ↔ z ∈ orthogonal R := by
  rw [mem_orthogonal_iff, mem_orthogonal_iff]
  simp only [BimoduleRightDual.tensorBimoduleMap_apply]
  constructor
  · intro hz r hr'
    apply b.injective
    rw [← b.tensorMap_bimoduleRightDualCongr e e hr hl hr, hz _ ((h r).2 hr'), map_zero]
  · intro hz t ht
    obtain ⟨r, rfl⟩ := (C).surjective t
    rw [b.tensorMap_bimoduleRightDualCongr e e hr hl hr, hz _ ((h r).1 ht), map_zero]

/-- Isomorphism on right quadratic dual algebras induced by an isomorphism of presentations. -/
def rightQuadraticDualCongr (h : ∀ r, C r ∈ Q ↔ r ∈ R) :
    rightQuadraticDual R ≃ₐ[k] rightQuadraticDual Q :=
  congrAlong _ _ b d (b.bimoduleRightDualCongr_smul e.toAddEquiv hr)
    (b.bimoduleRightDualCongr_op_smul e.toAddEquiv hr hl)
    (congrAlong_bimoduleRightDualCongr_mem_orthogonal_iff R Q b e hl hr h)

/-- Transport on the right quadratic dual applies the base isomorphism to a coefficient. -/
@[simp]
theorem rightQuadraticDualCongr_base (h : ∀ r, C r ∈ Q ↔ r ∈ R) (s : S) :
    rightQuadraticDualCongr R Q b e hl hr h (base (orthogonal R) s) =
      base (orthogonal Q) (b s) :=
  congrAlong_base (orthogonal R) (orthogonal Q) b d
    (b.bimoduleRightDualCongr_smul e.toAddEquiv hr)
    (b.bimoduleRightDualCongr_op_smul e.toAddEquiv hr hl)
    (congrAlong_bimoduleRightDualCongr_mem_orthogonal_iff R Q b e hl hr h) s

/-- Transport on the right quadratic dual maps a generator by transport of its functional. -/
@[simp]
theorem rightQuadraticDualCongr_ι (h : ∀ r, C r ∈ Q ↔ r ∈ R) (f : D S V) :
    rightQuadraticDualCongr R Q b e hl hr h (ι (orthogonal R) f) =
      ι (orthogonal Q) (d f) :=
  congrAlong_ι (orthogonal R) (orthogonal Q) b d
    (b.bimoduleRightDualCongr_smul e.toAddEquiv hr)
    (b.bimoduleRightDualCongr_op_smul e.toAddEquiv hr hl)
    (congrAlong_bimoduleRightDualCongr_mem_orthogonal_iff R Q b e hl hr h) f

/-- Inverse transport on the right quadratic dual pulls back coefficients. -/
@[simp]
theorem rightQuadraticDualCongr_symm_base (h : ∀ r, C r ∈ Q ↔ r ∈ R) (t : B) :
    (rightQuadraticDualCongr R Q b e hl hr h).symm (base (orthogonal Q) t) =
      base (orthogonal R) (b.symm t) := by
  rw [AlgEquiv.symm_apply_eq, rightQuadraticDualCongr_base, AlgEquiv.apply_symm_apply]

/-- Inverse transport on generators uses the inverse equivalence of right duals. -/
@[simp]
theorem rightQuadraticDualCongr_symm_ι (h : ∀ r, C r ∈ Q ↔ r ∈ R) (g : D B W) :
    (rightQuadraticDualCongr R Q b e hl hr h).symm (ι (orthogonal Q) g) =
      ι (orthogonal R) ((d).symm g) := by
  rw [AlgEquiv.symm_apply_eq, rightQuadraticDualCongr_ι, LinearEquiv.apply_symm_apply]

end TauCeti.RelativeQuadraticAlgebra
