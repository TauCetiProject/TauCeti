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
  (b : S ≃ₐ[k] B) (e : V ≃ₗ[k] W)
  (hl : ∀ (s : S) v, e (s • v) = b s • e v)
  (hr : ∀ (s : S) v, e (op s • v) = op (b s) • e v)

local notation "D" => BimoduleRightDual

local notation "d" => BimoduleRightDual.congrAlong b e hr
local notation "C" => congrAlong b.toEquiv e e hr hl
local notation "E" => congrAlong b.toEquiv d d
  (BimoduleRightDual.congrAlong_op_smul b e hr hl) (BimoduleRightDual.congrAlong_smul b e hr)

variable (R : Relations k S V) (Q : Relations k B W)

/-- Transport identifies the kernels of restriction to the relation bimodules. -/
theorem rightDualTransport_mem_orthogonal_iff (h : ∀ r, C r ∈ Q ↔ r ∈ R)
    (z : BalancedTensorProduct k S (D S V) (D S V)) :
    E z ∈ orthogonal Q ↔ z ∈ orthogonal R := by
  rw [mem_orthogonal_iff, mem_orthogonal_iff]
  simp only [BimoduleRightDual.tensorBimoduleMap_apply]
  constructor
  · intro hz r hr'
    apply b.injective
    rw [← BimoduleRightDual.tensorMap_congrAlong b e e hr hl hr, hz _ ((h r).2 hr'), map_zero]
  · intro hz t ht
    obtain ⟨r, rfl⟩ := (C).surjective t
    rw [BimoduleRightDual.tensorMap_congrAlong b e e hr hl hr, hz _ ((h r).1 ht), map_zero]

/-- Isomorphism on right quadratic dual algebras induced by an isomorphism of presentations. -/
def rightQuadraticDualTransport (h : ∀ r, C r ∈ Q ↔ r ∈ R) :
    rightQuadraticDual R ≃ₐ[k] rightQuadraticDual Q :=
  congrBase _ _ b d (BimoduleRightDual.congrAlong_smul b e hr)
    (BimoduleRightDual.congrAlong_op_smul b e hr hl)
    (rightDualTransport_mem_orthogonal_iff b e hl hr R Q h)

/-- Transport on the right quadratic dual applies the base isomorphism to a coefficient. -/
@[simp]
theorem rightQuadraticDualTransport_base (h : ∀ r, C r ∈ Q ↔ r ∈ R) (s : S) :
    rightQuadraticDualTransport b e hl hr R Q h (base (orthogonal R) s) =
      base (orthogonal Q) (b s) :=
  congrBase_base (orthogonal R) (orthogonal Q) b d
    (BimoduleRightDual.congrAlong_smul b e hr)
    (BimoduleRightDual.congrAlong_op_smul b e hr hl)
    (rightDualTransport_mem_orthogonal_iff b e hl hr R Q h) s

/-- Transport on the right quadratic dual maps a generator by transport of its functional. -/
@[simp]
theorem rightQuadraticDualTransport_ι (h : ∀ r, C r ∈ Q ↔ r ∈ R) (f : D S V) :
    rightQuadraticDualTransport b e hl hr R Q h (ι (orthogonal R) f) =
      ι (orthogonal Q) (d f) :=
  congrBase_ι (orthogonal R) (orthogonal Q) b d
    (BimoduleRightDual.congrAlong_smul b e hr)
    (BimoduleRightDual.congrAlong_op_smul b e hr hl)
    (rightDualTransport_mem_orthogonal_iff b e hl hr R Q h) f

end TauCeti.RelativeQuadraticAlgebra
