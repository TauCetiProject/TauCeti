/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic

/-!
# Transport on the pair groupoid

A group-valued family `B` assigns `B s' * (B s)⁻¹` to the arrow from `s` to `s'`.
These values compose along pairs and invert on reversal.
-/

public section

namespace TauCeti

variable {S S' : Type*} {H : Type*} [Group H]

/-- The pair-groupoid transport `B s' * (B s)⁻¹` associated with a group-valued family `B`. -/
def pairTransport (B : S → H) (s' s : S) : H :=
  B s' * (B s)⁻¹

/-- Definition of `pairTransport`. -/
theorem pairTransport_def (B : S → H) (s' s : S) :
    pairTransport B s' s = B s' * (B s)⁻¹ :=
  (rfl)

/-- Transport from a point to itself is the identity. -/
@[simp]
theorem pairTransport_self (B : S → H) (s : S) :
    pairTransport B s s = 1 := by
  simp [pairTransport]

/-- Transports satisfy the cocycle law along composable pairs. -/
@[simp]
theorem pairTransport_mul (B : S → H) (s'' s' s : S) :
    pairTransport B s'' s' * pairTransport B s' s = pairTransport B s'' s := by
  simp [pairTransport, mul_assoc]

/-- Reversing the endpoints inverts the transport. -/
@[simp]
theorem pairTransport_inv (B : S → H) (s' s : S) :
    (pairTransport B s' s)⁻¹ = pairTransport B s s' := by
  simp [pairTransport, _root_.mul_inv_rev]

/-- Right-multiplying the trivialization by a constant group element leaves `pairTransport`
unchanged. -/
@[simp]
theorem pairTransport_mul_const (B : S → H) (C : H) (s' s : S) :
    pairTransport (fun t ↦ B t * C) s' s = pairTransport B s' s := by
  simp [pairTransport, mul_assoc]

/-- Pulling back a trivialization commutes with forming `pairTransport`. -/
@[simp] theorem pairTransport_comp (B : S → H) (φ : S' → S) (u' u : S') :
    pairTransport (B ∘ φ) u' u = pairTransport B (φ u') (φ u) :=
  (rfl)

/-- Left-multiplying the trivialization by a time-dependent group-valued family conjugates
`pairTransport`. -/
theorem pairTransport_left_mul (G B : S → H) (s' s : S) :
    pairTransport (fun t ↦ G t * B t) s' s = G s' * pairTransport B s' s * (G s)⁻¹ := by
  simp [pairTransport, _root_.mul_inv_rev, mul_assoc]

end TauCeti
