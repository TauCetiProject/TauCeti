/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The universe lift of an algebraically closed field

The universe lift `ULift k` of an algebraically closed field `k` is algebraically closed.
Mathlib's `IsAlgClosed.of_ringEquiv` only transports algebraic closedness between fields in the
same universe, so it does not apply to `ULift.{v} k` for an arbitrary universe `v`. Instead, a
polynomial over `ULift k` is mapped to `k` along `ULift.ringEquiv`, a root is found there, and it
is lifted back. This lets results over an algebraically closed base field, such as
`AlgebraicGeometry.pointEquivClosedPoint`, be applied over `ULift ℂ` in every universe.
-/

public section

universe v

/-- **The universe lift of an algebraically closed field is algebraically closed.** -/
instance IsAlgClosed.ulift {k : Type*} [Field k] [IsAlgClosed k] : IsAlgClosed (ULift.{v} k) :=
  IsAlgClosed.of_exists_root _ fun p _ hirr ↦ by
    let e : ULift.{v} k ≃+* k := ULift.ringEquiv
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.toRingHom)
      (by
        rw [Polynomial.degree_map_eq_of_injective e.injective]
        exact (Polynomial.degree_pos_of_irreducible hirr).ne')
    refine ⟨ULift.up x, e.injective ?_⟩
    rw [map_zero, ← RingEquiv.coe_toRingHom, ← Polynomial.eval₂_hom]
    -- `e (ULift.up x)` is `x` by definition of `ULift.ringEquiv`.
    exact (Polynomial.eval_map _ _).symm.trans hx
