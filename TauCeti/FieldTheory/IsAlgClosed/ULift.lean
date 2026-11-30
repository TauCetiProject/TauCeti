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

Algebraic closedness transports along a ring isomorphism between fields in possibly different
universes (`IsAlgClosed.of_ringEquiv'`); Mathlib's `IsAlgClosed.of_ringEquiv` only transports it
between fields in the same universe. A polynomial is mapped back along the isomorphism, a root is
found there, and it is transported forward. In particular the universe lift `ULift k` of an
algebraically closed field `k` is algebraically closed (`IsAlgClosed.ulift`). This lets results
over an algebraically closed base field, such as `AlgebraicGeometry.pointEquivClosedPoint`, be
applied over `ULift ℂ` in every universe.
-/

public section

universe u v

/-- Algebraic closedness transports along a ring isomorphism between fields in possibly
different universes. -/
theorem IsAlgClosed.of_ringEquiv' {k : Type u} {k' : Type v} [Field k] [Field k']
    (e : k ≃+* k') [IsAlgClosed k] : IsAlgClosed k' :=
  IsAlgClosed.of_exists_root _ fun p _ hirr ↦ by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.symm.toRingHom)
      (by
        rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
        exact (Polynomial.degree_pos_of_irreducible hirr).ne')
    refine ⟨e x, e.symm.injective ?_⟩
    rw [map_zero, ← RingEquiv.coe_toRingHom, ← Polynomial.eval₂_hom, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
    exact (Polynomial.eval_map _ _).symm.trans hx

/-- **The universe lift of an algebraically closed field is algebraically closed.** -/
instance IsAlgClosed.ulift {k : Type u} [Field k] [IsAlgClosed k] : IsAlgClosed (ULift.{v} k) :=
  .of_ringEquiv' ULift.ringEquiv.symm
