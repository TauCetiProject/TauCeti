/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.RingTheory.LocalRing.Module

/-!
# The endomorphism algebra of a projective module over a local ring is central

Mathlib proves that the endomorphism algebra of a free module is central
(`Mathlib.Algebra.Central.End`). This file proves the same for a projective module, not necessarily
finitely generated, over a commutative local ring.

## Main results

* `Algebra.IsCentral.end_of_isLocalRing`: `End_R(V)` is central over the local ring `R`, for `V`
  projective.
-/

public section

open Module

/-- **The endomorphism algebra of a projective module over a commutative local ring is central.**
For free modules over any commutative ring this is an instance in Mathlib. -/
theorem Algebra.IsCentral.end_of_isLocalRing {R V : Type*} [CommRing R] [IsLocalRing R]
    [AddCommMonoid V] [Module R V] [Projective R V] : Algebra.IsCentral R (End R V) where
  out f hf := by
    cases subsingleton_or_nontrivial V
    · exact Subsingleton.elim 0 f ▸ zero_mem _
    obtain ⟨x, d, hd⟩ := Projective.exists_dual_apply_eq_one_of_isLocalRing (R := R) (M := V)
    -- `f` commutes with `v ↦ d v • y`; at `x` this says that `f y = d (f x) • y`
    refine Algebra.mem_bot.mpr ⟨d (f x), LinearMap.ext fun y ↦ ?_⟩
    have h := LinearMap.congr_fun (Subalgebra.mem_center_iff.mp hf (d.smulRight y)) x
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smulRight_apply,
      LinearMap.smulRight_apply, hd, one_smul] at h
    rw [algebraMap_end_apply, h]
