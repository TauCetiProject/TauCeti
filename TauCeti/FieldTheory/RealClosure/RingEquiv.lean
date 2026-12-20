/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Ring.Semireal

/-!
# Real closed fields under ring isomorphisms

A field isomorphic to a real closed field is real closed. In particular the copy `ULift R` of a real
closed field `R` in a larger universe is real closed.

## Main results

* `RingEquiv.isRealClosed`: transport of real closedness along a ring isomorphism.
* `TauCeti.isRealClosed_ulift`: `ULift R` is real closed if `R` is.
-/

public section

/-- A field isomorphic to a real closed field is real closed. -/
theorem RingEquiv.isRealClosed {R S : Type*} [Field R] [Field S] [IsRealClosed R] (e : R ≃+* S) :
    IsRealClosed S where
  toIsSemireal := .of_ringHom e.symm
  isSquare_or_isSquare_neg x := by
    simpa only [map_neg, RingEquiv.apply_symm_apply] using
      (IsRealClosed.isSquare_or_isSquare_neg (e.symm x)).imp (·.map e) (·.map e)
  exists_isRoot_of_odd_natDegree {f} hf := by
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := f.map (e.symm : S →+* R))
      (by rwa [Polynomial.natDegree_map])
    refine ⟨(e : R →+* S) r, ?_⟩
    simpa only [Polynomial.map_map, RingEquiv.comp_symm, Polynomial.map_id] using
      hr.map (e : R →+* S)

universe u v

/-- `ULift` of a real closed field is real closed. -/
instance TauCeti.isRealClosed_ulift (R : Type u) [Field R] [IsRealClosed R] :
    IsRealClosed (ULift.{v} R) :=
  ULift.ringEquiv.symm.isRealClosed
