/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Algebra.Ring.Semireal

/-! # The relative algebraic closure in a real closed field

For a field extension `E / F` with `E` real closed, the elements of `E` that are algebraic over
`F` form a real closed field, Mathlib's relative algebraic closure `algebraicClosure F E`. This is
the real counterpart of `algebraicClosure.isAlgClosure`, and it is how an embedding of `F` into an
arbitrary real closed field is cut down to a real closed field algebraic over `F`.

## Main results

* `algebraicClosure.isRealClosed`: the relative algebraic closure of `F` in a real closed field
  is real closed.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), §1.3.
* S. Kuhlmann, *Real Algebraic Geometry, Lecture 8*, Corollary 2.5.
-/

public section

open Polynomial

namespace algebraicClosure

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [IsRealClosed E]

/-- **The relative algebraic closure in a real closed field is real closed.** -/
instance isRealClosed : IsRealClosed (algebraicClosure F E) where
  toIsSemireal := IsSemireal.of_ringHom (algebraMap (algebraicClosure F E) E)
  isSquare_or_isSquare_neg a := by
    -- A square root in `E` of an element algebraic over `F` is algebraic over `F`.
    have key {b : algebraicClosure F E} (hb : IsSquare (b : E)) : IsSquare b := by
      obtain ⟨y, hy⟩ := hb
      have hyalg : IsAlgebraic F y := IsAlgebraic.of_pow two_pos <| by
        rw [sq, ← hy]
        exact mem_algebraicClosure_iff.mp b.property
      exact ⟨⟨y, mem_algebraicClosure_iff.mpr hyalg⟩, Subtype.ext hy⟩
    exact (IsRealClosed.isSquare_or_isSquare_neg (a : E)).imp key key
  exists_isRoot_of_odd_natDegree {f} hf := by
    have hdeg : (f.map (algebraMap (algebraicClosure F E) E)).natDegree = f.natDegree :=
      natDegree_map _
    obtain ⟨y, hy⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hdeg ▸ hf)
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    -- A root in `E` of a polynomial with coefficients algebraic over `F` is algebraic over `F`.
    have hy' : aeval y f = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
    have hyalg : IsAlgebraic (algebraicClosure F E) y := ⟨f, hf0, hy'⟩
    refine ⟨⟨y, mem_algebraicClosure_iff.mpr (hyalg.restrictScalars F)⟩, ?_⟩
    -- Evaluating at `⟨y, _⟩` and mapping to `E` is evaluating at `y`, which gives `0`.
    apply (algebraMap (algebraicClosure F E) E).injective
    rw [map_zero, ← coe_aeval_eq_eval, ← aeval_algebraMap_apply]
    exact hy'

end algebraicClosure
