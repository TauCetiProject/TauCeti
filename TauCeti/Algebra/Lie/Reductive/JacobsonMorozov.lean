/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Sl2
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import TauCeti.Algebra.Lie.Sl2.RangeKer

/-!
# The Jacobson–Morozov theorem for reductive Lie algebras

Let `L` be a finite-dimensional reductive Lie algebra over a field of characteristic zero, that is,
one whose solvable radical is its centre. An element of `L` is the nilpositive element of an `sl₂`
triple if and only if it is a nonzero `ad`-nilpotent element of the derived ideal `[L, L]`. The
condition that it lies in `[L, L]` excludes the central elements, all of which are `ad`-nilpotent.
For semisimple `L` it always holds, and the statement is `TauCeti.exists_isSl2Triple_iff`.

## Main results

* `TauCeti.exists_isSl2Triple_iff_mem_derivedSeries`: the nilpositive elements of the `sl₂` triples
  in a reductive Lie algebra.

## References

* N. Jacobson, *Lie Algebras*, Interscience, 1962, Chapter III, §11.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Chapter VIII, §11.
-/

public section

open LieAlgebra

namespace TauCeti

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [HasCentralRadical K L]

/-- **The Jacobson–Morozov theorem for reductive Lie algebras.** In a finite-dimensional reductive
Lie algebra over a field of characteristic zero, the nilpositive elements of `sl₂` triples are
exactly the nonzero `ad`-nilpotent elements of the derived ideal. -/
theorem exists_isSl2Triple_iff_mem_derivedSeries {e : L} :
    (∃ h f : L, IsSl2Triple h e f) ↔
      e ∈ derivedSeries K L 1 ∧ IsNilpotent (ad K L e) ∧ e ≠ 0 := by
  constructor
  · rintro ⟨h, f, t⟩
    refine ⟨?_, t.isNilpotent_toEnd_e (M := L), t.e_ne_zero⟩
    have h2 : (2 : K)⁻¹ • ⁅h, e⁆ = e := by
      rw [t.lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul, Nat.cast_ofNat,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    exact h2 ▸ (derivedSeries K L 1).smul_mem _ (lie_mem_derivedSeries_one h e)
  · rintro ⟨hmem, hnil, h0⟩
    obtain ⟨h, f, t⟩ := (exists_isSl2Triple_iff (K := K) (e := (⟨e, hmem⟩ : derivedSeries K L 1))).2
      ⟨LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (derivedSeries K L 1).toLieSubalgebra
        (x := ⟨e, hmem⟩) hnil, fun h ↦ h0 (congrArg Subtype.val h)⟩
    exact ⟨h, f, t.map (derivedSeries K L 1).toLieSubalgebra.incl
      fun h ↦ t.h_ne_zero (Subtype.ext h)⟩

end TauCeti
