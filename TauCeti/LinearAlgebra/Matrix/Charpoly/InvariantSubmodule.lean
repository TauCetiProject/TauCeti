/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.Quotient
import Mathlib.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.Defs

/-!
# Matrices keeping an invariant subspace

A matrix over a field that keeps a subspace `W` of `K^n` other than `⊥` and `⊤` has a
characteristic polynomial that is not irreducible: it is the product of those of the matrix on
`W` and on `K^n ⧸ W` (`LinearMap.not_irreducible_charpoly_of_le_comap`). This file collects
matrix consequences of that fact.

Let `J` be a nonzero matrix over a field `K` with involution, and `⟨x, y⟩ = xᴴ J y` the form it
defines on `K^n`. A nonzero subspace `W` on which this form vanishes is not all of `K^n`, since
`J ≠ 0`. So a matrix `g` with `g W ⊆ W` has a characteristic polynomial that is not irreducible.

The column space of an idempotent matrix `e` is kept by `b` exactly when `(1 - e) * b * e = 0`.
So if `b` has irreducible characteristic polynomial, then `e` is `0` or `1`. Over a commutative
ring, the same applies modulo a maximal ideal `𝔭`: if the reduction of `e` is neither `0` nor `1`,
then `(1 - e) * b * e` does not vanish modulo `𝔭`, which the nondegeneracy of the trace pairing
detects as a trace `tr ((1 - e) * b * e * Y)` outside `𝔭`.

## Main results

* `Matrix.not_irreducible_charpoly_of_isotropic`: for a nonzero `J`, a matrix `g` with
  `g W ⊆ W` for a nonzero subspace `W` of `K^n` on which `⟨x, y⟩ = xᴴ J y` vanishes has a
  characteristic polynomial that is not irreducible.
* `IsIdempotentElem.eq_zero_or_eq_one_of_irreducible_charpoly`: over a field, an idempotent matrix
  whose column space is preserved by a matrix with irreducible characteristic polynomial is `0` or
  `1`.
* `IsIdempotentElem.exists_trace_mul_notMem_of_irreducible_charpoly`: modulo a maximal ideal `𝔭`,
  for `b` with irreducible characteristic polynomial and an idempotent `e` whose reduction is
  neither `0` nor `1`, some trace `tr ((1 - e) * b * e * Y)` lies outside `𝔭`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/Adelic/TraceFormula/IsotropicStabiliser.lean`
  (`New.IsIsotropicFrame.not_irreducible_charpoly`), for the statement on isotropic subspaces.
-/

public section

namespace Matrix

variable {K n : Type*} [Field K] [StarRing K] [Fintype n] [DecidableEq n]

/-- **A matrix keeping a nonzero isotropic subspace has a reducible characteristic polynomial.**
Let `J` be nonzero and `W` a nonzero subspace of `K^n` on which the form `⟨x, y⟩ = xᴴ J y`
vanishes. If `g W ⊆ W`, then the characteristic polynomial of `g` is not irreducible. Neither
`J` hermitian or invertible nor `g` unitary is needed. -/
theorem not_irreducible_charpoly_of_isotropic {J g : Matrix n n K} (hJ : J ≠ 0)
    {W : Submodule K (n → K)} (hbot : W ≠ ⊥)
    (hiso : ∀ x ∈ W, ∀ y ∈ W, star x ⬝ᵥ J *ᵥ y = 0) (hg : ∀ x ∈ W, g *ᵥ x ∈ W) :
    ¬ Irreducible g.charpoly := by
  rw [← charpoly_mulVecLin]
  refine LinearMap.not_irreducible_charpoly_of_le_comap _ (W := W) hg hbot fun htop ↦ hJ ?_
  ext a b
  simpa [← Pi.single_star, single_dotProduct, mulVec_single_one] using
    hiso (Pi.single a 1) (by simp [htop]) (Pi.single b 1) (by simp [htop])

end Matrix

namespace IsIdempotentElem

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invariant idempotents of a matrix with irreducible characteristic polynomial.** Over a field,
an idempotent `e` with `(1 - e) * b * e = 0`, whose column space `b` preserves, is `0` or `1` when
the characteristic polynomial of `b` is irreducible. -/
theorem eq_zero_or_eq_one_of_irreducible_charpoly {k : Type*} [Field k] {b e : Matrix n n k}
    (hb : Irreducible b.charpoly) (he : IsIdempotentElem e) (h : (1 - e) * b * e = 0) :
    e = 0 ∨ e = 1 := by
  have he' : IsIdempotentElem e.mulVecLin := by
    simpa only [mulVecModuleEnd_apply] using he.map mulVecModuleEnd
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  have hW : LinearMap.range e.mulVecLin ∈ Module.End.invtSubmodule b.mulVecLin :=
    (LinearMap.IsIdempotentElem.range_mem_invtSubmodule_iff he').mpr
      (by rw [← mulVecLin_mul, ← mulVecLin_mul, ← mul_assoc, ← h])
  by_contra! hne
  refine b.mulVecLin.not_irreducible_charpoly_of_le_comap ((Module.End.mem_invtSubmodule _).mp hW)
    (fun h0 ↦ hne.1 ?_) (fun h1 ↦ hne.2 ?_) (by rwa [charpoly_mulVecLin])
  · exact mulVecLin_injective (by rw [LinearMap.range_eq_bot.mp h0, mulVecLin_zero])
  · refine mulVecLin_injective (LinearMap.ext fun v ↦ ?_)
    rw [mulVecLin_one, LinearMap.id_apply, ← LinearMap.IsIdempotentElem.mem_range_iff he', h1]
    exact Submodule.mem_top

/-- **Idempotents modulo a maximal ideal.** If `b` has irreducible characteristic polynomial
modulo a maximal ideal `𝔭` and the reduction of an idempotent `e` is neither `0` nor `1`, then
`(1 - e) * b * e` does not vanish modulo `𝔭`, so some trace `tr ((1 - e) * b * e * Y)` lies
outside `𝔭`. -/
theorem exists_trace_mul_notMem_of_irreducible_charpoly {R : Type*} [CommRing R] {𝔭 : Ideal R}
    [𝔭.IsMaximal] {b e : Matrix n n R} (hb : Irreducible (b.map (Ideal.Quotient.mk 𝔭)).charpoly)
    (he : IsIdempotentElem e) (h₀ : e.map (Ideal.Quotient.mk 𝔭) ≠ 0)
    (h₁ : e.map (Ideal.Quotient.mk 𝔭) ≠ 1) :
    ∃ Y : Matrix n n R, ((1 - e) * b * e * Y).trace ∉ 𝔭 := by
  let := Ideal.Quotient.field 𝔭
  by_contra! h
  -- The reduction of `(1 - e) * b * e` is orthogonal to every matrix for the trace pairing.
  have hz : (Ideal.Quotient.mk 𝔭).mapMatrix ((1 - e) * b * e) = 0 := by
    refine ext_iff_trace_mul_right.mpr fun Y' ↦ ?_
    obtain ⟨Y, rfl⟩ : ∃ Y : Matrix n n R, Y.map (Ideal.Quotient.mk 𝔭) = Y' :=
      map_surjective Ideal.Quotient.mk_surjective Y'
    rw [zero_mul, trace_zero, ← RingHom.mapMatrix_apply, ← map_mul, RingHom.mapMatrix_apply,
      ← AddMonoidHom.map_trace, Ideal.Quotient.eq_zero_iff_mem]
    exact h Y
  have he' : IsIdempotentElem (e.map (Ideal.Quotient.mk 𝔭)) := by
    simpa only [RingHom.mapMatrix_apply] using he.map (Ideal.Quotient.mk 𝔭).mapMatrix
  simp only [map_mul, map_sub, map_one, RingHom.mapMatrix_apply] at hz
  exact (he'.eq_zero_or_eq_one_of_irreducible_charpoly hb hz).elim h₀ h₁

end IsIdempotentElem
