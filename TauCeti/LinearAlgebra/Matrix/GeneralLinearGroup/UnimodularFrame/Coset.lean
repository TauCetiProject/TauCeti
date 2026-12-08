/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Changes of basis between integral frames

Let `f : R →+* S` be an injective map of commutative rings, such as the inclusion of the ring of
integers of a nonarchimedean field. A change of column basis over `S` between two unimodular
frames over `R` is already invertible over `R`. Hence, once one change of basis `g` takes an
`n × k` matrix `X` over `S` to a unimodular frame over `R`, the changes of basis that do so are
exactly the left coset `g GL_k(R)`: the property depends only on the coset in
`GL_k(S) / GL_k(R)`. This singles out one coset in a sum over `GL_k(S) / GL_k(R)` whose summand
is supported on integral unimodular frames.

## Main results

* `TauCeti.mem_range_map_of_unimodularFrames`: a change of basis between frames over `R` comes
  from `GL_k(R)`.
* `TauCeti.exists_mul_eq_map_unimodularFrames_iff_quotient_eq`: the changes of basis taking `X`
  to a frame over `R` form one left coset of `GL_k(R)`.

## Formalization source

Adapted from TauCetiProject/TauCeti#50311 by sqrt-of-2. The normalization is used by
`New.exists_isCommonCosetRep` in the construction of `New.localSection` in
[grh-lean, `New/Determinant/Exchange/MatchingPartners.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

open Matrix

namespace TauCeti

variable {R S n k : Type*} [CommRing R] [CommRing S] [Fintype n] [Fintype k] [DecidableEq k]
  {f : R →+* S}

/-- A change of column basis between two unimodular frames over `R`, computed over a larger
ring `S`, is already invertible over `R`. -/
theorem mem_range_map_of_unimodularFrames (hf : Function.Injective f)
    {A B : Matrix n k R} (hA : A ∈ unimodularFrames R n k) (hB : B ∈ unimodularFrames R n k)
    {g : GL k S} (h : A.map f * (g : Matrix k k S) = B.map f) :
    g ∈ (GeneralLinearGroup.map (n := k) f).range := by
  obtain ⟨L, hL⟩ := hA
  obtain ⟨M, hM⟩ := hB
  have hg : (L * B).map f = (g : Matrix k k S) := by
    rw [Matrix.map_mul, ← h, ← Matrix.mul_assoc, map_mul_map_eq_one f hL, Matrix.one_mul]
  have hinv : B.map f * ((g⁻¹ : GL k S) : Matrix k k S) = A.map f := by
    rw [← h, Matrix.mul_assoc, g.mul_inv, Matrix.mul_one]
  have hg' : (M * A).map f = ((g⁻¹ : GL k S) : Matrix k k S) := by
    rw [Matrix.map_mul, ← hinv, ← Matrix.mul_assoc, map_mul_map_eq_one f hM, Matrix.one_mul]
  exact (GeneralLinearGroup.mem_range_map_iff_of_injective hf).2
    ⟨fun i j ↦ ⟨(L * B) i j, congrFun₂ hg i j⟩, fun i j ↦ ⟨(M * A) i j, congrFun₂ hg' i j⟩⟩

/-- Once one change of column basis `g` takes `X` to a unimodular frame over `R`, the changes of
basis that do so are exactly the elements of the left coset `g GL_k(R)`. -/
theorem exists_mul_eq_map_unimodularFrames_iff_quotient_eq (hf : Function.Injective f)
    {X : Matrix n k S} {A : Matrix n k R} (hA : A ∈ unimodularFrames R n k)
    {g g' : GL k S} (hg : X * (g : Matrix k k S) = A.map f) :
    (∃ B ∈ unimodularFrames R n k, X * (g' : Matrix k k S) = B.map f) ↔
      (g' : GL k S ⧸ (GeneralLinearGroup.map (n := k) f).range) = g := by
  rw [eq_comm, QuotientGroup.eq]
  constructor
  · rintro ⟨B, hB, hB'⟩
    refine mem_range_map_of_unimodularFrames hf hA hB (g := g⁻¹ * g') ?_
    rw [← hg, Units.val_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X]
    rw [g.mul_inv, Matrix.mul_one, hB']
  · rintro ⟨u, hu⟩
    refine ⟨A * (u : Matrix k k R), mul_units_mem_unimodularFrames hA u, ?_⟩
    have hmap : (u : Matrix k k R).map f = (GeneralLinearGroup.map f u : Matrix k k S) :=
      Matrix.ext fun i j ↦ (GeneralLinearGroup.map_apply f i j u).symm
    rw [Matrix.map_mul, hmap, ← hg, Matrix.mul_assoc]
    rw [← Units.val_mul, hu, mul_inv_cancel_left]

end TauCeti
