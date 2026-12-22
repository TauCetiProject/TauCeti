/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Changes of basis between integral frames

For an injective map `f : R →+* S` of commutative rings, a change of column basis over `S`
between two unimodular frames over `R` is invertible over `R`. So once `g` takes an `n × k`
matrix `X` over `S` to a frame over `R`, the changes of basis that do so form the left coset
`g GL_k(R)`, and the property depends only on the coset in `GL_k(S) / GL_k(R)`.

## Main results

* `TauCeti.mem_range_map_of_unimodularFrames`: changes of basis between frames are integral.
* `TauCeti.exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk`: they form one coset.

## Formalization source

Adapted from TauCetiProject/TauCeti#50311 by sqrt-of-2. The normalization is used by
`New.exists_isCommonCosetRep` (for `New.localSection`) in [grh-lean][source].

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
  -- a change of basis `c` from `P` to `Q` is recovered by a left inverse `N` of `P`
  have recover {P Q : Matrix n k R} {N : Matrix k n R} (hN : N * P = 1) {c : Matrix k k S}
      (hc : P.map f * c = Q.map f) : ∀ i j, c i j ∈ f.range := by
    have hNQ : (N * Q).map f = c := by
      rw [Matrix.map_mul, ← hc, ← Matrix.mul_assoc]
      simp [N.map_mul_map_eq_one f hN]
    intro i j
    rw [← hNQ, Matrix.map_apply]
    exact f.mem_range_self _
  obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hA
  obtain ⟨M, hM⟩ := mem_unimodularFrames_iff.mp hB
  have hinv : B.map f * ((g⁻¹ : GL k S) : Matrix k k S) = A.map f := by
    rw [← h]
    simp [Matrix.mul_assoc]
  exact (GeneralLinearGroup.mem_range_map_iff_of_injective hf).2 ⟨recover hL h, recover hM hinv⟩

/-- Once one change of column basis `g` takes `X` to a unimodular frame over `R`, the changes of
basis that do so are exactly the elements of the left coset `g GL_k(R)`. -/
theorem exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk (hf : Function.Injective f)
    {X : Matrix n k S} {A : Matrix n k R} (hA : A ∈ unimodularFrames R n k)
    {g g' : GL k S} (hg : X * (g : Matrix k k S) = A.map f) :
    (∃ B ∈ unimodularFrames R n k, X * (g' : Matrix k k S) = B.map f) ↔
      (g' : GL k S ⧸ (GeneralLinearGroup.map (n := k) f).range) = g := by
  rw [eq_comm, QuotientGroup.eq]
  constructor
  · rintro ⟨B, hB, hB'⟩
    refine mem_range_map_of_unimodularFrames hf hA hB (g := g⁻¹ * g') ?_
    rw [← hg]
    simpa [Matrix.mul_assoc] using hB'
  · rw [MonoidHom.mem_range]
    rintro ⟨u, hu⟩
    have hgu : g * GeneralLinearGroup.map f u = g' := by rw [hu, mul_inv_cancel_left]
    refine ⟨A * (u : Matrix k k R), mul_units_mem_unimodularFrames hA u, ?_⟩
    rw [← hgu]
    simp [Units.val_mul, ← Matrix.mul_assoc, hg, Matrix.map_mul, GeneralLinearGroup.val_map_apply]

end TauCeti
