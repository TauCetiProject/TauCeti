/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Block.Horizontal
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PureNormalForm.Iterate

/-!
# Laurent comparison for pure rational-slope normal forms

Applying the ramified iterate formula at `r s` to two normal forms of ranks `r` and `s` proves that
every formal horizontal matrix lifts uniquely to a meromorphic one. Neither fraction
needs to be reduced. Only equal slopes require an infinite-order dilation.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations* (2007), §1.
-/

public section

open Matrix
open scoped LaurentSeries

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
local notation "K" => meromorphicGerms 𝕜 0
variable (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
local notation "M" => pureNormalForm q r p hp a c
local notation "b" => pureNormalFormBasis q r p hp a c

/-- Laurent expansion gives a bijection on horizontal matrices for two rational-slope
normal forms of arbitrary ranks. Equal slopes require an infinite-order dilation. -/
theorem bijOn_horizontal_pureNormalForm (s : ℕ+) (t : 𝕜ˣ) (ht : t ^ (s : ℕ) = q)
    (a' : ℤ) (c' : 𝕜ˣ)
    (hq : (s : ℤ) * a = (r : ℤ) * a' → ¬ IsOfFinOrder q) :
    let A := (((M).systemMatrix (b))⁻¹).val
    let B := (((pureNormalForm q s t ht a' c').systemMatrix
      (pureNormalFormBasis q s t ht a' c'))⁻¹).val
    Set.BijOn (fun Y : Matrix (Fin r) (Fin s) K ↦ Y.map (laurentSeries 0))
      {Y | A * Y.map (rescale q) = Y * B}
      {X | A.map (laurentSeries 0) * X.map (TauCeti.LaurentSeries.rescale q) =
        X * B.map (laurentSeries 0)} := by
  have ha := twistedNorm_pureNormalForm q r p hp a c s
  have hb := twistedNorm_pureNormalForm q s t ht a' c' r
  rw [Nat.mul_comm (s : ℕ) (r : ℕ)] at hb
  have hc : IsUnit (diagonal (fun j : Fin r ↦
      (pureNormalFormIterateCoeff p c a ((r : ℕ) * s) j : 𝕜))) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ ↦ Units.isUnit _)
  rw [← neg_neg ((s : ℤ) * a)] at ha
  rw [← neg_neg ((r : ℤ) * a')] at hb
  refine bijOn_horizontal_of_twistedNorm (q := q) (m := -((s : ℤ) * a))
    (n := -((r : ℤ) * a')) ((r : ℕ) * s) ha hb (fun _ ↦ hc) (fun _ ↦ ?_) ?_
  · exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ ↦ Units.isUnit _)
  intro h
  refine ⟨?_, Or.inl hc⟩
  exact fun hf ↦ hq (neg_injective h) (hf.of_pow (by positivity))

end TauCeti.meromorphicGerms
