/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Multiplicity
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The spectrum of the Paley graph

For a finite field `F` with `q ≡ 1 (mod 4)` elements, the Paley graph is strongly regular with
parameters `(q, (q - 1)/2, (q - 5)/4, (q - 1)/4)` (`TauCeti.paleyGraph_isSRGWith`). These are
conference parameters: `ℓ - μ = -1` and `k - μ = (q - 1)/4`, so the discriminant of the
strongly regular quadratic is `1 + (q - 1) = q`, and the two eigenvalues other than the degree
are `(√q - 1)/2` and `-(√q + 1)/2`. The multiplicity formula for strongly regular graphs gives
each of them multiplicity `(q - 1)/2`. Reading this off the sorted adjacency spectrum
`SimpleGraph.adjEigenvalues`, which lists the eigenvalues in nonincreasing order with
multiplicity, determines every entry.

The smallest eigenvalue `-(√q + 1)/2` and the bound `(√q + 1)/2` on the absolute values of the
eigenvalues after the first are the inputs of Hoffman's ratio bound and of the expander mixing
lemma for Paley graphs.

## Main results

* `TauCeti.adjEigenvalues_paleyGraph`: for `q ≡ 1 (mod 4)`, the sorted adjacency eigenvalues of
  the Paley graph are `(q - 1)/2` at index `0`, `(√q - 1)/2` at the indices `1, …, (q - 1)/2`
  and `-(√q + 1)/2` at the remaining `(q - 1)/2` indices.
* `TauCeti.smallestEigenvalue_paleyGraph`: for `q ≡ 1 (mod 4)`, the smallest adjacency
  eigenvalue of the Paley graph is `-(√q + 1)/2`.
* `TauCeti.nontrivialSpectralRadius_paleyGraph`: for `q ≡ 1 (mod 4)`, the nontrivial spectral
  radius of the Paley graph is `(√q + 1)/2`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Proposition 9.1.1, p. 114.
-/

public section

open SimpleGraph

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

-- Used in the proofs, after the given `Fintype` instance is replaced by this one.
attribute [local instance] Fintype.ofFinite

/-- **The spectrum of the Paley graph.** For a finite field with `q ≡ 1 (mod 4)` elements, the
sorted adjacency eigenvalues of the Paley graph are `(q - 1)/2` at index `0`, `(√q - 1)/2` at
the indices `1, …, (q - 1)/2` and `-(√q + 1)/2` at the remaining `(q - 1)/2` indices. -/
theorem adjEigenvalues_paleyGraph (hF : Nat.card F % 4 = 1) (i : Fin (Fintype.card F)) :
    (paleyGraph F).adjEigenvalues i =
      if (i : ℕ) = 0 then ((Nat.card F : ℝ) - 1) / 2
      else if (i : ℕ) ≤ (Nat.card F - 1) / 2 then (√(Nat.card F) - 1) / 2
      else -(√(Nat.card F) + 1) / 2 := by
  -- Replace the `Fintype` instance by the one of `TauCeti.paleyGraph_isSRGWith`, built from a
  -- `Finite` instance that does not mention it.
  have : Finite F := inferInstance
  obtain rfl : ‹Fintype F› = Fintype.ofFinite F := Subsingleton.elim _ _
  have h := paleyGraph_isSRGWith hF
  have htop : paleyGraph F ≠ ⊤ :=
    paleyGraph_ne_top ((FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr (by omega))
      (FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hF)))
  -- Write `q = 4t + 1` with `t ≥ 1`, so that `k = 2t`, `ℓ = t - 1` and `μ = t`.
  set q := Nat.card F
  have hq1 : 1 < q := Finite.one_lt_card
  obtain ⟨t, hqt⟩ : ∃ t, q = 4 * t + 1 := ⟨q / 4, by omega⟩
  have ht : 1 ≤ t := by omega
  rw [show (q - 1) / 2 = 2 * t by omega, show (q - 5) / 4 = t - 1 by omega,
    show (q - 1) / 4 = t by omega] at h
  rw [show (q - 1) / 2 = 2 * t by omega]
  have hqR : (q : ℝ) = 4 * t + 1 := by exact_mod_cast hqt
  have hΔ : srgDiscriminant (2 * t) (t - 1) t = q := by
    rw [srgDiscriminant_def, hqR]
    push_cast [Nat.cast_sub ht]
    ring
  have hr : srgEigenvalueR (2 * t) (t - 1) t = (√q - 1) / 2 := by
    rw [srgEigenvalueR_def, hΔ]
    push_cast [Nat.cast_sub ht]
    ring
  have hs : srgEigenvalueS (2 * t) (t - 1) t = -(√q + 1) / 2 := by
    rw [srgEigenvalueS_def, hΔ]
    push_cast [Nat.cast_sub ht]
    ring
  -- The multiplicity formula reads `2 f √q = (q - 1) √q`, so `f = (q - 1)/2 = 2t`.
  have hf : (paleyGraph F).adjEigenMultiplicity (srgEigenvalueR (2 * t) (t - 1) t) = 2 * t := by
    have hspec := (h.adjEigenMultiplicity_spec (by omega) htop).2.1
    rw [hΔ] at hspec
    push_cast [Nat.cast_sub ht] at hspec
    have hsqrt : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by positivity)
    have key : ((paleyGraph F).adjEigenMultiplicity (srgEigenvalueR (2 * t) (t - 1) t) - 2 * t :
        ℝ) * √(q : ℝ) = 0 := by
      linear_combination (1 / 2 : ℝ) * hspec + (1 / 2 : ℝ) * (√(q : ℝ) + 1) * hqR
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hsqrt.ne')
  have hk : ((2 * t : ℕ) : ℝ) = ((q : ℝ) - 1) / 2 := by
    rw [hqR]
    push_cast
    ring
  rw [h.adjEigenvalues_eq (by omega) htop i, hf, hr, hs, hk]

/-- For a finite field with `q ≡ 1 (mod 4)` elements, the smallest adjacency eigenvalue of the
Paley graph is `-(√q + 1)/2`. -/
theorem smallestEigenvalue_paleyGraph (hF : Nat.card F % 4 = 1) :
    (paleyGraph F).smallestEigenvalue = -(√(Nat.card F) + 1) / 2 := by
  have hq1 : 1 < Nat.card F := Finite.one_lt_card
  have hcard : Fintype.card F = Nat.card F := Nat.card_eq_fintype_card.symm
  rw [smallestEigenvalue_def, adjEigenvalues_paleyGraph hF, Fin.val_mk, hcard,
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For a finite field with `q ≡ 1 (mod 4)` elements, the nontrivial spectral radius of the Paley
graph, the largest absolute value of an adjacency eigenvalue after the first, is `(√q + 1)/2`. -/
theorem nontrivialSpectralRadius_paleyGraph (hF : Nat.card F % 4 = 1) :
    (paleyGraph F).nontrivialSpectralRadius = (√(Nat.card F) + 1) / 2 := by
  have hs : 0 ≤ √(Nat.card F : ℝ) := Real.sqrt_nonneg _
  refine le_antisymm (((paleyGraph F).nontrivialSpectralRadius_le_iff (by positivity)).2
    fun i hi ↦ ?_) ?_
  · rw [adjEigenvalues_paleyGraph hF, ite_eq_right hi]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · -- The smallest eigenvalue `-(√q + 1)/2` attains the bound.
    rw [nontrivialSpectralRadius_eq_max, smallestEigenvalue_paleyGraph hF]
    refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonpos (by linarith), neg_div, neg_neg]

end TauCeti
