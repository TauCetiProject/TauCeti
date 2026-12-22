/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.SignPrescription

/-!
# Quaternion algebras with prescribed ramification

Let `F` be a number field. A quaternion algebra over `F` is ramified at finitely many places, all
of them finite or real, and their number is even. This file proves the converse: every finite set
of finite and real places with an even number of elements is the set of ramified places of some
quaternion algebra `ℍ[F,a,b]`.

The number of ramified places is even by Hilbert's product formula. For the converse, Hilbert sign
prescription gives `a, b ∈ Fˣ` whose Hilbert symbol is `-1` at the chosen places and `1` at all
other finite and real places. The result constructs, for example, the quaternion algebra over `ℚ`
that is ramified exactly at a given prime and at the real place.

## Main results

* `TauCeti.QuaternionAlgebra.exists_ramifiedPlaces_eq_iff`: a finite set `S` of finite places and a
  finite set `T` of real places are the ramified places of some `ℍ[F,a,b]` if and only if
  `#S + #T` is even.
* `TauCeti.QuaternionAlgebra.exists_nonsplitPlaces_eq_iff`: the same for a finite set `T` of
  infinite places, in terms of the completions `ℍ[F_v,a,b]` that are not isomorphic to `M₂(F_v)`.
  Here `T` must consist of real places.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Chapter 14, §14.6.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 71:19.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F]

/-- **Quaternion algebras with prescribed ramification.** A finite set `S` of finite places and a
finite set `T` of real places of a number field `F` are the sets of ramified places of a quaternion
algebra `ℍ[F,a,b]` if and only if `#S + #T` is even. -/
theorem exists_ramifiedPlaces_eq_iff (S : Finset (HeightOneSpectrum (𝓞 F)))
    (T : Finset {w : InfinitePlace F // w.IsReal}) :
    (∃ a b : Fˣ, ramifiedFinitePlaces a b = S ∧ ramifiedRealPlaces a b = T) ↔
      Even (S.card + T.card) := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, b, rfl, rfl⟩
    exact even_card_ramifiedFinitePlaces_add_card_ramifiedRealPlaces a b
  · obtain ⟨a, b, hS, hT⟩ :=
      TauCeti.NumberField.QuadraticForm.exists_pair_hilbertSymbol_eq_ite S T h
    refine ⟨a, b, Finset.ext fun v ↦ ?_, Finset.ext fun w ↦ ?_⟩
    · rw [mem_ramifiedFinitePlaces, isRamifiedAt_def, hS v]
      split_ifs with hv
      exacts [iff_of_true rfl hv, iff_of_false (by decide) hv]
    · rw [mem_ramifiedRealPlaces, isRamifiedAtReal_def, hT w]
      split_ifs with hw
      exacts [iff_of_true rfl hw, iff_of_false (by decide) hw]

/-- **Quaternion algebras with prescribed nonsplit places.** Let `S` be a finite set of finite
places and `T` a finite set of infinite places of a number field `F`. There is a quaternion algebra
`ℍ[F,a,b]` whose completion at a place `v` is not isomorphic to `M₂(F_v)` exactly for `v` in `S` or
`T` if and only if every place in `T` is real and `#S + #T` is even. -/
theorem exists_nonsplitPlaces_eq_iff (S : Finset (HeightOneSpectrum (𝓞 F)))
    (T : Finset (InfinitePlace F)) :
    (∃ a b : Fˣ,
      (∀ v : HeightOneSpectrum (𝓞 F),
        Nonempty (ℍ[v.adicCompletion F,algebraMap F (v.adicCompletion F) (a : F),
            algebraMap F (v.adicCompletion F) (b : F)] ≃ₐ[v.adicCompletion F]
          Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) ↔ v ∉ S) ∧
      ∀ w : InfinitePlace F,
        Nonempty (ℍ[w.Completion,algebraMap F w.Completion (a : F),
            algebraMap F w.Completion (b : F)] ≃ₐ[w.Completion]
          Matrix (Fin 2) (Fin 2) w.Completion) ↔ w ∉ T) ↔
      (∀ w ∈ T, w.IsReal) ∧ Even (S.card + T.card) := by
  classical
  have hcard (hT : ∀ w ∈ T, w.IsReal) : (T.subtype IsReal).card = T.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hT]
  constructor
  · rintro ⟨a, b, hS, hT⟩
    have hreal (w : InfinitePlace F) (hw : w ∈ T) :
        ∃ h : w.IsReal, IsRamifiedAtReal a b ⟨w, h⟩ := by
      by_contra hn
      exact (hT w).1 (nonempty_algEquiv_matrix_completion_iff.2 fun h hr ↦ hn ⟨h, hr⟩) hw
    have hTreal (w : InfinitePlace F) (hw : w ∈ T) : w.IsReal := (hreal w hw).fst
    refine ⟨hTreal, ?_⟩
    rw [← hcard hTreal, ← exists_ramifiedPlaces_eq_iff]
    refine ⟨a, b, Finset.ext fun v ↦ ?_, Finset.ext fun w ↦ ?_⟩
    · rw [mem_ramifiedFinitePlaces, isRamifiedAt_iff_isEmpty_algEquiv_matrix, ← not_nonempty_iff,
        hS v, not_not]
    · rw [mem_ramifiedRealPlaces, Finset.mem_subtype]
      refine ⟨fun hr ↦ ?_, fun hw ↦ (hreal w hw).snd⟩
      by_contra hw
      exact nonempty_algEquiv_matrix_completion_iff.1 ((hT w).2 hw) w.property hr
  · rintro ⟨hTreal, hST⟩
    rw [← hcard hTreal, ← exists_ramifiedPlaces_eq_iff] at hST
    obtain ⟨a, b, hS, hT⟩ := hST
    refine ⟨a, b, fun v ↦ ?_, fun w ↦ ?_⟩
    · rw [← hS, mem_ramifiedFinitePlaces, isRamifiedAt_iff_isEmpty_algEquiv_matrix,
        ← not_nonempty_iff, not_not]
    · have hmem (h : w.IsReal) : IsRamifiedAtReal a b ⟨w, h⟩ ↔ w ∈ T := by
        rw [← mem_ramifiedRealPlaces, hT, Finset.mem_subtype]
      rw [nonempty_algEquiv_matrix_completion_iff]
      exact ⟨fun h hw ↦ h (hTreal w hw) ((hmem _).2 hw), fun hw h hr ↦ hw ((hmem h).1 hr)⟩

/-- **Worked example.** For a finite place `v` and a real place `w`, some quaternion algebra is
ramified exactly at `v` and `w`. Over `ℚ` this is the definite quaternion algebra ramified at one
given prime. -/
example (v : HeightOneSpectrum (𝓞 F)) (w : {w : InfinitePlace F // w.IsReal}) :
    ∃ a b : Fˣ, ramifiedFinitePlaces a b = {v} ∧ ramifiedRealPlaces a b = {w} :=
  (exists_ramifiedPlaces_eq_iff {v} {w}).2 (by simp)

/-- **Worked example.** No quaternion algebra is ramified at exactly one place. -/
example (v : HeightOneSpectrum (𝓞 F)) :
    ¬∃ a b : Fˣ, ramifiedFinitePlaces a b = {v} ∧ ramifiedRealPlaces a b = ∅ := by
  rw [exists_ramifiedPlaces_eq_iff]
  simp

end TauCeti.QuaternionAlgebra
