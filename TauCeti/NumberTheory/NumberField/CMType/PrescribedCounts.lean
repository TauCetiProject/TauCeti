/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.InvolutionTransversal
public import TauCeti.NumberTheory.NumberField.CMType.Basic

/-!
# CM types with prescribed counts

A CM type takes one embedding from each conjugate pair. Let `π` be a map on the complex embeddings
that intertwines complex conjugation with an involution `g`. This file determines which numbers
`n b` occur as the numbers of embeddings of a CM type in the fibres of `π`. It is used to construct
CM types with a given distribution over the places of a CM field above a prime.

## Main results

* `TauCeti.CMType.exists_coe_eq_iff_isInvolutionTransversal`: with finitely many embeddings, the
  CM types are the transversals of complex conjugation.
* `TauCeti.CMType.exists_ncard_inter_preimage_eq_iff`: if there are finitely many embeddings and
  none is real, a CM type with `n b` embeddings over each `b` exists exactly when `n b + n (g b)`
  is the number of embeddings over `b`.

## References

* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki 352 (1968/69), §3 Lemma 2, pp. 100–101, and §4 after Lemma 5,
  pp. 104–105: the counting law.
-/

public section

namespace TauCeti.CMType

variable {E : Type*} [CommRing E]

/-- With finitely many complex embeddings, a finite set of embeddings is a CM type exactly when it
is a transversal of complex conjugation on all embeddings. -/
theorem exists_coe_eq_iff_isInvolutionTransversal [Fintype (E →+* ℂ)]
    (T : Finset (E →+* ℂ)) :
    (∃ Φ : CMType E, (Φ : Set (E →+* ℂ)) = T) ↔
      IsInvolutionTransversal star Finset.univ T := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Finset.subset_univ _, fun φ _ => ?_⟩
    simp only [← Finset.mem_coe, ← hΦ, SetLike.mem_coe, star_mem_iff, not_not]
  · intro hT
    refine ⟨⟨T, fun φ => ?_⟩, coe_mk _ _⟩
    simpa using hT.mem_iff_notMem (star φ) (Finset.mem_univ _)

/-- **CM types with prescribed counts.** Suppose that `E` has finitely many complex embeddings,
none of them real, and that `π` intertwines complex conjugation with an involution `g`. There is a
CM type with `n b` embeddings over each `b` exactly when `n b + n (g b)` is the number of
embeddings over `b`. -/
theorem exists_ncard_inter_preimage_eq_iff [Finite (E →+* ℂ)]
    (hreal : ∀ φ : E →+* ℂ, star φ ≠ φ) {β : Type*} {π : (E →+* ℂ) → β} {g : β → β}
    (hg : Function.Involutive g) (hπ : ∀ φ, π (star φ) = g (π φ)) (n : β → ℕ) :
    (∃ Φ : CMType E, ∀ b, ((Φ : Set (E →+* ℂ)) ∩ π ⁻¹' {b}).ncard = n b) ↔
      ∀ b, n b + n (g b) = (π ⁻¹' {b}).ncard := by
  classical
  have := Fintype.ofFinite (E →+* ℂ)
  have hinter : ∀ (T : Finset (E →+* ℂ)) b,
      ((T : Set (E →+* ℂ)) ∩ π ⁻¹' {b}).ncard = {φ ∈ T | π φ = b}.card := fun T b => by
    rw [← Set.ncard_coe_finset, Finset.coe_filter,
      Set.preimage_singleton, Set.inter_ofPred_eq_sep]
    simp only [Finset.mem_coe]
  have hfib : ∀ b, (π ⁻¹' {b}).ncard =
      {φ ∈ (Finset.univ : Finset (E →+* ℂ)) | π φ = b}.card := fun b => by
    rw [← hinter Finset.univ b, Finset.coe_univ, Set.univ_inter]
  have key := exists_isInvolutionTransversal_card_filter_eq_iff (f := star)
    (S := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun φ _ => star_star φ)
    (fun φ _ => hreal φ) hg (fun φ _ => hπ φ) n
  simp only [hfib]
  rw [← key]
  constructor
  · rintro ⟨Φ, hΦ⟩
    have hco : ((Φ : Set (E →+* ℂ)).toFinset : Set (E →+* ℂ)) = Φ := Set.coe_toFinset _
    refine ⟨_, (exists_coe_eq_iff_isInvolutionTransversal _).1 ⟨Φ, hco.symm⟩, fun b => ?_⟩
    rw [← hinter, hco, hΦ]
  · rintro ⟨T, hT, hn⟩
    obtain ⟨Φ, hΦ⟩ := (exists_coe_eq_iff_isInvolutionTransversal T).2 hT
    exact ⟨Φ, fun b => by rw [hΦ, hinter, hn]⟩

end TauCeti.CMType
