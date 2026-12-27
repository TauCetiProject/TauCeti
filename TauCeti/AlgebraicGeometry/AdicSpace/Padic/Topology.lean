/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Padic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.PadicInt

/-!
# The topology of the pre-adic space of the p-adic integers

For a prime `p`, `TauCeti.PreAdicSpace.exists_spaPadicInt_points` identifies the two points
of `spaPadicInt p`, their strict specialization and all its opens. This is the pre-adic
space in the comparison with the diamond of the p-adic integers.

## References

* P. Scholze, *Étale cohomology of diamonds*, Berkeley lectures, Lecture 18,
  §18.2, Proposition 18.2.2, p. 162.
* `TauCeti.ValuationSpectrum.spa_padicInt` and
  `TauCeti.IsDiscreteValuationRing.ofValuation_intValuation_specializes_trivialSection_top`.
-/

public section

namespace TauCeti.PreAdicSpace

open Huber ValuationSpectrum

/-- The generic and closed points of the integral pre-adic space are the adic valuation and
the trivial valuation of the maximal ideal. The generic point specializes strictly to the
closed point, and its singleton is the only nonempty proper open. -/
theorem exists_spaPadicInt_points (p : ℕ) [Fact p.Prime] :
    ∃ η s : spaPadicInt p,
      (η.val : Spv ℤ_[p]) = ofValuation
        (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation ∧
      (s.val : Spv ℤ_[p]) = trivialSection (⊤ : PrimeSpectrum ℤ_[p]) ∧
      (∀ x : spaPadicInt p, x = η ∨ x = s) ∧ η ⤳ s ∧ ¬ s ⤳ η ∧
      ∀ U : Set (spaPadicInt p), IsOpen U ↔ U = ∅ ∨ U = {η} ∨ U = Set.univ := by
  let A := powerBoundedSubring ℤ_[p]
  let η : spaPadicInt p := ⟨ofValuation
    (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation, by rw [spa_padicInt]; simp⟩
  let s : spaPadicInt p := ⟨trivialSection (⊤ : PrimeSpectrum ℤ_[p]), by
    rw [spa_padicInt]; simp⟩
  have hpoints (x : spaPadicInt p) : x = η ∨ x = s := by
    have hx := (Set.ext_iff.mp (spa_padicInt A) x.val).mp x.property
    exact (Set.mem_insert_iff.mp hx).imp Subtype.ext
      (fun h ↦ Subtype.ext (Set.mem_singleton_iff.mp h))
  have hηs : η ⤳ s := (subtype_specializes_iff _ _).mpr
    IsDiscreteValuationRing.ofValuation_intValuation_specializes_trivialSection_top
  have hsη : ¬ s ⤳ η := by
    intro h
    exact IsDiscreteValuationRing.ofValuation_intValuation_ne_trivialSection_top
      (((subtype_specializes_iff _ _).mp hηs).antisymm
        ((subtype_specializes_iff _ _).mp h)).eq
  refine ⟨η, s, rfl, rfl, hpoints, hηs, hsη, fun U ↦ ⟨fun hU ↦ ?_, ?_⟩⟩
  · by_cases hs : s ∈ U
    · right
      right
      exact Set.eq_univ_of_forall fun x ↦ (hpoints x).elim
        (fun h ↦ h.symm ▸ hηs.mem_open hU hs) (fun h ↦ h.symm ▸ hs)
    by_cases hη : η ∈ U
    · exact Or.inr (Or.inl (Set.eq_singleton_iff_unique_mem.mpr
        ⟨hη, fun x hx ↦ (hpoints x).resolve_right fun h ↦ hs (h ▸ hx)⟩))
    exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (hpoints x).elim (fun h ↦ hη (h ▸ hx)) (fun h ↦ hs (h ▸ hx)))
  · rintro (rfl | rfl | rfl)
    · exact isOpen_empty
    · obtain ⟨V, hV, hη, hs⟩ := not_specializes_iff_exists_open.mp hsη
      rw [← Set.eq_singleton_iff_unique_mem.mpr
        ⟨hη, fun x hx ↦ (hpoints x).resolve_right fun h ↦ hs (h ▸ hx)⟩]
      exact hV
    · exact isOpen_univ

end TauCeti.PreAdicSpace

