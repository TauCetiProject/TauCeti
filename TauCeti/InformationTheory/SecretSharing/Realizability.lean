/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.InformationTheory.SecretSharing.UnionInter
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.UpperLower.Closure

/-!
# Realizable access structures

For finitely many parties and a finite secret type with at least two elements,
`TauCeti.DistributionScheme.exists_realizes_iff` characterizes the families of authorized
sets in perfectly private secret sharing. Each nonempty coalition generates a principal
upper set, realized by intersecting the schemes for its individual parties. Taking unions
then realizes every upper set that excludes the empty coalition.

## References

* A. Beimel, *Secret-sharing schemes: a survey*, Coding and Cryptology (IWCC 2011),
  LNCS 6639, §§3.3–3.4 of the author's copy.
-/

open MeasureTheory

public section

namespace TauCeti.DistributionScheme

/-- For finite party and secret types with at least two secrets, a family of coalitions
is realized by a distribution scheme if and only if it is closed under enlarging coalitions
and excludes the empty coalition. The empty family is allowed. -/
theorem exists_realizes_iff {P S : Type*} [Finite P] [Finite S] [Nontrivial S]
    {𝒜 : Set (Finset P)} :
    (∃ D : DistributionScheme.{_, _, 0, 0} P S, D.Realizes 𝒜) ↔ IsUpperSet 𝒜 ∧ ∅ ∉ 𝒜 := by
  classical
  refine ⟨fun ⟨_, h⟩ ↦ ⟨h.isUpperSet, h.empty_notMem⟩, ?_⟩
  rintro ⟨hu, hempty⟩
  -- Relabel the secrets by a cyclic group for the intersection construction.
  let := Fintype.ofFinite S
  let G := Fin (Fintype.card S)
  have principal (B : Finset P) (hB : B ≠ ∅) :
      ∃ D : DistributionScheme.{_, _, 0, 0} P G, D.Realizes (Set.Ici B) := by
    induction B using Finset.induction_on with
    | empty => exact (hB rfl).elim
    | @insert i B _ ih =>
      rcases eq_or_ne B ∅ with rfl | h
      · have heq : Set.Ici ({i} : Finset P) = {T : Finset P | i ∈ T} := by
          ext T
          exact Finset.singleton_subset_iff
        rw [Finset.insert_empty, heq]
        exact ⟨_, realizes_single i⟩
      obtain ⟨D, hD⟩ := ih h
      have heq : Set.Ici (insert i B) = {T : Finset P | i ∈ T} ∩ Set.Ici B := by
        ext T
        exact Finset.insert_subset_iff
      rw [heq]
      exact ⟨_, realizes_andScheme (realizes_single i) hD⟩
  suffices ∃ D : DistributionScheme.{_, _, 0, 0} P G, D.Realizes (upperClosure 𝒜) by
    obtain ⟨D, hD⟩ := this
    rw [hu.upperClosure] at hD
    exact ⟨_, (realizes_mapSecret_iff (Fintype.equivFin S).symm).2 hD⟩
  clear hu
  induction 𝒜, Set.toFinite 𝒜 using Set.Finite.induction_on with
  | empty =>
    rw [upperClosure_empty, UpperSet.coe_top]
    refine ⟨{ Rand := Unit, law := Measure.dirac (), Share := fun _ ↦ Unit,
              share := fun _ _ _ ↦ () }, realizes_iff.mpr ⟨by simp, fun T _ ↦ ?_⟩⟩
    refine isPrivateOn_iff.mpr fun s t v ↦ congrArg _ (Set.ext fun r ↦ ?_)
    exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  | @insert B 𝒜 _ _ ih =>
    obtain ⟨D, hD⟩ := principal B (by rintro rfl; exact hempty (Set.mem_insert _ _))
    obtain ⟨E, hE⟩ := ih fun h ↦ hempty (Set.mem_insert_of_mem _ h)
    rw [← Set.singleton_union, upperClosure_union, UpperSet.coe_inf, upperClosure_singleton,
      UpperSet.coe_Ici]
    exact ⟨_, realizes_orScheme hD hE⟩

end TauCeti.DistributionScheme
