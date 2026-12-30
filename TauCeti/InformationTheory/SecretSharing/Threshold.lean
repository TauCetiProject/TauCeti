/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.SecretSharing.Realizability

/-!
# Two-party reconstruction and the number of parties

Suppose each party's share is private but any two distinct parties can recover the secret.
With at least two secrets, there must be at least as many random strings of positive
probability as parties. This bound is independent of the sizes of the individual share types.

For a finite secret type with at least two elements, the threshold of two is therefore
realizable exactly when the party type is finite. This shows why the finite-party hypothesis
in `TauCeti.DistributionScheme.exists_realizes_iff` is necessary even though every coalition
under consideration is finite.
-/

open Finset

public section

namespace TauCeti.DistributionScheme

/-- With at least two secrets, if precisely the coalitions of size at least two are authorized,
the parties inject into the random strings of positive probability. -/
theorem Realizes.exists_injective_rand_of_two_le_card {P S : Type*} [Nontrivial S]
    {D : DistributionScheme P S}
    (hD : D.Realizes {B | 2 ≤ #B}) :
    ∃ f : P → D.Rand, Function.Injective f ∧ ∀ i, D.law {f i} ≠ 0 := by
  classical
  obtain ⟨hcorrect, hprivate⟩ := realizes_iff.mp hD
  obtain ⟨s, t, hst⟩ := exists_pair_ne S
  obtain ⟨r, hr⟩ := D.exists_law_singleton_ne_zero
  -- Each party can see its share from (s, r) under the other secret t.
  have matchShare (i : P) : ∃ u, D.law {u} ≠ 0 ∧ D.share t u i = D.share s r i := by
    have hi := hprivate {i} (by simp)
    obtain ⟨u, hu, he⟩ := hi.exists_sharesOn_eq (s₁ := s) hr t
    exact ⟨u, hu, by simpa using congrFun he ⟨i, by simp⟩⟩
  choose f hf he using matchShare
  refine ⟨f, fun i j hij ↦ ?_, hf⟩
  by_contra hne
  -- A common witness would make the whole pair's shares agree for distinct secrets.
  have hc := hcorrect {i, j} (by simp [card_pair hne])
  apply hst
  refine hc.eq_of_sharesOn_eq hr (hf i) (funext fun ⟨k, hk⟩ ↦ ?_)
  rcases mem_insert.mp hk with rfl | hk
  · simpa using (he k).symm
  · obtain rfl := mem_singleton.mp hk
    simpa [hij] using (he k).symm

/-- For a finite secret type with at least two elements, the family of coalitions of
size at least two is realizable if and only if there are finitely many parties. -/
theorem exists_realizes_two_le_card_iff (P S : Type*) [Finite S] [Nontrivial S] :
    (∃ D : DistributionScheme.{_, _, 0, 0} P S, D.Realizes {B | 2 ≤ #B}) ↔ Finite P := by
  constructor
  · rintro ⟨_, hD⟩
    obtain ⟨f, hf, -⟩ := hD.exists_injective_rand_of_two_le_card
    exact Finite.of_injective f hf
  · intro hP
    exact exists_realizes_iff.mpr ⟨(IsUpperSet.Ici 2).preimage card_mono, by simp⟩

/-- With a finite nontrivial secret type, every upper family excluding the empty coalition
is realizable if and only if the party type is finite. -/
theorem forall_exists_realizes_iff_finite (P S : Type*) [Finite S] [Nontrivial S] :
    (∀ 𝒜 : Set (Finset P), IsUpperSet 𝒜 → ∅ ∉ 𝒜 →
      ∃ D : DistributionScheme.{_, _, 0, 0} P S, D.Realizes 𝒜) ↔ Finite P := by
  constructor
  · intro h
    apply (exists_realizes_two_le_card_iff P S).mp
    exact h _ ((IsUpperSet.Ici 2).preimage card_mono) (by simp)
  · exact fun _ _ hu he ↦ exists_realizes_iff.mpr ⟨hu, he⟩

end TauCeti.DistributionScheme
