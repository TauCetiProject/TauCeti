/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.PiCore
public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SchurZassenhaus
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal

/-!
# Hall subgroups of finite solvable groups

A Hall `π`-subgroup is a `π`-subgroup whose index has all its prime divisors outside `π`.
Hall subgroups generalize Sylow subgroups from one prime to a set of primes.

Hall's existence theorem is proved by induction on the order of the group. Over a nontrivial
minimal normal subgroup, the Hall subgroup of the quotient lifts either to its full preimage
or to a complement of the kernel in that preimage, according to whether the prime dividing
the order of the kernel belongs to `π`.

## References

* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., §9.1, Hall's theorem.
-/

public section

open Subgroup

namespace TauCeti

variable {G Q : Type*} [Group G] [Group Q] {π : Set ℕ}

/-- A Hall `π`-subgroup is a `π`-subgroup whose index has no prime divisor in `π`. -/
structure IsHallFor (π : Set ℕ) (H : Subgroup G) : Prop where
  /-- The order of the subgroup is a `π`-number. -/
  isPiGroup : IsPiGroup π H
  /-- The coset space has order divisible only by primes outside `π`. -/
  isPiGroup_quotient : IsPiGroup πᶜ (G ⧸ H)

/-- The prime divisors of the order and index characterize a Hall `π`-subgroup. -/
theorem isHallFor_iff {H : Subgroup G} :
    IsHallFor π H ↔
      (∀ p, p.Prime → p ∣ Nat.card H → p ∈ π) ∧ (∀ p, p.Prime → p ∣ H.index → p ∉ π) := by
  simp only [← isPiGroup_iff, index_eq_card, ← Set.mem_compl_iff]
  exact ⟨fun h ↦ ⟨h.isPiGroup, h.isPiGroup_quotient⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsHallFor

variable {H : Subgroup G}

/-- A prime in `π` cannot divide the index of a Hall `π`-subgroup. -/
theorem not_dvd_index (h : IsHallFor π H) {p : ℕ} (hp : p.Prime) (hπ : p ∈ π) :
    ¬ p ∣ H.index :=
  fun hd ↦ (isPiGroup_iff.mp h.isPiGroup_quotient) p hp hd hπ

/-- A Hall subgroup has order coprime to its index. -/
theorem coprime (h : IsHallFor π H) : (Nat.card H).Coprime H.index := by
  by_contra hc
  obtain ⟨p, hp, hcard, hindex⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact h.not_dvd_index hp ((isPiGroup_iff.mp h.isPiGroup) p hp hcard) hindex

/-- Hall subgroups for the same set of primes cannot properly contain one another. -/
theorem eq_of_le {K : Subgroup G} (hH : IsHallFor π H) (hK : IsHallFor π K) (hle : H ≤ K) :
    H = K := by
  refine le_antisymm hle (relIndex_eq_one.mp ?_)
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  exact hH.not_dvd_index hp
    (isPiGroup_iff.mp hK.isPiGroup p hp (hd.trans (relIndex_dvd_card H K)))
    (hd.trans (relIndex_dvd_index_of_le hle))

/-- A surjective homomorphism takes a Hall `π`-subgroup to a Hall `π`-subgroup. -/
theorem map (h : IsHallFor π H) (f : G →* Q) (hf : Function.Surjective f) :
    IsHallFor π (H.map f) :=
  ⟨h.isPiGroup.map f, h.isPiGroup_quotient.of_natCard_dvd (H.index_map_dvd hf)⟩

/-- The preimage of a Hall `π`-subgroup under a surjection with a `π`-group kernel is Hall. -/
theorem comap_of_isPiGroup_ker {K : Subgroup Q} (h : IsHallFor π K) (f : G →* Q)
    (hf : Function.Surjective f) (hker : IsPiGroup π f.ker) :
    IsHallFor π (K.comap f) :=
  isHallFor_iff.mpr ⟨isPiGroup_iff.mp (h.isPiGroup.comap_of_ker_isPiGroup K f hker), by
    rw [K.index_comap_of_surjective hf]
    exact (isHallFor_iff.mp h).2⟩

/-- If a surjection has a `πᶜ`-group kernel, every Hall `π`-subgroup of the target is the
image of a Hall `π`-subgroup of the source. -/
theorem exists_map_eq_of_isPiGroup_ker_compl {K : Subgroup Q}
    (h : IsHallFor π K) (f : G →* Q) (hf : Function.Surjective f)
    (hker : IsPiGroup πᶜ f.ker) :
    ∃ H : Subgroup G, IsHallFor π H ∧ H.map f = K := by
  let L := K.comap f
  let N := f.ker.subgroupOf L
  have hkerL : f.ker ≤ L := fun _ hx ↦ mem_comap.mpr (by simp [MonoidHom.mem_ker.mp hx])
  have hcard : Nat.card N = Nat.card f.ker :=
    Nat.card_congr (subgroupOfEquivOfLe hkerL).toEquiv
  have hindex : N.index = Nat.card K := by
    rw [← relIndex, ← MonoidHom.comap_bot, relIndex_comap, map_comap_eq_self_of_surjective hf,
      relIndex_bot_left]
  have hcoprime : (Nat.card N).Coprime N.index := by
    rw [hcard, hindex]
    by_contra hc
    obtain ⟨p, hp, hpn, hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (isPiGroup_iff.mp hker p hp hpn) (isPiGroup_iff.mp h.isPiGroup p hp hpk)
  obtain ⟨C, hC⟩ := N.exists_right_complement'_of_coprime hcoprime
  have hHall : IsHallFor π (C.map L.subtype) := by
    refine isHallFor_iff.mpr ⟨?_, ?_⟩
    · rw [card_map_of_injective L.subtype_injective, ← hC.symm.index_eq_card, hindex]
      exact isPiGroup_iff.mp h.isPiGroup
    · rw [index_map_subtype, hC.index_eq_card, hcard, K.index_comap_of_surjective hf]
      intro p hp hd
      exact (hp.dvd_mul.mp hd).elim (isPiGroup_iff.mp hker p hp) ((isHallFor_iff.mp h).2 p hp)
  exact ⟨_, hHall, (hHall.map f hf).eq_of_le h (map_le_iff_le_comap.mpr (map_subtype_le C))⟩

end IsHallFor

/-- A subgroup is Hall for some set of primes exactly when its order and index are coprime. -/
theorem exists_isHallFor_iff_coprime (H : Subgroup G) :
    (∃ π : Set ℕ, IsHallFor π H) ↔ (Nat.card H).Coprime H.index := by
  refine ⟨fun ⟨_, h⟩ ↦ h.coprime, fun h ↦ ⟨{p | p ∣ Nat.card H}, isHallFor_iff.mpr ⟨?_, ?_⟩⟩⟩
  · exact fun _ _ hd ↦ hd
  · exact fun p hp hi hc ↦ (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hc, hi⟩) h

/-- The whole group is a Hall `π`-subgroup exactly when it is a `π`-group. -/
@[simp]
theorem isHallFor_top_iff : IsHallFor π (⊤ : Subgroup G) ↔ IsPiGroup π G := by
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  exact ⟨fun h ↦ isPiGroup_top_iff.mp h.isPiGroup,
    fun h ↦ ⟨isPiGroup_top_iff.mpr h, IsPiGroup.of_subsingleton⟩⟩

/-- The trivial subgroup is a Hall `π`-subgroup exactly when the group has order prime to
every prime in `π`. -/
@[simp]
theorem isHallFor_bot_iff : IsHallFor π (⊥ : Subgroup G) ↔ IsPiGroup πᶜ G := by
  let e := (QuotientGroup.quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G)
  exact ⟨fun h ↦ h.isPiGroup_quotient.of_equiv e, fun h ↦ ⟨.of_bot, h.of_equiv e.symm⟩⟩

/-- The Hall `{p}`-subgroups of a finite group are exactly its Sylow `p`-subgroups. -/
theorem isHallFor_singleton_iff [Finite G] {p : ℕ} [Fact p.Prime] (H : Subgroup G) :
    IsHallFor {p} H ↔ ∃ P : Sylow p G, (P : Subgroup G) = H := by
  have hp : p.Prime := Fact.out
  refine ⟨fun h ↦ ⟨((isPiGroup_singleton_iff hp).mp h.isPiGroup).toSylow
    (h.not_dvd_index hp (Set.mem_singleton p)), rfl⟩, ?_⟩
  rintro ⟨P, rfl⟩
  exact ⟨(isPiGroup_singleton_iff hp).mpr P.isPGroup,
    (isPiGroup_compl_singleton_iff hp).mpr P.not_dvd_index⟩

universe u

/-- Hall's existence theorem for finite solvable groups. -/
theorem exists_isHallFor_of_isSolvable (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    (π : Set ℕ) : ∃ H : Subgroup G, IsHallFor π H := by
  suffices ∀ n (K : Type u) [Group K] [Finite K] [Group.IsSolvable K],
      Nat.card K = n → ∃ H : Subgroup K, IsHallFor π H from
    this (Nat.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K _ _ _ hK
    rcases subsingleton_or_nontrivial K with htriv | hnt
    · exact ⟨⊥, isHallFor_bot_iff.mpr IsPiGroup.of_subsingleton⟩
    obtain ⟨N, hN, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup K)) top_ne_bot
    have := hN.normal
    have : Nat.card (K ⧸ N) < n := hK ▸ N.card_quotient_lt_card_of_ne_bot hN.ne_bot
    obtain ⟨L, hL⟩ := ih _ this (K ⧸ N) rfl
    let p := Monoid.exponent N
    have hp : p.Prime := hN.prime_exponent
    have hNp : IsPiGroup {p} (QuotientGroup.mk' N).ker := by
      rw [QuotientGroup.ker_mk']
      exact (isPiGroup_singleton_iff hp).mpr (IsPGroup.of_exponent_dvd_pow (n := 1)
        (by rw [pow_one]))
    by_cases hpπ : p ∈ π
    · exact ⟨_, hL.comap_of_isPiGroup_ker _ (QuotientGroup.mk'_surjective N)
        (hNp.mono (Set.singleton_subset_iff.mpr hpπ))⟩
    · obtain ⟨H, hH, -⟩ := hL.exists_map_eq_of_isPiGroup_ker_compl _
        (QuotientGroup.mk'_surjective N) (hNp.mono (Set.singleton_subset_iff.mpr hpπ))
      exact ⟨H, hH⟩

end TauCeti
