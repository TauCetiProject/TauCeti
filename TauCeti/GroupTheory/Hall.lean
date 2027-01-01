/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.PiCore
import Mathlib.GroupTheory.SchurZassenhaus
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal

/-!
# Hall subgroups of finite groups

A Hall `π`-subgroup accounts for the entire part of the group order supported on the primes
in `π`. For a single prime these are the Sylow subgroups. For complementary sets of primes,
two Hall subgroups are complements, even when neither is normal.

Hall's existence theorem (`TauCeti.exists_isHallFor_of_isSolvable`) gives a Hall subgroup
for every set of primes in a finite solvable group. The lifting results separate the two
steps of the induction. Across a surjection with a `π`-kernel the full preimage works.
With a `πᶜ`-kernel, Schur–Zassenhaus gives a complement to the kernel in the preimage.
Both constructions lift a prescribed Hall subgroup of the quotient. Basic structural properties of
Hall subgroups are also recorded: invariance under automorphisms (`TauCeti.IsHallFor.smul`,
`TauCeti.isHallFor_smul_iff`), automatic finiteness when `π` contains one prime and omits another
(`TauCeti.IsHallFor.finite`), coprimality of indices for covering prime sets
(`TauCeti.IsHallFor.coprime_index`), and restriction to subgroups of coprime index
(`TauCeti.IsHallFor.subgroupOf_of_relIndex_dvd`, `TauCeti.IsHallFor.subgroupOf_of_coprime_index`).

Translates of Hall subgroups under an action by automorphisms, in particular their conjugates, are
Hall subgroups (`TauCeti.IsHallFor.smul`).

For a normal subgroup `N` whose index has no prime divisor in `π`, the `π`-core of `N` is a Hall
`π`-subgroup of `N` iff the `π`-core of `G` is one of `G` (`TauCeti.isHallFor_piCore_iff`). For
`π = {p}ᶜ` this says that `G` has a normal `p`-complement iff a normal subgroup of `p`-power index
has one.

## References

* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., §9.1.
* H. Bender and G. Glauberman, *Local Analysis for the Odd Order Theorem*, Chapter I, §1.
-/

public section

open Subgroup

namespace TauCeti

variable {G G' : Type*} [Group G] [Group G'] {π : Set ℕ} {H K : Subgroup G}

/-- A **Hall `π`-subgroup** is a `π`-subgroup whose index has no prime divisor in `π`.
Only the primes in `π` matter. As both infinite cardinality and infinite index are
represented by zero, in an infinite group only `⊥` and `⊤` can be Hall subgroups. -/
structure IsHallFor (π : Set ℕ) (H : Subgroup G) : Prop where
  /-- All prime divisors of the order belong to `π`. -/
  isPiGroup : IsPiGroup π H
  /-- All prime divisors of the index lie outside `π`. -/
  notMem_of_dvd_index : ∀ p, p.Prime → p ∣ H.index → p ∉ π

/-- The two prime divisor conditions for a Hall subgroup. -/
theorem isHallFor_iff : IsHallFor π H ↔
    (∀ p, p.Prime → p ∣ Nat.card H → p ∈ π) ∧ (∀ p, p.Prime → p ∣ H.index → p ∉ π) :=
  ⟨fun h ↦ ⟨isPiGroup_iff.mp h.isPiGroup, h.notMem_of_dvd_index⟩,
    fun h ↦ ⟨isPiGroup_iff.mpr h.1, h.2⟩⟩

/-- The whole group is a Hall `π`-subgroup precisely for a `π`-group. -/
@[simp] theorem isHallFor_top_iff : IsHallFor π (⊤ : Subgroup G) ↔ IsPiGroup π G := by
  refine ⟨fun h ↦ isPiGroup_top_iff.mp h.isPiGroup, fun h ↦ ⟨isPiGroup_top_iff.mpr h, ?_⟩⟩
  intro p hp hd
  rw [index_top] at hd
  exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim

/-- The trivial subgroup is a Hall `π`-subgroup precisely for a `πᶜ`-group. -/
@[simp] theorem isHallFor_bot_iff : IsHallFor π (⊥ : Subgroup G) ↔ IsPiGroup πᶜ G := by
  rw [isPiGroup_iff]
  exact ⟨fun h p hp hd ↦ h.notMem_of_dvd_index p hp (by rwa [index_bot]),
    fun h ↦ ⟨IsPiGroup.of_bot, fun p hp hd ↦ h p hp (by rwa [index_bot] at hd)⟩⟩

/-- The order of any `π`-subgroup is coprime to the index of a Hall `π`-subgroup. -/
theorem IsHallFor.coprime_card_index (h : IsHallFor π H) (hK : IsPiGroup π K) :
    Nat.Coprime (Nat.card K) H.index :=
  Nat.coprime_of_dvd fun p hp hd hi ↦
    h.notMem_of_dvd_index p hp hi (isPiGroup_iff.mp hK p hp hd)

/-- Coprimality of order and index characterizes Hall subgroups when the prime set is free. -/
theorem _root_.Subgroup.coprime_card_index_iff_exists_isHallFor (H : Subgroup G) :
    Nat.Coprime (Nat.card H) H.index ↔ ∃ π, IsHallFor π H := by
  refine ⟨fun h ↦ ⟨{p | p ∣ Nat.card H}, isPiGroup_iff.mpr fun _ _ hd ↦ hd, ?_⟩,
    fun ⟨_, h⟩ ↦ h.coprime_card_index h.isPiGroup⟩
  exact fun _ hp hi hd ↦ Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hi h

/-- A Sylow `p`-subgroup is a Hall subgroup for the singleton `{p}`. -/
theorem _root_.Sylow.isHallFor [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    IsHallFor {p} (P : Subgroup G) :=
  ⟨(isPiGroup_singleton_iff Fact.out).mpr P.isPGroup, fun _ _ hd he ↦
    P.not_dvd_index (Set.mem_singleton_iff.mp he ▸ hd)⟩

/-- The Hall subgroups for a single prime are exactly its Sylow subgroups. -/
theorem isHallFor_singleton_iff [Finite G] {p : ℕ} [hp : Fact p.Prime] :
    IsHallFor {p} H ↔ ∃ P : Sylow p G, (P : Subgroup G) = H := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hP := (isPiGroup_singleton_iff hp.out).mp h.isPiGroup
    exact ⟨hP.toSylow (fun hd ↦ h.notMem_of_dvd_index p hp.out hd rfl), rfl⟩
  · rintro ⟨P, rfl⟩
    exact P.isHallFor

namespace IsHallFor

/-- The order of every `π`-subgroup divides the order of a Hall `π`-subgroup. -/
theorem card_dvd (h : IsHallFor π H) (hK : IsPiGroup π K) : Nat.card K ∣ Nat.card H := by
  apply (h.coprime_card_index hK).dvd_of_dvd_mul_right
  rw [card_mul_index]
  exact K.card_subgroup_dvd_card

/-- Two Hall subgroups for the same set of primes have equal order. -/
theorem card_eq (h : IsHallFor π H) (hK : IsHallFor π K) : Nat.card H = Nat.card K :=
  Nat.dvd_antisymm (hK.card_dvd h.isPiGroup) (h.card_dvd hK.isPiGroup)

/-- A Hall `π`-subgroup is maximal among the `π`-subgroups. -/
theorem eq_of_le (h : IsHallFor π H) (hK : IsPiGroup π K) (hle : H ≤ K) :
    H = K :=
  le_antisymm hle <| relIndex_eq_one.mp <| Nat.eq_one_of_dvd_coprimes
    (h.coprime_card_index hK) (H.relIndex_dvd_card K) (relIndex_dvd_index_of_le hle)

/-- The complements of a Hall subgroup are exactly the Hall subgroups for the
complementary set of primes. Neither subgroup needs to be normal. -/
theorem isComplement'_iff (h : IsHallFor π H) : H.IsComplement' K ↔ IsHallFor πᶜ K := by
  constructor
  · intro hc
    rw [isHallFor_iff, ← hc.symm.index_eq_card, hc.index_eq_card]
    exact ⟨h.notMem_of_dvd_index, fun p hp hd hn ↦ hn (isPiGroup_iff.mp h.isPiGroup p hp hd)⟩
  intro hK
  -- Outside the finite case, coprimality forces one of the two extreme subgroups.
  obtain hG | hH := finite_or_eq_bot_or_eq_top_of_coprime (h.coprime_card_index h.isPiGroup)
  case inr =>
    rcases hH with rfl | rfl
    · exact isComplement'_bot_left.mpr <|
        hK.eq_of_le (isPiGroup_top_iff.mpr (isHallFor_bot_iff.mp h)) le_top
    · have hb : IsHallFor πᶜ (⊥ : Subgroup G) := by simpa using h
      exact isComplement'_top_left.mpr (hb.eq_of_le hK.isPiGroup bot_le).symm
  have hc : Nat.Coprime (Nat.card H) (Nat.card K) := Nat.coprime_of_dvd fun p hp hd hd' ↦
    isPiGroup_iff.mp hK.isPiGroup p hp hd' (isPiGroup_iff.mp h.isPiGroup p hp hd)
  have hi : Nat.Coprime H.index K.index := Nat.coprime_of_dvd fun p hp hd hd' ↦
    hK.notMem_of_dvd_index p hp hd' (h.notMem_of_dvd_index p hp hd)
  have he : H.index = Nat.card K := by
    apply Nat.dvd_antisymm
    · apply hi.dvd_of_dvd_mul_right
      rw [card_mul_index]
      exact H.index_dvd_card
    · apply hc.symm.dvd_of_dvd_mul_left
      rw [card_mul_index]
      exact K.card_subgroup_dvd_card
  exact isComplement'_of_coprime (he ▸ H.card_mul_index) hc

/-- A surjection takes Hall subgroups to Hall subgroups for the same primes. -/
theorem map {f : G →* G'} (h : IsHallFor π H) (hf : Function.Surjective f) :
    IsHallFor π (H.map f) :=
  ⟨h.isPiGroup.map f, fun p hp hd ↦ h.notMem_of_dvd_index p hp (hd.trans (H.index_map_dvd hf))⟩

open scoped Pointwise in
/-- An action by automorphisms carries Hall `π`-subgroups to Hall `π`-subgroups. In particular every
conjugate `MulAut.conj g • H` of a Hall `π`-subgroup is a Hall `π`-subgroup. -/
theorem smul {α : Type*} [Group α] [MulDistribMulAction α G] (h : IsHallFor π H) (a : α) :
    IsHallFor π (a • H) := by
  rw [pointwise_smul_def]
  exact h.map fun x ↦ ⟨a⁻¹ • x, by
    rw [MulDistribMulAction.toMonoidEnd_apply, MulDistribMulAction.toMonoidHom_apply,
      smul_inv_smul]⟩

/-- The preimage of a Hall subgroup under a surjection with `π`-kernel is Hall. -/
theorem comap_of_ker_isPiGroup {f : G' →* G} (h : IsHallFor π H)
    (hf : Function.Surjective f) (hker : IsPiGroup π f.ker) : IsHallFor π (H.comap f) :=
  ⟨h.isPiGroup.comap_of_ker_isPiGroup H f hker, by
    rw [index_comap_of_surjective _ hf]
    exact h.notMem_of_dvd_index⟩

open scoped Pointwise in
/-- Acting by an automorphism preserves Hall `π`-subgroups; in particular, every conjugate
`MulAut.conj g • H` of a Hall `π`-subgroup is a Hall `π`-subgroup. -/
theorem smul {α : Type*} [Group α] [MulDistribMulAction α G] (h : IsHallFor π H) (a : α) :
    IsHallFor π (a • H) :=
  h.map (MulDistribMulAction.toMulAut α G a).surjective

/-- If `π` contains a prime `p` and omits a prime `q`, then any group admitting a Hall
`π`-subgroup is finite. -/
theorem finite {p q : ℕ} (h : IsHallFor π H) (hp : p.Prime) (hpπ : p ∈ π)
    (hq : q.Prime) (hqπ : q ∉ π) : Finite G := by
  rcases finite_or_eq_bot_or_eq_top_of_coprime (h.coprime_card_index h.isPiGroup) with
    hfin | rfl | rfl
  · exact hfin
  · exact Nat.finite_of_card_ne_zero fun h0 ↦
      h.notMem_of_dvd_index p hp (by rw [index_bot, h0]; exact dvd_zero p) hpπ
  · exact Nat.finite_of_card_ne_zero fun h0 ↦
      hqπ (isPiGroup_iff.mp (isHallFor_top_iff.mp h) q hq (h0 ▸ dvd_zero q))

/-- Hall subgroups whose prime sets cover all primes have coprime indices. -/
theorem coprime_index {σ : Set ℕ} (hH : IsHallFor π H) (hK : IsHallFor σ K)
    (hcov : ∀ p : ℕ, p.Prime → p ∈ π ∨ p ∈ σ) : Nat.Coprime H.index K.index :=
  Nat.coprime_of_dvd fun p hp hdH hdK ↦
    (hcov p hp).elim (hH.notMem_of_dvd_index p hp hdH) (hK.notMem_of_dvd_index p hp hdK)

/-- Intersecting a Hall `π`-subgroup `K` with a subgroup `H` in which `K` has relative index
dividing `[G : K]` gives a Hall `π`-subgroup of `H`. -/
theorem subgroupOf_of_relIndex_dvd (hK : IsHallFor π K) (hdvd : K.relIndex H ∣ K.index) :
    IsHallFor π (K.subgroupOf H) :=
  ⟨hK.isPiGroup.comap_of_ker_isPiGroup K H.subtype (by rw [H.ker_subtype]; exact .of_bot),
    fun p hp hd ↦
      hK.notMem_of_dvd_index p hp ((by rwa [← relIndex] at hd : p ∣ K.relIndex H).trans hdvd)⟩

/-- Intersecting a Hall `π`-subgroup `K` with a subgroup `H` of coprime index gives a Hall
`π`-subgroup of `H`. -/
theorem subgroupOf_of_coprime_index (hK : IsHallFor π K) (hcop : Nat.Coprime H.index K.index) :
    IsHallFor π (K.subgroupOf H) :=
  hK.subgroupOf_of_relIndex_dvd (relIndex_eq_index_of_coprime_index hcop).dvd

end IsHallFor

open scoped Pointwise in
/-- Acting by an automorphism preserves the Hall `π`-subgroup property. -/
@[simp]
theorem isHallFor_smul_iff {α : Type*} [Group α] [MulDistribMulAction α G] (a : α) :
    IsHallFor π (a • H) ↔ IsHallFor π H :=
  ⟨fun h ↦ by simpa using h.smul a⁻¹, fun h ↦ h.smul a⟩

/-- A subgroup of `H` is Hall in the ambient group iff it is Hall in `H` and no prime in
`π` divides the index of `H`. -/
theorem isHallFor_map_subtype_iff {L : Subgroup H} :
    IsHallFor π (L.map H.subtype) ↔ IsHallFor π L ∧ (∀ p, p.Prime → p ∣ H.index → p ∉ π) := by
  rw [isHallFor_iff, card_map_of_injective H.subtype_injective, index_map_subtype, isHallFor_iff]
  constructor
  · rintro ⟨hc, hi⟩
    exact ⟨⟨hc, fun p hp hd ↦ hi p hp (dvd_mul_of_dvd_left hd _)⟩,
      fun p hp hd ↦ hi p hp (dvd_mul_of_dvd_right hd _)⟩
  · rintro ⟨⟨hc, hi⟩, hH⟩
    exact ⟨hc, fun p hp hd ↦ (hp.dvd_mul.mp hd).elim (hi p hp) (hH p hp)⟩

/-- For a normal subgroup `N` of a finite group whose index has no prime divisor in `π`, the
`π`-core of `N` is a Hall `π`-subgroup of `N` iff the `π`-core of `G` is a Hall `π`-subgroup
of `G`. By `TauCeti.IsHallFor.isComplement'_iff`, for `π = {p}ᶜ` both sides say that the
`p'`-core is a normal complement of a Sylow `p`-subgroup. -/
theorem isHallFor_piCore_iff [Finite G] (N : Subgroup G) [N.Normal]
    (hN : ∀ p, p.Prime → p ∣ N.index → p ∉ π) :
    IsHallFor π (piCore π N) ↔ IsHallFor π (piCore π G) := by
  rw [← map_subtype_piCore_eq_piCore N hN, isHallFor_map_subtype_iff, and_iff_left hN]

/-- Across a surjection with `πᶜ`-kernel, every Hall `π`-subgroup lifts
to a Hall `π`-subgroup mapping onto it. -/
theorem IsHallFor.exists_map_eq_of_ker_isPiGroup_compl {f : G' →* G}
    (h : IsHallFor π H) (hf : Function.Surjective f) (hker : IsPiGroup πᶜ f.ker) :
    ∃ L : Subgroup G', IsHallFor π L ∧ L.map f = H := by
  let M := H.comap f
  -- In the preimage the kernel has index equal to the order of the prescribed subgroup.
  have hN : IsHallFor πᶜ (f.ker.subgroupOf M) := by
    refine ⟨hker.of_equiv (subgroupOfEquivOfLe (ker_le_comap f H)).symm, ?_⟩
    rw [← relIndex, relIndex_ker, map_comap_eq_self_of_surjective hf]
    exact fun p hp hd hn ↦ hn (isPiGroup_iff.mp h.isPiGroup p hp hd)
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime (hN.coprime_card_index hN.isPiGroup)
  have hKπ : IsHallFor π K := by
    simpa only [compl_compl] using hN.isComplement'_iff.mp hK
  have hL := isHallFor_map_subtype_iff.mpr ⟨hKπ, by
    rw [index_comap_of_surjective _ hf]
    exact h.notMem_of_dvd_index⟩
  exact ⟨_, hL, (hL.map hf).eq_of_le h.isPiGroup (map_le_iff_le_comap.mpr (map_subtype_le K))⟩

variable (G) in
/-- **Hall's theorem.** Every finite solvable group has a Hall `π`-subgroup for every
set of primes `π`. -/
theorem exists_isHallFor_of_isSolvable [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    ∃ H : Subgroup G, IsHallFor π H := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  cases subsingleton_or_nontrivial G with
  | inl _ => exact ⟨⊤, isHallFor_top_iff.mpr IsPiGroup.of_subsingleton⟩
  | inr _ =>
    obtain ⟨N, hN, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup G)) top_ne_bot
    have := hN.normal
    have hlt : Nat.card (G ⧸ N) < n := hn ▸ N.card_quotient_lt_card_of_ne_bot hN.ne_bot
    obtain ⟨H, hH⟩ := ih _ hlt (G ⧸ N) rfl
    -- The minimal normal subgroup is elementary abelian, so all its primes lie on one side.
    have hP : IsPiGroup {Monoid.exponent N} N :=
      (isPiGroup_singleton_iff hN.prime_exponent).mpr
        (IsPGroup.of_exponent_dvd_pow (n := 1) (by rw [pow_one]))
    have hf := QuotientGroup.mk'_surjective N
    by_cases hp : Monoid.exponent N ∈ π
    · exact ⟨_, hH.comap_of_ker_isPiGroup hf (by
        rw [QuotientGroup.ker_mk']
        exact hP.mono (Set.singleton_subset_iff.mpr hp))⟩
    · obtain ⟨L, hL, -⟩ := hH.exists_map_eq_of_ker_isPiGroup_compl hf (by
        rw [QuotientGroup.ker_mk']
        exact hP.mono (Set.singleton_subset_iff.mpr hp))
      exact ⟨L, hL⟩

end TauCeti
