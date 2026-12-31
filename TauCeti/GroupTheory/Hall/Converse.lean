/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Hall.Basic
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Hall's converse

A `p`-complement of a finite group is a Hall `{q | q ≠ p}`-subgroup: a subgroup of order prime to
`p` whose index is a power of `p`. Hall's converse says that a finite group with a `p`-complement
for every prime `p` dividing its order is solvable
(`TauCeti.isSolvable_of_forall_exists_isHallFor_compl`). With Hall's theorem
(`TauCeti.exists_isHallFor_of_isSolvable`) for `π = {q | q ≠ p}`, this characterises the finite
solvable groups (`TauCeti.isSolvable_iff_forall_exists_isHallFor_compl`).

The proof is Wielandt's, by induction on the order. If at most two primes divide the order, the
group is solvable by Burnside's `pᵃqᵇ` theorem. Otherwise let `p₁`, `p₂`, `p₃` be distinct prime
divisors, with complements `H₁`, `H₂`, `H₃`.

* Complements for distinct primes have coprime indices, so a complement `K` for `p ≠ p₁` meets
  `H₁` in a `p`-complement of `H₁`. Hence each `Hᵢ` inherits the hypothesis, and is solvable by
  induction.
* `H₁` is nontrivial, as `p₂` divides its order, so it has a minimal normal subgroup `N`; this is
  an elementary abelian `r`-group for a prime `r`. Choose `p ∈ {p₂, p₃}` different from `r`, and a
  `p`-complement `K`. Every conjugate of `K` is a `p`-complement, which meets `H₁` in a Hall
  subgroup of `H₁` for the primes other than `p`; such a Hall subgroup contains the normal
  subgroup `N` of `H₁`, whose order is prime to `p`.
* So `N` lies in the normal core of `K`, a nontrivial normal subgroup of `G` that is solvable as
  a subgroup of `K`. The quotient by it inherits the hypothesis, as images of Hall subgroups are
  Hall subgroups, and is solvable by induction.

## References

* P. Hall, *A characteristic property of soluble groups*, J. London Math. Soc. 12 (1937).
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., §9.1.
-/

public section

open Subgroup

namespace TauCeti

variable {G : Type*} [Group G]

/-- A group with a `p`-complement, for a prime `p`, is finite: in an infinite group, a subgroup of
order prime to `p` has nonzero order, so its index is `0`, which a prime other than `p` divides. -/
private theorem IsHallFor.finite_of_compl {p : ℕ} {H : Subgroup G} (hH : IsHallFor {q | q ≠ p} H)
    (hp : p.Prime) : Finite G := by
  refine Nat.finite_of_card_ne_zero fun h0 ↦ ?_
  have hc : Nat.card H ≠ 0 := fun hc ↦
    isPiGroup_iff.mp hH.isPiGroup p hp (hc ▸ dvd_zero p) rfl
  have hi : H.index = 0 := by
    have := H.card_mul_index
    rw [h0] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  exact hH.notMem_of_dvd_index q hq (hi ▸ dvd_zero q) (Nat.lt_of_succ_le hpq).ne'

/-- A `p`-complement of a group whose order the prime `p` divides has smaller order. -/
private theorem IsHallFor.card_lt_of_dvd_card {p : ℕ} {H : Subgroup G}
    (hH : IsHallFor {q | q ≠ p} H) (hp : p.Prime) (hpG : p ∣ Nat.card G) :
    Nat.card H < Nat.card G := by
  have := hH.finite_of_compl hp
  refine (card_lt_of_lt (lt_top_iff_ne_top.mpr ?_)).trans_eq card_top
  rintro rfl
  exact isPiGroup_iff.mp hH.isPiGroup p hp (by rwa [card_top]) rfl

/-- Complements for two distinct primes have coprime indices: the prime divisors of the indices are
the two primes. -/
private theorem coprime_index_of_isHallFor_compl {p p' : ℕ} {H K : Subgroup G}
    (hH : IsHallFor {q | q ≠ p} H) (hK : IsHallFor {q | q ≠ p'} K) (hpp' : p ≠ p') :
    Nat.Coprime H.index K.index :=
  Nat.coprime_of_dvd fun r hr hrH hrK ↦ hpp' <|
    (not_not.mp (hH.notMem_of_dvd_index r hr hrH)).symm.trans
      (not_not.mp (hK.notMem_of_dvd_index r hr hrK))

/-- If a group has a `p`-complement for every prime `p` dividing its order, then so does each of its
`p₀`-complements. -/
private theorem exists_isHallFor_compl_of_isHallFor_compl {p₀ : ℕ} {H : Subgroup G}
    (hH : IsHallFor {q | q ≠ p₀} H)
    (h : ∀ p, p.Prime → p ∣ Nat.card G → ∃ K : Subgroup G, IsHallFor {q | q ≠ p} K) :
    ∀ p, p.Prime → p ∣ Nat.card H → ∃ K : Subgroup H, IsHallFor {q | q ≠ p} K := by
  intro p hp hpH
  obtain ⟨K, hK⟩ := h p hp (hpH.trans H.card_subgroup_dvd_card)
  have hne : p₀ ≠ p := fun e ↦ isPiGroup_iff.mp hH.isPiGroup p hp hpH e.symm
  exact ⟨_, hK.subgroupOf (coprime_index_of_isHallFor_compl hH hK hne)⟩

/-- Let `H` be a `p₀`-complement and `K` a `p`-complement, for distinct primes `p₀` and `p`. Then a
normal subgroup of `H` of order prime to `p` lies in the normal core of `K`. -/
private theorem map_subtype_le_normalCore {p₀ p : ℕ} {H K : Subgroup G}
    (hH : IsHallFor {q | q ≠ p₀} H) (hK : IsHallFor {q | q ≠ p} K) (hne : p₀ ≠ p)
    {N : Subgroup H} [N.Normal] (hN : IsPiGroup {q | q ≠ p} N) :
    N.map H.subtype ≤ K.normalCore := by
  rw [normalCore_eq_iInf_map_conj]
  refine le_iInf fun g ↦ map_le_iff_le_comap.mpr ?_
  -- Each conjugate of `K` is a `p`-complement, meeting `H` in a Hall subgroup of `H`.
  have hKg := hK.map (f := ((MulAut.conj g : G ≃* G) : G →* G)) (MulAut.conj g).surjective
  exact (hKg.subgroupOf (coprime_index_of_isHallFor_compl hH hKg hne)).le_of_le_normalizer
    le_normalizer_of_normal hN

/-- **Wielandt's step.** If a group with a `p`-complement for every prime `p` dividing its order
has three distinct prime divisors, and all these complements are solvable, then it has a
nontrivial solvable normal subgroup. -/
private theorem exists_normal_isSolvable_ne_bot
    (h : ∀ p, p.Prime → p ∣ Nat.card G → ∃ K : Subgroup G, IsHallFor {q | q ≠ p} K)
    (hsolv : ∀ p, p.Prime → p ∣ Nat.card G → ∀ K : Subgroup G, IsHallFor {q | q ≠ p} K →
      Group.IsSolvable K)
    {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₁G : p₁ ∣ Nat.card G)
    (hp₂G : p₂ ∣ Nat.card G) (hp₃G : p₃ ∣ Nat.card G) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃)
    (h₂₃ : p₂ ≠ p₃) :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ Group.IsSolvable M := by
  obtain ⟨H, hH⟩ := h p₁ hp₁ hp₁G
  have := hH.finite_of_compl hp₁
  have := hsolv p₁ hp₁ hp₁G H hH
  -- `H` is nontrivial, as `p₂` divides its order.
  have hp₂H : p₂ ∣ Nat.card H := by
    rw [← H.card_mul_index] at hp₂G
    exact (hp₂.dvd_mul.mp hp₂G).resolve_right fun hd ↦
      h₁₂ (not_not.mp (hH.notMem_of_dvd_index p₂ hp₂ hd)).symm
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp
    (hp₂.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hp₂H))
  -- A minimal normal subgroup `N` of `H` is an elementary abelian `r`-group.
  obtain ⟨N, hN, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup H)) top_ne_bot
  have := hN.normal
  have hNr : IsPiGroup {Monoid.exponent N} N :=
    (isPiGroup_singleton_iff hN.prime_exponent).mpr
      (IsPGroup.of_exponent_dvd_pow (n := 1) (by rw [pow_one]))
  obtain ⟨p, hp, hpG, hp₁p, hrp⟩ :
      ∃ p, p.Prime ∧ p ∣ Nat.card G ∧ p₁ ≠ p ∧ Monoid.exponent N ≠ p := by
    by_cases hr : Monoid.exponent N = p₂
    · exact ⟨p₃, hp₃, hp₃G, h₁₃, hr ▸ h₂₃⟩
    · exact ⟨p₂, hp₂, hp₂G, h₁₂, hr⟩
  -- The normal core of a `p`-complement `K` contains `N`.
  obtain ⟨K, hK⟩ := h p hp hpG
  have := hsolv p hp hpG K hK
  have hNK : N.map H.subtype ≤ K.normalCore :=
    map_subtype_le_normalCore hH hK hp₁p (hNr.mono (Set.singleton_subset_iff.mpr hrp))
  refine ⟨K.normalCore, inferInstance, fun hbot ↦ hN.ne_bot ?_,
    Group.isSolvable_of_isSolvable_injective (inclusion_injective K.normalCore_le)⟩
  exact (map_eq_bot_iff_of_injective N H.subtype_injective).mp (le_bot_iff.mp (hbot ▸ hNK))

/-- An infinite group has no `2`-complement, although `2` divides its order `0`. -/
private theorem finite_of_forall_exists_isHallFor_compl
    (h : ∀ p, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, IsHallFor {q | q ≠ p} H) :
    Finite G := by
  refine Nat.finite_of_card_ne_zero fun h0 ↦ ?_
  obtain ⟨H, hH⟩ := h 2 Nat.prime_two (h0 ▸ dvd_zero 2)
  have := hH.finite_of_compl Nat.prime_two
  exact Nat.card_pos.ne' h0

/-- **Hall's converse.** A group with a `p`-complement, that is a Hall `{q | q ≠ p}`-subgroup, for
every prime `p` dividing its order is solvable. Such a group is finite: an infinite group has order
`0`, which every prime divides, and it has no `2`-complement. -/
theorem isSolvable_of_forall_exists_isHallFor_compl
    (h : ∀ p, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, IsHallFor {q | q ≠ p} H) :
    Group.IsSolvable G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  have := finite_of_forall_exists_isHallFor_compl h
  -- With at most two prime divisors, this is Burnside's theorem.
  by_cases h3 : 2 < (Nat.card G).primeFactors.card
  swap
  · exact isSolvable_of_card_primeFactors_le_two (not_lt.mp h3)
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card_iff.mp h3
  rw [Nat.mem_primeFactors] at h₁ h₂ h₃
  -- Complements are smaller and inherit the hypothesis, so they are solvable by induction.
  obtain ⟨M, hMn, hM, hMs⟩ := exists_normal_isSolvable_ne_bot h
    (fun p hp hpG K hK ↦ ih _ (hK.card_lt_of_dvd_card hp hpG)
      (exists_isHallFor_compl_of_isHallFor_compl hK h) rfl)
    h₁.1 h₂.1 h₃.1 h₁.2.1 h₂.2.1 h₃.2.1 h₁₂ h₁₃ h₂₃
  -- The quotient by a nontrivial solvable normal subgroup is smaller and inherits the hypothesis.
  have : Group.IsSolvable (G ⧸ M) := ih _ (M.card_quotient_lt_card_of_ne_bot hM)
    (fun p hp hpd ↦ by
      obtain ⟨L, hL⟩ := h p hp (hpd.trans M.card_quotient_dvd_card)
      exact ⟨_, hL.map (QuotientGroup.mk'_surjective M)⟩) rfl
  exact Group.isSolvable_of_ker_le_range M.subtype (QuotientGroup.mk' M)
    (by rw [QuotientGroup.ker_mk', range_subtype])

/-- **Hall's characterisation of solvability.** A finite group is solvable iff it has a
`p`-complement, that is a Hall `{q | q ≠ p}`-subgroup, for every prime `p`. -/
theorem isSolvable_iff_forall_exists_isHallFor_compl [Finite G] :
    Group.IsSolvable G ↔ ∀ p, p.Prime → ∃ H : Subgroup G, IsHallFor {q | q ≠ p} H :=
  ⟨fun _ _ _ ↦ exists_isHallFor_of_isSolvable G _,
    fun h ↦ isSolvable_of_forall_exists_isHallFor_compl fun p hp _ ↦ h p hp⟩

end TauCeti
