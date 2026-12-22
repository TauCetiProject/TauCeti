/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Sylow

/-!
# Indices dividing a power of `q`

If every element of a group has a power `g ^ q ^ n` in a subgroup of finite index, then every
prime factor of the index divides `q`, so the index divides a power of `q`
(`Subgroup.exists_index_dvd_pow_of_forall_exists_pow_pow_mem`). For a normal subgroup this says
that a finite quotient in which every element is killed by some power of `q` (its order divides a
power of `q`) has order dividing a power of `q` (`isPGroup_iff_card_dvd_pow`); the subgroup need
not be normal here, and `q` need not be prime. This bounds the indices of stabilisers, and with
them the cover multiplicities of `Subgroup.coverMultiplicity`, when conjugates of a level have
`q`-power powers in a larger level.

In a commutative group a relative index splits along every coprime factorization: if `H ≤ K` and
`[K : H] = a * b` with `a` and `b` coprime, the elements of `K` whose `b`-th power lies in `H` form
a subgroup `L` with `[L : H] = b` and `[K : L] = a`
(`Subgroup.exists_relIndex_eq_and_relIndex_eq_of_coprime`). For a finite cover of a torus, given by
a sublattice of finite index, this factors the cover into a cover of odd degree followed by one of
degree a power of two.
-/

public section

namespace Subgroup

/-- If every element `g` of `G` has a power `g ^ q ^ n` in a subgroup `H` of finite index, then
every prime factor of the index of `H` divides `q`, so the index divides a power of `q`. Neither
primality of `q` nor a bound on `n` independent of `g` is needed. When `G` is a `p`-group for a
prime `p`, the powers `g ^ p ^ n` can be taken to be `1` and this is `IsPGroup.index`. -/
theorem exists_index_dvd_pow_of_forall_exists_pow_pow_mem {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] {q : ℕ} (h : ∀ g : G, ∃ n : ℕ, g ^ q ^ n ∈ H) :
    ∃ n : ℕ, H.index ∣ q ^ n := by
  -- For a prime `p ∤ q`, every element of a Sylow `p`-subgroup `P` of the finite quotient of `G`
  -- by the normal core of `H` is a power of its own `q ^ n`-th power, so `P` lies in the image
  -- of `H`, whose index is therefore prime to `p`.
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨1, by simp⟩
  rw [Nat.exists_dvd_pow_iff H.index_ne_zero hq]
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine hpp.mem_primeFactors (by_contra fun hpq ↦ ?_) hq
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p (G ⧸ H.normalCore)) := inferInstance
  let f := QuotientGroup.mk' H.normalCore
  have hPH : (P : Subgroup (G ⧸ H.normalCore)) ≤ H.map f := by
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨n, hn⟩ := h g
    have hcop := P.isPGroup.orderOf_coprime ((hpp.coprime_iff_not_dvd.mpr hpq).pow_right n)
      ⟨f g, hx⟩
    rw [Subgroup.orderOf_mk] at hcop
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop.symm
    rw [← hm, ← map_pow, ← map_pow]
    exact mem_map_of_mem f (pow_mem hn m)
  have hker : f.ker ≤ H := by simpa [f] using H.normalCore_le
  exact P.not_dvd_index ((Nat.dvd_of_mem_primeFactors hp).trans
    (H.index_map_eq (QuotientGroup.mk'_surjective _) hker ▸ index_dvd_of_le hPH))

section CommGroup

variable {G : Type*} [CommGroup G] {H K : Subgroup G}

/-- **Splitting a relative index along a coprime factorization.** In a commutative group, if
`H ≤ K` and `[K : H] = a * b` with `a` and `b` coprime, the elements of `K` whose `b`-th power
lies in `H` form a subgroup `L` between `H` and `K` with `[L : H] = b` and `[K : L] = a`. -/
@[to_additive /-- **Splitting a relative index along a coprime factorization.** In a commutative
additive group, if `H ≤ K` and `[K : H] = a * b` with `a` and `b` coprime, the elements `g` of `K`
with `b • g ∈ H` form a subgroup `L` between `H` and `K` with `[L : H] = b` and `[K : L] = a`. -/]
theorem exists_relIndex_eq_and_relIndex_eq_of_coprime (hHK : H ≤ K) {a b : ℕ}
    (hab : H.relIndex K = a * b) (hcop : a.Coprime b) :
    ∃ L : Subgroup G, H ≤ L ∧ L ≤ K ∧ H.relIndex L = b ∧ L.relIndex K = a := by
  set L := K ⊓ H.comap (powMonoidHom b)
  have hmem {g : G} : g ∈ L ↔ g ∈ K ∧ g ^ b ∈ H := Iff.rfl
  have hHL : H ≤ L := fun g hg ↦ hmem.2 ⟨hHK hg, pow_mem hg b⟩
  have hLK : L ≤ K := inf_le_left
  have hmul := relIndex_mul_relIndex H L K hHL hLK
  refine ⟨L, hHL, hLK, ?_⟩
  -- If `b = 0` then `a = 1` and `L = K`; if `a = 0` then `b = 1` and `L = H`.
  rcases eq_or_ne b 0 with rfl | hb
  · have hKL : K ≤ L := fun g hg ↦ hmem.2 ⟨hg, by simp⟩
    rw [relIndex_eq_one.2 hKL, mul_one] at hmul
    rw [(Nat.coprime_zero_right _).1 hcop, hmul, hab, mul_zero]
    exact ⟨rfl, relIndex_eq_one.2 hKL⟩
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := (Nat.coprime_zero_left _).1 hcop
    have hLH : L ≤ H := fun g hg ↦ by simpa using (hmem.1 hg).2
    rw [relIndex_eq_one.2 hLH, one_mul] at hmul
    rw [hmul, hab, zero_mul]
    exact ⟨relIndex_eq_one.2 hLH, rfl⟩
  have h0 : H.relIndex L * L.relIndex K ≠ 0 := by rw [hmul, hab]; exact mul_ne_zero ha hb
  -- A finite relative index `[K' : H']` with `g ^ n ∈ H'` for `g ∈ K'` divides a power of `n`: the
  -- quotient `K' ⧸ H'` has exponent dividing `n`.
  have hdvd {H' K' : Subgroup G} (h0 : H'.relIndex K' ≠ 0) {n : ℕ} (hn : ∀ g ∈ K', g ^ n ∈ H') :
      ∃ r, H'.relIndex K' ∣ n ^ r := by
    have : (H'.subgroupOf K').FiniteIndex := ⟨h0⟩
    refine ⟨_, card_dvd_exponent_pow_rank' (K' ⧸ H'.subgroupOf K') fun q ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf, coe_pow]
    exact hn g g.property
  -- `g ^ a ∈ L` for `g ∈ K` and `g ^ b ∈ H` for `g ∈ L`, so `[K : L]` is prime to `b` and
  -- `[L : H]` is prime to `a`.
  obtain ⟨r, hr⟩ := hdvd (right_ne_zero_of_mul h0) fun g hg ↦ hmem.2 ⟨pow_mem hg a, by
    rw [← pow_mul, ← hab]; exact pow_relIndex_mem H hg⟩
  obtain ⟨s, hs⟩ := hdvd (left_ne_zero_of_mul h0) fun g hg ↦ (hmem.1 hg).2
  have hcopL : (L.relIndex K).Coprime b := Nat.Coprime.coprime_dvd_left hr (hcop.pow_left r)
  have hcopH : (H.relIndex L).Coprime a := Nat.Coprime.coprime_dvd_left hs (hcop.symm.pow_left s)
  rw [hab] at hmul
  have hLa : L.relIndex K ∣ a := hcopL.dvd_of_dvd_mul_right (Dvd.intro_left _ hmul)
  have hHb : H.relIndex L ∣ b := hcopH.dvd_of_dvd_mul_left (Dvd.intro _ hmul)
  -- Both divisibilities are equalities, since the product of the two indices is `a * b`.
  have haL : a ∣ L.relIndex K := Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hb) <| by
    rw [← hmul, mul_comm]; exact mul_dvd_mul_left _ hHb
  have hLa' := Nat.dvd_antisymm hLa haL
  rw [hLa', mul_comm] at hmul
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hmul, hLa'⟩

end CommGroup

end Subgroup
