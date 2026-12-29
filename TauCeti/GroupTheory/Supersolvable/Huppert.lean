/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Supersolvable.Basic
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.CoprimeAction.FixedPoints
import TauCeti.GroupTheory.NormalSubgroup.FinitePower
import TauCeti.GroupTheory.NormalSubgroup.PrimeOrder
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Normal
import TauCeti.GroupTheory.Subgroup.CyclicExtension
import TauCeti.GroupTheory.Sylow.Basic
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Huppert's criterion for supersolvability

A finite group is supersolvable if and only if each of its maximal subgroups has prime index.
One direction holds for every supersolvable group, finite or not. The other is a theorem of Huppert.

## Main results

* `TauCeti.IsSupersolvable.index_prime_of_isCoatom`: maximal subgroups of a supersolvable group
  have prime index. The group may be infinite.
* `TauCeti.isSupersolvable_iff_forall_isCoatom_index_prime`: **Huppert's criterion**, a finite group
  is supersolvable if and only if all of its maximal subgroups have prime index.
* `TauCeti.IsSupersolvable.normal_sylow_of_forall_prime_dvd_card_le`: the Sylow subgroup of a finite
  supersolvable group for the largest prime divisor of the order is normal.

## Proof of the criterion

Let `G` be finite with all maximal subgroups of prime index, and argue by induction on the order;
the hypothesis passes to quotients. Counting Sylow subgroups shows that the Sylow `p`-subgroup `P`
is normal for the largest prime divisor `p` of the order. A minimal normal subgroup `N ≤ P` of `G`
is a central subgroup of `P` of exponent `p`, and `G ⧸ N` is supersolvable; it remains to see that
`N` has prime order. If some maximal subgroup does not contain `N`, it complements `N`, so `N` has
prime order. If all of them contain `N`, that is, if `N` lies in the Frattini subgroup, let `K` be a
complement of `P`. The elements of `K` that centralize `P ⧸ N` form a normal subgroup `K₀` of `K`,
and by coprime action `K₀` centralizes `P`, hence `N`. As `K` acts on the chief factors of `P ⧸ N`
through groups of order dividing `p - 1`, the commutators and the `(p - 1)`-st powers of elements of
`K` lie in `K₀`. Hence `G` acts on `N` through a commutative group of exponent dividing `p - 1`, and
`N` again has prime order.

## References

* B. Huppert, *Normalteiler und maximale Untergruppen endlicher Gruppen*, Math. Z. 60 (1954),
  409–434, Satz 9.
* B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften 134, Springer,
  1967, Kapitel VI, Hauptsatz 9.5.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics 80,
  Springer, 1996, §5.4.
-/

public section

namespace TauCeti

open _root_.Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ### Maximal subgroups of supersolvable groups -/

/-- Maximal subgroups of a supersolvable group, finite or not, have prime index. -/
theorem IsSupersolvable.index_prime_of_isCoatom [IsSupersolvable G] {M : Subgroup G}
    (hM : IsCoatom M) : M.index.Prime := by
  obtain ⟨A, B, c, hA, hB, hc, hle, hnle⟩ :=
    exists_normal_eq_sup_zpowers_of_not_top (p := (· ≤ M)) bot_le fun h ↦ hM.1 (top_le_iff.mp h)
  -- Divide by `A`: the image of `B` is cyclic and not contained in that of `M`.
  let π := QuotientGroup.mk' A
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hcomap : (M.map π).comap π = M := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hle]
  have hMπ : IsCoatom (M.map π) := by
    refine ⟨fun h ↦ hM.1 (by rw [← hcomap, h, comap_top]), fun L hL ↦ comap_injective hπ ?_⟩
    have hlt := (comap_lt_comap_of_surjective hπ).mpr hL
    rw [hcomap] at hlt
    rw [hM.2 _ hlt, comap_top]
  have := hB.map π hπ
  have := isCyclic_map_mk'_of_eq_sup_zpowers hc
  have := index_prime_of_isCoatom_of_not_le_of_isCyclic hMπ (C := B.map π) fun h ↦
    hnle (hcomap ▸ map_le_iff_le_comap.mp h)
  rwa [← index_comap_of_surjective _ hπ, hcomap] at this

/-! ### The Sylow subgroup for the largest prime -/

/-- The Sylow subgroup of a finite supersolvable group for the largest prime divisor of the order
is normal. -/
theorem IsSupersolvable.normal_sylow_of_forall_prime_dvd_card_le [Finite G] [IsSupersolvable G]
    {p : ℕ} [Fact p.Prime] (hp : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ p) (P : Sylow p G) :
    (P : Subgroup G).Normal :=
  P.normal_of_forall_isCoatom_index_le fun M hM ↦
    hp _ (index_prime_of_isCoatom hM) M.index_dvd_card

/-! ### Huppert's criterion -/

/-- In a finite supersolvable group, let `k` be a commutator or a `(p - 1)`-st power. If the order
of `k` is prime to `p`, then `k` centralizes every normal `p`-subgroup. Indeed `k` centralizes the
chief factors of order `p`. -/
private theorem commute_of_coprime_orderOf {p : ℕ} (hp : p.Prime) {H : Type*} [Group H] [Finite H]
    [IsSupersolvable H] {Q : Subgroup H} [hQn : Q.Normal] (hQ : IsPGroup p Q) {k : H}
    (hk : (orderOf k).Coprime p) (hk' : k ∈ commutator H ∨ ∃ a, k = a ^ (p - 1)) {x : H}
    (hx : x ∈ Q) : Commute k x := by
  have := Fact.mk hp
  induction h : Nat.card H using Nat.strong_induction_on generalizing H with
  | _ n ih =>
  obtain rfl | hbot := eq_or_ne Q ⊥
  · rw [mem_bot.mp hx]
    exact .one_right k
  obtain ⟨L, hL, hLQ⟩ := exists_isMinimalNormal_le hbot
  have := hL.normal
  have hLcard : Nat.card L = p := by
    have hprime := IsSupersolvable.prime_card_of_isMinimalNormal hL
    exact ((Nat.prime_dvd_prime_iff_eq hp hprime).mp
      ((hQ.to_le hLQ).card_eq_or_dvd.resolve_left hprime.ne_one)).symm
  have hLcyc : IsCyclic L := isCyclic_of_prime_card hLcard
  have hkL : k ∈ centralizer (L : Set H) := by
    obtain hk' | ⟨a, rfl⟩ := hk'
    · exact commutator_le_centralizer_of_isCyclic L hk'
    · have := L.pow_card_mulAut_mem_centralizer a
      rwa [IsCyclic.card_mulAut, hLcard, Nat.totient_prime hp] at this
  -- By induction `k` centralizes `Q ⧸ L`.
  let π := QuotientGroup.mk' L
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have := hQn.map π hπ
  have hcomm : Commute (π k) (π x) := by
    refine ih _ (h ▸ card_quotient_lt_card_of_ne_bot L hL.ne_bot) (hQ.map π)
      (hk.coprime_dvd_left (orderOf_map_dvd π k)) ?_ (mem_map_of_mem π hx) rfl
    exact hk'.imp (fun h ↦ map_commutator_of_surjective hπ ▸ mem_map_of_mem π h)
      fun ⟨a, ha⟩ ↦ ⟨π a, by rw [ha, map_pow]⟩
  have hmem : ⁅k, x⁆ ∈ L := by
    rwa [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ← MonoidHom.mem_ker,
      QuotientGroup.ker_mk'] at hcomm
  refine .of_commute_commutatorElement_of_coprime ((commute_iff_eq _ _).mpr
    (mem_centralizer_iff.mp hkL _ hmem).symm) (hk.coprime_dvd_right (hLcard ▸ ?_))
  exact orderOf_dvd_natCard L hmem

/-- A step of Huppert's theorem. If the finite group `G` has a normal Sylow `p`-subgroup `P`, and a
minimal normal subgroup `N ≤ P` that lies in the Frattini subgroup of `G` and for which `G ⧸ N` is
supersolvable, then `N` has order `p`. -/
private theorem natCard_eq_of_le_frattini [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) [hPn : (P : Subgroup G).Normal] {N : Subgroup G} [N.Normal]
    [IsSupersolvable (G ⧸ N)] (hN : N.IsMinimalNormal) (hNP : N ≤ P) (hNΦ : N ≤ frattini G) :
    Nat.card N = p := by
  have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup.isNilpotent
  have hPN : (P : Subgroup G) ≤ centralizer (N : Set G) := hN.le_centralizer_of_isNilpotent
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime P.card_coprime_index
  have hcop : (Nat.card K).Coprime p := by
    rw [← hK.symm.index_eq_card]
    exact ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr P.not_dvd_index).symm
  have hcopP : (Nat.card K).Coprime (Nat.card (P : Subgroup G)) := by
    rw [← hK.symm.index_eq_card]
    exact P.card_coprime_index.symm
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have := hPn.map π hπ
  -- `K₀` consists of the elements of `K` that centralize `P ⧸ N`.
  let K₀ : Subgroup G := K ⊓ (centralizer ((P : Subgroup G).map π : Set (G ⧸ N))).comap π
  have hKK₀ : K ≤ normalizer (K₀ : Set G) := le_normalizer_iff.mpr fun k hk x hx ↦
    mem_inf.mpr ⟨mul_mem (mul_mem hk (mem_inf.mp hx).1) (inv_mem hk),
      (inferInstance : (comap π (centralizer _)).Normal).conj_mem x (mem_inf.mp hx).2 k⟩
  have hcomm : ⁅K₀, (P : Subgroup G)⁆ ≤ N := commutator_le.mpr fun k hk x hx ↦ by
    have h := mem_centralizer_iff.mp (mem_comap.mp (mem_inf.mp hk).2) (π x) (mem_map_of_mem π hx)
    rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr h.symm
  have hK₀ : K₀ ≤ centralizer (N : Set G) := by
    refine (le_centralizer_of_commutator_le_frattini_of_coprime ?_ ?_ (hcomm.trans hNΦ)).trans
      (centralizer_le (SetLike.coe_subset_coe.mpr hNP))
    · exact (hcopP.coprime_dvd_left (card_dvd_of_le inf_le_left)).coprime_dvd_right
        (card_dvd_of_le (hcomm.trans hNP))
    · exact top_le_iff.mp (hK.sup_eq_top.ge.trans (sup_le_sup_left hKK₀ _))
  have hmem {k : G} (hk : k ∈ K) (hk' : π k ∈ commutator (G ⧸ N) ∨ ∃ a, π k = a ^ (p - 1)) :
      k ∈ centralizer (N : Set G) := by
    refine hK₀ (mem_inf.mpr ⟨hk, mem_comap.mpr (mem_centralizer_iff.mpr fun y hy ↦ ?_)⟩)
    refine (commute_of_coprime_orderOf hp.out (P.isPGroup.map π) ?_ hk' hy).symm.eq
    exact hcop.coprime_dvd_left ((orderOf_map_dvd π k).trans (orderOf_dvd_natCard K hk))
  have hsup : centralizer (N : Set G) ⊔ K = ⊤ :=
    top_le_iff.mp (hK.sup_eq_top ▸ sup_le_sup_right hPN K)
  refine hN.natCard_eq_prime_of_centralizer_sup_eq_top (P.isPGroup.to_le hNP) hsup
    (commutator_le.mpr fun a ha b hb ↦ ?_)
    fun a ha ↦ hmem (pow_mem ha _) (.inr ⟨π a, map_pow π a _⟩)
  refine hmem (commutator_le_self K (commutator_mem_commutator ha hb)) (.inl ?_)
  rw [map_commutatorElement]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

/-- A subgroup contained in every maximal subgroup is contained in the Frattini subgroup. -/
private theorem le_frattini_of_forall_isCoatom_le {N : Subgroup G}
    (h : ∀ M : Subgroup G, IsCoatom M → N ≤ M) : N ≤ frattini G :=
  -- `frattini G` is by definition the infimum of the maximal subgroups.
  le_iInf₂ h

/-- **Huppert's theorem**: a finite group whose maximal subgroups all have prime index is
supersolvable. -/
private theorem isSupersolvable_of_forall_isCoatom [Finite G]
    (h : ∀ M : Subgroup G, IsCoatom M → M.index.Prime) : IsSupersolvable G := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  obtain _ | _ := subsingleton_or_nontrivial G
  · infer_instance
  -- The prime index condition passes to quotients.
  have hquot (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : IsSupersolvable (G ⧸ N) := by
    have hπ := QuotientGroup.mk'_surjective N
    exact ih _ (hcard ▸ card_quotient_lt_card_of_ne_bot N hN) (fun M hM ↦
      index_comap_of_surjective M hπ ▸ h _ (isCoatom_comap_of_surjective hπ hM)) rfl
  -- The Sylow subgroup `P` for the largest prime divisor `p` is normal.
  obtain ⟨p, hp, hpmax⟩ := (Nat.card G).primeFactors.exists_max_image id
    (Nat.nonempty_primeFactors.mpr Finite.one_lt_card)
  simp only [id_eq] at hpmax
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hPn : (P : Subgroup G).Normal := P.normal_of_forall_isCoatom_index_le fun M hM ↦
    hpmax _ (Nat.mem_primeFactors.mpr ⟨h M hM, M.index_dvd_card, Nat.card_pos.ne'⟩)
  have hP : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨N, hN, hNP⟩ := exists_isMinimalNormal_le hP
  have := hN.normal
  have := hquot N hN.ne_bot
  have hprime : (Nat.card N).Prime := by
    by_cases hmax : ∀ M : Subgroup G, IsCoatom M → N ≤ M
    · exact natCard_eq_of_le_frattini P hN hNP (le_frattini_of_forall_isCoatom_le hmax) ▸ Fact.out
    push Not at hmax
    obtain ⟨M, hM, hNM⟩ := hmax
    have : Group.IsNilpotent N := (P.isPGroup.to_le hNP).isNilpotent
    exact hN.natCard_eq_index_of_isCoatom_of_not_le hM hNM ▸ h M hM
  have : IsCyclic N := isCyclic_of_prime_card (hp := ⟨hprime⟩) rfl
  exact .of_isCyclic_normal N

/-- **Huppert's criterion**: a finite group is supersolvable if and only if each of its maximal
subgroups has prime index. -/
theorem isSupersolvable_iff_forall_isCoatom_index_prime [Finite G] :
    IsSupersolvable G ↔ ∀ M : Subgroup G, IsCoatom M → M.index.Prime :=
  ⟨fun _ _ hM ↦ IsSupersolvable.index_prime_of_isCoatom hM, isSupersolvable_of_forall_isCoatom⟩

end TauCeti
