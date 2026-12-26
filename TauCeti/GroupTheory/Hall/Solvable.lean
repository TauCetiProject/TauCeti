/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.GroupTheory.Hall
import Mathlib.GroupTheory.SpecificGroups.Alternating
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Complement.Conjugacy
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Hall's theorem: conjugacy, containment, and Hall's converse

In a finite solvable group, Hall's existence theorem (`TauCeti.exists_isHallFor_of_isSolvable`)
produces a Hall `π`-subgroup for every set of primes `π`. This file proves the two companion parts
of Hall's theorem for solvable groups — containment of arbitrary `π`-subgroups and conjugacy of
Hall `π`-subgroups — together with Hall's converse characterizing finite solvable groups by the
existence of `p`-complements.

## Containment and conjugacy

For a solvable group `G`, any `π`-subgroup `K` lies in a conjugate of any Hall `π`-subgroup `H`
(`TauCeti.IsHallFor.exists_le_conj_smul_of_isSolvable`), and any two Hall `π`-subgroups are
conjugate (`TauCeti.IsHallFor.exists_conj_smul_eq_of_isSolvable`). No explicit finiteness
assumption is needed: when `G` is infinite, `IsHallFor π H` forces `H = ⊥` or `H = ⊤`, where both
statements are immediate. For finite `G`, induction on `Nat.card G` passes to `G ⧸ N` for a
minimal normal subgroup `N` (an elementary abelian `p`-group). If `p ∈ π`, maximality of the Hall
`π`-subgroup absorbs `N`; if `p ∉ π`, `K` and `g H g⁻¹ ∩ (N ⊔ K)` are coprime complements of the
solvable normal subgroup `N` in `N ⊔ K`, hence conjugate by
`Subgroup.IsComplement'.exists_mem_conj_smul_eq_of_isSolvable`.

## Hall's converse

A group having a `p`-complement (a Hall `{p}ᶜ`-subgroup) for every prime `p` is necessarily finite
and solvable (`TauCeti.isSolvable_of_forall_exists_isHallFor_compl`). Combined with Hall's
existence theorem, a finite group is solvable if and only if it has a `p`-complement for every
prime `p` (`TauCeti.isSolvable_iff_forall_exists_isHallFor_compl`).

The proof follows Wielandt's argument by induction on `Nat.card G`. If `Nat.card G` has at most two
prime divisors, Burnside's `pᵃqᵇ` theorem (`TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow`)
applies directly. Otherwise three distinct prime divisors yield three proper `p`-complements
`H₁, H₂, H₃`, each inheriting `q`-complements by intersecting with the others (using
`Subgroup.relIndex_eq_index_of_coprime_index` and `Subgroup.mul_eq_univ_of_coprime_index`), hence
solvable by induction. A nontrivial `q`-subgroup `Q ≤ H₁` normalized by `H₁` lies in a conjugate
`H'` of `H₂` or `H₃` with `q ∤ [G : H']`. Since `G = H' H₁`, the normal closure of `Q` lies in
`H'`, providing a nontrivial solvable normal subgroup modulo which the induction closes.

## Main results

* `Subgroup.relIndex_eq_index_of_coprime_index`: if `[G : H]` and `[G : K]` are coprime, then
  `[H : H ∩ K] = [G : K]`.
* `Subgroup.mul_eq_univ_of_coprime_index`: if `[G : H]` and `[G : K]` are coprime, then `G = H K`.
* `TauCeti.IsHallFor.conj_smul`: a conjugate of a Hall `π`-subgroup is a Hall `π`-subgroup.
* `TauCeti.IsHallFor.finite`: a group admitting a Hall `π`-subgroup for a set `π` containing one
  prime and omitting another is finite.
* `TauCeti.IsHallFor.coprime_index`: Hall subgroups for prime sets covering all primes have coprime
  indices.
* `TauCeti.IsHallFor.subgroupOf_of_coprime_index`: intersecting a Hall `π`-subgroup with a subgroup
  of coprime index yields a Hall `π`-subgroup of that subgroup.
* `TauCeti.IsHallFor.exists_le_conj_smul_of_isSolvable`: in a solvable group, every `π`-subgroup is
  contained in a conjugate of any Hall `π`-subgroup.
* `TauCeti.IsHallFor.exists_conj_smul_eq_of_isSolvable`: in a solvable group, any two Hall
  `π`-subgroups are conjugate.
* `TauCeti.isSolvable_of_forall_exists_isHallFor_compl`: **Hall's converse**, a group with a
  `p`-complement for every prime `p` is solvable.
* `TauCeti.isSolvable_iff_forall_exists_isHallFor_compl`: a finite group is solvable iff it has a
  `p`-complement for every prime `p`.

## References

* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996, Section 9.1.
-/

public section

open Subgroup
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- The canonical left-coset map `H ⧸ K.subgroupOf H → G ⧸ K`. -/
private def quotientSubgroupOfToQuotient (H K : Subgroup G) : H ⧸ K.subgroupOf H → G ⧸ K :=
  Quotient.lift (fun h : H ↦ (h : G ⧸ K)) fun a b hab ↦
    QuotientGroup.eq.mpr (by simpa [QuotientGroup.leftRel_apply, mem_subgroupOf] using hab)

private theorem quotientSubgroupOfToQuotient_injective (H K : Subgroup G) :
    Function.Injective (quotientSubgroupOfToQuotient H K) := by
  intro x y hxy
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
  exact Quotient.sound (by
    simpa [QuotientGroup.leftRel_apply, mem_subgroupOf] using QuotientGroup.eq.mp hxy)

/-- If `[G : H]` and `[G : K]` are coprime, then `K` has the same relative index in `H` as its
index in `G`: `[H : H ∩ K] = [G : K]`. No finiteness assumption on `G` is needed. -/
theorem relIndex_eq_index_of_coprime_index (hcop : Nat.Coprime H.index K.index) :
    K.relIndex H = K.index := by
  rcases eq_or_ne H.index 0 with hH0 | hH0
  · rw [hH0, Nat.coprime_zero_left] at hcop
    rw [index_eq_one.mp hcop, relIndex_top_left, index_top]
  rcases eq_or_ne K.index 0 with hK0 | hK0
  · rw [hK0, Nat.coprime_zero_right] at hcop
    rw [index_eq_one.mp hcop, relIndex_top_right]
  have : H.FiniteIndex := ⟨hH0⟩
  have : K.FiniteIndex := ⟨hK0⟩
  have : Finite (G ⧸ K) := finite_quotient_of_finiteIndex
  have hle : K.relIndex H ≤ K.index := by
    rw [relIndex, index_eq_card, index_eq_card]
    exact Nat.card_le_card_of_injective _ (quotientSubgroupOfToQuotient_injective H K)
  have hdvd : K.index * H.index ∣ K.relIndex H * H.index := by
    rw [← inf_relIndex_right, relIndex_mul_index inf_le_right]
    exact hcop.symm.mul_dvd_of_dvd_of_dvd (index_dvd_of_le inf_le_left)
      (index_dvd_of_le inf_le_right)
  have hpos : 0 < K.relIndex H * H.index := by
    rw [← inf_relIndex_right, relIndex_mul_index inf_le_right]
    exact Nat.pos_of_ne_zero FiniteIndex.index_ne_zero
  exact le_antisymm hle
    (Nat.le_of_mul_le_mul_right (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero hH0))

/-- If `[G : H]` and `[G : K]` are coprime, then `G = H K`. No finiteness assumption on `G` is
needed. -/
theorem mul_eq_univ_of_coprime_index (hcop : Nat.Coprime H.index K.index) :
    (H : Set G) * (K : Set G) = Set.univ := by
  rcases eq_or_ne H.index 0 with hH0 | hH0
  · rw [hH0, Nat.coprime_zero_left] at hcop
    rw [index_eq_one.mp hcop, coe_top]
    exact Set.eq_univ_of_forall fun g ↦ ⟨1, H.one_mem, g, trivial, one_mul g⟩
  rcases eq_or_ne K.index 0 with hK0 | hK0
  · rw [hK0, Nat.coprime_zero_right] at hcop
    rw [index_eq_one.mp hcop, coe_top]
    exact Set.eq_univ_of_forall fun g ↦ ⟨g, trivial, 1, K.one_mem, mul_one g⟩
  have : K.FiniteIndex := ⟨hK0⟩
  have : Finite (G ⧸ K) := finite_quotient_of_finiteIndex
  have hinj := quotientSubgroupOfToQuotient_injective H K
  have : Finite (H ⧸ K.subgroupOf H) := Finite.of_injective _ hinj
  let : Fintype (H ⧸ K.subgroupOf H) := Fintype.ofFinite _
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  have hcard : Fintype.card (H ⧸ K.subgroupOf H) = Fintype.card (G ⧸ K) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← index_eq_card, ← relIndex,
      relIndex_eq_index_of_coprime_index hcop, index_eq_card]
  have hsurj : Function.Surjective (quotientSubgroupOfToQuotient H K) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).surjective
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨q, hq⟩ := hsurj (g : G ⧸ K)
  induction q using Quotient.inductionOn with | h h =>
  refine ⟨h, h.property, (h : G)⁻¹ * g, QuotientGroup.eq.mp hq, mul_inv_cancel_left (h : G) g⟩

end Subgroup

namespace TauCeti

universe u

variable {G : Type*} [Group G] {π σ : Set ℕ} {H K : Subgroup G}

namespace IsHallFor

/-- A conjugate of a Hall `π`-subgroup is again a Hall `π`-subgroup. -/
theorem conj_smul (h : IsHallFor π H) (g : G) : IsHallFor π (MulAut.conj g • H) :=
  h.map (MulAut.conj g).surjective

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
theorem coprime_index (hH : IsHallFor π H) (hK : IsHallFor σ K)
    (hcov : ∀ p : ℕ, p.Prime → p ∈ π ∨ p ∈ σ) : Nat.Coprime H.index K.index :=
  Nat.coprime_of_dvd fun p hp hdH hdK ↦
    (hcov p hp).elim (hH.notMem_of_dvd_index p hp hdH) (hK.notMem_of_dvd_index p hp hdK)

/-- Intersecting a Hall `π`-subgroup `K` with a subgroup `H` of coprime index gives a Hall
`π`-subgroup of `H`. -/
theorem subgroupOf_of_coprime_index (hK : IsHallFor π K) (hcop : Nat.Coprime H.index K.index) :
    IsHallFor π (K.subgroupOf H) := by
  refine ⟨?_, ?_⟩
  · exact hK.isPiGroup.of_injective
      ((H.subtype.domRestrict (K.subgroupOf H)).codRestrict K fun x ↦ x.property)
      fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : K → G) hab))
  · rw [← relIndex, relIndex_eq_index_of_coprime_index hcop]
    exact hK.notMem_of_dvd_index

end IsHallFor

/-! ### Containment and conjugacy of Hall subgroups in solvable groups -/

/-- A `π`-subgroup and a `πᶜ`-subgroup meet trivially. -/
private theorem isPiGroup_inf_eq_bot {A B : Subgroup G}
    (hA : IsPiGroup π A) (hB : IsPiGroup πᶜ B) : A ⊓ B = ⊥ := by
  apply Subgroup.card_eq_one.mp
  by_contra h1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
  exact isPiGroup_iff.mp hB p hp (hpdvd.trans (card_dvd_of_le inf_le_right))
    (isPiGroup_iff.mp hA p hp (hpdvd.trans (card_dvd_of_le inf_le_left)))

/-- The `p ∉ π` step of Hall containment: if `N` is a normal `πᶜ`-subgroup, `H` is a `π`-subgroup,
`K` is a `π`-subgroup contained in `H ⊔ N`, and `G` is solvable, then `K` lies in a conjugate of
`H`. -/
private theorem exists_le_conj_smul_of_le_sup [Group.IsSolvable G] {N : Subgroup G}
    [N.Normal] (hN : IsPiGroup πᶜ N) (hH : IsPiGroup π H) (hK : IsPiGroup π K)
    (hKL : K ≤ H ⊔ N) : ∃ y : G, K ≤ MulAut.conj y • H := by
  have hL : N.IsLocalComplement H (N ⊔ H) := ⟨isPiGroup_inf_eq_bot hN (by simpa using hH), rfl⟩
  have hM : N.IsLocalComplement K (N ⊔ K) := ⟨isPiGroup_inf_eq_bot hN (by simpa using hK), rfl⟩
  have hML : N ⊔ K ≤ N ⊔ H := sup_le le_sup_left (hKL.trans_eq (sup_comm H N))
  have hM' : N.IsLocalComplement (H ⊓ (N ⊔ K)) (N ⊔ K) := hL.restrict le_sup_left hML
  set M := N ⊔ K
  have hcK : (N.subgroupOf M).IsComplement' (K.subgroupOf M) := hM.isComplement'_subgroupOf
  have hcH : (N.subgroupOf M).IsComplement' ((H ⊓ M).subgroupOf M) := hM'.isComplement'_subgroupOf
  have hcop : Nat.Coprime (Nat.card (N.subgroupOf M)) (N.subgroupOf M).index := by
    rw [Nat.card_congr (subgroupOfEquivOfLe le_sup_left).toEquiv, hcK.symm.index_eq_card,
      Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv]
    exact Nat.coprime_of_dvd fun p hp hdN hdK ↦
      isPiGroup_iff.mp hN p hp hdN (isPiGroup_iff.mp hK p hp hdK)
  obtain ⟨y, -, hy⟩ := hcH.exists_mem_conj_smul_eq_of_isSolvable hcop hcK
  have hyG : MulAut.conj (y : G) • (H ⊓ M) = K :=
    conj_smul_eq_of_conj_smul_subgroupOf_eq inf_le_right le_sup_right y hy
  exact ⟨y, hyG ▸ pointwise_smul_le_pointwise_smul_iff.mpr inf_le_left⟩

/-- Hall containment for finite solvable groups, by induction on the group order. -/
private theorem exists_le_conj_smul_of_isSolvable_of_finite {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] {π : Set ℕ} {H K : Subgroup G}
    (hH : IsHallFor π H) (hK : IsPiGroup π K) : ∃ g : G, K ≤ MulAut.conj g • H := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  cases subsingleton_or_nontrivial G with
  | inl _ => exact ⟨1, fun x _ ↦ by rw [Subsingleton.elim x 1]; exact one_mem _⟩
  | inr _ =>
    obtain ⟨N, hN, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup G)) top_ne_bot
    have := hN.normal
    have hf := QuotientGroup.mk'_surjective N
    have hlt : Nat.card (G ⧸ N) < n := hn ▸ N.card_quotient_lt_card_of_ne_bot hN.ne_bot
    obtain ⟨x, hx⟩ := ih _ hlt (hH.map hf) (hK.map (QuotientGroup.mk' N)) rfl
    obtain ⟨g, rfl⟩ := hf x
    have hKsup : K ≤ MulAut.conj g • H ⊔ N := by
      have hmap : K.map (QuotientGroup.mk' N) ≤ (MulAut.conj g • H).map (QuotientGroup.mk' N) := by
        rw [← map_conj_eq_conj_smul, ← MulEquiv.toMonoidHom_eq_coe, map_map_conj,
          MulEquiv.toMonoidHom_eq_coe, map_conj_eq_conj_smul]
        exact hx
      have hcom := comap_mono (f := QuotientGroup.mk' N) hmap
      rw [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk'] at hcom
      exact le_sup_left.trans hcom
    have hP : IsPiGroup {Monoid.exponent N} N :=
      (isPiGroup_singleton_iff hN.prime_exponent).mpr
        (IsPGroup.of_exponent_dvd_pow (n := 1) (by rw [pow_one]))
    by_cases hp : Monoid.exponent N ∈ π
    · have hNπ : IsPiGroup π N := hP.mono (Set.singleton_subset_iff.mpr hp)
      have heq := (hH.conj_smul g).eq_of_le
        ((hH.conj_smul g).isPiGroup.to_sup_of_normal_right hNπ) le_sup_left
      exact ⟨g, heq ▸ hKsup⟩
    · have hNπc : IsPiGroup πᶜ N := hP.mono (Set.singleton_subset_iff.mpr hp)
      obtain ⟨y, hy⟩ := exists_le_conj_smul_of_le_sup hNπc (hH.conj_smul g).isPiGroup hK hKsup
      exact ⟨y * g, by rwa [map_mul, mul_smul]⟩

/-- **Hall's containment theorem.** In a solvable group, every `π`-subgroup is contained in a
conjugate of any Hall `π`-subgroup. No finiteness assumption on `G` is needed. -/
theorem IsHallFor.exists_le_conj_smul_of_isSolvable [Group.IsSolvable G]
    (hH : IsHallFor π H) (hK : IsPiGroup π K) : ∃ g : G, K ≤ MulAut.conj g • H := by
  rcases finite_or_eq_bot_or_eq_top_of_coprime (hH.coprime_card_index hH.isPiGroup) with
    _ | rfl | rfl
  · exact exists_le_conj_smul_of_isSolvable_of_finite hH hK
  · have hKbot : K = ⊥ := Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_one (by
      simpa using hH.card_dvd hK))
    exact ⟨1, by simp [hKbot]⟩
  · exact ⟨1, by simp⟩

/-- **Hall's conjugacy theorem.** In a solvable group, any two Hall `π`-subgroups are conjugate.
No finiteness assumption on `G` is needed. -/
theorem IsHallFor.exists_conj_smul_eq_of_isSolvable [Group.IsSolvable G]
    (hH : IsHallFor π H) (hK : IsHallFor π K) : ∃ g : G, MulAut.conj g • H = K := by
  obtain ⟨g, hle⟩ := hH.exists_le_conj_smul_of_isSolvable hK.isPiGroup
  exact ⟨g, (hK.eq_of_le (hH.conj_smul g).isPiGroup hle).symm⟩

/-! ### Hall's converse -/

/-- A finite group whose order has at most two distinct prime divisors is solvable, by Burnside's
`pᵃqᵇ` theorem. -/
private theorem isSolvable_of_card_primeFactors_le_two [Finite G]
    (h : (Nat.card G).primeFactors.card ≤ 2) : Group.IsSolvable G := by
  have hprod : ∏ p ∈ (Nat.card G).primeFactors, p ^ (Nat.card G).factorization p = Nat.card G :=
    (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
  rcases Nat.le_succ_iff.mp h with h1 | h2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
      have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hprod.symm).left
      infer_instance
    · obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp h1'
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hpS ▸ Finset.mem_singleton_self p)
      rw [hpS, Finset.prod_singleton] at hprod
      exact isSolvable_of_card_eq_prime_pow_mul_prime_pow hp Nat.prime_two
        (a := (Nat.card G).factorization p) (b := 0) (by simp [hprod])
  · obtain ⟨p, q, hpq, hpqS⟩ := Finset.card_eq_two.mp h2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hpqS ▸ Finset.mem_insert_self p {q})
    have hq : q.Prime := Nat.prime_of_mem_primeFactors
      (hpqS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    rw [hpqS, Finset.prod_pair hpq] at hprod
    exact isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hq hprod.symm

/-- If `G = H₂ H₁`, `Q ≤ H₂`, and `H₁` normalizes `Q`, then the normal closure of `Q` lies in
`H₂`. -/
private theorem normalClosure_le_of_mul_eq_univ {Q H₁ H₂ : Subgroup G}
    (hmul : (H₂ : Set G) * (H₁ : Set G) = Set.univ) (hQH₂ : Q ≤ H₂)
    (hH₁Q : H₁ ≤ normalizer (Q : Set G)) : normalClosure (Q : Set G) ≤ H₂ := by
  rw [normalClosure, closure_le]
  intro x hx
  rw [Group.conjugatesOfSet, Set.mem_iUnion₂] at hx
  obtain ⟨q, hq, hconj⟩ := hx
  obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
  obtain ⟨a, b, hab⟩ := exists_mul_eq_of_mul_eq_univ hmul g
  have hbq : (b : G) * q * (b : G)⁻¹ ∈ Q :=
    (mem_normalizer_iff.mp (hH₁Q b.property) q).mp hq
  have heq : g * q * g⁻¹ = (a : G) * ((b : G) * q * (b : G)⁻¹) * (a : G)⁻¹ := by
    rw [← hab]
    group
  rw [heq]
  exact H₂.mul_mem (H₂.mul_mem a.property (hQH₂ hbq)) (H₂.inv_mem a.property)

/-- A `p`-complement inherits `q`-complements for every prime `q` from the ambient group. -/
private theorem forall_exists_isHallFor_compl_subgroupOf {p : ℕ}
    (hH : IsHallFor {p}ᶜ H)
    (h : ∀ q : ℕ, q.Prime → ∃ K : Subgroup G, IsHallFor {q}ᶜ K) :
    ∀ q : ℕ, q.Prime → ∃ K : Subgroup H, IsHallFor {q}ᶜ K := by
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact ⟨⊤, isHallFor_top_iff.mpr hH.isPiGroup⟩
  · obtain ⟨K, hK⟩ := h q hq
    have hcov : ∀ r : ℕ, r.Prime → r ∈ ({p}ᶜ : Set ℕ) ∨ r ∈ ({q}ᶜ : Set ℕ) := by
      intro r _
      by_cases hrp : r = p
      · exact Or.inr fun hrq ↦ hqp (hrq.symm.trans hrp)
      · exact Or.inl hrp
    exact ⟨K.subgroupOf H, hK.subgroupOf_of_coprime_index (hH.coprime_index hK hcov)⟩

/-- Extract three distinct elements from a finset of cardinality greater than `2`. -/
private theorem exists_three_distinct_of_two_lt_card {s : Finset ℕ} (hs : 2 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 1 < (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have h2 : 0 < ((s.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h2
  rw [Finset.mem_erase] at hc
  rw [Finset.mem_erase] at hb
  exact ⟨a, ha, b, hb.right, c, (Finset.mem_erase.mp hc.right).right,
    hb.left.symm, (Finset.mem_erase.mp hc.right).left.symm, hc.left.symm⟩

/-- Wielandt's step: from a `p₁`-complement `H₁` and a solvable `p'`-complement `H'` (with
`p' ≠ p₁`) whose index is not divisible by the prime `q` of an `H₁`-normalized `q`-subgroup `Q`,
produce a nontrivial solvable normal subgroup of `G`. -/
private theorem exists_normal_solvable_ne_bot {p₁ p' q : ℕ}
    {H₁ H' Q : Subgroup G} [Group.IsSolvable H'] (hp : p₁ ≠ p') (hq : q.Prime) (hqp' : q ≠ p')
    (hH₁ : IsHallFor {p₁}ᶜ H₁) (hH' : IsHallFor {p'}ᶜ H')
    (hQp : IsPGroup q Q) (hQne : Q ≠ ⊥) (hH₁Q : H₁ ≤ normalizer (Q : Set G)) :
    ∃ M : Subgroup G, M.Normal ∧ Group.IsSolvable M ∧ M ≠ ⊥ := by
  have : Fact q.Prime := ⟨hq⟩
  have hqidx : ¬ q ∣ H'.index := fun hd ↦ hH'.notMem_of_dvd_index q hq hd hqp'
  obtain ⟨x, hx⟩ := hQp.exists_le_map_conj_of_not_dvd_index H' hqidx
  rw [MulEquiv.toMonoidHom_eq_coe, map_conj_eq_conj_smul] at hx
  set H'' := MulAut.conj x • H'
  have hH'' : IsHallFor {p'}ᶜ H'' := hH'.conj_smul x
  have hcop : Nat.Coprime H''.index H₁.index := hH''.coprime_index hH₁ fun r _ ↦ by
    by_cases hr : r = p'
    · exact Or.inr fun hr₁ ↦ hp (hr₁.symm.trans hr)
    · exact Or.inl hr
  have hMle : normalClosure (Q : Set G) ≤ H'' :=
    normalClosure_le_of_mul_eq_univ (mul_eq_univ_of_coprime_index hcop) hx hH₁Q
  have hSolvH'' : Group.IsSolvable H'' :=
    Group.isSolvable_of_surjective (f := (Subgroup.equivSMul (MulAut.conj x) H').toMonoidHom)
      (Subgroup.equivSMul (MulAut.conj x) H').surjective
  refine ⟨normalClosure (Q : Set G), normalClosure_normal,
    Group.isSolvable_of_isSolvable_injective (inclusion_injective hMle), fun hbot ↦ hQne ?_⟩
  exact eq_bot_iff.mpr (hbot ▸ subset_normalClosure)

/-- The induction step of Wielandt's proof of Hall's converse for finite groups. -/
private theorem isSolvable_of_forall_exists_isHallFor_compl_of_finite {G : Type u} [Group G]
    [Finite G] (h : ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsHallFor {p}ᶜ H) :
    Group.IsSolvable G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hcard : (Nat.card G).primeFactors.card ≤ 2
  · exact isSolvable_of_card_primeFactors_le_two hcard
  obtain ⟨p₁, hp₁m, p₂, hp₂m, p₃, hp₃m, h12, h13, h23⟩ :=
    exists_three_distinct_of_two_lt_card (Nat.lt_of_not_ge hcard)
  have hp₁ := Nat.prime_of_mem_primeFactors hp₁m
  have hp₂ := Nat.prime_of_mem_primeFactors hp₂m
  obtain ⟨H₁, hH₁⟩ := h p₁ hp₁
  have hH₁lt : Nat.card H₁ < n := hn ▸ H₁.card_lt_card_of_ne_top fun htop ↦ by
    have htop' : IsHallFor {p₁}ᶜ (⊤ : Subgroup G) := htop ▸ hH₁
    exact isPiGroup_iff.mp (isHallFor_top_iff.mp htop') p₁ hp₁
      (Nat.dvd_of_mem_primeFactors hp₁m) rfl
  have hSolv₁ : Group.IsSolvable H₁ :=
    ih _ hH₁lt (forall_exists_isHallFor_compl_subgroupOf hH₁ h) rfl
  have hH₁ne : H₁ ≠ ⊥ := fun hbot ↦ by
    have hbot' : IsHallFor {p₁}ᶜ (⊥ : Subgroup G) := hbot ▸ hH₁
    exact isPiGroup_iff.mp (isHallFor_bot_iff.mp hbot') p₂ hp₂
      (Nat.dvd_of_mem_primeFactors hp₂m) (by simpa using h12.symm)
  obtain ⟨q, hq, Q, hQp, hQne, -, hH₁Q⟩ := Subgroup.exists_isPGroup_le_le_normalizer hH₁ne
  obtain ⟨p', hp'm, h1p', hqp'⟩ : ∃ p' ∈ (Nat.card G).primeFactors, p₁ ≠ p' ∧ q ≠ p' := by
    by_cases hq2 : q = p₂
    · exact ⟨p₃, hp₃m, h13, hq2 ▸ h23⟩
    · exact ⟨p₂, hp₂m, h12, hq2⟩
  have hp' := Nat.prime_of_mem_primeFactors hp'm
  obtain ⟨H', hH'⟩ := h p' hp'
  have hH'lt : Nat.card H' < n := hn ▸ H'.card_lt_card_of_ne_top fun htop ↦ by
    have htop' : IsHallFor {p'}ᶜ (⊤ : Subgroup G) := htop ▸ hH'
    exact isPiGroup_iff.mp (isHallFor_top_iff.mp htop') p' hp'
      (Nat.dvd_of_mem_primeFactors hp'm) rfl
  have hSolv' : Group.IsSolvable H' :=
    ih _ hH'lt (forall_exists_isHallFor_compl_subgroupOf hH' h) rfl
  obtain ⟨M, hMn, hMsolv, hMne⟩ :=
    exists_normal_solvable_ne_bot h1p' hq hqp' hH₁ hH' hQp hQne hH₁Q
  have hQsolv : Group.IsSolvable (G ⧸ M) := by
    refine ih _ (hn ▸ M.card_quotient_lt_card_of_ne_bot hMne) (fun p hp ↦ ?_) rfl
    obtain ⟨K, hK⟩ := h p hp
    exact ⟨K.map (QuotientGroup.mk' M), hK.map (QuotientGroup.mk'_surjective M)⟩
  exact (Group.isSolvable_iff_subgroup_quotient M).mpr ⟨hMsolv, hQsolv⟩

/-- **Hall's converse.** A group that has a `p`-complement (a Hall `{p}ᶜ`-subgroup) for every prime
`p` is solvable. Finiteness is deduced automatically from the existence of a `2`-complement. -/
theorem isSolvable_of_forall_exists_isHallFor_compl
    (h : ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsHallFor {p}ᶜ H) : Group.IsSolvable G := by
  obtain ⟨H, hH⟩ := h 2 Nat.prime_two
  have : Finite G := hH.finite Nat.prime_three (by decide) Nat.prime_two (by decide)
  exact isSolvable_of_forall_exists_isHallFor_compl_of_finite h

/-- **Hall's solvability criterion.** A finite group is solvable if and only if it has a
`p`-complement for every prime `p`. -/
theorem isSolvable_iff_forall_exists_isHallFor_compl [Finite G] :
    Group.IsSolvable G ↔ ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsHallFor {p}ᶜ H :=
  ⟨fun _ p _ ↦ exists_isHallFor_of_isSolvable G {p}ᶜ, isSolvable_of_forall_exists_isHallFor_compl⟩

/-! ### Examples and sharpness checks -/

section Examples

/-- The alternating group on `Fin n` has index `2` and order `n! / 2` for `n ≥ 2`. -/
private theorem index_and_card_alternatingGroup_fin {n : ℕ} (hn : 2 ≤ n) :
    (alternatingGroup (Fin n)).index = 2 ∧
      Nat.card (alternatingGroup (Fin n)) * 2 = n.factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hidx : (alternatingGroup (Fin n)).index = 2 := alternatingGroup.index_eq_two
  refine ⟨hidx, ?_⟩
  rw [← hidx, Subgroup.card_mul_index, Nat.card_perm, Nat.card_fin]

/-- Every element of order dividing `5` in `A₅` lies in any subgroup of index at most `4`. -/
private theorem mem_of_pow_five_eq_one_of_index_le_four {H : Subgroup (alternatingGroup (Fin 5))}
    (hidx : H.index ≤ 4) {x : alternatingGroup (Fin 5)} (hx5 : x ^ 5 = 1) : x ∈ H := by
  let φ := MulAction.toPermHom (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5) ⧸ H)
  have hcop : Nat.Coprime 5 (Nat.card (Equiv.Perm (alternatingGroup (Fin 5) ⧸ H))) := by
    rw [Nat.card_perm, ← Subgroup.index_eq_card]
    interval_cases H.index <;> decide
  have h1 : φ x = 1 := by
    have hd1 : orderOf (φ x) ∣ 5 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx5, map_one])
    have hd2 : orderOf (φ x) ∣ Nat.card (Equiv.Perm (alternatingGroup (Fin 5) ⧸ H)) :=
      orderOf_dvd_natCard (φ x)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hd1 hd2)
  have hact := Equiv.Perm.ext_iff.mp h1 ((1 : alternatingGroup (Fin 5)) : _)
  simpa [φ, QuotientGroup.eq] using hact

/-- A product of two swaps is an even permutation. -/
private theorem swap_mul_swap_mem_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]
  rfl

/-- Any subgroup of `A₅` of index at most `4` has order divisible by both `2` and `3`: its coset
action kills all `5`-cycles, and `(0 1 2 3 4)` and `(0 1 2 4 3)` multiply to elements of order `2`
and `3`. -/
private theorem two_and_three_dvd_card_of_index_le_four {H : Subgroup (alternatingGroup (Fin 5))}
    (hidx : H.index ≤ 4) : 2 ∣ Nat.card H ∧ 3 ∣ Nat.card H := by
  let p₁ : Equiv.Perm (Fin 5) :=
    (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 2 3 * Equiv.swap 3 4)
  let p₂ : Equiv.Perm (Fin 5) :=
    (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 2 4 * Equiv.swap 4 3)
  let c₁ : alternatingGroup (Fin 5) :=
    ⟨p₁, (alternatingGroup (Fin 5)).mul_mem
      (swap_mul_swap_mem_alternatingGroup (by decide) (by decide))
      (swap_mul_swap_mem_alternatingGroup (by decide) (by decide))⟩
  let c₂ : alternatingGroup (Fin 5) :=
    ⟨p₂, (alternatingGroup (Fin 5)).mul_mem
      (swap_mul_swap_mem_alternatingGroup (by decide) (by decide))
      (swap_mul_swap_mem_alternatingGroup (by decide) (by decide))⟩
  have h1H : c₁ ∈ H := mem_of_pow_five_eq_one_of_index_le_four hidx <|
    Subtype.ext <| Equiv.ext fun i ↦ by
      change (p₁ ^ 5) i = i
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply, p₁]
      fin_cases i <;> decide
  have h2H : c₂ ∈ H := mem_of_pow_five_eq_one_of_index_le_four hidx <|
    Subtype.ext <| Equiv.ext fun i ↦ by
      change (p₂ ^ 5) i = i
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply, p₂]
      fin_cases i <;> decide
  have hord2 : orderOf (⟨c₁ * c₂, H.mul_mem h1H h2H⟩ : H) = 2 := by
    rw [Subgroup.orderOf_mk]
    refine orderOf_eq_prime (Subtype.ext <| Equiv.ext fun i ↦ ?_) fun h ↦ ?_
    · change ((p₁ * p₂) ^ 2) i = i
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply, p₁, p₂]
      fin_cases i <;> decide
    · have h0 : (p₁ * p₂) 0 = 0 :=
        congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) h
      exact absurd h0 (by decide)
  have hord3 : orderOf (⟨c₁ * c₂⁻¹, H.mul_mem h1H (H.inv_mem h2H)⟩ : H) = 3 := by
    rw [Subgroup.orderOf_mk]
    refine orderOf_eq_prime (Subtype.ext <| Equiv.ext fun i ↦ ?_) fun h ↦ ?_
    · change ((p₁ * p₂⁻¹) ^ 3) i = i
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        mul_inv_rev, Equiv.swap_inv, p₁, p₂]
      fin_cases i <;> decide
    · have h0 : (p₁ * p₂⁻¹) 0 = 0 :=
        congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) h
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, mul_inv_rev, Equiv.swap_inv, p₁, p₂] at h0
      exact absurd h0 (by decide)
  exact ⟨hord2 ▸ orderOf_dvd_natCard _, hord3 ▸ orderOf_dvd_natCard _⟩

/-- The point stabilizer of `4 : Fin 5` in `A₅` has index `5` and order `12`. -/
private theorem stabilizer_fin_five_index_and_card :
    (MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)).index = 5 ∧
      Nat.card (MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)) = 12 := by
  have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have hmul := (index_and_card_alternatingGroup_fin (n := 5) (by decide)).right
    have h120 : (5 : ℕ).factorial = 120 := rfl
    omega
  have horb : MulAction.orbit (alternatingGroup (Fin 5)) (4 : Fin 5) = Set.univ := by
    refine Set.eq_univ_of_forall fun i ↦ ?_
    fin_cases i
    · exact ⟨⟨_, swap_mul_swap_mem_alternatingGroup (a := (0 : Fin 5)) (b := 4) (c := 1) (d := 2)
        (by decide) (by decide)⟩, rfl⟩
    · exact ⟨⟨_, swap_mul_swap_mem_alternatingGroup (a := (1 : Fin 5)) (b := 4) (c := 0) (d := 2)
        (by decide) (by decide)⟩, rfl⟩
    · exact ⟨⟨_, swap_mul_swap_mem_alternatingGroup (a := (2 : Fin 5)) (b := 4) (c := 0) (d := 1)
        (by decide) (by decide)⟩, rfl⟩
    · exact ⟨⟨_, swap_mul_swap_mem_alternatingGroup (a := (3 : Fin 5)) (b := 4) (c := 0) (d := 1)
        (by decide) (by decide)⟩, rfl⟩
    · exact ⟨1, rfl⟩
  have hidx : (MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)).index = 5 := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ (4 : Fin 5)).symm, horb,
      Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hmul := (MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)).card_mul_index
  rw [hidx, h60] at hmul
  exact ⟨hidx, by omega⟩

/-- Definitional compatibility of `{p}ᶜ` with `{q | q ≠ p}` in Hall's converse. -/
example (h : ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsHallFor {q | q ≠ p} H) :
    Group.IsSolvable G :=
  isSolvable_of_forall_exists_isHallFor_compl h

/-- In the trivial group, `⊥` and `⊤` are Hall `π`-subgroups for every `π`. -/
example (π : Set ℕ) :
    IsHallFor π (⊥ : Subgroup (Equiv.Perm (Fin 1))) ∧
      IsHallFor π (⊤ : Subgroup (Equiv.Perm (Fin 1))) :=
  ⟨isHallFor_bot_iff.mpr IsPiGroup.of_subsingleton,
    isHallFor_top_iff.mpr IsPiGroup.of_subsingleton⟩

/-- In `S₃`, `A₃` is a Hall `{3}`-subgroup. -/
example : IsHallFor {3} (alternatingGroup (Fin 3)) := by
  obtain ⟨hidx, hmul⟩ := index_and_card_alternatingGroup_fin (n := 3) (by decide)
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have h6 : (3 : ℕ).factorial = 6 := rfl
    omega
  rw [isHallFor_iff, hcard, hidx]
  exact ⟨fun p hp hd ↦ (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd,
    fun p hp hd h3 ↦ by
      have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
      exact absurd (hp2.symm.trans h3) (by decide)⟩

/-- In `S₃`, `⟨(0 1)⟩` is a Hall `{2}`-subgroup. -/
example : IsHallFor {2} (zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self])
      (fun h ↦ absurd (Equiv.ext_iff.mp h 0) (by decide))
  have hcard : Nat.card (zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
    rw [Nat.card_zpowers, hord]
  have hidx : (zpowers (Equiv.swap (0 : Fin 3) 1)).index = 3 := by
    have hmul := (zpowers (Equiv.swap (0 : Fin 3) 1)).card_mul_index
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    rw [hcard, h6] at hmul
    omega
  rw [isHallFor_iff, hcard, hidx]
  exact ⟨fun p hp hd ↦ (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd,
    fun p hp hd h2 ↦ by
      have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
      exact absurd (hp3.symm.trans h2) (by decide)⟩

/-- In `S₃`, `⊥` is a Hall `π`-subgroup iff neither `2` nor `3` lies in `π`. -/
example (π : Set ℕ) : IsHallFor π (⊥ : Subgroup (Equiv.Perm (Fin 3))) ↔ 2 ∉ π ∧ 3 ∉ π := by
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  rw [isHallFor_bot_iff, isPiGroup_iff, h6]
  refine ⟨fun h ↦ ⟨h 2 Nat.prime_two (by decide), h 3 Nat.prime_three (by decide)⟩, ?_⟩
  rintro ⟨h2, h3⟩ p hp hd
  have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd
  interval_cases p
  all_goals first | exact h2 | exact h3 | exact absurd hp (by decide) | exact absurd hd (by decide)

/-- `S₄` is solvable and has a `2`-complement of order `3` and a `3`-complement of order `8`. -/
example : (∃ H : Subgroup (Equiv.Perm (Fin 4)), IsHallFor {2}ᶜ H ∧ Nat.card H = 3) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 4)), IsHallFor {3}ᶜ H ∧ Nat.card H = 8) := by
  have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) :=
    isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two Nat.prime_three (a := 3) (b := 1)
      h24
  constructor
  · obtain ⟨H, hH⟩ := exists_isHallFor_of_isSolvable (Equiv.Perm (Fin 4)) {2}ᶜ
    refine ⟨H, hH, ?_⟩
    have hmul : Nat.card H * H.index = 24 := H.card_mul_index.trans h24
    have h2 : ¬ 2 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 2 Nat.prime_two hd rfl
    have h3 : ¬ 3 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 3 Nat.prime_three hd (by decide)
    have hle : Nat.card H ≤ 24 := Nat.le_of_dvd (by decide) ⟨H.index, hmul.symm⟩
    interval_cases Nat.card H <;> omega
  · obtain ⟨H, hH⟩ := exists_isHallFor_of_isSolvable (Equiv.Perm (Fin 4)) {3}ᶜ
    refine ⟨H, hH, ?_⟩
    have hmul : Nat.card H * H.index = 24 := H.card_mul_index.trans h24
    have h3 : ¬ 3 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 3 Nat.prime_three hd rfl
    have h2 : ¬ 2 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 2 Nat.prime_two hd (by decide)
    have hle : Nat.card H ≤ 24 := Nat.le_of_dvd (by decide) ⟨H.index, hmul.symm⟩
    interval_cases Nat.card H <;> omega

/-- `A₄` is solvable and has a `2`-complement of order `3` and a `3`-complement of order `4`. -/
example : (∃ H : Subgroup (alternatingGroup (Fin 4)), IsHallFor {2}ᶜ H ∧ Nat.card H = 3) ∧
    (∃ H : Subgroup (alternatingGroup (Fin 4)), IsHallFor {3}ᶜ H ∧ Nat.card H = 4) := by
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have hmul := (index_and_card_alternatingGroup_fin (n := 4) (by decide)).right
    have h24 : (4 : ℕ).factorial = 24 := rfl
    omega
  have : Group.IsSolvable (alternatingGroup (Fin 4)) :=
    isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two Nat.prime_three (a := 2) (b := 1)
      h12
  constructor
  · obtain ⟨H, hH⟩ := exists_isHallFor_of_isSolvable (alternatingGroup (Fin 4)) {2}ᶜ
    refine ⟨H, hH, ?_⟩
    have hmul : Nat.card H * H.index = 12 := H.card_mul_index.trans h12
    have h2 : ¬ 2 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 2 Nat.prime_two hd rfl
    have h3 : ¬ 3 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 3 Nat.prime_three hd (by decide)
    have hle : Nat.card H ≤ 12 := Nat.le_of_dvd (by decide) ⟨H.index, hmul.symm⟩
    interval_cases Nat.card H <;> omega
  · obtain ⟨H, hH⟩ := exists_isHallFor_of_isSolvable (alternatingGroup (Fin 4)) {3}ᶜ
    refine ⟨H, hH, ?_⟩
    have hmul : Nat.card H * H.index = 12 := H.card_mul_index.trans h12
    have h3 : ¬ 3 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 3 Nat.prime_three hd rfl
    have h2 : ¬ 2 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 2 Nat.prime_two hd (by decide)
    have hle : Nat.card H ≤ 12 := Nat.le_of_dvd (by decide) ⟨H.index, hmul.symm⟩
    interval_cases Nat.card H <;> omega

/-- `A₅` has no `3`-complement. -/
private theorem not_exists_isHallFor_compl_three_alternatingGroup_fin_five :
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), IsHallFor {3}ᶜ H := by
  have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have hmul := (index_and_card_alternatingGroup_fin (n := 5) (by decide)).right
    have h120 : (5 : ℕ).factorial = 120 := rfl
    omega
  rintro ⟨H, hH⟩
  have hmul : Nat.card H * H.index = 60 := H.card_mul_index.trans h60
  have h3 : ¬ 3 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 3 Nat.prime_three hd rfl
  have h2 : ¬ 2 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 2 Nat.prime_two hd (by decide)
  have h5 : ¬ 5 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 5 Nat.prime_five hd (by decide)
  have hle : H.index ≤ 60 := Nat.le_of_dvd (by decide) ⟨Nat.card H, by linarith⟩
  have hidx : H.index ≤ 4 := by interval_cases H.index <;> omega
  exact h3 (two_and_three_dvd_card_of_index_le_four hidx).right

/-- Sharpness of solvability in Hall's existence theorem: `A₅` has neither a Hall `{3, 5}`-subgroup
(which would have index `4`) nor a `3`-complement (which would have index `3`). -/
example : (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), IsHallFor {3, 5} H) ∧
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), IsHallFor {3}ᶜ H) := by
  have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have hmul := (index_and_card_alternatingGroup_fin (n := 5) (by decide)).right
    have h120 : (5 : ℕ).factorial = 120 := rfl
    omega
  refine ⟨?_, not_exists_isHallFor_compl_three_alternatingGroup_fin_five⟩
  rintro ⟨H, hH⟩
  have hmul : Nat.card H * H.index = 60 := H.card_mul_index.trans h60
  have h2 : ¬ 2 ∣ Nat.card H := fun hd ↦ by
    have := isPiGroup_iff.mp hH.isPiGroup 2 Nat.prime_two hd; simp at this
  have h3 : ¬ 3 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 3 Nat.prime_three hd (by simp)
  have h5 : ¬ 5 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 5 Nat.prime_five hd (by simp)
  have hle : H.index ≤ 60 := Nat.le_of_dvd (by decide) ⟨Nat.card H, by linarith⟩
  have hidx : H.index ≤ 4 := by interval_cases H.index <;> omega
  exact h2 (two_and_three_dvd_card_of_index_le_four hidx).left

/-- Sharpness of requiring *all* primes in Hall's converse: `A₅` is not solvable, yet it does have
a `5`-complement (the point stabilizer of `4 : Fin 5`, of order `12` and index `5`). -/
example : (∃ H : Subgroup (alternatingGroup (Fin 5)), IsHallFor {5}ᶜ H ∧ Nat.card H = 12) ∧
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  obtain ⟨hidx, hcard⟩ := stabilizer_fin_five_index_and_card
  refine ⟨⟨MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5), ?_, hcard⟩,
    fun _ ↦ not_exists_isHallFor_compl_three_alternatingGroup_fin_five
      (exists_isHallFor_of_isSolvable (alternatingGroup (Fin 5)) {3}ᶜ)⟩
  rw [isHallFor_iff, hcard, hidx]
  exact ⟨fun p _ hd hp5 ↦ absurd (hp5 ▸ hd) (by decide),
    fun p hp hd hp5 ↦ hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hd)⟩

/-- If `τ` satisfies `τ ^ 2 = 1` and `τ * σ * τ⁻¹ = σ⁻¹`, then `⟨τ⟩` normalizes `⟨σ⟩`. -/
private theorem zpowers_le_normalizer_zpowers {σ τ : G} (hτ2 : τ ^ 2 = 1)
    (hconj : τ * σ * τ⁻¹ = σ⁻¹) : zpowers τ ≤ normalizer (zpowers σ : Set G) := by
  rw [zpowers_le, mem_normalizer_iff]
  intro x
  have hτinv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hτ2)
  have hconj' : τ⁻¹ * σ * τ = σ⁻¹ := by simpa [hτinv] using hconj
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    change σ ^ (-k) = (MulAut.conj τ) (σ ^ k)
    rw [map_zpow, MulAut.conj_apply, hconj, inv_zpow, zpow_neg]
  · rintro ⟨k, hk⟩
    dsimp only at hk
    refine ⟨-k, ?_⟩
    have h1 : τ⁻¹ * (τ * x * τ⁻¹) * τ = x := by group
    have h2 : (MulAut.conj τ⁻¹) (σ ^ k) = x := by
      rw [MulAut.conj_apply, inv_inv, hk, h1]
    change σ ^ (-k) = x
    rw [← h2, map_zpow, MulAut.conj_apply, inv_inv, hconj', inv_zpow, zpow_neg]

/-- If `σ ^ 3 = 1`, `τ ^ 2 = 1`, and `τ * σ * τ⁻¹ = σ⁻¹`, then `⟨σ⟩ ⊔ ⟨τ⟩` is a `{2, 3}`-group. -/
private theorem isPiGroup_sup_zpowers_of_pow_three_pow_two {σ τ : G}
    (hσ3 : σ ^ 3 = 1) (hτ2 : τ ^ 2 = 1) (hconj : τ * σ * τ⁻¹ = σ⁻¹) :
    IsPiGroup {2, 3} ↥(zpowers σ ⊔ zpowers τ) := by
  have hσpi : IsPiGroup {2, 3} (zpowers σ) := by
    rw [isPiGroup_iff, Nat.card_zpowers]
    intro p hp hd
    have h3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hd.trans (orderOf_dvd_of_pow_eq_one hσ3))
    simp [h3]
  have hτpi : IsPiGroup {2, 3} (zpowers τ) := by
    rw [isPiGroup_iff, Nat.card_zpowers]
    intro p hp hd
    have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hd.trans (orderOf_dvd_of_pow_eq_one hτ2))
    simp [h2]
  set K := zpowers σ ⊔ zpowers τ
  have : ((zpowers σ).subgroupOf K).Normal :=
    (normal_subgroupOf_iff_le_normalizer le_sup_left).mpr
      (sup_le (zpowers σ).le_normalizer (zpowers_le_normalizer_zpowers hτ2 hconj))
  have htop : (zpowers σ).subgroupOf K ⊔ (zpowers τ).subgroupOf K = ⊤ := by
    rw [← subgroupOf_sup le_sup_left le_sup_right, subgroupOf_self]
  have hσK : IsPiGroup {2, 3} ((zpowers σ).subgroupOf K) :=
    hσpi.of_equiv (subgroupOfEquivOfLe le_sup_left).symm
  have hτK : IsPiGroup {2, 3} ((zpowers τ).subgroupOf K) :=
    hτpi.of_equiv (subgroupOfEquivOfLe le_sup_right).symm
  exact isPiGroup_top_iff.mp (htop ▸ hσK.to_sup_of_normal_left hτK)

/-- The `3`-cycle `(0 1 2)` and double transposition `(0 1)(3 4)` in `A₅` generate a
`{2, 3}`-subgroup that fixes no point of `Fin 5`. -/
private theorem exists_isPiGroup_no_fixed_point_fin_five :
    ∃ K : Subgroup (alternatingGroup (Fin 5)), IsPiGroup {2, 3} K ∧
      ∀ i : Fin 5, ∃ k ∈ K, k • i ≠ i := by
  let s₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let s₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 3 4
  let σ : alternatingGroup (Fin 5) := ⟨s₁, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]; rfl⟩
  let τ : alternatingGroup (Fin 5) := ⟨s₂, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]; rfl⟩
  have hσ3 : σ ^ 3 = 1 := Subtype.ext <| Equiv.ext fun i ↦ by
    rw [SubmonoidClass.coe_pow, Subgroup.coe_one]
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_one,
      Function.comp_apply, id_eq, σ, s₁]
    fin_cases i <;> decide
  have hτ2 : τ ^ 2 = 1 := Subtype.ext <| Equiv.ext fun i ↦ by
    rw [SubmonoidClass.coe_pow, Subgroup.coe_one]
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_one,
      Function.comp_apply, id_eq, τ, s₂]
    fin_cases i <;> decide
  have hconj : τ * σ * τ⁻¹ = σ⁻¹ := Subtype.ext <| Equiv.ext fun i ↦ by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv, InvMemClass.coe_inv]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, mul_inv_rev, Equiv.swap_inv, σ, τ, s₁, s₂]
    fin_cases i <;> decide
  refine ⟨zpowers σ ⊔ zpowers τ,
    isPiGroup_sup_zpowers_of_pow_three_pow_two hσ3 hτ2 hconj, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨σ, mem_sup_left (mem_zpowers σ), by decide⟩
  · exact ⟨σ, mem_sup_left (mem_zpowers σ), by decide⟩
  · exact ⟨σ, mem_sup_left (mem_zpowers σ), by decide⟩
  · exact ⟨τ, mem_sup_right (mem_zpowers τ), by decide⟩
  · exact ⟨τ, mem_sup_right (mem_zpowers τ), by decide⟩

/-- Sharpness of solvability in Hall's containment theorem: in `A₅`, the `{2, 3}`-subgroup
`⟨(0 1 2)⟩ ⊔ ⟨(0 1)(3 4)⟩ ≅ S₃` has no fixed point on `Fin 5`, hence lies in no conjugate of the
Hall `{2, 3}`-subgroup `stabilizer A₅ 4 ≅ A₄`. -/
example : ∃ H K : Subgroup (alternatingGroup (Fin 5)),
    IsHallFor {2, 3} H ∧ IsPiGroup {2, 3} K ∧
      ¬ ∃ g : alternatingGroup (Fin 5), K ≤ MulAut.conj g • H := by
  let H := MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)
  obtain ⟨K, hKpi, hKnofix⟩ := exists_isPiGroup_no_fixed_point_fin_five
  refine ⟨H, K, ?_, hKpi, ?_⟩
  · obtain ⟨hidx, hcard⟩ := stabilizer_fin_five_index_and_card
    rw [isHallFor_iff, hcard, hidx]
    refine ⟨fun p hp hd ↦ ?_, fun p hp hd hp23 ↦ ?_⟩
    · have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hd
      interval_cases p
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide) |
        exact absurd hd (by decide)
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hd
      simp [hp5] at hp23
  · rintro ⟨g, hg⟩
    obtain ⟨k, hkK, hkfix⟩ := hKnofix (g • (4 : Fin 5))
    have hkH : g⁻¹ * k * g ∈ H := (mem_conj_smul g H k).mp (hg hkK)
    have h1 : (g⁻¹ * k * g) • (4 : Fin 5) = 4 := hkH
    refine hkfix ?_
    calc k • (g • (4 : Fin 5)) = g • ((g⁻¹ * k * g) • (4 : Fin 5)) := by simp [mul_smul]
      _ = g • (4 : Fin 5) := by rw [h1]

/-- Sharpness of `[Finite G]` in Hall's existence theorem and solvability equivalence:
`Multiplicative ℤ` is abelian (hence solvable) yet has no Hall `{2}`-subgroup. -/
example : Group.IsSolvable (Multiplicative ℤ) ∧
    ¬ ∃ H : Subgroup (Multiplicative ℤ), IsHallFor {2} H := by
  refine ⟨inferInstance, fun ⟨H, hH⟩ ↦ ?_⟩
  have : Finite (Multiplicative ℤ) :=
    hH.finite Nat.prime_two rfl Nat.prime_three (by decide)
  exact not_finite (Multiplicative ℤ)

end Examples

end TauCeti
