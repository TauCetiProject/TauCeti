/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.Index.Coatom
import TauCeti.Algebra.Group.Subgroup.Centralizer
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.Index.Basic

/-!
# Sylow subgroups and conjugacy of prime-power order elements

When a prime `p` divides the order of a group exactly once, its Sylow `p`-subgroups have
order `p`. This is the form in which Sylow's theorems are applied to groups such as `S₅`, whose
order `120` is divisible by `5` but not by `25`, and to their subgroups.

The file also records that `p` times the number of Sylow `p`-subgroups divides the order of the
group whenever `p` does. When `p ^ 2` does not divide the order, any two elements of order `p`
generate conjugate subgroups. More generally, every element of prime-power order is conjugate
to an element of any chosen Sylow subgroup for that prime. For `p = 2`: when `4` does not
divide the order, all elements of order `2` are conjugate and so form a single conjugacy class.

Finally, a Sylow `p`-subgroup is normal as soon as every maximal subgroup has index at most `p`.

## Main results

* `Sylow.exists_isConj_of_orderOf_dvd_pow`: an element of prime-power order has a conjugate
  in any chosen Sylow subgroup.
* `Sylow.exists_isConj_of_orderOf_eq`: an element of order `p` is conjugate to an element of
  order `p` of any chosen Sylow `p`-subgroup.
* `Sylow.isConj_of_subsingleton_orderOf_eq`: if a Sylow `p`-subgroup has at most one element of
  order `p`, then all elements of order `p` are conjugate.
* `Sylow.not_dvd_relIndex_of_le_normalizer`: a Sylow `p`-subgroup `P` meets every subgroup `N` that
  it normalizes, for instance every normal subgroup, in a Sylow `p`-subgroup of `N`.
* `Sylow.card_eq_of_dvd_of_not_sq_dvd`: a Sylow `p`-subgroup has order `p` when `p` divides the
  order of the group but `p ^ 2` does not.
* `Sylow.card_map_subtype`: a Sylow `p`-subgroup of a finite subgroup `H` of `G`, read in `G`, has
  order the largest power of `p` dividing `|H|`.
* `Sylow.mul_card_sylow_dvd_card`: if `p` divides the order of the group, then so does `p` times
  the number of Sylow `p`-subgroups.
* `Sylow.normal_of_forall_isCoatom_index_le`: if every maximal subgroup has index at most `p`, then
  the Sylow `p`-subgroups are normal.
* `TauCeti.exists_mul_mul_inv_mem_zpowers_of_not_sq_dvd`: if `p ^ 2` does not divide the order of
  the group, some conjugate of an element of order `p` is a power of any other element of
  order `p`.
* `TauCeti.not_sq_dvd_natCard_of_forall_commute_mem_zpowers`: if the elements of `p`-power order
  that commute with an element `c` of order `p` are powers of `c`, then `p ^ 2` does not divide
  the order of the group.
* `Commute.mem_zpowers_of_not_sq_dvd_natCard`: conversely, if `p ^ 2` does not divide the order of
  the group, an element of `p`-power order that commutes with an element `c` of order divisible by
  `p` is a power of `c`.
* `TauCeti.isConj_of_orderOf_eq_two_of_not_four_dvd`: if `4` does not divide the order of the
  group, any two elements of order `2` are conjugate.
* `TauCeti.carrier_mk_eq_setOf_orderOf_eq_two`: if `4` does not divide the order of the group,
  the elements of order `2` form a single conjugacy class.
* `TauCeti.subsingleton_sylow_of_forall_dvd_natCard_modEq_one`: the Sylow `p`-subgroup is unique
  when no divisor of the group order other than `1` is congruent to `1` modulo `p`.
-/

public section

namespace Sylow

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

/-- Every element of prime-power order is conjugate to an element of any chosen Sylow subgroup
for that prime. Only finiteness of the set of Sylow subgroups is needed. -/
theorem exists_isConj_of_orderOf_dvd_pow [Finite (Sylow p G)]
    (P : Sylow p G) {g : G} {n : ℕ} (hg : orderOf g ∣ p ^ n) :
    ∃ x : P, IsConj (x : G) g := by
  have hcyc : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card_dvd_pow ((Nat.card_zpowers g).symm ▸ hg)
  obtain ⟨Q, hQ⟩ := hcyc.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G Q P
  have hmem : c * g * c⁻¹ ∈ (P : Subgroup G) := by
    rw [← hc, Sylow.coe_subgroup_smul, ← MulAut.conj_apply]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ (hQ (Subgroup.mem_zpowers g))
  exact ⟨⟨c * g * c⁻¹, hmem⟩, (isConj_iff.mpr ⟨c, rfl⟩).symm⟩

/-- Every element of prime order `p` is conjugate to an element of order `p` of any chosen Sylow
`p`-subgroup. Only finiteness of the set of Sylow subgroups is needed. -/
theorem exists_isConj_of_orderOf_eq [Finite (Sylow p G)] (P : Sylow p G) {g : G}
    (hg : orderOf g = p) : ∃ x : P, orderOf x = p ∧ IsConj (x : G) g := by
  obtain ⟨x, hx⟩ := P.exists_isConj_of_orderOf_dvd_pow (g := g) (n := 1) (by rw [hg, pow_one])
  obtain ⟨c, hc⟩ := hx
  exact ⟨x, (Subgroup.orderOf_coe x).symm.trans ((hc.orderOf_eq (c : G)).trans hg), c, hc⟩

/-- If a Sylow `p`-subgroup `P` has at most one element of order `p`, and there are finitely many
Sylow `p`-subgroups (for instance, the group is finite), then any two elements of order `p` are
conjugate. For `p = 2`: all involutions are conjugate. -/
theorem isConj_of_subsingleton_orderOf_eq [Finite (Sylow p G)] (P : Sylow p G)
    (hP : {x : P | orderOf x = p}.Subsingleton) {g h : G} (hg : orderOf g = p)
    (hh : orderOf h = p) : IsConj g h := by
  obtain ⟨x, hx, hxg⟩ := P.exists_isConj_of_orderOf_eq hg
  obtain ⟨y, hy, hyh⟩ := P.exists_isConj_of_orderOf_eq hh
  rw [hP hx hy] at hxg
  exact hxg.symm.trans hyh

/-- If a Sylow `p`-subgroup `P` normalizes `N`, then `p` does not divide `[N : P ⊓ N]`, so `P ⊓ N`
is a Sylow `p`-subgroup of `N`. For normal `N` the hypothesis is
`Subgroup.le_normalizer_of_normal`. -/
theorem not_dvd_relIndex_of_le_normalizer (P : Sylow p G) [P.FiniteIndex] {N : Subgroup G}
    (hN : (P : Subgroup G) ≤ Subgroup.normalizer N) : ¬ p ∣ (P : Subgroup G).relIndex N := by
  -- `[N : P ⊓ N] = [P ⊔ N : P]` divides `[G : P]`.
  rw [← Subgroup.relIndex_sup_of_le_normalizer hN]
  exact fun h ↦ P.not_dvd_index (h.trans (Subgroup.relIndex_dvd_index_of_le le_sup_left))

/-- A Sylow `p`-subgroup has order `p` when `p` divides the order of the group exactly once. -/
theorem card_eq_of_dvd_of_not_sq_dvd (P : Sylow p G) (hdvd : p ∣ Nat.card G)
    (hsq : ¬ p ^ 2 ∣ Nat.card G) : Nat.card P = p := by
  have hG : Nat.card G ≠ 0 := fun h0 => hsq (h0 ▸ dvd_zero _)
  have : Finite G := Nat.finite_of_card_ne_zero hG
  have h1 := (hp.out.dvd_iff_one_le_factorization hG).1 hdvd
  have h2 := mt (hp.out.pow_dvd_iff_le_factorization (k := 2) hG).2 hsq
  -- `p` divides `|G|` but `p ^ 2` does not, so `p` occurs exactly once in `|G|`.
  have hfac : (Nat.card G).factorization p = 1 := by omega
  rw [P.card_eq_multiplicity, hfac, pow_one]

/-- A Sylow `p`-subgroup of a finite subgroup `H` of `G`, read in `G`, has order the largest power
of `p` dividing `|H|`. -/
theorem card_map_subtype {H : Subgroup G} [Finite H] (S : Sylow p H) :
    Nat.card ((S : Subgroup H).map H.subtype) = p ^ (Nat.card H).factorization p :=
  (Subgroup.card_map_of_injective H.subtype_injective).trans S.card_eq_multiplicity

/-- If a prime `p` divides the order of a group, then so does `p` times the number of
Sylow `p`-subgroups. -/
theorem mul_card_sylow_dvd_card (hdvd : p ∣ Nat.card G) :
    p * Nat.card (Sylow p G) ∣ Nat.card G := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  by_cases hG : Nat.card G = 0
  · rw [hG]
    exact dvd_zero _
  have : Finite G := Nat.finite_of_card_ne_zero hG
  have hfac := (hp.out.dvd_iff_one_le_factorization hG).1 hdvd
  have hP : p ∣ Nat.card P := by
    rw [P.card_eq_multiplicity]
    exact dvd_pow_self p (Nat.one_le_iff_ne_zero.1 hfac)
  have hN : p ∣ Nat.card (Subgroup.normalizer (P : Set G)) :=
    hP.trans (Subgroup.card_dvd_of_le Subgroup.le_normalizer)
  rw [P.card_eq_index_normalizer, ← (Subgroup.normalizer (P : Set G)).index_mul_card, mul_comm]
  exact Nat.mul_dvd_mul_left _ hN

/-- If every maximal subgroup of a group with finitely many Sylow `p`-subgroups has index at most
`p`, then the Sylow `p`-subgroups are normal. For a finite group whose maximal subgroups have prime
index, this applies to the largest prime divisor of the order. -/
theorem normal_of_forall_isCoatom_index_le [Finite (Sylow p G)]
    (h : ∀ M : Subgroup G, IsCoatom M → M.index ≤ p) (P : Sylow p G) : (P : Subgroup G).Normal := by
  by_contra hP
  have hfin : (Subgroup.normalizer (P : Set G)).FiniteIndex :=
    ⟨P.card_eq_index_normalizer ▸ Nat.card_pos.ne'⟩
  obtain ⟨M, hM, hle⟩ := Subgroup.exists_isCoatom_le_of_finiteIndex
    (K := Subgroup.normalizer (P : Set G)) (mt Subgroup.normalizer_eq_top_iff.mp hP)
  have hPM : (P : Subgroup G) ≤ M := Subgroup.le_normalizer.trans hle
  -- The numbers of Sylow subgroups of `G` and of `M` are `1` modulo `p`, hence so is `M.index`.
  have hG : (Subgroup.normalizer (P : Set G)).index ≡ 1 [MOD p] :=
    P.card_eq_index_normalizer ▸ card_sylow_modEq_one p G
  have hM' : (Subgroup.normalizer (P : Set G)).relIndex M ≡ 1 [MOD p] := by
    have := (P.subtype hPM).card_eq_index_normalizer ▸ card_sylow_modEq_one p M
    rwa [← Sylow.coe_coe, P.coe_subtype, ← Subgroup.subgroupOf_normalizer_eq hPM,
      ← Subgroup.relIndex] at this
  have hM1 : M.index ≡ 1 [MOD p] := by
    rw [← Subgroup.relIndex_mul_index hle] at hG
    simpa using (hM'.symm.mul_right M.index).trans hG
  obtain hlt | heq := (h M hM).lt_or_eq
  · exact hM.1 (Subgroup.index_eq_one.mp (hM1.eq_of_lt_of_lt hlt hp.out.one_lt))
  · rw [heq] at hM1
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp
      (Nat.modEq_zero_iff_dvd.mp (hM1.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))))

end Sylow

namespace TauCeti

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

/-- If `p ^ 2` does not divide the order of a group, then the subgroups generated by two
elements of order `p` are Sylow `p`-subgroups, hence conjugate: some conjugate of `h` is a power
of `g`. -/
theorem exists_mul_mul_inv_mem_zpowers_of_not_sq_dvd (hsq : ¬ p ^ 2 ∣ Nat.card G) {g h : G}
    (hg : orderOf g = p) (hh : orderOf h = p) : ∃ y : G, y * h * y⁻¹ ∈ Subgroup.zpowers g := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h0 => hsq (h0 ▸ dvd_zero _)
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hcard : p ^ (Nat.card G).factorization p = p := by
    rw [← P.card_eq_multiplicity, P.card_eq_of_dvd_of_not_sq_dvd (hg ▸ orderOf_dvd_natCard g) hsq]
  let Pg := Sylow.ofCard (Subgroup.zpowers g) (by rw [Nat.card_zpowers, hcard, hg])
  obtain ⟨x, hx⟩ := Pg.exists_isConj_of_orderOf_dvd_pow (g := h) (n := 1) (by simp [hh])
  obtain ⟨y, hy⟩ := isConj_iff.mp hx.symm
  have hmem : (x : G) ∈ (Pg : Subgroup G) := x.property
  simp only [Pg, Sylow.coe_ofCard] at hmem
  exact ⟨y, hy ▸ hmem⟩

/-- If `c` has order `p` and every element with `g ^ p ^ 2 = 1` that commutes with `c` is a power
of `c`, then `p ^ 2` does not divide the order of the group: a subgroup of order `p ^ 2` that
contains `c` would be commutative. -/
theorem not_sq_dvd_natCard_of_forall_commute_mem_zpowers [Finite G] {c : G} (hc : orderOf c = p)
    (h : ∀ g : G, Commute g c → g ^ p ^ 2 = 1 → g ∈ Subgroup.zpowers c) :
    ¬ p ^ 2 ∣ Nat.card G := by
  intro hdvd
  obtain ⟨K, hK, hle⟩ := Sylow.exists_subgroup_card_pow_succ (n := 1) hdvd
    (H := Subgroup.zpowers c) (by rw [Nat.card_zpowers, hc, pow_one])
  have : IsMulCommutative K := IsPGroup.isMulCommutative_of_card_eq_prime_sq hK
  have hKc : K ≤ Subgroup.zpowers c := fun g hg ↦
    h g (congrArg Subtype.val (mul_comm' (⟨g, hg⟩ : K) ⟨c, hle (Subgroup.mem_zpowers c)⟩))
      (congrArg Subtype.val (hK ▸ pow_card_eq_one' (x := (⟨g, hg⟩ : K))))
  have hcard := Subgroup.card_le_of_le hKc
  rw [hK, Nat.card_zpowers, hc] at hcard
  exact hcard.not_gt (lt_self_pow₀ hp.out.one_lt one_lt_two)

/-- If `p` divides the order of `c`, `p ^ 2` does not divide the order of the group, and `g`
commutes with `c` and satisfies `g ^ p ^ n = 1`, then `g` is a power of `c`: the subgroup generated
by `c` normalizes the one generated by `g`, and its index is coprime to the order of `g`. -/
theorem _root_.Commute.mem_zpowers_of_not_sq_dvd_natCard {g c : G} (hgc : Commute g c) {n : ℕ}
    (hg : g ^ p ^ n = 1) (hc : p ∣ orderOf c) (hsq : ¬ p ^ 2 ∣ Nat.card G) :
    g ∈ Subgroup.zpowers c := by
  have hindex : ¬ p ∣ (Subgroup.zpowers c).index := fun h ↦ hsq (by
    rw [← (Subgroup.zpowers c).card_mul_index, Nat.card_zpowers, sq]
    exact mul_dvd_mul hc h)
  refine Subgroup.zpowers_le.mp (Subgroup.le_of_coprime_index ?_ ?_)
  · exact Subgroup.zpowers_le.mpr (Subgroup.centralizer_le_normalizer _
      (Subgroup.mem_centralizer_zpowers_iff.mpr hgc.eq.symm))
  · rw [Nat.card_zpowers]
    exact Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one hg)
      (hp.out.coprime_pow_of_not_dvd hindex)

/-- If `4` does not divide the order of a group, any two elements of order `2` are conjugate. For
a finite group this applies exactly when the order is odd or twice an odd number. -/
theorem isConj_of_orderOf_eq_two_of_not_four_dvd (h4 : ¬ 4 ∣ Nat.card G) {g h : G}
    (hg : orderOf g = 2) (hh : orderOf h = 2) : IsConj g h := by
  obtain ⟨y, hy⟩ := exists_mul_mul_inv_mem_zpowers_of_not_sq_dvd (p := 2) (by norm_num [h4]) hg hh
  rcases (Subgroup.mem_zpowers_iff_of_orderOf_eq_two hg).mp hy with h1 | hgy
  · simp_all
  · exact (isConj_iff.mpr ⟨y, hgy⟩).symm

/-- If `4` does not divide the order of a group, the elements of order `2` form a single conjugacy
class, the class of any one of them. -/
theorem carrier_mk_eq_setOf_orderOf_eq_two (h4 : ¬ 4 ∣ Nat.card G) {g : G} (hg : orderOf g = 2) :
    (ConjClasses.mk g).carrier = {x : G | orderOf x = 2} := by
  ext x
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Set.mem_ofPred_eq]
  refine ⟨fun hx => ?_, fun hx => isConj_of_orderOf_eq_two_of_not_four_dvd h4 hx hg⟩
  obtain ⟨y, rfl⟩ := isConj_iff.mp hx.symm
  rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hg]

/-- A group has a unique Sylow `p`-subgroup when `1` is the only divisor of its order congruent
to `1` modulo `p`. The hypothesis forces the group to be finite, since every number divides
`Nat.card G = 0`. -/
theorem subsingleton_sylow_of_forall_dvd_natCard_modEq_one
    (h : ∀ d, d ∣ Nat.card G → d ≡ 1 [MOD p] → d = 1) : Subsingleton (Sylow p G) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h0 ↦
    hp.out.ne_zero (Nat.succ_injective (h (p + 1) (h0 ▸ dvd_zero _) (by simp [Nat.ModEq])))
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  exact (Nat.card_eq_one_iff_unique.mp
    (h _ (P.card_dvd_index.trans (Subgroup.index_dvd_card _)) (card_sylow_modEq_one p G))).1

end TauCeti
