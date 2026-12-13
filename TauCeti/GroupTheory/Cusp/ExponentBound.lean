/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.GroupTheory.Cusp.ObstructionPair
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.PGroup.Basic

/-!
# Square subgroups from cusp automorphisms and the `ℓ`-adic bound on `m′_c`

Let `G` be a finite group, `ℓ` a prime, and suppose that every proper normal subgroup of `G` has
order prime to `ℓ` (for instance `G` nonabelian simple). Chen shows that a cusp automorphism of
`ℓ`-power order forces a large abelian subgroup: if `(u, h)` is a generating pair with
`⁅u, h⁆ ≠ 1` and `z ∈ A(G, u, h)` has order `ℓ ^ k`, then `G` contains a subgroup isomorphic to
`ℤ/ℓ^k × ℤ/ℓ^k`. Applied to the marked cusp stabilizers defining the cusp vertical exponent
`m′_c`, this bounds the `ℓ`-adic valuation of `m′_c` by half that of `|G|`. Together with the
bound `v_ℓ(|c|) + v_ℓ(d′_c) ≤ v_ℓ(|G|)` on the centralizer quotient order `d′_c`, these are the
group-theoretic bounds on the obstruction pair `(m′_c, d′_c)` of Chen's combinatorial congruence
which, combined with bounds on abelian subgroups of simple groups, give congruences for the
degrees of the components of moduli of elliptic `G`-level structures.

The argument: `|A(G, u, h)|` divides `|Z(G)| * orderOf u`, and `Z(G)` is a proper normal subgroup,
so `ℓ ^ k` divides `orderOf u`. The intersection `⟨u⟩ ∩ ⟨h⁻¹ u h⟩` is normal in `G`
(`TauCeti.normal_zpowers_inf_zpowers_conj`) and proper, so it has order prime to `ℓ`. The
subgroups of the cyclic `ℓ`-group `⟨z⟩` are totally ordered, so one of `⟨z⟩ ∩ ⟨u⟩` and
`⟨z⟩ ∩ ⟨h⁻¹ u h⟩` lies in that intersection and has order prime to `ℓ`. The subgroup of order
`ℓ ^ k` of the corresponding cyclic group commutes with `z` and meets `⟨z⟩` trivially, so together
with `z` it generates `ℤ/ℓ^k × ℤ/ℓ^k`.

## Main results

* `TauCeti.normal_zpowers_inf_zpowers_conj`: for a generating pair `(u, h)` with `u` of finite
  order, `⟨u⟩ ∩ ⟨h⁻¹ * u * h⟩` is a normal subgroup.
* `TauCeti.exists_mulEquiv_zmod_prod_of_mem_cuspAutomorphismGroup`: a cusp automorphism of order
  `ℓ ^ k` of a noncommuting generating pair produces a subgroup isomorphic to
  `ℤ/ℓ^k × ℤ/ℓ^k`.
* `TauCeti.exists_mulEquiv_zmod_prod_of_pow_dvd_cuspVerticalExponent`: if `ℓ ^ k` divides `m′_c`,
  then `G` contains a subgroup isomorphic to `ℤ/ℓ^k × ℤ/ℓ^k`;
  `TauCeti.pow_two_mul_dvd_card_of_pow_dvd_cuspVerticalExponent`: hence `ℓ ^ (2 * k)` divides
  `|G|`.
* `TauCeti.two_mul_factorization_cuspVerticalExponent_le`: `2 * v_ℓ(m′_c) ≤ v_ℓ(|G|)`.
* `TauCeti.factorization_orderOf_add_factorization_centralizerQuotientOrder_le`:
  `v_ℓ(|c|) + v_ℓ(d′_c) ≤ v_ℓ(|G|)`.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. (2) 199 (2024), 301–443; Lemmas 4.12.1 and 4.12.2 (in the case `j = 0`) and
  Corollary 4.12.4(a).
-/

public section

open scoped commutatorElement

namespace TauCeti

open Subgroup

variable {G : Type*} [Group G] {u h z : G}

/-- **Chen's Lemma 4.12.1.** For a generating pair `(u, h)` with `u` of finite order, the
intersection `⟨u⟩ ∩ ⟨h⁻¹ * u * h⟩` is normal in `G`. It is centralized by `u`, and conjugation by
`h⁻¹` carries it to a subgroup of the finite cyclic group `⟨h⁻¹ * u * h⟩` of the same order. -/
theorem normal_zpowers_inf_zpowers_conj (hu : IsOfFinOrder u) (hgen : closure {u, h} = ⊤) :
    (zpowers u ⊓ zpowers (h⁻¹ * u * h)).Normal := by
  have : Finite (zpowers u) := finite_zpowers.mpr hu
  have : Finite ↥(zpowers u ⊓ zpowers (h⁻¹ * u * h)) :=
    .of_injective _ (inclusion_injective inf_le_left)
  rw [← normalizer_eq_top_iff, eq_top_iff, ← hgen, closure_le]
  refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩ <;> rw [SetLike.mem_coe]
  · -- Conjugation by `u` fixes every power of `u`.
    refine mem_normalizer_iff_map_conj_eq.mpr
      (eq_of_le_of_card_ge ?_ (card_map_of_injective (MulAut.conj u).injective).ge)
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hy
    rw [MonoidHom.coe_ofClass, MulAut.conj_apply, (Commute.self_zpow u i).eq, mul_inv_cancel_right]
    exact ⟨hy, hy'⟩
  · -- Conjugation by `h⁻¹` maps the intersection into `⟨h⁻¹ * u * h⟩`, which already contains it.
    have hmap : (zpowers u).map (MulAut.conj h⁻¹ : G →* G) = zpowers (h⁻¹ * u * h) := by
      rw [MonoidHom.map_zpowers, MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv]
    rw [← inv_mem_iff, mem_normalizer_iff_map_conj_eq]
    exact ((eq_iff_card_eq_of_le_zpowers inf_le_right (hmap ▸ map_mono inf_le_left)).mpr
      (card_map_of_injective (MulAut.conj h⁻¹).injective).symm).symm

/-- The choice of cyclic factor: for a generating pair `(u, h)` with `⁅u, h⁆ ≠ 1` and a cusp
automorphism `z` of `ℓ`-power order, one of `u` and `h⁻¹ * u * h` commutes with `z`, has the
order of `u`, and generates a cyclic group meeting `⟨z⟩` in a subgroup of order prime to `ℓ`. -/
private theorem exists_commute_not_dvd_card_zpowers_inf [Finite G] {ℓ k : ℕ} (hℓ : ℓ.Prime)
    (hN : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → ¬ ℓ ∣ Nat.card N)
    (hgen : closure {u, h} = ⊤) (hcomm : ¬ Commute u h) (hz : z ∈ cuspAutomorphismGroup u h)
    (hzk : orderOf z = ℓ ^ k) :
    ∃ g : G, Commute z g ∧ orderOf g = orderOf u ∧
      ¬ ℓ ∣ Nat.card (zpowers g ⊓ zpowers z : Subgroup G) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  -- `⟨u⟩ ∩ ⟨h⁻¹ * u * h⟩` is a proper normal subgroup, so its order is prime to `ℓ`.
  have hNℓ : ¬ ℓ ∣ Nat.card (zpowers u ⊓ zpowers (h⁻¹ * u * h) : Subgroup G) := by
    refine hN _ (normal_zpowers_inf_zpowers_conj (isOfFinOrder_of_finite u) hgen)
      fun htop => hcomm ?_
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ((inf_eq_top_iff.mp htop).1 ▸ mem_top h)
    exact Commute.self_zpow u i
  -- The subgroups of the cyclic `ℓ`-group `⟨z⟩` are totally ordered, so one of its intersections
  -- with `⟨u⟩` and `⟨h⁻¹ * u * h⟩` lies in the other, hence in `⟨u⟩ ∩ ⟨h⁻¹ * u * h⟩`.
  have hp : IsPGroup ℓ (zpowers z) := IsPGroup.of_card ((Nat.card_zpowers z).trans hzk)
  have key (a b : G) (hab : (zpowers a).subgroupOf (zpowers z) ≤ (zpowers b).subgroupOf (zpowers z))
      (hN' : ¬ ℓ ∣ Nat.card (zpowers a ⊓ zpowers b : Subgroup G)) :
      ¬ ℓ ∣ Nat.card (zpowers a ⊓ zpowers z : Subgroup G) := by
    have hle : zpowers a ⊓ zpowers z ≤ zpowers a ⊓ zpowers b := by
      refine le_inf inf_le_left ?_
      have := map_mono (f := (zpowers z).subtype) hab
      rw [subgroupOf_map_subtype, subgroupOf_map_subtype] at this
      exact this.trans inf_le_left
    exact fun hd => hN' (hd.trans (card_dvd_of_le hle))
  rcases hp.le_total_of_isCyclic ((zpowers u).subgroupOf (zpowers z))
      ((zpowers (h⁻¹ * u * h)).subgroupOf (zpowers z)) with hle | hle
  · exact ⟨u, (mem_cuspAutomorphismGroup.mp hz).1, rfl, key _ _ hle hNℓ⟩
  · rw [inf_comm] at hNℓ
    refine ⟨h⁻¹ * u * h, ?_, by simpa using (MulAut.conj h⁻¹).orderOf_eq u, key _ _ hle hNℓ⟩
    simpa [mul_assoc] using (commute_inv_mul_inv_mul_of_mem_cuspAutomorphismGroup hz).inv_right

/-- **Chen's Lemma 4.12.2**, in the case `j = 0`. Let `ℓ` be a prime such that every proper normal
subgroup of the finite group `G` has order prime to `ℓ`, and let `(u, h)` be a generating pair
with `⁅u, h⁆ ≠ 1`. If a cusp automorphism `z ∈ A(G, u, h)` has order `ℓ ^ k`, then `G` contains a
subgroup isomorphic to `ℤ/ℓ^k × ℤ/ℓ^k`. -/
theorem exists_mulEquiv_zmod_prod_of_mem_cuspAutomorphismGroup [Finite G] {ℓ k : ℕ}
    (hℓ : ℓ.Prime) (hN : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → ¬ ℓ ∣ Nat.card N)
    (hgen : closure {u, h} = ⊤) (huh : ⁅u, h⁆ ≠ 1) (hz : z ∈ cuspAutomorphismGroup u h)
    (hzk : orderOf z = ℓ ^ k) :
    ∃ H : Subgroup G,
      Nonempty (H ≃* Multiplicative (ZMod (ℓ ^ k)) × Multiplicative (ZMod (ℓ ^ k))) := by
  have hu : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hcomm : ¬ Commute u h := fun hc => huh hc.commutator_eq
  -- `ℓ ^ k` divides `orderOf u`, because `|A(G, u, h)|` divides `|Z(G)| * orderOf u` and the centre
  -- is a proper normal subgroup.
  have hku : ℓ ^ k ∣ orderOf u := by
    have hZ : center G ≠ ⊤ := fun hZ => hcomm (mem_center_iff.mp (hZ ▸ mem_top u) h).symm
    refine (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr
      (hN _ inferInstance hZ))).dvd_of_dvd_mul_left ?_
    rw [← hzk]
    exact ((cuspAutomorphismGroup u h).orderOf_dvd_natCard hz).trans
      (card_cuspAutomorphismGroup_dvd hu hgen)
  obtain ⟨g, hzg, hgu, hd⟩ := exists_commute_not_dvd_card_zpowers_inf hℓ hN hgen hcomm hz hzk
  -- The subgroup `⟨w⟩` of order `ℓ ^ k` of `⟨g⟩` meets `⟨z⟩` in a subgroup of order dividing
  -- `ℓ ^ k` and prime to `ℓ`, that is trivially; so `z` and `w` generate `ℤ/ℓ^k × ℤ/ℓ^k`.
  set w := g ^ (orderOf g / ℓ ^ k)
  have hw : orderOf w = ℓ ^ k := orderOf_pow_orderOf_div (hgu ▸ hu.orderOf_pos.ne') (hgu ▸ hku)
  have hdisj : Disjoint (zpowers z) (zpowers w) := by
    have hcop : Nat.Coprime (Nat.card (zpowers g ⊓ zpowers z : Subgroup G)) (ℓ ^ k) :=
      Nat.Coprime.pow_right k ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hd)))
    rw [disjoint_iff, ← card_eq_one]
    refine Nat.eq_one_of_dvd_coprimes hcop (card_dvd_of_le ?_) ?_
    · rw [inf_comm]
      exact inf_le_inf_right _ (zpowers_le.mpr (pow_mem (mem_zpowers g) _))
    · rw [← hw, ← Nat.card_zpowers]
      exact card_dvd_of_le inf_le_right
  obtain ⟨e⟩ := (hzg.pow_right _).nonempty_mulEquiv_zpowers_sup_zpowers hdisj
  rw [hzk, hw] at e
  exact ⟨_, ⟨e⟩⟩

/-- **Square subgroups from cusp stabilizers** (Chen, Lemma 4.12.2 with `j = 0`). Let `ℓ` be a
prime such that every proper normal subgroup of the finite group `G` has order prime to `ℓ`. If
`ℓ ^ k` divides the cusp vertical exponent `m′_c`, then `G` contains a subgroup isomorphic to
`ℤ/ℓ^k × ℤ/ℓ^k`. -/
theorem exists_mulEquiv_zmod_prod_of_pow_dvd_cuspVerticalExponent [Finite G] {ℓ k : ℕ}
    (hℓ : ℓ.Prime) (hN : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → ¬ ℓ ∣ Nat.card N) {c : G}
    (hk : ℓ ^ k ∣ cuspVerticalExponent c) :
    ∃ H : Subgroup G,
      Nonempty (H ≃* Multiplicative (ZMod (ℓ ^ k)) × Multiplicative (ZMod (ℓ ^ k))) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain _ | k := k
  · -- For `k = 0` the trivial subgroup will do.
    obtain ⟨e⟩ := (Commute.one_left (1 : G)).nonempty_mulEquiv_zpowers_sup_zpowers
      (by simp only [zpowers_one_eq_bot, disjoint_bot_left])
    rw [orderOf_one, ← pow_zero ℓ] at e
    exact ⟨_, ⟨e⟩⟩
  -- Write `m′_c = ℓ ^ (k + 1) * q`. Some element `x` of a marked cusp stabilizer in the family of
  -- `m′_c` is not killed by `ℓ ^ k * q`, and then `x ^ q` has order `ℓ ^ (k + 1)`.
  obtain ⟨q, hq⟩ := hk
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact cuspVerticalExponent_pos.ne' (hq.trans (mul_zero _))
  have hndvd : ¬ cuspVerticalExponent c ∣ ℓ ^ k * q := by
    rw [hq, pow_succ, mul_right_comm]
    intro hd
    have h0 : ℓ ^ k * q ≠ 0 := mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) hq0
    exact hℓ.ne_one (Nat.dvd_one.mp ((mul_dvd_mul_iff_left h0).mp (by rwa [mul_one])))
  rw [cuspVerticalExponent_dvd_iff] at hndvd
  push Not at hndvd
  obtain ⟨u, h, hgen, hc, x, hx, hx1⟩ := hndvd
  have hxm : x ^ (ℓ ^ (k + 1) * q) = 1 :=
    hq ▸ cuspVerticalExponent_dvd_iff.mp dvd_rfl u h hgen hc x hx
  have hy : orderOf (x ^ q) = ℓ ^ (k + 1) := by
    refine orderOf_eq_prime_pow ?_ ?_ <;> rwa [← pow_mul, mul_comm]
  -- The marked cusp stabilizer lies in `⟨⁅u⁻¹, h⁻¹⁆⟩` and contains `x ≠ 1`, so `⁅u, h⁆ ≠ 1`.
  have huh : ⁅u, h⁆ ≠ 1 := by
    intro h1
    have h2 : IsConj ⁅u⁻¹, h⁻¹⁆ 1 := h1 ▸ isConj_commutatorElement_inv_inv u h
    have hx' := (mem_cuspMarkedStabilizer.mp hx).2
    rw [isConj_one_left.mp h2, zpowers_one_eq_bot, mem_bot] at hx'
    rw [hx', one_pow, orderOf_one] at hy
    exact (Nat.one_lt_pow k.succ_ne_zero hℓ.one_lt).ne hy
  exact exists_mulEquiv_zmod_prod_of_mem_cuspAutomorphismGroup hℓ hN hgen huh
    (pow_mem (mem_cuspMarkedStabilizer.mp hx).1 q) hy

/-- If `ℓ ^ k` divides the cusp vertical exponent `m′_c`, where `ℓ` is a prime and every proper
normal subgroup of the finite group `G` has order prime to `ℓ`, then `ℓ ^ (2 * k)` divides `|G|`. -/
theorem pow_two_mul_dvd_card_of_pow_dvd_cuspVerticalExponent [Finite G] {ℓ k : ℕ}
    (hℓ : ℓ.Prime) (hN : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → ¬ ℓ ∣ Nat.card N) {c : G}
    (hk : ℓ ^ k ∣ cuspVerticalExponent c) : ℓ ^ (2 * k) ∣ Nat.card G := by
  obtain ⟨H, ⟨e⟩⟩ := exists_mulEquiv_zmod_prod_of_pow_dvd_cuspVerticalExponent hℓ hN hk
  have hH : Nat.card H = ℓ ^ (2 * k) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, two_mul, pow_add]
  exact hH ▸ card_subgroup_dvd_card H

/-- **Chen's Corollary 4.12.4(a)**, for `m′_c`. If `ℓ` is a prime and every proper normal subgroup
of the finite group `G` has order prime to `ℓ`, then `2 * v_ℓ(m′_c) ≤ v_ℓ(|G|)`. -/
theorem two_mul_factorization_cuspVerticalExponent_le [Finite G] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hN : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → ¬ ℓ ∣ Nat.card N) (c : G) :
    2 * (cuspVerticalExponent c).factorization ℓ ≤ (Nat.card G).factorization ℓ :=
  (hℓ.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp
    (pow_two_mul_dvd_card_of_pow_dvd_cuspVerticalExponent hℓ hN (Nat.ordProj_dvd _ ℓ))

/-- **Chen's Corollary 4.12.4(a)**, for `d′_c`: in a finite group,
`v_ℓ(orderOf c) + v_ℓ(d′_c) ≤ v_ℓ(|G|)`, since `orderOf c * d′_c = |C_G(c)|` divides `|G|`. -/
theorem factorization_orderOf_add_factorization_centralizerQuotientOrder_le [Finite G] (c : G)
    (ℓ : ℕ) :
    (orderOf c).factorization ℓ + (centralizerQuotientOrder c).factorization ℓ ≤
      (Nat.card G).factorization ℓ := by
  have h0 : orderOf c * centralizerQuotientOrder c ≠ 0 :=
    mul_ne_zero (orderOf_pos c).ne' (centralizerQuotientOrder_pos c).ne'
  rw [← Finsupp.add_apply, ← Nat.factorization_mul (orderOf_pos c).ne'
    (centralizerQuotientOrder_pos c).ne']
  exact (Nat.factorization_le_iff_dvd h0 Nat.card_pos.ne').mpr
    (orderOf_mul_centralizerQuotientOrder_dvd_card c) ℓ

end TauCeti
