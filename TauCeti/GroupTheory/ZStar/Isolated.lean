/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.OrderOfElement.Involutions
public import TauCeti.GroupTheory.ZStar.Basic
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.GroupTheory.Sylow.Basic

/-!
# Isolated involutions and fusion

An isolated involution is the only member of its conjugacy class commuting with it.
This is the hypothesis of Glauberman's Z* theorem. In a finite group the product of an
isolated involution with any conjugate has odd order. If the second factor is instead an
involution in another class, the order is twice an odd number.

The odd order criterion yields fusion in overgroups, descent to quotients and the
equivalence with weak closure in a Sylow `2`-subgroup (`Sylow.isIsolatedInvolution_iff`).
In particular, fusion lets us test membership in `Z*` in a normal subgroup containing
the involution (`TauCeti.IsIsolatedInvolution.mem_zStar_subgroup_iff`).

## References

* G. Glauberman, *Central elements in core-free groups*, J. Algebra 4 (1966), Theorem 1.
* R. Waldecker, *Isolated Involutions in Finite Groups*, Chapter 1 and Lemma 3.1.
* R. M. Guralnick, H. P. Tong-Viet and G. Tracey, *Weakly subnormal subgroups and variations
  of the Baer–Suzuki theorem*, Theorem 5.1 (i)–(ii).
-/

public section

open Subgroup

namespace TauCeti

variable {G H : Type*} [Group G] [Group H] {t x : G}

/-- An **isolated involution** is an element of order two which commutes with no other
member of its conjugacy class. -/
structure IsIsolatedInvolution (t : G) : Prop where
  /-- The element is an involution. -/
  orderOf_eq : orderOf t = 2
  /-- A commuting conjugate coincides with the involution. -/
  eq_of_commute : ∀ {x : G}, IsConj t x → Commute x t → x = t

/-- Isolation expressed using conjugation by elements of the ambient group. -/
theorem isIsolatedInvolution_iff :
    IsIsolatedInvolution t ↔ orderOf t = 2 ∧
      ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t := by
  refine ⟨fun h ↦ ⟨h.orderOf_eq, fun g ↦ h.eq_of_commute (isConj_iff.mpr ⟨g, rfl⟩)⟩,
    fun ⟨ht, h⟩ ↦ ⟨ht, ?_⟩⟩
  intro x hx
  obtain ⟨g, rfl⟩ := isConj_iff.mp hx
  exact h g

/-- Every central involution is isolated. -/
theorem isIsolatedInvolution_of_mem_center (ht : orderOf t = 2) (hc : t ∈ center G) :
    IsIsolatedInvolution t := by
  refine ⟨ht, fun hx _ ↦ hx.symm.eq_of_right_mem_center ?_⟩
  rwa [← coe_center]

/-- Isolation restricts along an injective homomorphism, in particular to any subgroup
containing the involution. -/
theorem IsIsolatedInvolution.of_map {f : G →* H} (h : IsIsolatedInvolution (f t))
    (hf : Function.Injective f) : IsIsolatedInvolution t :=
  ⟨(orderOf_injective f hf t).symm.trans h.orderOf_eq,
    fun hx hc ↦ hf (h.eq_of_commute (f.map_isConj hx) (hc.map f))⟩

/-- Isolation is invariant under isomorphisms. -/
@[simp]
theorem _root_.MulEquiv.isIsolatedInvolution_apply_iff (e : G ≃* H) :
    IsIsolatedInvolution (e t) ↔ IsIsolatedInvolution t := by
  refine ⟨fun h ↦ h.of_map (f := e.toMonoidHom) e.injective, fun h ↦ ?_⟩
  apply IsIsolatedInvolution.of_map (f := e.symm.toMonoidHom) _ e.symm.injective
  simpa using h

/-- Every conjugate of an isolated involution is isolated. -/
theorem IsIsolatedInvolution.of_isConj (h : IsIsolatedInvolution t) (hx : IsConj t x) :
    IsIsolatedInvolution x := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hx
  rw [← MulAut.conj_apply, MulEquiv.isIsolatedInvolution_apply_iff]
  exact h

namespace IsIsolatedInvolution

/-- The square of an isolated involution is one. -/
theorem mul_self_eq_one (h : IsIsolatedInvolution t) : t * t = 1 :=
  mul_self_eq_one_of_orderOf_eq_two h.orderOf_eq

/-- For an isolated involution and a second involution with product of order `2 * k ≠ 0`,
the half-order is odd and the involutions are in different conjugacy classes. -/
theorem odd_and_not_isConj_of_orderOf_mul_eq_two_mul (h : IsIsolatedInvolution t)
    (hx : x * x = 1) {k : ℕ} (hk : orderOf (t * x) = 2 * k) (hk0 : k ≠ 0) :
    Odd k ∧ ¬ IsConj t x := by
  -- The half-turn commutes with t, but is nontrivial, so multiplying t by it
  -- cannot produce a conjugate of t.
  have hn : ¬ IsConj t (t * (t * x) ^ k) := by
    intro hc
    have hw := mul_pow_mem_centralizer_closure_pair h.mul_self_eq_one hx
      (hk ▸ pow_orderOf_eq_one (t * x) : (t * x) ^ (2 * k) = 1)
    have htw : Commute t ((t * x) ^ k) :=
      mem_centralizer_iff.mp hw t (subset_closure (by simp))
    have he := h.eq_of_commute hc ((Commute.refl t).mul_left htw.symm)
    exact pow_ne_one_of_lt_orderOf hk0 (by omega : k < orderOf (t * x)) (mul_eq_left.mp he)
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨c, _, hc⟩ := exists_mem_zpowers_conj_eq_mul_pow_of_even h.mul_self_eq_one hx he
    exact (hn (isConj_iff.mpr ⟨c, hc⟩)).elim
  · obtain ⟨c, _, hc⟩ := exists_mem_zpowers_conj_eq_mul_pow_of_odd h.mul_self_eq_one hx ho
    exact ⟨ho, fun htx ↦ hn (htx.trans (isConj_iff.mpr ⟨c, hc⟩))⟩

/-- If the product of an isolated involution with a conjugate has finite order, it has odd order
(Waldecker, Lemma 3.1 (3)). -/
theorem odd_orderOf_mul (h : IsIsolatedInvolution t) (hx : IsConj t x)
    (hfin : IsOfFinOrder (t * x)) : Odd (orderOf (t * x)) := by
  refine Nat.not_even_iff_odd.mp fun he ↦ ?_
  obtain ⟨k, hk⟩ := he.two_dvd
  have := hfin.orderOf_pos
  exact (h.odd_and_not_isConj_of_orderOf_mul_eq_two_mul
    (h.of_isConj hx).mul_self_eq_one hk (by omega)).2 hx

variable [Finite G]

/-- An involution is conjugate to an isolated involution exactly when their product
has odd order. -/
theorem isConj_iff_odd_orderOf_mul (h : IsIsolatedInvolution t) (hx : x * x = 1) :
    IsConj t x ↔ Odd (orderOf (t * x)) := by
  refine ⟨fun hc ↦ h.odd_orderOf_mul hc (isOfFinOrder_of_finite _), fun ho ↦ ?_⟩
  obtain ⟨c, _, hc⟩ := exists_mem_zpowers_conj_eq_of_odd_orderOf_mul h.mul_self_eq_one hx ho
  exact (isConj_iff.mpr ⟨c, hc⟩).symm

/-- For an involution in a different conjugacy class, the order of the product is twice
an odd number (Waldecker, Lemma 3.1 (5)). -/
theorem exists_odd_orderOf_mul_eq_two_mul (h : IsIsolatedInvolution t) (hx : x * x = 1)
    (hne : ¬ IsConj t x) : ∃ k : ℕ, Odd k ∧ orderOf (t * x) = 2 * k := by
  have he := Nat.not_odd_iff_even.mp (mt (h.isConj_iff_odd_orderOf_mul hx).mpr hne)
  obtain ⟨k, hk⟩ := he.two_dvd
  have := orderOf_pos (t * x)
  exact ⟨k, (h.odd_and_not_isConj_of_orderOf_mul_eq_two_mul hx hk (by omega)).1, hk⟩

/-! ## Fusion -/

/-- A conjugate `x` of `t` can be conjugated back to `t` inside any subgroup containing
`t * x`. This applies both to overgroups of the pair and to kernels identifying them. -/
theorem exists_mem_conj_eq (h : IsIsolatedInvolution t) (hx : IsConj t x)
    {K : Subgroup G} (hK : t * x ∈ K) :
    ∃ c ∈ K, c * x * c⁻¹ = t := by
  obtain ⟨c, hc, he⟩ := exists_mem_zpowers_conj_eq_of_odd_orderOf_mul h.mul_self_eq_one
    (h.of_isConj hx).mul_self_eq_one (h.odd_orderOf_mul hx (isOfFinOrder_of_finite _))
  exact ⟨c, zpowers_le.mpr hK hc, he⟩

/-- Fusion in overgroups (Waldecker, Lemma 3.1 (4)). The conjugacy class of an isolated
involution in a subgroup is the restriction of its ambient class to that subgroup. -/
theorem isConj_subgroup_iff (h : IsIsolatedInvolution t) {K : Subgroup G}
    (ht : t ∈ K) (hx : x ∈ K) :
    IsConj (⟨t, ht⟩ : K) ⟨x, hx⟩ ↔ IsConj t x := by
  refine ⟨fun hc ↦ K.subtype.map_isConj hc, fun hc ↦ ?_⟩
  obtain ⟨c, hK, he⟩ := h.exists_mem_conj_eq hc (K.mul_mem ht hx)
  refine (isConj_iff.mpr ⟨⟨c, hK⟩, Subtype.ext ?_⟩).symm
  simpa only [coe_mul, coe_inv] using he

/-- Multiplication by an isolated involution preserves and reflects ambient conjugacy
of elements of its centralizer (Glauberman, product conjugacy). -/
theorem isConj_mul_left_iff (h : IsIsolatedInvolution t) {a b : G}
    (ha : Commute a t) (hb : Commute b t) :
    IsConj (t * a) (t * b) ↔ IsConj a b := by
  have step {a b : G} (ha : Commute a t) (hb : Commute b t) (hab : IsConj a b) :
      IsConj (t * a) (t * b) := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hab
    have ht := mem_centralizer_singleton_iff.mpr hb.symm
    have hx := mem_centralizer_singleton_iff.mpr (ha.symm.map (MulAut.conj g))
    obtain ⟨c, hc, he⟩ := h.exists_mem_conj_eq (isConj_iff.mpr ⟨g, rfl⟩) (mul_mem ht hx)
    have hfix := mem_centralizer_singleton_iff_mul_mul_inv_eq.mp hc
    refine isConj_iff.mpr ⟨c * g, ?_⟩
    calc
      _ = c * (g * (t * a) * g⁻¹) * c⁻¹ := by group
      _ = _ := by rw [← conj_mul (b := g), ← conj_mul, he, hfix]
  refine ⟨fun hab ↦ ?_, step ha hb⟩
  simpa only [← mul_assoc, h.mul_self_eq_one, one_mul] using
    step ((Commute.refl t).mul_left ha) ((Commute.refl t).mul_left hb) hab

/-! ## Quotients -/

/-- The nonidentity image of an isolated involution under a surjection is isolated
(Waldecker, Lemma 3.1 (7)). -/
theorem map (h : IsIsolatedInvolution t) {f : G →* H} (hf : Function.Surjective f)
    (ht : f t ≠ 1) : IsIsolatedInvolution (f t) := by
  have hs : f t * f t = 1 := by rw [← map_mul, h.mul_self_eq_one, map_one]
  refine isIsolatedInvolution_iff.mpr ⟨orderOf_eq_prime (by rw [sq, hs]) ht, ?_⟩
  intro y
  obtain ⟨g, rfl⟩ := hf y
  have hx : IsConj t (g * t * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
  have ho := Odd.of_dvd_nat (h.odd_orderOf_mul hx (isOfFinOrder_of_finite _))
    (orderOf_map_dvd f _)
  have hx' := congrArg f (h.of_isConj hx).mul_self_eq_one
  simp only [map_mul, map_inv, map_one] at ho hx'
  intro hc
  exact (Commute.eq_of_odd_orderOf_mul (Commute.symm hc) hs hx' ho).symm

/-- The centralizer of an isolated involution maps onto the centralizer of its image
under every surjection, even when the involution lies in the kernel. -/
theorem map_centralizer (h : IsIsolatedInvolution t) {f : G →* H} (hf : Function.Surjective f) :
    (centralizer {t}).map f = centralizer {f t} := by
  refine le_antisymm (by simpa only [Set.image_singleton] using
    map_centralizer_le_centralizer_image {t} f) ?_
  intro y hy
  obtain ⟨g, rfl⟩ := hf y
  have hfix := mem_centralizer_singleton_iff_mul_mul_inv_eq.mp hy
  have hker : t * (g * t * g⁻¹) ∈ f.ker := by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, hfix]
    rw [← map_mul, h.mul_self_eq_one, map_one]
  obtain ⟨c, hc, he⟩ := h.exists_mem_conj_eq (isConj_iff.mpr ⟨g, rfl⟩) hker
  refine ⟨c * g, mem_centralizer_singleton_iff_mul_mul_inv_eq.mpr ?_, by
    rw [map_mul, MonoidHom.mem_ker.mp hc, one_mul]⟩
  simpa only [mul_inv_rev, mul_assoc] using he

end IsIsolatedInvolution

/-- An involution is isolated exactly when its image modulo a normal subgroup of odd
order is isolated. -/
theorem isIsolatedInvolution_quotient_iff [Finite G] {N : Subgroup G} [N.Normal]
    (hN : Odd (Nat.card N)) (ht : orderOf t = 2) :
    IsIsolatedInvolution (t : G ⧸ N) ↔ IsIsolatedInvolution t := by
  refine ⟨fun h ↦ ⟨ht, ?_⟩, fun h ↦ h.map (QuotientGroup.mk'_surjective N) ?_⟩
  · intro x hx hc
    have hs := mul_self_eq_one_of_orderOf_eq_two ht
    have hx' := mul_self_eq_one_of_orderOf_eq_two (hx.orderOf_eq.symm.trans ht)
    have he := h.eq_of_commute ((QuotientGroup.mk' N).map_isConj hx)
      (hc.map (QuotientGroup.mk' N))
    have hmem : t * x ∈ N := by
      rw [← inv_eq_self_of_orderOf_eq_two ht, ← QuotientGroup.eq]
      exact he.symm
    exact (hc.symm.eq_of_odd_orderOf_mul hs hx'
      (Odd.of_dvd_nat hN (N.orderOf_dvd_natCard hmem))).symm
  · rw [QuotientGroup.mk'_apply, Ne, QuotientGroup.eq_one_iff]
    intro htN
    exact hN.not_two_dvd_nat (ht ▸ N.orderOf_dvd_natCard htN)

/-! ## Weak closure in Sylow subgroups -/

namespace IsIsolatedInvolution

variable {P : Subgroup G}

/-- An isolated involution coincides with a conjugate if their product belongs to a
`2`-subgroup. In particular, it is weakly closed in every `2`-subgroup containing it. -/
theorem eq_of_mul_mem (h : IsIsolatedInvolution t) (hx : IsConj t x)
    (hP : IsPGroup 2 P) (hm : t * x ∈ P) : x = t := by
  have he : (⟨t * x, hm⟩ : P) = 1 := by
    by_contra hn
    have hd := hP.dvd_orderOf hn
    have hp := (hP.isOfFinOrder (by decide) ⟨t * x, hm⟩).orderOf_pos
    rw [Subgroup.orderOf_mk] at hd hp
    exact (h.odd_orderOf_mul hx (orderOf_pos_iff.mp hp)).not_two_dvd_nat hd
  have he' : t * x = 1 := congrArg Subtype.val he
  exact (inv_eq_of_mul_eq_one_right he').symm.trans (inv_eq_self_of_orderOf_eq_two h.orderOf_eq)

/-- Every `2`-subgroup normalized by an isolated involution is centralized by it
(Waldecker, Lemma 3.1 (2)). -/
theorem le_centralizer (h : IsIsolatedInvolution t) (hP : IsPGroup 2 P)
    (ht : t ∈ normalizer P) : P ≤ centralizer {t} := by
  intro g hg
  have hm : t * (g * t * g⁻¹) ∈ P := by
    have htg := (mem_normalizer_iff.mp ht g).mp hg
    rw [inv_eq_self_of_orderOf_eq_two h.orderOf_eq] at htg
    simpa only [mul_assoc] using P.mul_mem htg (P.inv_mem hg)
  exact mem_centralizer_singleton_iff_mul_mul_inv_eq.mpr
    (h.eq_of_mul_mem (isConj_iff.mpr ⟨g, rfl⟩) hP hm)

/-- An isolated involution is central in each `2`-subgroup containing it. -/
theorem mem_center (h : IsIsolatedInvolution t) (hP : IsPGroup 2 P) (ht : t ∈ P) :
    (⟨t, ht⟩ : P) ∈ center P := by
  have hc := h.le_centralizer hP (le_normalizer ht)
  exact mem_center_iff.mpr fun g ↦
    Subtype.ext (mem_centralizer_singleton_iff.mp (hc g.property)).eq

/-- An isolated involution commutes with every element of a `2`-subgroup containing it. -/
theorem commute_of_mem (h : IsIsolatedInvolution t) (hP : IsPGroup 2 P) (ht : t ∈ P)
    (hx : x ∈ P) : Commute x t :=
  mem_centralizer_singleton_iff.mp (h.le_centralizer hP (le_normalizer ht) hx)

/-- An isolated involution is the only one of its conjugates in a `2`-subgroup containing it:
for `t, x` in such a subgroup, `x` is conjugate to `t` exactly when `x = t`. -/
theorem isConj_iff_eq_of_mem (h : IsIsolatedInvolution t) (hP : IsPGroup 2 P) (ht : t ∈ P)
    (hx : x ∈ P) : IsConj t x ↔ x = t :=
  ⟨fun hc ↦ h.eq_of_mul_mem hc hP (mul_mem ht hx), fun he ↦ he ▸ IsConj.refl t⟩

/-- The centralizer of an isolated involution contains a Sylow `2`-subgroup containing it. -/
theorem exists_sylow_le_centralizer (h : IsIsolatedInvolution t) :
    ∃ S : Sylow 2 G, t ∈ S ∧ (S : Subgroup G) ≤ centralizer {t} := by
  have hp : IsPGroup 2 (zpowers t) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h.orderOf_eq, pow_one])
  obtain ⟨S, hs⟩ := hp.exists_le_sylow
  have ht := hs (mem_zpowers t)
  exact ⟨S, ht, h.le_centralizer S.isPGroup (le_normalizer ht)⟩

end IsIsolatedInvolution

/-- **Isolation is equivalent to weak closure of the singleton in a Sylow `2`-subgroup**
(Guralnick–Tong-Viet–Tracey, Theorem 5.1 (i)–(ii)). -/
theorem _root_.Sylow.isIsolatedInvolution_iff [Finite (Sylow 2 (centralizer {t}))]
    (S : Sylow 2 G) (ht : orderOf t = 2) (htS : t ∈ S) :
    IsIsolatedInvolution t ↔ ∀ g : G, g⁻¹ * t * g ∈ S → g⁻¹ * t * g = t := by
  have hconj (g : G) : IsConj t (g⁻¹ * t * g) :=
    isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]⟩
  refine ⟨fun h g hg ↦ h.eq_of_mul_mem (hconj g) S.isPGroup (mul_mem htS hg),
    fun h ↦ ⟨ht, ?_⟩⟩
  intro x hx hc
  have hclosed {y : G} (hy : IsConj t y) (hyS : y ∈ S) : y = t := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hy
    simpa only [inv_inv] using h g⁻¹ (by rwa [inv_inv])
  -- Weak closure puts S inside the centralizer, so we can conjugate x into S
  -- without moving t.
  have hS : (S : Subgroup G) ≤ centralizer {t} := by
    intro g hg
    exact mem_centralizer_singleton_iff_mul_mul_inv_eq.mpr
      (hclosed (isConj_iff.mpr ⟨g, rfl⟩) (mul_mem (mul_mem hg htS) (inv_mem hg)))
  let z : centralizer {t} := ⟨x, mem_centralizer_singleton_iff.mpr hc⟩
  have hz : orderOf z ∣ 2 ^ 1 := by
    rw [← Subgroup.orderOf_coe, pow_one, ← ht, hx.orderOf_eq]
  obtain ⟨y, hy⟩ := (S.subtype hS).exists_isConj_of_orderOf_dvd_pow hz
  have hyS : (y.val : G) ∈ S := by
    have hy' : y.val ∈ (S.subtype hS : Subgroup (centralizer {t})) := y.property
    rwa [Sylow.coe_subtype, mem_subgroupOf] at hy'
  have he : (y.val : G) = t :=
    hclosed (hx.trans ((centralizer {t}).subtype.map_isConj hy.symm)) hyS
  obtain ⟨c, hc'⟩ := isConj_iff.mp hy
  have hfix := mem_centralizer_singleton_iff_mul_mul_inv_eq.mp c.property
  simpa only [coe_mul, coe_inv, he, hfix, z] using (congrArg Subtype.val hc').symm

/-- **Lifting from a normal subgroup.** For an isolated involution in a normal subgroup,
membership in `Z*` can be tested in that subgroup. This allows reduction to the group
generated by the conjugates of the involution. -/
theorem IsIsolatedInvolution.mem_zStar_subgroup_iff [Finite G] (h : IsIsolatedInvolution t)
    {N : Subgroup G} [hN : N.Normal] (ht : t ∈ N) :
    (⟨t, ht⟩ : N) ∈ zStar 2 N ↔ t ∈ zStar 2 G := by
  refine ⟨fun hz ↦ mem_zStar_iff.mpr fun g ↦ ?_, fun hz ↦
    subgroupOf_zStar_le N (mem_subgroupOf.mpr hz)⟩
  -- Fusion replaces the ambient conjugator by an element of N.
  obtain ⟨c, hc⟩ := isConj_iff.mp <|
    (h.isConj_subgroup_iff ht (hN.conj_mem t ht g)).mpr (isConj_iff.mpr ⟨g, rfl⟩)
  have hm := mem_map_of_mem N.subtype (mem_zStar_iff.mp hz c)
  rw [map_subtype_piCore, hc] at hm
  simpa using (mem_inf.mp hm).1

end TauCeti
