/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The triple product property

Three subsets `S`, `T`, `U` of a group have the *triple product property* of Cohn and Umans when
an equation `s' s⁻¹ · t' t⁻¹ · u' u⁻¹ = 1` with `s, s' ∈ S`, `t, t' ∈ T`, `u, u' ∈ U` holds only
for `s' = s`, `t' = t` and `u' = u`. A group *realizes* `⟨n, m, p⟩` when it has finite subsets of
sizes `n`, `m`, `p` with this property. Such a realization lets the multiplication of `n × m` by
`m × p` matrices be carried out inside the group algebra, which is the starting point of the
group-theoretic approach to the exponent of matrix multiplication.

This file develops the basic laws of realizations: they are invariant under permuting `n, m, p`,
multiply under direct products and under extensions by a normal subgroup, and are bounded by the
order of the group, with `(n m p)² < |G|³` when `n m p > 1` and `n m p ≤ |G|` for abelian `G`.

## Main definitions

* `Set.IsTPP S T U`: the triple product property, with right quotients `s' s⁻¹`.
* `TauCeti.Realizes G n m p`: `G` has finite subsets of sizes `n`, `m`, `p` with the triple
  product property.

## Main results

* `Set.IsTPP.rotate`, `Set.IsTPP.reverse`: the property is invariant under permuting the three
  sets; `TauCeti.Realizes.rotate`, `TauCeti.Realizes.reverse` for realizations.
* `Subgroup.isTPP_coe_iff`: for subgroups, the property says that `a b c = 1` forces
  `a = b = c = 1`.
* `TauCeti.Realizes.prod`: `G × H` realizes the product of a realization of `G` and one of `H`.
* `TauCeti.Realizes.sq_lt_natCard_pow_three`: if `n m p > 1`, then `(n m p)² < |G|³`.
* `TauCeti.Realizes.le_natCard`: for an abelian group, `n m p ≤ |G|`.
* `TauCeti.realizes_of_normal`: if a normal subgroup `N` realizes `⟨n, m, p⟩` and `G ⧸ N`
  realizes `⟨n', m', p'⟩`, then `G` realizes `⟨n n', m m', p p'⟩`.

## References

* H. Cohn and C. Umans, *A group-theoretic approach to fast matrix multiplication*, FOCS 2003,
  Definition 2.1, Lemmas 2.1, 2.2 and 3.1.
* H. Cohn, R. Kleinberg, B. Szegedy and C. Umans, *Group-theoretic algorithms for matrix
  multiplication*, FOCS 2005, Definition 1.3 and Lemma 1.5.
* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5 (2013),
  Definition 10.1, Lemmas 10.2 and 10.5.
-/

public section

open Finset

namespace Set

variable {G H : Type*} [Group G] [Group H]

/-- Three subsets `S`, `T`, `U` of a group have the *triple product property* when an equation
`s' s⁻¹ · t' t⁻¹ · u' u⁻¹ = 1` with `s, s' ∈ S`, `t, t' ∈ T` and `u, u' ∈ U` forces all three
right quotients to be trivial, that is `s' = s`, `t' = t` and `u' = u`. -/
def IsTPP (S T U : Set G) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ S, ∀ t ∈ T, ∀ t' ∈ T, ∀ u ∈ U, ∀ u' ∈ U,
    s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 → s' = s ∧ t' = t ∧ u' = u

variable {S S' T T' U U' : Set G}

/-- The defining property of `Set.IsTPP`, for use where the definition is not unfolded. -/
theorem isTPP_iff : S.IsTPP T U ↔ ∀ s ∈ S, ∀ s' ∈ S, ∀ t ∈ T, ∀ t' ∈ T, ∀ u ∈ U, ∀ u' ∈ U,
    s' * s⁻¹ * (t' * t⁻¹) * (u' * u⁻¹) = 1 → s' = s ∧ t' = t ∧ u' = u :=
  Iff.rfl

/-- The triple product property passes to subsets. -/
theorem IsTPP.mono (h : S.IsTPP T U) (hS : S' ⊆ S) (hT : T' ⊆ T) (hU : U' ⊆ U) :
    S'.IsTPP T' U' :=
  fun s hs s' hs' t ht t' ht' u hu u' hu' =>
    h s (hS hs) s' (hS hs') t (hT ht) t' (hT ht') u (hU hu) u' (hU hu')

/-- The triple product property is invariant under rotating the three sets: conjugating
`t' t⁻¹ · u' u⁻¹ · s' s⁻¹ = 1` by `s' s⁻¹` gives the equation for `(S, T, U)`. -/
theorem IsTPP.rotate (h : S.IsTPP T U) : T.IsTPP U S := by
  intro t ht t' ht' u hu u' hu' s hs s' hs' he
  have := h s hs s' hs' t ht t' ht' u hu u' hu' <| by
    rw [mul_assoc]; exact mul_eq_one_comm.1 he
  exact ⟨this.2.1, this.2.2, this.1⟩

/-- The triple product property is invariant under reversing the order of the three sets:
inverting `u' u⁻¹ · t' t⁻¹ · s' s⁻¹ = 1` gives the equation for `(S, T, U)` with the primed and
unprimed elements exchanged. -/
theorem IsTPP.reverse (h : S.IsTPP T U) : U.IsTPP T S := by
  intro u hu u' hu' t ht t' ht' s hs s' hs' he
  have := h s' hs' s hs t' ht' t ht u' hu' u hu <| by
    rw [← inv_inj, inv_one, ← he]; group
  exact ⟨this.2.2.symm, this.2.1.symm, this.1.symm⟩

/-- The triple product property of three products of sets in `G × H` follows from the property of
the factors in `G` and in `H`: an equation in `G × H` is a pair of equations. -/
theorem IsTPP.prod {S' T' U' : Set H} (h : S.IsTPP T U) (h' : S'.IsTPP T' U') :
    (S ×ˢ S').IsTPP (T ×ˢ T') (U ×ˢ U') := by
  intro s hs s₁ hs₁ t ht t₁ ht₁ u hu u₁ hu₁ he
  obtain ⟨e₁, e₂, e₃⟩ := h s.1 hs.1 s₁.1 hs₁.1 t.1 ht.1 t₁.1 ht₁.1 u.1 hu.1 u₁.1 hu₁.1
    congr(($he).1)
  obtain ⟨e₁', e₂', e₃'⟩ := h' s.2 hs.2 s₁.2 hs₁.2 t.2 ht.2 t₁.2 ht₁.2 u.2 hu.2 u₁.2 hu₁.2
    congr(($he).2)
  exact ⟨Prod.ext e₁ e₁', Prod.ext e₂ e₂', Prod.ext e₃ e₃'⟩

/-- If `S`, `T`, `U` have the triple product property and `U` is nonempty, then
`(s, t) ↦ s⁻¹ t` is injective on `S × T`. -/
theorem IsTPP.injOn_inv_mul (h : S.IsTPP T U) (hU : U.Nonempty) :
    (S ×ˢ T).InjOn fun x => x.1⁻¹ * x.2 := by
  obtain ⟨u, hu⟩ := hU
  rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ (he : s⁻¹ * t = s'⁻¹ * t')
  have := h s hs s' hs' t' ht' t ht u hu u hu <| by
    rw [mul_inv_cancel, mul_one, ← mul_assoc, mul_assoc s', he]; group
  exact Prod.ext this.1.symm this.2.1

/-- If `S`, `T`, `U` have the triple product property and `u ≠ u'` lie in `U`, no translate
`s₁⁻¹ (u' u⁻¹) t₁` with `s₁ ∈ S`, `t₁ ∈ T` is of the form `s⁻¹ t` with `s ∈ S`, `t ∈ T`. -/
theorem IsTPP.inv_mul_mul_ne_inv_mul (h : S.IsTPP T U) {u u' : G} (hu : u ∈ U) (hu' : u' ∈ U)
    (hne : u' ≠ u) {s s₁ t t₁ : G} (hs : s ∈ S) (hs₁ : s₁ ∈ S) (ht : t ∈ T) (ht₁ : t₁ ∈ T) :
    s₁⁻¹ * (u' * u⁻¹) * t₁ ≠ s⁻¹ * t := by
  intro he
  refine hne (h s hs s₁ hs₁ t₁ ht₁ t ht u' hu' u hu ?_).2.2.symm
  rw [show t = s * (s₁⁻¹ * (u' * u⁻¹) * t₁) by rw [he]; group]
  group

/-- In an abelian group, if `S`, `T`, `U` have the triple product property, then the product map
`(s, t, u) ↦ s t u` is injective on `S × T × U`. -/
theorem IsTPP.injOn_mul_mul {G : Type*} [CommGroup G] {S T U : Set G} (h : S.IsTPP T U) :
    (S ×ˢ T ×ˢ U).InjOn fun x => x.1 * x.2.1 * x.2.2 := by
  rintro ⟨s, t, u⟩ ⟨hs, ht, hu⟩ ⟨s', t', u'⟩ ⟨hs', ht', hu'⟩ (he : s * t * u = s' * t' * u')
  have := h s' hs' s hs t' ht' t ht u' hu' u hu <| by
    rw [← mul_inv_eq_one.2 he]; simp only [mul_inv_rev]; ac_rfl
  rw [this.1, this.2.1, this.2.2]

end Set

namespace Subgroup

variable {G : Type*} [Group G]

/-- For subgroups, the triple product property says that `a b c = 1` with `a ∈ H₁`, `b ∈ H₂` and
`c ∈ H₃` forces `a = b = c = 1`: the right quotients of a subgroup are its elements. -/
theorem isTPP_coe_iff {H₁ H₂ H₃ : Subgroup G} :
    (H₁ : Set G).IsTPP H₂ H₃ ↔
      ∀ a ∈ H₁, ∀ b ∈ H₂, ∀ c ∈ H₃, a * b * c = 1 → a = 1 ∧ b = 1 ∧ c = 1 := by
  refine ⟨fun h a ha b hb c hc he => ?_, fun h s hs s' hs' t ht t' ht' u hu u' hu' he => ?_⟩
  · simpa using h 1 H₁.one_mem a ha 1 H₂.one_mem b hb 1 H₃.one_mem c hc (by simpa using he)
  · obtain ⟨e₁, e₂, e₃⟩ := h _ (H₁.mul_mem hs' (H₁.inv_mem hs)) _ (H₂.mul_mem ht' (H₂.inv_mem ht))
      _ (H₃.mul_mem hu' (H₃.inv_mem hu)) he
    exact ⟨mul_inv_eq_one.1 e₁, mul_inv_eq_one.1 e₂, mul_inv_eq_one.1 e₃⟩

end Subgroup

namespace Set.IsTPP

variable {G : Type*} [Group G] [Finite G] {S T U : Finset G}

/-- If finite subsets `S`, `T`, `U` of a finite group have the triple product property and `U` is
nonempty, then `|S| |T| ≤ |G|`, through the injective map `(s, t) ↦ s⁻¹ t`. -/
theorem card_mul_card_le (h : (S : Set G).IsTPP T U) (hU : U.Nonempty) :
    #S * #T ≤ Nat.card G := by
  have := Fintype.ofFinite G
  rw [← Finset.card_product, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (by simpa [Finset.coe_product] using h.injOn_inv_mul (by simpa using hU))

/-- If finite subsets `S`, `T`, `U` of a finite group have the triple product property and `U` has
at least two elements, then `|S| |T| < |G|`: besides the `|S| |T|` elements `s⁻¹ t`, the group
contains a translate `s₁⁻¹ (u' u⁻¹) t₁` by a nontrivial quotient of `U`, which is none of them. -/
theorem card_mul_card_lt (h : (S : Set G).IsTPP T U) (hU : 1 < #U) :
    #S * #T < Nat.card G := by
  have := Fintype.ofFinite G
  classical
  rw [Nat.card_eq_fintype_card]
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₁, hs₁⟩
  · simpa using Fintype.card_pos
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₁, ht₁⟩
  · simpa using Fintype.card_pos
  obtain ⟨u', hu', u, hu, hne⟩ := Finset.one_lt_card.1 hU
  have hx : s₁⁻¹ * (u' * u⁻¹) * t₁ ∈ (Finset.univ : Finset G) := Finset.mem_univ _
  rw [← Finset.card_product, ← Finset.card_univ, ← Finset.card_erase_add_one hx,
    Nat.lt_add_one_iff]
  refine Finset.card_le_card_of_injOn (fun x => x.1⁻¹ * x.2) (fun x hx' => ?_)
    (by simpa [Finset.coe_product] using h.injOn_inv_mul ⟨u, Finset.mem_coe.2 hu⟩)
  obtain ⟨hs, ht⟩ := Finset.mem_product.1 hx'
  exact Finset.mem_erase.2
    ⟨(h.inv_mul_mul_ne_inv_mul hu hu' hne hs hs₁ ht ht₁).symm, Finset.mem_univ _⟩

/-- If finite subsets `S`, `T`, `U` of a finite abelian group have the triple product property,
then `|S| |T| |U| ≤ |G|`, through the injective map `(s, t, u) ↦ s t u`. -/
theorem card_mul_card_mul_card_le {G : Type*} [CommGroup G] [Finite G] {S T U : Finset G}
    (h : (S : Set G).IsTPP T U) : #S * #T * #U ≤ Nat.card G := by
  have := Fintype.ofFinite G
  rw [mul_assoc, ← Finset.card_product, ← Finset.card_product, Nat.card_eq_fintype_card,
    ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (by simpa [Finset.coe_product] using h.injOn_mul_mul)

end Set.IsTPP

namespace TauCeti

/-- A group `G` *realizes* `⟨n, m, p⟩` when it has finite subsets of sizes `n`, `m` and `p` with
the triple product property. This is the hypothesis under which Cohn and Umans carry out the
multiplication of `n × m` by `m × p` matrices in the group algebra of `G`. -/
def Realizes (G : Type*) [Group G] (n m p : ℕ) : Prop :=
  ∃ S T U : Finset G, #S = n ∧ #T = m ∧ #U = p ∧ (S : Set G).IsTPP T U

variable {G H : Type*} [Group G] [Group H] {n m p n' m' p' : ℕ}

/-- The defining property of `TauCeti.Realizes`, for use where the definition is not unfolded. -/
theorem realizes_iff : Realizes G n m p ↔
    ∃ S T U : Finset G, #S = n ∧ #T = m ∧ #U = p ∧ (S : Set G).IsTPP T U :=
  Iff.rfl

/-- A group `G` realizes `⟨|G|, 1, 1⟩`: through `G`, `{1}` and `{1}` when `G` is finite, and
through `∅`, `{1}` and `{1}` when it is infinite, as `Nat.card G = 0` then. -/
theorem realizes_natCard_one_one : Realizes G (Nat.card G) 1 1 := by
  cases finite_or_infinite G
  swap
  · refine ⟨∅, {1}, {1}, by simp, card_singleton _, card_singleton _, ?_⟩
    simp [Set.isTPP_iff]
  have := Fintype.ofFinite G
  refine ⟨univ, {1}, {1}, by simp [Nat.card_eq_fintype_card], card_singleton _,
    card_singleton _, ?_⟩
  intro s _ s' _ t ht t' ht' u hu u' hu'
  simp only [coe_singleton, Set.mem_singleton_iff] at ht ht' hu hu'
  subst ht ht' hu hu'
  simp [mul_inv_eq_one]

/-- The symmetric group on three letters realizes `⟨2, 2, 2⟩`, through its three subgroups of
order `2`. As `2 · 2 · 2 > 6`, the bound `n m p ≤ |G|` of abelian groups fails for it. -/
theorem realizes_perm_fin_three : Realizes (Equiv.Perm (Fin 3)) 2 2 2 := by
  refine ⟨{1, Equiv.swap 0 1}, {1, Equiv.swap 1 2}, {1, Equiv.swap 0 2}, by decide, by decide,
    by decide, ?_⟩
  simp only [Set.isTPP_iff, mem_coe]
  decide

namespace Realizes

/-- Realizations are invariant under rotating the sizes: if `G` realizes `⟨n, m, p⟩`, it realizes
`⟨m, p, n⟩`. -/
theorem rotate (h : Realizes G n m p) : Realizes G m p n := by
  obtain ⟨S, T, U, hS, hT, hU, h⟩ := h
  exact ⟨T, U, S, hT, hU, hS, h.rotate⟩

/-- Realizations are invariant under reversing the sizes: if `G` realizes `⟨n, m, p⟩`, it
realizes `⟨p, m, n⟩`. With `Realizes.rotate`, this gives every permutation of `⟨n, m, p⟩`. -/
theorem reverse (h : Realizes G n m p) : Realizes G p m n := by
  obtain ⟨S, T, U, hS, hT, hU, h⟩ := h
  exact ⟨U, T, S, hU, hT, hS, h.reverse⟩

/-- If `G` realizes `⟨n, m, p⟩` and `H` realizes `⟨n', m', p'⟩`, then `G × H` realizes
`⟨n n', m m', p p'⟩`. -/
theorem prod (h : Realizes G n m p) (h' : Realizes H n' m' p') :
    Realizes (G × H) (n * n') (m * m') (p * p') := by
  obtain ⟨S, T, U, hS, hT, hU, h⟩ := h
  obtain ⟨S', T', U', hS', hT', hU', h'⟩ := h'
  exact ⟨S ×ˢ S', T ×ˢ T', U ×ˢ U', by rw [card_product, hS, hS'],
    by rw [card_product, hT, hT'], by rw [card_product, hU, hU'],
    by simpa [coe_product] using h.prod h'⟩

/-- If a finite group `G` realizes `⟨n, m, p⟩` with `n m p > 1`, then `(n m p)² < |G|³`. Each
of `n m`, `m p` and `p n` is at most `|G|`, and strictly less when the third size is at least
`2`, which happens for one of them. -/
theorem sq_lt_natCard_pow_three [Finite G] (h : Realizes G n m p) (hnmp : 1 < n * m * p) :
    (n * m * p) ^ 2 < Nat.card G ^ 3 := by
  obtain ⟨S, T, U, rfl, rfl, rfl, h⟩ := h
  have hS : S.Nonempty := card_pos.1 <| Nat.pos_of_ne_zero fun h0 => by simp [h0] at hnmp
  have hT : T.Nonempty := card_pos.1 <| Nat.pos_of_ne_zero fun h0 => by simp [h0] at hnmp
  have hU : U.Nonempty := card_pos.1 <| Nat.pos_of_ne_zero fun h0 => by simp [h0] at hnmp
  have h₁ := h.card_mul_card_le hU
  have h₂ := h.rotate.card_mul_card_le hS
  have h₃ := h.rotate.rotate.card_mul_card_le hT
  have h₁' := fun hp => h.card_mul_card_lt (U := U) hp
  have h₂' := fun hn => h.rotate.card_mul_card_lt (U := S) hn
  have h₃' := fun hm => h.rotate.rotate.card_mul_card_lt (U := T) hm
  have hn := card_pos.2 hS
  have hm := card_pos.2 hT
  have hp := card_pos.2 hU
  rw [show (#S * #T * #U) ^ 2 = (#S * #T) * (#T * #U) * (#U * #S) by ring, pow_three,
    ← mul_assoc]
  rcases Nat.lt_or_ge 1 #U with hU₂ | hU₂
  · nlinarith [h₁' hU₂, Nat.mul_le_mul h₂ h₃, Nat.mul_pos (Nat.mul_pos hm hp)
      (Nat.mul_pos hp hn)]
  rcases Nat.lt_or_ge 1 #S with hS₂ | hS₂
  · nlinarith [h₂' hS₂, Nat.mul_le_mul h₁ h₃, Nat.mul_pos (Nat.mul_pos hn hm)
      (Nat.mul_pos hp hn)]
  have hT₂ : 1 < #T := by
    by_contra hT₂
    exact hnmp.ne (by rw [show #S = 1 by omega, show #T = 1 by omega, show #U = 1 by omega])
  nlinarith [h₃' hT₂, Nat.mul_le_mul h₁ h₂, Nat.mul_pos (Nat.mul_pos hn hm) (Nat.mul_pos hm hp)]

/-- If a finite abelian group `G` realizes `⟨n, m, p⟩`, then `n m p ≤ |G|`. -/
theorem le_natCard {G : Type*} [CommGroup G] [Finite G] (h : Realizes G n m p) :
    n * m * p ≤ Nat.card G := by
  obtain ⟨S, T, U, rfl, rfl, rfl, h⟩ := h
  exact h.card_mul_card_mul_card_le

end Realizes

section Normal

variable (N : Subgroup G) [N.Normal]

/-- An element of `N` maps to `1` in `G ⧸ N`. -/
private theorem mk_coe_eq_one (a : N) : ((a : G) : G ⧸ N) = 1 :=
  (QuotientGroup.eq_one_iff (a : G)).2 a.property

/-- An element `a x.out` with `a ∈ N` maps to `x` in `G ⧸ N`. -/
private theorem mk_coe_mul_out (a : N) (x : G ⧸ N) :
    (((a : G) * x.out : G) : G ⧸ N) = x := by
  rw [QuotientGroup.mk_mul, mk_coe_eq_one, one_mul, QuotientGroup.out_eq']

/-- The products `a x.out` with `a ∈ S` and `x ∈ T`: a subset of `G` of size `|S| |T|`, as an
element of `G` determines its class modulo `N` and then its factor in `N`. -/
private noncomputable def liftSet (S : Finset N) (T : Finset (G ⧸ N)) : Finset G := by
  classical exact (S ×ˢ T).image fun x => (x.1 : G) * x.2.out

omit [N.Normal] in
private theorem mem_liftSet {S : Finset N} {T : Finset (G ⧸ N)} {g : G} :
    g ∈ liftSet N S T ↔ ∃ a ∈ S, ∃ x ∈ T, (a : G) * x.out = g := by
  classical
  simp [liftSet, and_assoc]

private theorem card_liftSet (S : Finset N) (T : Finset (G ⧸ N)) :
    #(liftSet N S T) = #S * #T := by
  classical
  rw [liftSet, card_image_of_injOn, card_product]
  rintro ⟨a, x⟩ - ⟨b, y⟩ - (he : (a : G) * x.out = b * y.out)
  have hxy : x = y := by rw [← mk_coe_mul_out N a x, he, mk_coe_mul_out]
  subst hxy
  exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl

end Normal

/-- Cohn and Umans' extension lemma: if a normal subgroup `N` of `G` realizes `⟨n, m, p⟩` and the
quotient `G ⧸ N` realizes `⟨n', m', p'⟩`, then `G` realizes `⟨n n', m m', p p'⟩`. The sets are the
products of the sets of `N` with representatives of the sets of `G ⧸ N`. -/
theorem realizes_of_normal (N : Subgroup G) [N.Normal] (h : Realizes N n m p)
    (h' : Realizes (G ⧸ N) n' m' p') : Realizes G (n * n') (m * m') (p * p') := by
  obtain ⟨S₁, S₂, S₃, rfl, rfl, rfl, h⟩ := h
  obtain ⟨T₁, T₂, T₃, rfl, rfl, rfl, h'⟩ := h'
  refine ⟨liftSet N S₁ T₁, liftSet N S₂ T₂, liftSet N S₃ T₃, card_liftSet N _ _,
    card_liftSet N _ _, card_liftSet N _ _, ?_⟩
  intro g₁ hg₁ g₁' hg₁' g₂ hg₂ g₂' hg₂' g₃ hg₃ g₃' hg₃' he
  obtain ⟨a, ha, x, hx, rfl⟩ := mem_liftSet N |>.1 (mem_coe.1 hg₁)
  obtain ⟨a', ha', x', hx', rfl⟩ := mem_liftSet N |>.1 (mem_coe.1 hg₁')
  obtain ⟨b, hb, y, hy, rfl⟩ := mem_liftSet N |>.1 (mem_coe.1 hg₂)
  obtain ⟨b', hb', y', hy', rfl⟩ := mem_liftSet N |>.1 (mem_coe.1 hg₂')
  obtain ⟨c, hc, z, hz, rfl⟩ := mem_liftSet N |>.1 (mem_coe.1 hg₃)
  obtain ⟨c', hc', z', hz', rfl⟩ := mem_liftSet N |>.1 (mem_coe.1 hg₃')
  -- Reducing modulo `N` gives the equation of `G ⧸ N`, so the representatives agree.
  obtain ⟨rfl, rfl, rfl⟩ := h' x hx x' hx' y hy y' hy' z hz z' hz' <| by
    simpa only [map_mul, map_inv, QuotientGroup.mk'_apply, mk_coe_eq_one, QuotientGroup.out_eq',
      one_mul, map_one]
      using congrArg (QuotientGroup.mk' N) he
  -- The equation is then one of `N`, so the factors in `N` agree.
  obtain ⟨rfl, rfl, rfl⟩ := h a ha a' ha' b hb b' hb' c hc c' hc' <| Subtype.ext <| by
    push_cast; rw [← he]; group
  exact ⟨rfl, rfl, rfl⟩

end TauCeti
