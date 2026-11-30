/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.GroupTheory.Complement.Conjugacy

/-!
# Conjugacy in the generator coset of a coprime cyclic action

Let a group `S` act on a group `X` by automorphisms, form `X ⋊ S` as
`X ⋊[MulDistribMulAction.toMulAut S X] S`, and let `C = FixedPoints.subgroup S X` be the fixed-point
subgroup. Let `a` generate `S`. This file describes the conjugacy classes and centralizers in the
coset of `inr a` modulo the normal factor `inl X`.

* For finite `X` and `S` of coprime orders, the power `g ^ Nat.card X` of an element `g` of the
  coset has the order of `S` and so generates a complement of `inl X`. Conjugacy of coprime
  complements, `Subgroup.IsComplement'.exists_mem_conj_smul_eq_of_isSolvable_quotient`, conjugates
  this complement onto `inr S` by an element of `inl X`, and the same conjugator moves `g` to a
  representative `inr a * inl t` with `t ∈ C`.
* For `t ∈ C` of order prime to the order of `a`, a power of `inr a * inl t` recovers `inr a`.
  Hence anything semiconjugating two such representatives commutes with `inr a` and has normal
  coordinate in `C`. So `inr a * inl t₁` and `inr a * inl t₂` are conjugate in `X ⋊ S` exactly when
  `t₁` and `t₂` are conjugate in `C`, and the centralizer of `inr a * inl t` is the pointwise
  product of `inr S` with the image under `inl` of the centralizer of `t` in `C`.

## Main results

* `SemidirectProduct.exists_conj_inr_mul_inl_fixed_of_coprime`: every element of the coset of a
  generator is conjugate by an element of the normal factor to `inr a * inl t` with `t ∈ C`.
* `SemidirectProduct.semiconjBy_inr_mul_inl_iff_of_coprime`: semiconjugacy between two such
  representatives, in coordinates.
* `TauCeti.isConj_inr_mul_inl_iff_of_coprime`: two such representatives are conjugate exactly when
  their normal coordinates are conjugate in `C`.
* `TauCeti.mem_centralizer_singleton_inr_mul_inl_iff_of_coprime` and
  `TauCeti.centralizer_singleton_inr_mul_inl_eq_of_coprime`: the centralizer of such a
  representative.

## References

* G. Glauberman, [*Correspondences of characters for relatively prime operator groups*]
  [glauberman1968], Canadian Journal of Mathematics 20 (1968), Lemma 2, p. 1471.

[glauberman1968]: https://doi.org/10.4153/CJM-1968-148-X
-/

public section

open Subgroup
open scoped Pointwise

namespace SemidirectProduct

variable {X S : Type*} [Group X] [Group S] [MulDistribMulAction S X] {a : S}

/-- An element commuting with a power of `x` of exponent prime to the order of `x` commutes
with `x`. -/
private theorem commute_of_commute_pow_of_coprime {G : Type*} [Group G] {g x : G} {n : ℕ}
    (hn : n.Coprime (orderOf x)) (h : Commute g (x ^ n)) : Commute g x := by
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hn
  exact hk ▸ h.pow_right k

/-- If `a` generates `S`, an element commuting with `inr a` has normal coordinate fixed by `S`. -/
private theorem left_mem_fixedPoints_of_commute_inr
    {g : X ⋊[MulDistribMulAction.toMulAut S X] S} (ha : zpowers a = ⊤) (h : Commute g (inr a)) :
    g.left ∈ FixedPoints.subgroup S X := by
  rw [FixedPoints.mem_subgroup]
  intro s
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (ha ▸ mem_top s)
  have hk := h.zpow_right k
  rw [← map_zpow] at hk
  simpa using (commute_inr_iff.mp hk).1

/-- Let `a` generate `S`, and let `t₁, t₂ ∈ C` have orders whose product is prime to the order of
`a`. Then `g` semiconjugates `inr a * inl t₁` to `inr a * inl t₂` exactly when its normal coordinate
lies in `C` and semiconjugates `t₁` to `t₂`. -/
theorem semiconjBy_inr_mul_inl_iff_of_coprime (g : X ⋊[MulDistribMulAction.toMulAut S X] S)
    {t₁ t₂ : FixedPoints.subgroup S X} (ha : zpowers a = ⊤)
    (hcop : Nat.Coprime (orderOf t₁ * orderOf t₂) (orderOf a)) :
    SemiconjBy g (inr a * inl (t₁ : X)) (inr a * inl (t₂ : X)) ↔
      g.left ∈ FixedPoints.subgroup S X ∧ SemiconjBy g.left t₁ t₂ := by
  have ht₁ := (FixedPoints.mem_subgroup S X _).mp t₁.property
  have ht₂ := (FixedPoints.mem_subgroup S X _).mp t₂.property
  constructor
  · intro hg
    have hpow := hg.pow_right (orderOf t₁ * orderOf t₂)
    rw [inr_mul_inl_pow (by simpa using ht₁ a), inr_mul_inl_pow (by simpa using ht₂ a),
      ← Subgroup.coe_pow, ← Subgroup.coe_pow, orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_right _ _),
      orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_left _ _), OneMemClass.coe_one, map_one, mul_one,
      map_pow] at hpow
    have hf := left_mem_fixedPoints_of_commute_inr ha
      (commute_of_commute_pow_of_coprime (by rwa [orderOf_injective _ inr_injective]) hpow)
    have hf' := (FixedPoints.mem_subgroup S X _).mp hf
    refine ⟨hf, ?_⟩
    have h := congrArg SemidirectProduct.left hg.eq
    rw [SemiconjBy]
    simpa [ht₁, ht₂, hf'] using h
  · rintro ⟨hf, hg⟩
    have hf' := (FixedPoints.mem_subgroup S X _).mp hf
    have hS : Commute g.right a :=
      mem_centralizer_singleton_iff.mp (zpowers_le_centralizer_singleton a (ha ▸ mem_top g.right))
    ext
    · simpa [ht₁, ht₂, hf'] using hg.eq
    · simpa using hS.eq

/-- For `g` in the coset of a generator `a` of `S`, the power `g ^ Nat.card X` has the order of
`S` when `X` and `S` have coprime orders. -/
private theorem natCard_zpowers_pow_natCard {g : X ⋊[MulDistribMulAction.toMulAut S X] S}
    (hg : rightHom g = a) (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) :
    Nat.card (zpowers (g ^ Nat.card X)) = Nat.card S := by
  have hS : orderOf a = Nat.card S := orderOf_eq_card_of_zpowers_eq_top ha
  rw [Nat.card_zpowers]
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← card]
    exact pow_card_eq_one'
  · have h := orderOf_map_dvd rightHom (g ^ Nat.card X)
    rwa [map_pow, hg, Nat.Coprime.orderOf_pow (by rw [hS]; exact hcop.symm), hS] at h

/-- For finite `X` and `S` of coprime orders and `g` in the coset of a generator `a` of `S`, an
element of the normal factor conjugates `g ^ Nat.card X` to `inr (a ^ Nat.card X)`. -/
private theorem exists_conj_pow_natCard_eq_inr_pow_natCard [Finite X] [Finite S]
    {g : X ⋊[MulDistribMulAction.toMulAut S X] S} (hg : rightHom g = a) (ha : zpowers a = ⊤)
    (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) :
    ∃ z : X, inl z * g ^ Nat.card X * (inl z)⁻¹ = inr (a ^ Nat.card X) := by
  let N := (rightHom : X ⋊[MulDistribMulAction.toMulAut S X] S →* S).ker
  let A := (inr : S →* X ⋊[MulDistribMulAction.toMulAut S X] S).range
  have hK : N.IsComplement' (zpowers (g ^ Nat.card X)) :=
    isComplement'_ker_rightHom_of_natCard (natCard_zpowers_pow_natCard hg ha hcop) hcop
  have hA : N.IsComplement' A := isComplement'_ker_rightHom_of_natCard
    (Nat.card_congr (MonoidHom.ofInjective inr_injective).toEquiv).symm hcop
  have hN : Nat.Coprime (Nat.card N) N.index := by
    rwa [natCard_ker_rightHom, index_ker_rightHom]
  let _ : IsCyclic S := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, ha⟩
  let _ : CommGroup S := IsCyclic.commGroup
  let e : (X ⋊[MulDistribMulAction.toMulAut S X] S) ⧸ N ≃* S :=
    QuotientGroup.quotientKerEquivOfSurjective _ rightHom_surjective
  let _ : Group.IsSolvable ((X ⋊[MulDistribMulAction.toMulAut S X] S) ⧸ N) :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨z, hz, hconj⟩ := hK.exists_mem_conj_smul_eq_of_isSolvable_quotient hN hA
  have hz₀ : rightHom z = 1 := MonoidHom.mem_ker.mp hz
  have hzA : z * g ^ Nat.card X * z⁻¹ ∈ A := by
    rw [← hconj, mem_smul_pointwise_iff_exists]
    exact ⟨g ^ Nat.card X, mem_zpowers _, by rw [MulAut.smul_def, MulAut.conj_apply]⟩
  obtain ⟨s, hs⟩ := MonoidHom.mem_range.mp hzA
  have hs₀ : s = a ^ Nat.card X := by
    simpa only [rightHom_inr, map_mul, map_inv, map_pow, hg, hz₀, inv_one, one_mul, mul_one]
      using congrArg (rightHom : X ⋊[MulDistribMulAction.toMulAut S X] S →* S) hs
  have hzl : inl z.left = z := SemidirectProduct.ext (left_inl _) (by simpa using hz₀.symm)
  exact ⟨z.left, by rw [hzl, ← hs, hs₀]⟩

/-- The finite case of `SemidirectProduct.exists_conj_inr_mul_inl_fixed_of_coprime`. -/
private theorem exists_conj_inr_mul_inl_fixed_of_finite [Finite X] [Finite S]
    (g : X ⋊[MulDistribMulAction.toMulAut S X] S) (hg : rightHom g = a) (ha : zpowers a = ⊤)
    (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) :
    ∃ (z : X) (t : FixedPoints.subgroup S X), inl z * g * (inl z)⁻¹ = inr a * inl (t : X) := by
  obtain ⟨z, hz⟩ := exists_conj_pow_natCard_eq_inr_pow_natCard hg ha hcop
  obtain ⟨h, hh⟩ : ∃ h, h = inl z * g * (inl z)⁻¹ := ⟨_, rfl⟩
  have hc : Commute h (inr a ^ Nat.card X) := by
    rw [← map_pow, ← hz, hh, ← conj_pow]
    exact Commute.self_pow _ _
  have hn : (Nat.card X).Coprime (orderOf (inr a : X ⋊[MulDistribMulAction.toMulAut S X] S)) := by
    rwa [orderOf_injective _ inr_injective, orderOf_eq_card_of_zpowers_eq_top ha]
  have ht := left_mem_fixedPoints_of_commute_inr ha (commute_of_commute_pow_of_coprime hn hc)
  refine ⟨z, ⟨h.left, ht⟩, ?_⟩
  have ht' := (FixedPoints.mem_subgroup S X _).mp ht
  rw [← hh]
  ext
  · simp [ht']
  · simpa [hh] using hg

/-- Let `a` generate `S` with `X` and `S` of coprime orders. Every element `g` of the coset of
`inr a` modulo `inl X` is conjugate by an element of `inl X` to `inr a * inl t` with `t ∈ C`. -/
theorem exists_conj_inr_mul_inl_fixed_of_coprime (g : X ⋊[MulDistribMulAction.toMulAut S X] S)
    (hg : rightHom g = a) (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) :
    ∃ (z : X) (t : FixedPoints.subgroup S X), inl z * g * (inl z)⁻¹ = inr a * inl (t : X) := by
  rcases finite_or_infinite S with hS | hS
  · rcases finite_or_infinite X with hX | hX
    · exact exists_conj_inr_mul_inl_fixed_of_finite g hg ha hcop
    -- An infinite `X` forces `S` to be trivial, so every normal coordinate is fixed.
    rw [Nat.card_eq_zero_of_infinite, Nat.coprime_zero_left] at hcop
    have : Subsingleton S := (Nat.card_eq_one_iff_unique.mp hcop).1
    refine ⟨1, ⟨g.left, (FixedPoints.mem_subgroup S X _).mpr fun s ↦ by
      rw [Subsingleton.elim s 1, one_smul]⟩, ?_⟩
    ext <;> simp [Subsingleton.elim a 1, Subsingleton.elim g.right 1]
  -- An infinite `S` forces `X` to be trivial, so the coset is the single element `inr a`.
  rw [Nat.card_eq_zero_of_infinite (α := S), Nat.coprime_zero_right] at hcop
  have : Subsingleton X := (Nat.card_eq_one_iff_unique.mp hcop).1
  refine ⟨1, 1, ?_⟩
  ext
  · exact Subsingleton.elim _ _
  · simpa using hg

end SemidirectProduct

namespace TauCeti

open SemidirectProduct

variable {X S : Type*} [Group X] [Group S] [MulDistribMulAction S X] {a : S}

/-- Let `a` generate `S`, and let `t₁, t₂ ∈ C` have orders whose product is prime to the order of
`a`. Then `inr a * inl t₁` and `inr a * inl t₂` are conjugate in `X ⋊ S` exactly when `t₁` and `t₂`
are conjugate in `C`. -/
theorem isConj_inr_mul_inl_iff_of_coprime {t₁ t₂ : FixedPoints.subgroup S X}
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (orderOf t₁ * orderOf t₂) (orderOf a)) :
    IsConj (inr a * inl (t₁ : X) : X ⋊[MulDistribMulAction.toMulAut S X] S) (inr a * inl (t₂ : X)) ↔
      IsConj t₁ t₂ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hf, hc⟩ :=
      (semiconjBy_inr_mul_inl_iff_of_coprime (g : X ⋊[MulDistribMulAction.toMulAut S X] S) ha
        hcop).1 hg
    exact ⟨toUnits ⟨_, hf⟩, Subtype.ext hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨toUnits (inl ((c : FixedPoints.subgroup S X) : X)),
      (semiconjBy_inr_mul_inl_iff_of_coprime _ ha hcop).2
        ⟨by simp, congrArg Subtype.val hc⟩⟩

/-- Let `a` generate `S`, and let `t ∈ C` have order prime to the order of `a`. Then `g` centralizes
the representative `inr a * inl t` exactly when its normal coordinate lies in `C` and commutes with
`t`; its acting coordinate is arbitrary. -/
theorem mem_centralizer_singleton_inr_mul_inl_iff_of_coprime {t : FixedPoints.subgroup S X}
    {g : X ⋊[MulDistribMulAction.toMulAut S X] S} (ha : zpowers a = ⊤)
    (hcop : Nat.Coprime (orderOf t) (orderOf a)) :
    g ∈ centralizer {inr a * inl (t : X)} ↔
      g.left ∈ FixedPoints.subgroup S X ∧ Commute g.left t := by
  rw [mem_centralizer_singleton_iff]
  exact semiconjBy_inr_mul_inl_iff_of_coprime g ha (Nat.coprime_mul_iff_left.mpr ⟨hcop, hcop⟩)

/-- Let `a` generate `S`, and let `t ∈ C` have order prime to the order of `a`. Then the centralizer
of the representative `inr a * inl t` is the pointwise product of subsets of `X ⋊ S` of the image of
`inr` with the image under `inl` of the centralizer of `t` in `C`. -/
theorem centralizer_singleton_inr_mul_inl_eq_of_coprime {t : FixedPoints.subgroup S X}
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (orderOf t) (orderOf a)) :
    (centralizer ({inr a * inl (t : X)} : Set (X ⋊[MulDistribMulAction.toMulAut S X] S)) :
      Set (X ⋊[MulDistribMulAction.toMulAut S X] S)) =
      Set.range inr *
        ((centralizer {t}).map ((inl : X →* X ⋊[MulDistribMulAction.toMulAut S X] S).comp
          (FixedPoints.subgroup S X).subtype) : Set (X ⋊[MulDistribMulAction.toMulAut S X] S)) := by
  ext g
  rw [SetLike.mem_coe, mem_centralizer_singleton_inr_mul_inl_iff_of_coprime ha hcop]
  constructor
  · rintro ⟨hg, hcomm⟩
    have hg' := (FixedPoints.mem_subgroup S X _).mp hg
    refine ⟨inr g.right, ⟨g.right, rfl⟩, inl g.left,
      ⟨⟨g.left, hg⟩, mem_centralizer_singleton_iff.mpr (Subtype.ext hcomm.eq), rfl⟩, ?_⟩
    ext <;> simp [hg']
  · intro hg
    obtain ⟨_, ⟨s, rfl⟩, _, hy, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    have hx' := (FixedPoints.mem_subgroup S X _).mp x.property
    simpa [hx'] using And.intro x.property (mem_centralizer_singleton_iff.mp hx)

end TauCeti
