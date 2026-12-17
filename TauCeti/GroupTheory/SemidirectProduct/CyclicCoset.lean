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
import TauCeti.GroupTheory.OrderOfElement.Commute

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
* Together, these say that each element of the coset is `inl z * (inr a * inl t) * (inl z)⁻¹` for
  exactly `|C|` pairs `(z, t) ∈ X × C`. So the sum over the coset of a function invariant under
  conjugation by `inl X` is `|X : C|` times its sum over the representatives `inr a * inl t`.

## Main results

* `SemidirectProduct.exists_conj_inr_mul_inl_fixed_of_coprime`: every element of the coset of a
  generator is conjugate by an element of the normal factor to `inr a * inl t` with `t ∈ C`.
* `SemidirectProduct.semiconjBy_inr_mul_inl_iff_of_coprime`: semiconjugacy between two such
  representatives, in coordinates.
* `TauCeti.isConj_inr_mul_inl_iff_of_coprime`: two such representatives are conjugate exactly when
  their normal coordinates are conjugate in `C`.
* `TauCeti.mem_centralizer_singleton_inr_mul_inl_iff_of_coprime` and
  `TauCeti.coe_centralizer_singleton_inr_mul_inl_eq_of_coprime`: the centralizer of such a
  representative, as a set.
* `TauCeti.natCard_nsmul_sum_inr_mul_inl_eq_of_coprime`: a function invariant under conjugation by
  `inl X` has `|C| ∑_{g ∈ X} F (inr a * inl g) = |X| ∑_{t ∈ C} F (inr a * inl t)`.
* `Subgroup.natCard_nsmul_sum_mul_eq_of_coprime`: the same sum formula inside an ambient group, for
  the coset `a * N` of a finite subgroup `N` normalized by an element `a` of coprime order.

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
    have hpow : Commute g (inr a ^ (orderOf t₁ * orderOf t₂)) := by
      have h := hg.pow_right (orderOf t₁ * orderOf t₂)
      rwa [inr_mul_inl_pow_of_pow_eq_one (by simpa using ht₁ a)
          (orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_coe]; exact dvd_mul_right _ _)),
        inr_mul_inl_pow_of_pow_eq_one (by simpa using ht₂ a)
          (orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_coe]; exact dvd_mul_left _ _)),
        map_pow] at h
    have hf := left_mem_fixedPoints_of_commute_inr ha <|
      (TauCeti.commute_pow_right_iff_of_coprime
        (by rwa [orderOf_injective _ inr_injective])).mp hpow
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
    isComplement'_ker_rightHom_of_card_eq (natCard_zpowers_pow_natCard hg ha hcop) hcop
  have hA : N.IsComplement' A := isComplement'_ker_rightHom_range_inr
  have hN : Nat.Coprime (Nat.card N) N.index := coprime_card_index_ker_rightHom hcop.symm
  -- A cyclic acting group is solvable, so the quotient by `N` is solvable.
  have : IsCyclic S := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, ha⟩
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
  have ht :=
    left_mem_fixedPoints_of_commute_inr ha ((TauCeti.commute_pow_right_iff_of_coprime hn).mp hc)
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
    exact ⟨toUnits ⟨_, hf⟩, Subtype.ext (by simpa [SemiconjBy] using hc)⟩
  · rintro ⟨c, hc⟩
    exact ⟨toUnits (inl ((c : FixedPoints.subgroup S X) : X)),
      (semiconjBy_inr_mul_inl_iff_of_coprime _ ha hcop).2
        ⟨by simp, by simpa [SemiconjBy] using congrArg Subtype.val hc⟩⟩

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
theorem coe_centralizer_singleton_inr_mul_inl_eq_of_coprime {t : FixedPoints.subgroup S X}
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
      ⟨⟨g.left, hg⟩, mem_centralizer_singleton_iff.mpr (Subtype.ext (by simpa using hcomm.eq)),
        rfl⟩, ?_⟩
    ext <;> simp [hg']
  · intro hg
    obtain ⟨_, ⟨s, rfl⟩, _, hy, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    have hx' := (FixedPoints.mem_subgroup S X _).mp x.property
    simpa [hx'] using And.intro x.property (mem_centralizer_singleton_iff.mp hx)

/-- Elements of `C` have orders prime to that of `a` when `X` and `S` have coprime orders. -/
private theorem coprime_orderOf_mul_orderOf_of_coprime
    (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) (t₁ t₂ : FixedPoints.subgroup S X) :
    Nat.Coprime (orderOf t₁ * orderOf t₂) (orderOf a) := by
  have hdvd (t : FixedPoints.subgroup S X) : orderOf t ∣ Nat.card X :=
    (orderOf_dvd_natCard t).trans (card_subgroup_dvd_card _)
  have ha := Nat.Coprime.coprime_dvd_right (orderOf_dvd_natCard a) hcop
  exact Nat.coprime_mul_iff_left.2 ⟨ha.coprime_dvd_left (hdvd t₁), ha.coprime_dvd_left (hdvd t₂)⟩

/-- If `inl z₀` conjugates `inr a * inl g` to `inr a * inl t₀` with `t₀ ∈ C`, then for every
`c ∈ C`, `inl (z₀⁻¹ * c)` conjugates `inr a * inl (c⁻¹ * t₀ * c)` back to `inr a * inl g`. -/
private theorem conj_inr_mul_inl_conj_eq {z₀ g : X} {t₀ : FixedPoints.subgroup S X}
    (h₀ : inl z₀ * (inr a * inl g) * (inl z₀)⁻¹ =
      (inr a * inl (t₀ : X) : X ⋊[MulDistribMulAction.toMulAut S X] S))
    (c : FixedPoints.subgroup S X) :
    inl (z₀⁻¹ * c) * (inr a * inl ((c⁻¹ * t₀ * c : FixedPoints.subgroup S X) : X)) *
      (inl (z₀⁻¹ * c))⁻¹ = (inr a * inl g : X ⋊[MulDistribMulAction.toMulAut S X] S) := by
  have hc := (commute_inr_inl_of_mem_fixedPoints a c.property).symm
  have hg : (inr a * inl g : X ⋊[MulDistribMulAction.toMulAut S X] S) =
      (inl z₀)⁻¹ * (inr a * inl (t₀ : X)) * inl z₀ := by
    rw [← h₀]
    group
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hg, mul_assoc, hc.left_comm]
  group

/-- If `inl z` conjugates `inr a * inl t` to `inr a * inl g` and `inl z₀` conjugates the latter to
`inr a * inl t₀`, with `t, t₀ ∈ C`, then `z₀ * z ∈ C` conjugates `t` to `t₀`. -/
private theorem exists_mem_fixedPoints_conj_eq
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) {z z₀ g : X}
    {t t₀ : FixedPoints.subgroup S X}
    (h : inl z * (inr a * inl (t : X)) * (inl z)⁻¹ =
      (inr a * inl g : X ⋊[MulDistribMulAction.toMulAut S X] S))
    (h₀ : inl z₀ * (inr a * inl g) * (inl z₀)⁻¹ =
      (inr a * inl (t₀ : X) : X ⋊[MulDistribMulAction.toMulAut S X] S)) :
    ∃ hc : z₀ * z ∈ FixedPoints.subgroup S X,
      (⟨z₀ * z, hc⟩ : FixedPoints.subgroup S X)⁻¹ * t₀ * ⟨z₀ * z, hc⟩ = t := by
  have hsc : SemiconjBy (inl (z₀ * z) : X ⋊[MulDistribMulAction.toMulAut S X] S)
      (inr a * inl (t : X)) (inr a * inl (t₀ : X)) := by
    rw [SemiconjBy, ← h₀, ← h, map_mul]
    group
  obtain ⟨hC, hct⟩ := (semiconjBy_inr_mul_inl_iff_of_coprime _ ha
    (coprime_orderOf_mul_orderOf_of_coprime hcop t t₀)).1 hsc
  refine ⟨by simpa using hC, Subtype.ext ?_⟩
  simp only [left_inl] at hct
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [mul_assoc, ← hct.eq, inv_mul_cancel_left]

/-- **Sums over the generator coset.** Let `a` generate `S`, with `X` and `S` finite of coprime
orders, and let `F` be a function on `X ⋊ S` invariant under conjugation by `inl X`. Then
`|C| ∑_{g ∈ X} F (inr a * inl g) = |X| ∑_{t ∈ C} F (inr a * inl t)`: each element of the coset is
conjugate to some `inr a * inl t` with `t ∈ C`, and the conjugacy class of `inr a * inl t` under
`inl X` has `|X : C|` times as many elements as the class of `t` in `C`. -/
theorem natCard_nsmul_sum_inr_mul_inl_eq_of_coprime [Fintype X]
    [Fintype (FixedPoints.subgroup S X)] {M : Type*} [AddCommMonoid M]
    {F : X ⋊[MulDistribMulAction.toMulAut S X] S → M}
    (hF : ∀ (z : X) (x : X ⋊[MulDistribMulAction.toMulAut S X] S), F (inl z * x * (inl z)⁻¹) = F x)
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) :
    Nat.card (FixedPoints.subgroup S X) • ∑ g : X, F (inr a * inl g) =
      Nat.card X • ∑ t : FixedPoints.subgroup S X, F (inr a * inl (t : X)) := by
  -- Conjugate each `inr a * inl g` to a representative `inr a * inl (t₀ g)` with `t₀ g ∈ C`.
  choose z₀ t₀ h₀ using fun g : X =>
    exists_conj_inr_mul_inl_fixed_of_coprime (inr a * inl g) (by simp) ha hcop
  let Φ : X × FixedPoints.subgroup S X → X ⋊[MulDistribMulAction.toMulAut S X] S := fun p =>
    inl p.1 * (inr a * inl (p.2 : X)) * (inl p.1)⁻¹
  -- `Θ (c, g)` is a pair `(z, t)` with `Φ (z, t) = inr a * inl g`; every such pair arises once.
  let Θ : FixedPoints.subgroup S X × X → X × FixedPoints.subgroup S X := fun q =>
    ((z₀ q.2)⁻¹ * q.1, q.1⁻¹ * t₀ q.2 * q.1)
  have hΘ (q : FixedPoints.subgroup S X × X) : Φ (Θ q) = inr a * inl q.2 :=
    conj_inr_mul_inl_conj_eq (h₀ q.2) q.1
  have hbij : Function.Bijective Θ := by
    refine ⟨fun q q' h => ?_, fun p => ?_⟩
    · have hg : q.2 = q'.2 := inl_injective (mul_left_cancel ((hΘ q).symm.trans (h ▸ hΘ q')))
      obtain ⟨c, g⟩ := q
      obtain ⟨c', g'⟩ := q'
      obtain rfl : g = g' := hg
      exact Prod.ext (Subtype.ext (mul_left_cancel (congrArg Prod.fst h))) rfl
    · -- `Φ p` lies in the coset of `inr a`; read off its normal coordinate `y.left`.
      obtain ⟨z, t⟩ := p
      set y := (inr a)⁻¹ * Φ (z, t)
      have hy : inl y.left = y := by
        rw [← inl_left_mul_inr_right y]
        simp [y, Φ]
      have hΦ : Φ (z, t) = inr a * inl y.left := by
        rw [hy, mul_inv_cancel_left]
      obtain ⟨hC, hct⟩ := exists_mem_fixedPoints_conj_eq ha hcop hΦ (h₀ y.left)
      exact ⟨(⟨z₀ y.left * z, hC⟩, y.left), Prod.ext (by simp [Θ]) hct⟩
  -- Sum over `X × C` in two ways.
  have hsum := Fintype.sum_bijective Θ hbij (fun q => F (Φ (Θ q))) (fun p => F (Φ p))
    fun _ => rfl
  simp only [hΘ, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Φ, hF] at hsum
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hsum
  exact hsum

/-- **Sums over a coset of a coprime element.** Let `a` normalize a finite subgroup `N` of order
prime to the order of `a`, and let `F` be a function on the ambient group invariant under
conjugation by `N`. Then `|C_N(a)| ∑_{n ∈ N} F (a * n) = |N| ∑_{t ∈ C_N(a)} F (a * t)`. This is
`TauCeti.natCard_nsmul_sum_inr_mul_inl_eq_of_coprime` for the conjugation action of the cyclic
group generated by `a` on `N`. -/
theorem _root_.Subgroup.natCard_nsmul_sum_mul_eq_of_coprime {G : Type*} [Group G] (N : Subgroup G)
    [Fintype N] {a : G} [Fintype (N ⊓ centralizer {a} : Subgroup G)]
    (ha : a ∈ normalizer (N : Set G)) (hcop : (Nat.card N).Coprime (orderOf a))
    {M : Type*} [AddCommMonoid M] {F : G → M} (hF : ∀ z ∈ N, ∀ x, F (z * x * z⁻¹) = F x) :
    Nat.card (N ⊓ centralizer {a} : Subgroup G) • ∑ n : N, F (a * n) =
      Nat.card N • ∑ t : (N ⊓ centralizer {a} : Subgroup G), F (a * t) := by
  classical
  let := MulDistribMulAction.compHom N
    (N.normalizerMonoidHom.comp (inclusion (zpowers_le.2 ha)))
  have hsmul (s : zpowers a) (n : N) : ((s • n : N) : G) = s * n * (s : G)⁻¹ :=
    N.normalizerMonoidHom_apply_apply_coe _ _
  let g : zpowers a := ⟨a, mem_zpowers a⟩
  have hg : zpowers g = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨_, k, rfl⟩ -
    exact ⟨k, Subtype.ext (by simp [g])⟩
  -- Multiplication `N ⋊ ⟨a⟩ → G`.
  let m : N ⋊[MulDistribMulAction.toMulAut (zpowers a) N] zpowers a →* G :=
    SemidirectProduct.lift N.subtype (zpowers a).subtype fun s => by
      ext n
      simpa using hsmul s n
  have hfix (n : N) : n ∈ FixedPoints.subgroup (zpowers a) N ↔ (n : G) ∈ N ⊓ centralizer {a} := by
    rw [FixedPoints.mem_subgroup, mem_inf, and_iff_right n.property, mem_centralizer_singleton_iff]
    constructor
    · intro h
      have := congrArg Subtype.val (h g)
      rw [hsmul] at this
      exact (mul_inv_eq_iff_eq_mul.1 this).symm
    · rintro h ⟨_, k, rfl⟩
      refine Subtype.ext ?_
      rw [hsmul]
      exact mul_inv_eq_iff_eq_mul.2 ((show Commute (n : G) a from h).zpow_right k).eq.symm
  let e : FixedPoints.subgroup (zpowers a) N ≃ (N ⊓ centralizer {a} : Subgroup G) :=
    { toFun t := ⟨t, (hfix t).1 t.property⟩
      invFun t := ⟨⟨t, (mem_inf.1 t.property).1⟩, (hfix _).2 t.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hinl (n : N) : m (inl n) = n := lift_inl ..
  have hinr (s : zpowers a) : m (inr s) = s := lift_inr ..
  have h := natCard_nsmul_sum_inr_mul_inl_eq_of_coprime (F := F ∘ m)
    (fun z x => by simp only [Function.comp_apply, map_mul, map_inv, hinl, hF z z.property])
    hg (by rwa [Nat.card_zpowers])
  rw [Nat.card_congr e, ← e.symm.sum_comp] at h
  simp only [Function.comp_apply, map_mul, hinl, hinr] at h
  exact h

/-- The centralizer index of a generator of the acting group is the index of the fixed
subgroup in the normal factor. No coprimality assumption is needed. -/
theorem index_centralizer_inr [Finite X] [Finite S] (ha : zpowers a = ⊤) :
    (centralizer ({inr a} : Set (X ⋊[MulDistribMulAction.toMulAut S X] S))).index =
      (FixedPoints.subgroup S X).index := by
  have hmem (g : X ⋊[MulDistribMulAction.toMulAut S X] S) :
      g ∈ centralizer {inr a} ↔ g.left ∈ FixedPoints.subgroup S X := by
    simpa using mem_centralizer_singleton_inr_mul_inl_iff_of_coprime
      (t := (1 : FixedPoints.subgroup S X)) (g := g) ha (by simp)
  have hcard := natCard_eq_natCard_mul_natCard_of_forall_mem_iff hmem
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S))
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := FixedPoints.subgroup S X))
  calc
    _ = (centralizer ({inr a} : Set (X ⋊[MulDistribMulAction.toMulAut S X] S))).index *
        Nat.card (centralizer ({inr a} : Set (X ⋊[MulDistribMulAction.toMulAut S X] S))) := by
      rw [hcard]
      ac_rfl
    _ = Nat.card X * Nat.card S := by rw [index_mul_card, SemidirectProduct.card]
    _ = ((FixedPoints.subgroup S X).index * Nat.card (FixedPoints.subgroup S X)) *
        Nat.card S := by rw [(FixedPoints.subgroup S X).index_mul_card]
    _ = _ := by ac_rfl

end TauCeti
