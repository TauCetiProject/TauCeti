/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Complement.Conjugacy
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Conj

/-!
# Conjugacy in the generator coset of a coprime cyclic action

For a generator of the cyclic quotient, the coprime part of an element of its coset
generates a complement. Conjugacy of complements gives representatives with fixed
normal coordinate. Among such representatives, semiconjugacy is controlled by the
fixed subgroup of the normal factor.

## References

* G. Glauberman, [*Correspondences of characters for relatively prime operator groups*]
  [glauberman1968], Canadian Journal of Mathematics 20 (1968), Lemma 2, p. 1471.

[glauberman1968]: https://doi.org/10.4153/CJM-1968-148-X
-/

public section

open Set Subgroup
open scoped Pointwise

namespace SemidirectProduct

variable {X S : Type*} [Group X] [Group S]
  {φ : S →* MulAut X} {a : S}

private theorem orderOf_eq_natCard_of_zpowers_eq_top (ha : zpowers a = ⊤) :
    orderOf a = Nat.card S := by
  rw [← Nat.card_zpowers, ha, Nat.card_congr Subgroup.topEquiv.toEquiv]

private theorem inr_mul_inl_pow_natCard {t : X} (ht : φ a t = t) :
    ((inr a * inl t : X ⋊[φ] S) ^ Nat.card X) = (inr a) ^ Nat.card X := by
  have hc : Commute (inr a : X ⋊[φ] S) (inl t) := by
    apply SemidirectProduct.ext <;> simp [ht]
  rw [hc.mul_pow, ← (inl : X →* X ⋊[φ] S).map_pow, pow_card_eq_one', map_one, mul_one]

private theorem commute_inr_generator_of_commute_pow {g : X ⋊[φ] S}
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S))
    (hg : Commute g ((inr a) ^ Nat.card X)) : Commute g (inr a) := by
  have hmem : a ∈ zpowers (a ^ Nat.card X) :=
    mem_zpowers_pow_iff.mpr (by rwa [orderOf_eq_natCard_of_zpowers_eq_top ha])
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hmem
  have hz := hg.zpow_right n
  rw [← (inr : S →* X ⋊[φ] S).map_pow, ← (inr : S →* X ⋊[φ] S).map_zpow, hn] at hz
  exact hz

private theorem commute_inr_generator_of_semiconjBy {t₁ t₂ : X} {g : X ⋊[φ] S}
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S))
    (ht₁ : φ a t₁ = t₁) (ht₂ : φ a t₂ = t₂)
    (hg : SemiconjBy g (inr a * inl t₁) (inr a * inl t₂)) :
    Commute g (inr a) := by
  have hpow := hg.pow_right (Nat.card X)
  rw [inr_mul_inl_pow_natCard ht₁, inr_mul_inl_pow_natCard ht₂] at hpow
  exact commute_inr_generator_of_commute_pow ha hcop hpow

private theorem fixed_left_of_commute_inr_generator {g : X ⋊[φ] S} (ha : zpowers a = ⊤)
    (h : Commute g (inr a)) (s : S) : φ s g.left = g.left := by
  have hmem : s ∈ zpowers a := ha ▸ mem_top s
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hmem
  have hs := h.zpow_right n
  rw [← (inr : S →* X ⋊[φ] S).map_zpow, hn] at hs
  have hl := congrArg SemidirectProduct.left hs.eq
  simpa only [mul_left, left_inr, right_inr, map_one, mul_one, one_mul] using hl.symm

/-- Semiconjugating two fixed-coordinate representatives in the generator coset is exactly
semiconjugation in the normal factor by a fixed normal coordinate. -/
theorem semiconjBy_inr_mul_inl_iff_of_coprime {t₁ t₂ : X} (g : X ⋊[φ] S)
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S))
    (ht₁ : ∀ s, φ s t₁ = t₁) (ht₂ : ∀ s, φ s t₂ = t₂) :
    SemiconjBy g (inr a * inl t₁) (inr a * inl t₂) ↔
      (∀ s, φ s g.left = g.left) ∧ SemiconjBy g.left t₁ t₂ := by
  have hS : Commute g.right a := by
    have hmem : g.right ∈ zpowers a := ha ▸ mem_top g.right
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hmem
    rw [← hn]
    exact (Commute.refl a).zpow_left n
  constructor
  · intro hg
    have hf := fixed_left_of_commute_inr_generator ha
      (commute_inr_generator_of_semiconjBy ha hcop (ht₁ a) (ht₂ a) hg)
    refine ⟨hf, ?_⟩
    have h := congrArg SemidirectProduct.left hg.eq
    change g.left * t₁ = t₂ * g.left
    simpa only [mul_left, left_inr, right_inr, left_inl, right_inl, one_mul, mul_right,
      mul_one, ht₁, ht₂, hf] using h
  · rintro ⟨hf, hg⟩
    apply SemidirectProduct.ext
    · simpa only [mul_left, left_inr, right_inr, left_inl, right_inl, one_mul, mul_right,
        mul_one, ht₁, ht₂, hf] using hg.eq
    · simpa only [mul_right, right_inr, right_inl, mul_one] using hS.eq

/-- Two fixed-coordinate representatives in the generator coset are conjugate exactly when
their normal coordinates are conjugate by an element fixed by the acting group. -/
theorem isConj_inr_mul_inl_iff_of_coprime {t₁ t₂ : X}
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S))
    (ht₁ : ∀ s, φ s t₁ = t₁) (ht₂ : ∀ s, φ s t₂ = t₂) :
    IsConj (inr a * inl t₁ : X ⋊[φ] S) (inr a * inl t₂) ↔
      ∃ x : X, (∀ s, φ s x = x) ∧ SemiconjBy x t₁ t₂ := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(g : X ⋊[φ] S).left,
      (semiconjBy_inr_mul_inl_iff_of_coprime g ha hcop ht₁ ht₂).1 hg⟩
  · rintro ⟨x, hx, hg⟩
    exact ⟨toUnits (inl x),
      (semiconjBy_inr_mul_inl_iff_of_coprime (inl x) ha hcop ht₁ ht₂).2 ⟨hx, hg⟩⟩

/-- The centralizer of a fixed-coordinate representative consists of arbitrary acting
coordinates and fixed normal coordinates that centralize the representative's normal coordinate. -/
theorem mem_centralizer_inr_mul_inl_iff_of_coprime {t : X} {g : X ⋊[φ] S}
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S))
    (ht : ∀ s, φ s t = t) :
    g ∈ Subgroup.centralizer ({inr a * inl t} : Set (X ⋊[φ] S)) ↔
      (∀ s, φ s g.left = g.left) ∧ Commute g.left t := by
  rw [mem_centralizer_singleton_iff]
  exact semiconjBy_inr_mul_inl_iff_of_coprime g ha hcop ht ht

/-- The centralizer is the product of the acting factor with the image of the centralizer
inside the fixed subgroup of the normal factor. -/
theorem centralizer_inr_mul_inl_eq_of_coprime {t : X}
    (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S))
    (ht : ∀ s, φ s t = t) :
    (Subgroup.centralizer ({inr a * inl t} : Set (X ⋊[φ] S)) : Set (X ⋊[φ] S)) =
      Set.range (inr : S →* X ⋊[φ] S) *
        (inl '' {x : X | (∀ s, φ s x = x) ∧ Commute x t}) := by
  ext g
  rw [SetLike.mem_coe, mem_centralizer_inr_mul_inl_iff_of_coprime ha hcop ht]
  constructor
  · rintro ⟨hg, hcomm⟩
    refine ⟨inr g.right, ⟨g.right, rfl⟩, inl g.left, ⟨g.left, ⟨hg, hcomm⟩, rfl⟩, ?_⟩
    apply SemidirectProduct.ext <;> simp [hg]
  · rintro ⟨_, ⟨s, rfl⟩, _, ⟨x, ⟨hfix, hxt⟩, rfl⟩, rfl⟩
    simpa only [mul_left, left_inr, right_inr, left_inl, one_mul, hfix] using
      And.intro hfix hxt

section Finite

variable [Finite X] [Finite S]

private local instance : Finite (X ⋊[φ] S) :=
  Finite.of_equiv (X × S) SemidirectProduct.equivProd.symm

omit [Finite X] [Finite S] in
private theorem natCard_semidirect : Nat.card (X ⋊[φ] S) = Nat.card X * Nat.card S :=
  (Nat.card_congr SemidirectProduct.equivProd).trans (Nat.card_prod X S)

omit [Finite X] [Finite S] in
private theorem natCard_ker_rightHom : Nat.card (rightHom : X ⋊[φ] S →* S).ker = Nat.card X := by
  rw [← range_inl_eq_ker_rightHom]
  exact (Nat.card_congr (MonoidHom.ofInjective (f := (inl : X →* X ⋊[φ] S))
    inl_injective).toEquiv).symm

private theorem natCard_zpowers_normalPower {g : X ⋊[φ] S}
    (hg : rightHom g = a) (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) :
    Nat.card (zpowers (g ^ Nat.card X)) = Nat.card S := by
  have hpow : (g ^ Nat.card X) ^ Nat.card S = 1 := by
    rw [← pow_mul, ← natCard_semidirect (φ := φ)]
    exact pow_card_eq_one'
  have hdvd : Nat.card (zpowers (g ^ Nat.card X)) ∣ Nat.card S := by
    rw [Nat.card_zpowers, orderOf_dvd_iff_pow_eq_one]
    exact hpow
  have hmap : (zpowers (g ^ Nat.card X)).map (rightHom : X ⋊[φ] S →* S) = ⊤ := by
    rw [MonoidHom.map_zpowers, map_pow, hg]
    have hmem : a ∈ zpowers (a ^ Nat.card X) :=
      mem_zpowers_pow_iff.mpr (by rwa [orderOf_eq_natCard_of_zpowers_eq_top ha])
    rw [← ha]
    exact le_antisymm (zpowers_le.mpr (pow_mem (mem_zpowers a) _))
      (zpowers_le.mpr hmem)
  have hsurj : Function.Surjective (fun y : zpowers (g ^ Nat.card X) ↦ rightHom (y : X ⋊[φ] S)) :=
    fun s ↦ by
      have hs : s ∈ (zpowers (g ^ Nat.card X)).map (rightHom : X ⋊[φ] S →* S) := hmap ▸ mem_top s
      obtain ⟨y, hy, hy'⟩ := mem_map.mp hs
      exact ⟨⟨y, hy⟩, hy'⟩
  exact le_antisymm (Nat.le_of_dvd (Nat.card_pos (α := S)) hdvd)
    (Nat.card_le_card_of_surjective _ hsurj)

private theorem isComplement'_ker_rightHom_of_card {L : Subgroup (X ⋊[φ] S)}
    (hL : Nat.card L = Nat.card S) (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) :
    (rightHom : X ⋊[φ] S →* S).ker.IsComplement' L := by
  apply isComplement'_of_coprime
  · rw [natCard_ker_rightHom, hL, natCard_semidirect]
  · rw [natCard_ker_rightHom, hL]
    exact hcop

private theorem exists_conj_normalPower_eq_inr_pow {g : X ⋊[φ] S}
    (hg : rightHom g = a) (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) :
    ∃ z : X ⋊[φ] S, rightHom z = 1 ∧
      z * g ^ Nat.card X * z⁻¹ = (inr a)^Nat.card X := by
  let K := zpowers (g ^ Nat.card X)
  let A := (inr : S →* X ⋊[φ] S).range
  let N := (rightHom : X ⋊[φ] S →* S).ker
  have hK : N.IsComplement' K :=
    isComplement'_ker_rightHom_of_card (natCard_zpowers_normalPower hg ha hcop) hcop
  have hAcard : Nat.card A = Nat.card S :=
    (Nat.card_congr (MonoidHom.ofInjective (f := (inr : S →* X ⋊[φ] S))
      inr_injective).toEquiv).symm
  have hA : N.IsComplement' A := isComplement'_ker_rightHom_of_card hAcard hcop
  have hN : Nat.Coprime (Nat.card N) N.index := by
    rw [hA.symm.index_eq_card, natCard_ker_rightHom, hAcard]
    exact hcop
  let _ : IsCyclic S := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, ha⟩
  let _ : CommGroup S := IsCyclic.commGroup
  let e : (X ⋊[φ] S) ⧸ N ≃* S :=
    QuotientGroup.quotientKerEquivOfSurjective (rightHom : X ⋊[φ] S →* S) rightHom_surjective
  let _ : Group.IsSolvable ((X ⋊[φ] S) ⧸ N) :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨z, hz, hconj⟩ := hK.exists_mem_conj_smul_eq_of_isSolvable_quotient hN hA
  have hz₀ : rightHom z = 1 := hz
  have hzA : z * g ^ Nat.card X * z⁻¹ ∈ A := by
    rw [← hconj]
    exact (mem_smul_pointwise_iff_exists ..).2 ⟨g ^ Nat.card X, mem_zpowers _, rfl⟩
  obtain ⟨s, hs⟩ := MonoidHom.mem_range.mp hzA
  have hs₀ : s = a ^ Nat.card X := by
    simpa only [rightHom_inr, map_mul, map_inv, map_pow, hg, hz₀, inv_one, one_mul, mul_one]
      using congrArg (rightHom : X ⋊[φ] S →* S) hs
  rw [hs₀, map_pow] at hs
  exact ⟨z, hz₀, hs.symm⟩

/-- Every element in the generator coset is conjugate by an element of the normal factor to
a representative whose normal coordinate is fixed by the acting group. -/
theorem exists_conj_inr_mul_inl_fixed_of_coprime (g : X ⋊[φ] S)
    (hg : rightHom g = a) (ha : zpowers a = ⊤) (hcop : Nat.Coprime (Nat.card X) (Nat.card S)) :
    ∃ (z t : X), (∀ s, φ s t = t) ∧ inl z * g * (inl z)⁻¹ = inr a * inl t := by
  obtain ⟨u, hu, hp⟩ := exists_conj_normalPower_eq_inr_pow hg ha hcop
  let h := u * g * u⁻¹
  have hh : rightHom h = a := by
    simp only [h, map_mul, map_inv, hu, hg, inv_one, one_mul, mul_one]
  have hc : Commute h ((inr a) ^ Nat.card X) := by
    rw [← hp]
    exact (Commute.self_pow g (Nat.card X)).map (MulAut.conj u).toMonoidHom
  have ht := fixed_left_of_commute_inr_generator ha
    (commute_inr_generator_of_commute_pow ha hcop hc)
  refine ⟨u.left, h.left, ht, ?_⟩
  have hu' : (inl u.left : X ⋊[φ] S) = u :=
    SemidirectProduct.ext (left_inl _) hu.symm
  rw [hu']
  change h = _
  apply SemidirectProduct.ext
  · simp only [mul_left, left_inr, right_inr, left_inl, one_mul, ht]
  · simpa only [rightHom_eq_right, mul_right, right_inr, right_inl, mul_one] using hh

end Finite

end SemidirectProduct
