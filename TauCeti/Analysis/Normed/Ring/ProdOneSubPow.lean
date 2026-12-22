/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Multisets determined by the products `∏ (1 - α ^ r)`

Let `K` be a normed commutative ring of characteristic zero with multiplicative norm, for
example a normed field, and let `s` be a multiset of elements of `K` of norm
greater than `1`. Then `s` is determined by the numbers `∏ α ∈ s, (1 - α ^ r)` for `0 < r`.

The proof works in the monoid algebra of the multiplicative monoid of `K`. The element
`∏ α ∈ s, (1 - [α])` evaluates to `∏ α ∈ s, (1 - α ^ r)` under the character `[θ] ↦ θ ^ r`, so
the independence of characters recovers it from these numbers. If `β ≠ 0` has norm at most the
norm of every element of `s`, and `1 < ‖β‖`, then the coefficient of this element at `β` is minus
the multiplicity of `β` in `s`.

## Main results

* `Multiset.eq_of_prod_map_one_sub_pow_eq`: two multisets of elements of norm greater than `1`
  with the same products `∏ (1 - α ^ r)` for all `0 < r` are equal.
-/

public section

open MonoidAlgebra

namespace Multiset

section CommRing

variable {K : Type*} [CommRing K]

/-- The element `∏ α ∈ s, (1 - [α])` of the monoid algebra of `(K, *)`. -/
private noncomputable def oneSubProd (s : Multiset K) : MonoidAlgebra K K :=
  (s.map fun α ↦ 1 - single α 1).prod

/-- The character `[θ] ↦ θ ^ r` sends `oneSubProd s` to `∏ α ∈ s, (1 - α ^ r)`. -/
private theorem lift_oneSubProd (s : Multiset K) (r : ℕ) :
    lift K K K (powMonoidHom r) (oneSubProd s) = (s.map fun α ↦ 1 - α ^ r).prod := by
  simp [oneSubProd, map_multiset_prod]

/-- Adding `a` to `s` multiplies `oneSubProd s` by `1 - [a]`. -/
private theorem oneSubProd_cons (a : K) (s : Multiset K) :
    oneSubProd (a ::ₘ s) = oneSubProd s - single a 1 * oneSubProd s := by
  simp [oneSubProd, sub_mul]

/-- An element of the monoid algebra of `(K, *)` without a term at `0` vanishes if all the
characters `[θ] ↦ θ ^ r` with `0 < r` vanish on it. -/
private theorem eq_zero_of_lift_powMonoidHom_eq_zero [IsDomain K] {x : MonoidAlgebra K K}
    (h0 : x.coeff 0 = 0) (h : ∀ r, 0 < r → lift K K K (powMonoidHom r) x = 0) : x = 0 := by
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp (powersHom K)
    (powersHom K).injective
  have hsum : ∑ θ ∈ x.coeff.support, (x.coeff θ * θ) • ⇑(powersHom K θ) = 0 := by
    funext n
    rw [Finset.sum_apply, Pi.zero_apply, ← h (n.toAdd + 1) n.toAdd.succ_pos, lift_apply,
      Finsupp.sum]
    exact Finset.sum_congr rfl fun θ _ ↦ by simp [pow_succ', mul_assoc]
  ext θ
  by_cases hθ : θ ∈ x.coeff.support
  · have := linearIndependent_iff'.mp hli _ _ hsum θ hθ
    exact (mul_eq_zero.mp this).elim id fun hθ0 ↦ hθ0 ▸ h0
  · simpa using hθ

end CommRing

variable {K : Type*} [NormedCommRing K] [NormMulClass K] [NormOneClass K]

omit [NormOneClass K] in
/-- If `‖β‖ ≤ ‖a‖`, then `a * θ` has norm greater than `‖β‖`, unless `θ = 1` or `θ` has norm
smaller than `‖β‖`. -/
private theorem eq_one_of_norm_mul_le {β a θ : K} (hβ : 1 < ‖β‖) (ha : ‖β‖ ≤ ‖a‖)
    (hθ : θ = 1 ∨ ‖β‖ ≤ ‖θ‖) (h : ‖a * θ‖ ≤ ‖β‖) : θ = 1 := by
  refine hθ.resolve_right fun hθβ ↦ h.not_gt ?_
  rw [norm_mul]
  calc ‖β‖ < ‖β‖ * ‖β‖ := lt_mul_self hβ
    _ ≤ ‖a‖ * ‖θ‖ := mul_le_mul ha hθβ (norm_nonneg _) (norm_nonneg _)

omit [NormOneClass K] in
/-- Each term of `oneSubProd s` other than the constant term has norm at least `‖β‖`, if this
holds for the elements of `s`. -/
private theorem eq_one_or_le_norm_of_mem_support_oneSubProd {β : K} (hβ : 1 < ‖β‖)
    (s : Multiset K) (hs : ∀ α ∈ s, ‖β‖ ≤ ‖α‖) :
    ∀ θ ∈ (oneSubProd s).coeff.support, θ = 1 ∨ ‖β‖ ≤ ‖θ‖ := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    intro θ hθ
    rw [oneSubProd, Multiset.map_zero, Multiset.prod_zero] at hθ
    exact .inl (Finset.mem_one.mp (support_coeff_one_subset hθ))
  | cons a s ih =>
    have hs' := ih fun α hα ↦ hs α (mem_cons_of_mem hα)
    have ha : ‖β‖ ≤ ‖a‖ := hs a (mem_cons_self a s)
    intro θ hθ
    rw [oneSubProd_cons, coeff_sub] at hθ
    rcases Finset.mem_union.mp (Finsupp.support_sub hθ) with hθs | hθa
    · exact hs' θ hθs
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp (support_coeff_single_mul_subset _ _ _ hθa)
    refine .inr ?_
    rcases hs' φ hφ with rfl | hφβ
    · rwa [mul_one]
    rw [norm_mul]
    calc ‖β‖ ≤ ‖β‖ * ‖β‖ := le_mul_of_one_le_left (norm_nonneg _) hβ.le
      _ ≤ ‖a‖ * ‖φ‖ := mul_le_mul ha hφβ (norm_nonneg _) (norm_nonneg _)

/-- The constant term of `oneSubProd s` is `1` if the elements of `s` have norm greater than
`1`. -/
private theorem coeff_one_oneSubProd {β : K} (hβ : 1 < ‖β‖) (s : Multiset K)
    (hs : ∀ α ∈ s, ‖β‖ ≤ ‖α‖) : (oneSubProd s).coeff 1 = 1 := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [oneSubProd, one_def]
  | cons a s ih =>
    have hs' : ∀ α ∈ s, ‖β‖ ≤ ‖α‖ := fun α hα ↦ hs α (mem_cons_of_mem hα)
    have ha : ‖β‖ ≤ ‖a‖ := hs a (mem_cons_self a s)
    have h0 : (single a 1 * oneSubProd s).coeff 1 = 0 := by
      refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
      obtain ⟨θ, hθ, h⟩ := Finset.mem_image.mp (support_coeff_single_mul_subset _ _ _ hmem)
      have hθ1 := eq_one_of_norm_mul_le hβ ha
        (eq_one_or_le_norm_of_mem_support_oneSubProd hβ s hs' θ hθ) (by simp [h, hβ.le])
      rw [hθ1, mul_one] at h
      rw [h, norm_one] at ha
      exact ha.not_gt hβ
    rw [oneSubProd_cons, coeff_sub_apply, ih hs', h0, sub_zero]

/-- If `β` has norm greater than `1` and at most the norm of each element of `s`, then the
coefficient of `oneSubProd s` at `β` is minus the multiplicity of `β` in `s`. -/
private theorem coeff_oneSubProd [DecidableEq K] {β : K} (hβ : 1 < ‖β‖) (s : Multiset K)
    (hs : ∀ α ∈ s, ‖β‖ ≤ ‖α‖) : (oneSubProd s).coeff β = -(s.count β : K) := by
  induction s using Multiset.induction_on with
  | empty =>
    have hβ1 : β ≠ 1 := by rintro rfl; simp at hβ
    simp [oneSubProd, one_def, hβ1.symm]
  | cons a s ih =>
    have hs' : ∀ α ∈ s, ‖β‖ ≤ ‖α‖ := fun α hα ↦ hs α (mem_cons_of_mem hα)
    have ha : ‖β‖ ≤ ‖a‖ := hs a (mem_cons_self a s)
    have key : ∀ θ ∈ (oneSubProd s).coeff.support, a * θ = β → θ = 1 := fun θ hθ h ↦
      eq_one_of_norm_mul_le hβ ha
        (eq_one_or_le_norm_of_mem_support_oneSubProd hβ s hs' θ hθ) (by rw [h])
    have hat : (single a 1 * oneSubProd s).coeff β = if a = β then 1 else 0 := by
      split_ifs with haβ
      · rw [coeff_single_mul_eq_mul_coeff 1 fun θ hθ ↦
          ⟨key θ hθ, fun h ↦ by rw [h, mul_one, haβ]⟩,
          coeff_one_oneSubProd hβ s hs', mul_one]
      · refine Finsupp.notMem_support_iff.mp fun hmem ↦ haβ ?_
        obtain ⟨θ, hθ, h⟩ := Finset.mem_image.mp (support_coeff_single_mul_subset _ _ _ hmem)
        rwa [key θ hθ h, mul_one] at h
    rw [oneSubProd_cons, coeff_sub_apply, ih hs', hat, count_cons]
    simp only [eq_comm (a := β)]
    push_cast
    ring

/-- If `β` has norm greater than `1` and at most the norm of each element of `s` and of `t`, then
equal products `∏ (1 - α ^ r)` force `β` to have the same multiplicity in `s` and in `t`. -/
private theorem count_eq_of_prod_map_one_sub_pow_eq [CharZero K] [DecidableEq K] {β : K}
    (hβ1 : 1 < ‖β‖) {s t : Multiset K} (hs : ∀ α ∈ s, ‖β‖ ≤ ‖α‖) (ht : ∀ α ∈ t, ‖β‖ ≤ ‖α‖)
    (h : ∀ r, 0 < r → (s.map fun α ↦ 1 - α ^ r).prod = (t.map fun α ↦ 1 - α ^ r).prod) :
    s.count β = t.count β := by
  have : Nontrivial K := NormOneClass.nontrivial
  have : IsDomain K := NoZeroDivisors.to_isDomain K
  have hsupp := eq_one_or_le_norm_of_mem_support_oneSubProd hβ1 s hs
  have htupp := eq_one_or_le_norm_of_mem_support_oneSubProd hβ1 t ht
  have hsβ := coeff_oneSubProd hβ1 s hs
  have htβ := coeff_oneSubProd hβ1 t ht
  -- The two elements of the monoid algebra agree, because all characters agree on them.
  have hF : oneSubProd s = oneSubProd t := by
    have hzero : ∀ u : Multiset K, (∀ θ ∈ (oneSubProd u).coeff.support, θ = 1 ∨ ‖β‖ ≤ ‖θ‖) →
        (oneSubProd u).coeff 0 = 0 := by
      refine fun u hu ↦ Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
      rcases hu 0 hmem with h01 | h0β
      · exact zero_ne_one h01
      · rw [norm_zero] at h0β
        linarith
    rw [← sub_eq_zero]
    refine eq_zero_of_lift_powMonoidHom_eq_zero ?_ fun r hr ↦ ?_
    · rw [coeff_sub_apply, hzero s hsupp, hzero t htupp, sub_zero]
    · rw [map_sub, lift_oneSubProd, lift_oneSubProd, h r hr, sub_self]
  rw [hF, htβ, neg_inj, Nat.cast_inj] at hsβ
  exact hsβ.symm

omit [NormOneClass K] in
/-- Two multisets of elements of norm greater than `1`, in a normed commutative ring of
characteristic zero with multiplicative norm, are equal if the products `∏ (1 - α ^ r)` over them
agree for all `0 < r`. -/
theorem eq_of_prod_map_one_sub_pow_eq [CharZero K] {s t : Multiset K} (hs : ∀ α ∈ s, 1 < ‖α‖)
    (ht : ∀ α ∈ t, 1 < ‖α‖)
    (h : ∀ r, 0 < r → (s.map fun α ↦ 1 - α ^ r).prod = (t.map fun α ↦ 1 - α ^ r).prod) :
    s = t := by
  have : Nontrivial K :=
    ⟨1, 0, by simp⟩
  have : NormOneClass K := NormMulClass.toNormOneClass
  classical
  induction hn : (s + t).card using Nat.strong_induction_on generalizing s t with
  | _ n ih =>
    rcases eq_or_ne (s + t) 0 with h0 | h0
    · obtain ⟨rfl, rfl⟩ := add_eq_zero.mp h0
      rfl
    obtain ⟨β, hβ, hmin⟩ : ∃ β ∈ s + t, ∀ α ∈ s + t, ‖β‖ ≤ ‖α‖ := by
      simpa using (s + t).toFinset.exists_min_image (‖·‖) (toFinset_nonempty.mpr h0)
    have hβ1 : 1 < ‖β‖ := (mem_add.mp hβ).elim (hs β) (ht β)
    have hcount : s.count β = t.count β :=
      count_eq_of_prod_map_one_sub_pow_eq hβ1 (fun α hα ↦ hmin α (mem_add.mpr (.inl hα)))
        (fun α hα ↦ hmin α (mem_add.mpr (.inr hα))) h
    have hpos : 0 < s.count β + t.count β := by
      rw [← count_add]
      exact count_pos.mpr hβ
    obtain ⟨s', rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < s.count β))
    obtain ⟨t', rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < t.count β))
    have hcancel : ∀ r, 0 < r →
        (s'.map fun α ↦ 1 - α ^ r).prod = (t'.map fun α ↦ 1 - α ^ r).prod := by
      intro r hr
      have hne : (1 : K) - β ^ r ≠ 0 := by
        refine sub_ne_zero.mpr fun h1 ↦ (one_lt_pow₀ hβ1 hr.ne').ne ?_
        rw [← norm_pow, ← h1, norm_one]
      have : IsDomain K := NoZeroDivisors.to_isDomain K
      exact mul_left_cancel₀ hne (by simpa using h r hr)
    have hlt : (s' + t').card < n := by
      simp only [← hn, card_add, card_cons]
      omega
    rw [ih _ hlt (fun α hα ↦ hs α (mem_cons_of_mem hα))
      (fun α hα ↦ ht α (mem_cons_of_mem hα)) hcancel rfl]

end Multiset
