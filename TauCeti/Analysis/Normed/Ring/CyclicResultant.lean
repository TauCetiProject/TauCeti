/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Algebra.MonoidAlgebra.CharEval.PowMonoidHom

/-!
# Multisets determined by finitely many cyclic resultants

For a monic polynomial `P` with roots `α ∈ s`, the cyclic resultant `Res(P, X ^ r - 1)` is
`∏ α ∈ s, (α ^ r - 1)`, that is `(-1) ^ deg P` times `∏ α ∈ s, (1 - α ^ r)`.

Let `K` be a normed commutative ring of characteristic zero with multiplicative norm, for example a
normed field of characteristic zero, and let `s` and `t` be multisets of elements of `K` of norm
greater than `1`. Then `s = t` if the products `∏ (1 - α ^ r)` over them agree for all
`0 < r ≤ 2 ^ s.card + 2 ^ t.card`. This bound is not sharp: for two singletons `r = 1` suffices.

The proof works in the monoid algebra of the multiplicative monoid of `K`. The element
`∏ α ∈ s, (1 - [α])` has at most `2 ^ s.card` terms and evaluates to `∏ α ∈ s, (1 - α ^ r)` under
the character `[θ] ↦ θ ^ r`, so finitely many of these numbers determine it
(`MonoidAlgebra.eq_zero_of_lift_powMonoidHom_eq_zero`). If `1 < ‖β‖` and `‖β‖` is at most the norm
of every element of `s`, then the coefficient of this element at `β` is minus the multiplicity of
`β` in `s`.

The argument with a group ring is that of Hillar for cyclic resultants: in §4 the resultants of a
polynomial with the `X ^ m - 1` give a product of the factors `[1] - [α]` over its roots `α` in a
group ring, and unique factorization there (Lemma 2.5, by comparing the terms of lowest degree and
induction) gives back the roots. Here the norm takes the place of the degree. Since the roots have
norm greater than `1`, no pair `α`, `α⁻¹` occurs and the multiset is determined completely, whereas
in Hillar's Theorem 1.1 the polynomial is determined only up to exchanging `α` and `α⁻¹`.

Hillar and Levine prove that a generic monic polynomial of degree `d` is determined by its first
`2 ^ (d + 1)` cyclic resultants; see also Hillar, Section 5. The bound `2 ^ s.card + 2 ^ t.card`
here is the same number when `s` and `t` both have `d` elements.

The comparison of coefficients follows `PowerSeries.coeff_prod_map_one_sub_X_pow_of_le` and
`Multiset.eq_of_prod_map_one_sub_X_pow_eq`.

## Main results

* `Multiset.eq_of_prod_map_one_sub_pow_eq`: two multisets of elements of norm greater than `1`
  with the same products `∏ (1 - α ^ r)` for all `0 < r ≤ 2 ^ s.card + 2 ^ t.card` are equal.

## References

* C. J. Hillar, *Cyclic resultants*, Journal of Symbolic Computation, arXiv:math/0401220v3.
* C. J. Hillar, L. Levine, *Polynomial recurrences and cyclic resultants*, Proceedings of the
  American Mathematical Society, arXiv:math/0411414v4.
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

/-- The element `oneSubProd s` has at most `2 ^ s.card` terms. -/
private theorem card_support_oneSubProd_le (s : Multiset K) :
    (oneSubProd s).coeff.support.card ≤ 2 ^ s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    rw [oneSubProd, Multiset.map_zero, Multiset.prod_zero]
    exact Finset.card_le_card support_coeff_one_subset
  | cons a s ih =>
    have hsub : (oneSubProd (a ::ₘ s)).coeff.support ⊆
        (oneSubProd s).coeff.support ∪ (single a 1 * oneSubProd s).coeff.support := by
      rw [oneSubProd_cons, coeff_sub]
      exact Finsupp.support_sub
    have ha : (single a 1 * oneSubProd s).coeff.support.card ≤ 2 ^ s.card :=
      (Finset.card_le_card (support_coeff_single_mul_subset _ _ _)).trans
        (Finset.card_image_le.trans ih)
    rw [card_cons, pow_succ, mul_two]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (add_le_add ih ha))

end CommRing

variable {K : Type*} [NormedCommRing K] [NormMulClass K] [NormOneClass K]

omit [NormOneClass K] in
/-- If `1 < ‖β‖` and each element of `s` has norm at least `‖β‖`, then each index of a term of
`oneSubProd s` other than `1` has norm at least `‖β‖`. -/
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
    exact (TauCeti.lt_norm_mul_of_one_lt_norm_of_le_norm (zero_lt_one.trans hβ)
      (hβ.trans_le ha) hφβ).le

omit [NormOneClass K] in
/-- Let `1 < ‖β‖`, let `a` and the elements of `s` have norm at least `‖β‖`, and let `‖z‖ ≤ ‖β‖`.
Then only the constant term of `oneSubProd s` contributes to `[a] * oneSubProd s` at `z`. -/
private theorem coeff_single_mul_oneSubProd [DecidableEq K] {β a z : K} (hβ : 1 < ‖β‖)
    (ha : ‖β‖ ≤ ‖a‖) (s : Multiset K) (hs : ∀ α ∈ s, ‖β‖ ≤ ‖α‖) (hz : ‖z‖ ≤ ‖β‖) :
    (single a 1 * oneSubProd s).coeff z = if a = z then (oneSubProd s).coeff 1 else 0 := by
  have key : ∀ θ ∈ (oneSubProd s).coeff.support, a * θ = z → θ = 1 := by
    intro θ hθ h
    refine (eq_one_or_le_norm_of_mem_support_oneSubProd hβ s hs θ hθ).resolve_right fun hθβ ↦ ?_
    exact (h ▸ hz).not_gt (TauCeti.lt_norm_mul_of_one_lt_norm_of_le_norm (zero_lt_one.trans hβ)
      (hβ.trans_le ha) hθβ)
  split_ifs with haz
  · rw [coeff_single_mul_eq_mul_coeff 1 fun θ hθ ↦
      ⟨key θ hθ, fun h ↦ by rw [h, mul_one, haz]⟩, one_mul]
  · refine Finsupp.notMem_support_iff.mp fun hmem ↦ haz ?_
    obtain ⟨θ, hθ, h⟩ := Finset.mem_image.mp (support_coeff_single_mul_subset _ _ _ hmem)
    rwa [key θ hθ h, mul_one] at h

/-- If `1 < ‖β‖` and each element of `s` has norm at least `‖β‖`, then the constant term of
`oneSubProd s` is `1`. -/
private theorem coeff_one_oneSubProd {β : K} (hβ : 1 < ‖β‖) (s : Multiset K)
    (hs : ∀ α ∈ s, ‖β‖ ≤ ‖α‖) : (oneSubProd s).coeff 1 = 1 := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [oneSubProd, one_def]
  | cons a s ih =>
    have hs' : ∀ α ∈ s, ‖β‖ ≤ ‖α‖ := fun α hα ↦ hs α (mem_cons_of_mem hα)
    have ha : ‖β‖ ≤ ‖a‖ := hs a (mem_cons_self a s)
    have ha1 : a ≠ 1 := by
      rintro rfl
      rw [norm_one] at ha
      exact ha.not_gt hβ
    have hshift := coeff_single_mul_oneSubProd (z := 1) hβ ha s hs' (by rw [norm_one]; exact hβ.le)
    rw [ite_eq_right ha1] at hshift
    rw [oneSubProd_cons, coeff_sub_apply, ih hs', hshift, sub_zero]

/-- If `1 < ‖β‖` and each element of `s` has norm at least `‖β‖`, then the coefficient of
`oneSubProd s` at `β` is minus the multiplicity of `β` in `s`. -/
private theorem coeff_oneSubProd [DecidableEq K] {β : K} (hβ : 1 < ‖β‖) (s : Multiset K)
    (hs : ∀ α ∈ s, ‖β‖ ≤ ‖α‖) : (oneSubProd s).coeff β = -(s.count β : K) := by
  induction s using Multiset.induction_on with
  | empty =>
    have hβ1 : β ≠ 1 := by rintro rfl; simp at hβ
    simp [oneSubProd, one_def, hβ1.symm]
  | cons a s ih =>
    have hs' : ∀ α ∈ s, ‖β‖ ≤ ‖α‖ := fun α hα ↦ hs α (mem_cons_of_mem hα)
    have ha : ‖β‖ ≤ ‖a‖ := hs a (mem_cons_self a s)
    have hshift := coeff_single_mul_oneSubProd hβ ha s hs' le_rfl
    rw [coeff_one_oneSubProd hβ s hs'] at hshift
    rw [oneSubProd_cons, coeff_sub_apply, ih hs', hshift, count_cons]
    simp only [eq_comm (a := β)]
    push_cast
    ring

/-- If `β` has norm greater than `1` and at most the norm of each element of `s` and of `t`, then
equal products `∏ (1 - α ^ r)` for `0 < r ≤ 2 ^ s.card + 2 ^ t.card` force `β` to have the same
multiplicity in `s` and in `t`. -/
private theorem count_eq_of_prod_map_one_sub_pow_eq [CharZero K] [DecidableEq K] {β : K}
    (hβ1 : 1 < ‖β‖) {s t : Multiset K} (hs : ∀ α ∈ s, ‖β‖ ≤ ‖α‖) (ht : ∀ α ∈ t, ‖β‖ ≤ ‖α‖)
    (h : ∀ r, 0 < r → r ≤ 2 ^ s.card + 2 ^ t.card →
      (s.map fun α ↦ 1 - α ^ r).prod = (t.map fun α ↦ 1 - α ^ r).prod) :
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
    intro hr'
    have hcard : (oneSubProd s - oneSubProd t).coeff.support.card ≤ 2 ^ s.card + 2 ^ t.card := by
      refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
        (add_le_add (card_support_oneSubProd_le s) (card_support_oneSubProd_le t)))
      rw [coeff_sub]
      exact Finsupp.support_sub
    rw [map_sub, lift_oneSubProd, lift_oneSubProd, h r hr (hr'.trans hcard), sub_self]
  rw [hF, htβ, neg_inj, Nat.cast_inj] at hsβ
  exact hsβ.symm

omit [NormOneClass K] in
/-- Two multisets of elements of norm greater than `1`, in a normed commutative ring of
characteristic zero with multiplicative norm, are equal if the products `∏ (1 - α ^ r)` over them
agree for all `0 < r ≤ 2 ^ s.card + 2 ^ t.card`. -/
theorem eq_of_prod_map_one_sub_pow_eq [CharZero K] {s t : Multiset K} (hs : ∀ α ∈ s, 1 < ‖α‖)
    (ht : ∀ α ∈ t, 1 < ‖α‖)
    (h : ∀ r, 0 < r → r ≤ 2 ^ s.card + 2 ^ t.card →
      (s.map fun α ↦ 1 - α ^ r).prod = (t.map fun α ↦ 1 - α ^ r).prod) :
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
    have hcancel : ∀ r, 0 < r → r ≤ 2 ^ s'.card + 2 ^ t'.card →
        (s'.map fun α ↦ 1 - α ^ r).prod = (t'.map fun α ↦ 1 - α ^ r).prod := by
      intro r hr hr'
      have hr'' : r ≤ 2 ^ (β ::ₘ s').card + 2 ^ (β ::ₘ t').card :=
        hr'.trans (add_le_add (Nat.pow_le_pow_right two_pos (by simp))
          (Nat.pow_le_pow_right two_pos (by simp)))
      have hne : (1 : K) - β ^ r ≠ 0 := by
        exact sub_ne_zero.mpr fun h1 ↦
          hβ1.ne' (TauCeti.norm_eq_one_of_pow_eq_one h1.symm hr.ne')
      have : IsDomain K := NoZeroDivisors.to_isDomain K
      exact mul_left_cancel₀ hne (by simpa only [map_cons, prod_cons] using h r hr hr'')
    have hlt : (s' + t').card < n := by
      simp only [← hn, card_add, card_cons]
      omega
    rw [ih _ hlt (fun α hα ↦ hs α (mem_cons_of_mem hα))
      (fun α hα ↦ ht α (mem_cons_of_mem hα)) hcancel rfl]

end Multiset
