/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.Coset.Card
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Products over subsets of a cyclic group

Let a finite cyclic group `C` act by automorphisms on a commutative monoid `A`, and let `f` be a
`C`-invariant function on `A` with values in a commutative group `M`. For a subgroup `H` of `C`, the
values of `f` at the norms `∏ h : H, h • x` are controlled by the sums of `f` over the subsets of
`C` of a given size `m`, that is, by `∑ S, f (∏ s ∈ S, s • x)` over the `S` with `m` elements.

The group `C` permutes the subsets of size `m = |H|` by translation. A subset with stabilizer `J` is
a union of cosets of `J`, so that `|J|` divides `m`, its orbit has `[C : J]` elements, and
`∏ s ∈ S, s • x` is a norm from `J`. As `C` is cyclic, `J` has order `m` only for `J = H`, when `S`
is a coset of `H`; these cosets form one orbit, which contributes `[C : H] • f (∏ h : H, h • x)`. By
induction on `m`, every subgroup of `M` containing all the sums over subsets contains the elements
`[C : H] • f (∏ h : H, h • x)`.

When `C` is the Galois group of an extension of finite fields and `A` the multiplicative group of
the extension, this is used with the exterior powers of a virtual character of `GL_n`, to show that
irreducible cuspidal characters of `GL_n(𝔽_q)` come from regular characters of `𝔽_{q^n}ˣ`.

## Main results

* `TauCeti.index_nsmul_apply_prod_smul_mem`: if a subgroup `Z` of `M` contains the sums
  `∑ S, f (∏ s ∈ S, s • x)` over the subsets of each size, it contains
  `[C : H] • f (∏ h : H, h • x)`.
-/

public section
open Finset MulAction
open scoped Pointwise

namespace TauCeti

variable {C A M : Type*} [Group C] [Fintype C] [CommMonoid A] [MulDistribMulAction C A]
  [AddCommGroup M]

omit [Fintype C] in
/-- For a subset `S` of `C` stable under left translation by `J`, the product `∏ s ∈ S, s • x` is
the norm from `J` of a product over a set `R` of representatives of the cosets `J s` in `S`. -/
private theorem exists_prod_smul_eq_prod_subgroup [DecidableEq C] (J : Subgroup C) [Fintype J]
    {S : Finset C} (hS : ∀ j ∈ J, j • S = S) (x : A) :
    ∃ R : Finset C, #S = Fintype.card J * #R ∧
      ∏ s ∈ S, s • x = ∏ j : J, (j : C) • ∏ r ∈ R, r • x := by
  let r (s : C) : C := (Quotient.mk (QuotientGroup.rightRel J) s).out
  have hr (s : C) : s * (r s)⁻¹ ∈ J := by
    have := Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel J) s))
    exact QuotientGroup.rightRel_apply.1 this
  have hrJ (j : J) (s : C) : r (j * s) = r s := by
    refine congrArg Quotient.out (Quotient.sound ?_)
    refine QuotientGroup.rightRel_apply.2 ?_
    simp [mul_inv_rev]
  have hmem (j : J) {s : C} (hs : s ∈ S) : (j : C) * s ∈ S := by
    rw [← hS j j.property]; exact smul_mem_smul_finset hs
  have hrS {s : C} (hs : s ∈ S) : r s ∈ S := by
    have := hmem ⟨_, inv_mem (hr s)⟩ hs
    simpa using this
  let R := S.filter fun s ↦ r s = s
  have key : ((univ : Finset J) ×ˢ R).image (fun q ↦ (q.1 : C) * q.2) = S := by
    ext s
    simp only [mem_image, mem_product, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨j, t, ht, rfl⟩
      exact hmem j (mem_filter.1 ht).1
    · intro hs
      refine ⟨⟨_, hr s⟩, r s, mem_filter.2 ⟨hrS hs, ?_⟩, by simp⟩
      have := hrJ ⟨_, inv_mem (hr s)⟩ s
      simpa using this
  have hinj : Set.InjOn (fun q : J × C ↦ (q.1 : C) * q.2)
      ((univ : Finset J) ×ˢ R : Finset (J × C)) := by
    rintro ⟨j, t⟩ h ⟨j', t'⟩ h' heq
    simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe, R,
      mem_filter] at h h' heq
    have ht : t = t' := by rw [← h.2, ← h'.2, ← hrJ j t, ← hrJ j' t', heq]
    subst ht
    exact Prod.ext (Subtype.ext (mul_right_cancel heq)) rfl
  refine ⟨R, ?_, ?_⟩
  · conv_lhs => rw [← key]
    rw [card_image_of_injOn hinj, card_product, card_univ]
  · conv_lhs => rw [← key]
    rw [prod_image hinj, prod_product]
    exact Finset.prod_congr rfl fun j _ ↦ by simp only [Finset.smul_prod', mul_smul]

/-- A subgroup `H`, as a finset, has stabilizer `H` under left translation. -/
private theorem stabilizer_filter_mem [DecidableEq C] (H : Subgroup C) [DecidablePred (· ∈ H)] :
    stabilizer C (univ.filter (· ∈ H)) = H := by
  rw [← stabilizer_coe_finset, coe_filter_univ]
  exact stabilizer_subgroup H

/-- In a commutative group, a subset of `|H|` elements stable under translation by `H` is a
translate of `H`. -/
private theorem mem_orbit_filter_mem [IsMulCommutative C] [DecidableEq C] {H : Subgroup C}
    [Fintype H] [DecidablePred (· ∈ H)] {S : Finset C} (hS : ∀ h ∈ H, h • S = S)
    (hcard : #S = Fintype.card H) : S ∈ orbit C (univ.filter (· ∈ H)) := by
  obtain ⟨r, hr⟩ := card_pos.1 (hcard ▸ Fintype.card_pos)
  refine ⟨r, eq_of_subset_of_card_le (fun c hc ↦ ?_) ?_⟩
  · obtain ⟨h, hh, rfl⟩ := mem_smul_finset.1 hc
    rw [← hS h (mem_filter.1 hh).2, smul_eq_mul, mul_comm' r h]
    exact smul_mem_smul_finset hr
  · simp [card_smul_finset, hcard, Fintype.card_subtype]

/-- **Norms from subsets.** Let a finite cyclic group `C` act by automorphisms on a commutative
monoid `A`, let `f : A → M` be `C`-invariant, and let `Z` be a subgroup of `M` containing, for all
`m` and `x`, the sum of `f (∏ s ∈ S, s • x)` over the subsets `S` of `C` with `m` elements. Then `Z`
contains `[C : H] • f (∏ h : H, h • x)` for every subgroup `H` of `C` and every `x`. -/
theorem index_nsmul_apply_prod_smul_mem [IsCyclic C] (Z : AddSubgroup M) {f : A → M}
    (hf : ∀ (c : C) (x : A), f (c • x) = f x)
    (h : ∀ (m : ℕ) (x : A), ∑ S ∈ powersetCard m (univ : Finset C), f (∏ s ∈ S, s • x) ∈ Z)
    (H : Subgroup C) [Fintype H] (x : A) : H.index • f (∏ h : H, (h : C) • x) ∈ Z := by
  classical
  induction hm : Fintype.card H using Nat.strong_induction_on generalizing H x with
  | _ m ih =>
  -- `F` is the invariant function on all subsets of `C` whose sum is that of `h m x`.
  let F (S : Finset C) : M := if #S = m then f (∏ s ∈ S, s • x) else 0
  have hF (c : C) (S : Finset C) : F (c • S) = F S := by
    simp only [F, card_smul_finset]
    congr 1
    rw [← hf c (∏ s ∈ S, s • x), smul_prod', ← Finset.image_smul, prod_image (by simp)]
    simp [mul_smul]
  have hsum : ∑ S, F S ∈ Z := by
    convert h m x using 1
    rw [← powerset_univ, powersetCard_eq_filter, sum_filter]
  have := Fintype.ofFinite (orbitRel.Quotient C (Finset C))
  rw [sum_eq_sum_natCard_orbit_nsmul F hF] at hsum
  -- The subset `H` has stabilizer `H`, so its orbit contributes the element of the conclusion.
  let S₀ : Finset C := univ.filter (· ∈ H)
  have hFS₀ : F S₀ = f (∏ h : H, (h : C) • x) := by
    simp only [F, S₀, ← hm, Fintype.card_subtype, ↓reduceIte]
    exact congrArg f (prod_subtype _ (by simp) _)
  let ω₀ : orbitRel.Quotient C (Finset C) := Quotient.mk _ S₀
  have hterm : Nat.card (orbit C ω₀.out) • F ω₀.out = H.index • f (∏ h : H, (h : C) • x) := by
    have hω₀ : ω₀.out ∈ orbit C S₀ := orbitRel_apply.1 (Quotient.exact (Quotient.out_eq ω₀))
    obtain ⟨c, hc⟩ := mem_orbit_iff.1 hω₀
    rw [orbit_eq_iff.2 hω₀, Nat.card_coe_set_eq, ← index_stabilizer, stabilizer_filter_mem,
      ← hFS₀, ← hc]
    exact congrArg _ (hF c S₀)
  rw [Fintype.sum_eq_add_sum_compl ω₀, hterm] at hsum
  refine (Z.add_mem_cancel_right (sum_mem fun ω hω ↦ ?_)).1 hsum
  -- The orbit of any other subset, with stabilizer `J`, contributes an element of `Z`.
  by_cases hcard : #ω.out = m
  swap
  · simp [F, hcard]
  let J := stabilizer C ω.out
  obtain ⟨R, hR, hprod⟩ := exists_prod_smul_eq_prod_subgroup J (S := ω.out) (fun j hj ↦ hj) x
  simp only [F, hcard, ↓reduceIte, hprod, Nat.card_coe_set_eq, ← index_stabilizer]
  -- The order of `J` divides `m`. If it is `m`, then `J = H` as `C` is cyclic, so the subset is a
  -- translate of `H`.
  have hdvd : Fintype.card J ∣ m := ⟨#R, hcard.symm.trans hR⟩
  refine ih _ ((Nat.le_of_dvd (hm ▸ Fintype.card_pos) hdvd).lt_of_ne fun heq ↦ ?_) J _ rfl
  have hJH : J = H :=
    IsCyclic.subgroup_eq_iff_card_eq.2 (by simp [Nat.card_eq_fintype_card, heq, hm])
  refine (mem_compl.1 hω) (mem_singleton.2 ?_)
  rw [← Quotient.out_eq ω]
  exact Quotient.sound (orbitRel_apply.2 (mem_orbit_filter_mem (H := H)
    (fun j hj ↦ (hJH ▸ hj : j ∈ J)) (hcard.trans hm.symm)))

end TauCeti
