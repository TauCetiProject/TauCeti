/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Noncommutative.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Ideals, simplicity and centre of crossed products with commutative coefficients

Let `c` be a crossed system of a monoid `G` with coefficients in a commutative ring `S`, which need
not be a domain. The action of `G` on `S` is called free here if for each `g ≠ 1` the only `x : S`
with `x * (g s - s) = 0` for all `s` is `0`. Under this assumption we compute the centralizer of
`S`, show that each nonzero two-sided ideal of the crossed product contains a nonzero element of
`S`, characterize simplicity by the `G`-stable ideals of `S`, and compute the centre. The
coefficient ideals, the centralizer and the centre are treated for a monoid `G`; the results on
nonzero ideals and on simplicity need a group.

## Main results

* `TauCeti.CrossedSystem.Algebra.coeffIdeal`: the two-sided ideal of the elements with all
  coefficients in a stable two-sided ideal of the coefficients (no commutativity is needed).
* `TauCeti.CrossedSystem.Algebra.forall_commute_inc_iff_mem_range_inc`: the centralizer of `S`
  is `S`.
* `TauCeti.CrossedSystem.Algebra.exists_ne_zero_and_inc_mem`: a nonzero two-sided ideal contains a
  nonzero element of `S`.
* `TauCeti.CrossedSystem.Algebra.isSimpleRing_iff`: the crossed product is simple if and only if
  `S` is nontrivial and its only `G`-stable ideals are `⊥` and `⊤`.
* `TauCeti.CrossedSystem.Algebra.isSimpleRing_of_injective_action`: over a coefficient field,
  an injective action gives a simple crossed product.
* `TauCeti.CrossedSystem.Algebra.mem_center_iff`: the centre consists of the `G`-fixed elements
  of `S`.

## References

The argument with an element of minimal support and the computation of the centre follow
`TauCeti.CrossedProduct.exists_ne_zero_and_inc_mem` and `TauCeti.CrossedProduct.instIsCentral` in
`TauCeti/Algebra/CrossedProduct/CentralSimple.lean`.

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, §4.4.
* G. Karpilovsky, *Projective Representations of Finite Groups* (1985).
-/

public section

namespace TauCeti.CrossedSystem.Algebra

universe u v w

section Ring

variable {k : Type u} {D : Type v} {G : Type w} [CommSemiring k] [Monoid G] [Ring D]
  [_root_.Algebra k D] (c : CrossedSystem k D G)

/-- The two-sided ideal of the crossed product formed by the elements with all coefficients in `J`,
where `J` is a two-sided ideal of the coefficients that is stable under the automorphisms of the
crossed system. -/
noncomputable def coeffIdeal (J : TwoSidedIdeal D) (hJ : ∀ g, ∀ d ∈ J, c.action g d ∈ J) :
    TwoSidedIdeal (Algebra c) :=
  .mk' {a | ∀ g, (basis c).repr a g ∈ J}
    (fun g => by simp [J.zero_mem])
    (fun ha hb g => by simpa using J.add_mem (ha g) (hb g))
    (fun ha g => by simpa using J.neg_mem (ha g))
    (fun {x y} hy g => by
      simp only [mul_def, Finsupp.sum, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      exact sum_mem fun h _ => sum_mem fun j _ =>
        J.mul_mem_right _ _ (J.mul_mem_right _ _ (J.mul_mem_left _ _ (hJ _ _ (hy _)))))
    (fun {x y} hx g => by
      simp only [mul_def, Finsupp.sum, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      exact sum_mem fun h _ => sum_mem fun j _ =>
        J.mul_mem_right _ _ (J.mul_mem_right _ _ (J.mul_mem_right _ _ (hx _))))

/-- An element lies in `coeffIdeal c J hJ` if and only if all its coefficients lie in `J`. -/
@[simp]
theorem mem_coeffIdeal {J : TwoSidedIdeal D} {hJ : ∀ g, ∀ d ∈ J, c.action g d ∈ J}
    {a : Algebra c} : a ∈ coeffIdeal c J hJ ↔ ∀ g, (basis c).repr a g ∈ J :=
  TwoSidedIdeal.mem_mk' ..

/-- A coefficient lies in `coeffIdeal c J hJ` if and only if it lies in `J`. -/
@[simp high]
theorem inc_mem_coeffIdeal {J : TwoSidedIdeal D} {hJ : ∀ g, ∀ d ∈ J, c.action g d ∈ J}
    {d : D} : inc c d ∈ coeffIdeal c J hJ ↔ d ∈ J := by
  classical
  rw [mem_coeffIdeal]
  refine ⟨fun h => by simpa using h 1, fun h g => ?_⟩
  rw [repr_inc, Finsupp.single_apply]
  split_ifs
  exacts [h, J.zero_mem]

end Ring

section CommRingMonoid

variable {k : Type u} {S : Type v} {G : Type w} [CommSemiring k] [Monoid G] [CommRing S]
  [_root_.Algebra k S] (c : CrossedSystem k S G)

/-- If the action of `G` on the commutative coefficient ring is free (for `g ≠ 1`, only `x = 0`
satisfies `x * (g s - s) = 0` for all `s`), then an element of the crossed product commutes with
all coefficients if and only if it is a coefficient. -/
theorem forall_commute_inc_iff_mem_range_inc
    (hfree : ∀ g ≠ 1, ∀ x : S, (∀ s, x * (c.action g s - s) = 0) → x = 0) (a : Algebra c) :
    (∀ s, Commute a (inc c s)) ↔ a ∈ Set.range (inc c) := by
  constructor
  · intro h
    refine ⟨(basis c).repr a 1, (basis c).repr.injective ?_⟩
    ext g
    rw [repr_inc]
    by_cases hg : g = 1
    · simp [hg]
    · rw [Finsupp.single_eq_of_ne hg, eq_comm]
      refine hfree g hg _ fun s => ?_
      have hs := congrArg (fun b => (basis c).repr b g) (h s).eq
      simp only [repr_mul_inc, repr_inc_mul] at hs
      rw [mul_sub, hs, mul_comm, sub_self]
  · rintro ⟨t, rfl⟩ s
    exact (Commute.all t s).map (inc c)

/-- If the action of `G` on the commutative coefficient ring is free (for `g ≠ 1`, only `x = 0`
satisfies `x * (g s - s) = 0` for all `s`), then the centre of the crossed product consists of the
coefficients fixed by `G`. -/
theorem mem_center_iff
    (hfree : ∀ g ≠ 1, ∀ x : S, (∀ s, x * (c.action g s - s) = 0) → x = 0) (a : Algebra c) :
    a ∈ Subalgebra.center k (Algebra c) ↔ ∃ s : S, (∀ g, c.action g s = s) ∧ inc c s = a := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := (forall_commute_inc_iff_mem_range_inc c hfree a).1 fun s => (h _).symm
    refine ⟨s, fun g => ?_, rfl⟩
    have hg := h (basis c g)
    rw [basis_mul_inc, ← smul_def, ← smul_def] at hg
    simpa using congrArg (fun b => (basis c).repr b g) hg
  · rintro ⟨s, hs, rfl⟩ b
    induction b using induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | smul_basis g d =>
      rw [smul_def, mul_assoc, basis_mul_inc, hs]
      exact ((Commute.all d s).map (inc c)).left_comm _

end CommRingMonoid

section CommRing

variable {k : Type u} {S : Type v} {G : Type w} [CommSemiring k] [Group G] [CommRing S]
  [_root_.Algebra k S] (c : CrossedSystem k S G)

/-- If the action of `G` on the commutative coefficient ring is free (for `g ≠ 1`, only `x = 0`
satisfies `x * (g s - s) = 0` for all `s`), then each nonzero two-sided ideal of the crossed
product contains a nonzero coefficient. -/
theorem exists_ne_zero_and_inc_mem
    (hfree : ∀ g ≠ 1, ∀ x : S, (∀ s, x * (c.action g s - s) = 0) → x = 0)
    {I : TwoSidedIdeal (Algebra c)} (hI : I ≠ ⊥) : ∃ y : S, y ≠ 0 ∧ inc c y ∈ I := by
  classical
  obtain ⟨a, haI, ha⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.2 hI)
  rw [TwoSidedIdeal.mem_bot] at ha
  induction hn : ((basis c).repr a).support.card using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    obtain ⟨g₀, hg₀⟩ := Finsupp.support_nonempty_iff.2
      ((basis c).repr.map_ne_zero_iff.2 ha)
    -- translate `g₀` to the identity
    set b := a * basis c g₀⁻¹ with hb
    have hbI : b ∈ I := I.mul_mem_right _ _ haI
    have hbg (g : G) : (basis c).repr b g =
        (basis c).repr a (g * g₀) * c.factor (g * g₀) g₀⁻¹ := by
      rw [hb, repr_mul_basis, inv_inv]
    have hb1 : (basis c).repr b 1 ≠ 0 := by
      rw [hbg, one_mul, Ne, Units.mul_left_eq_zero]
      exact Finsupp.mem_support_iff.1 hg₀
    have hcard : ((basis c).repr b).support.card ≤ n := by
      refine hn ▸ Finset.card_le_card_of_injOn (· * g₀) (fun g hg => ?_)
        (mul_left_injective g₀).injOn
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hbg] at hg
      exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hg)
    by_cases hcomm : ∀ s, Commute b (inc c s)
    · obtain ⟨y, hy⟩ := (forall_commute_inc_iff_mem_range_inc c hfree b).1 hcomm
      refine ⟨y, fun h0 => hb1 ?_, hy ▸ hbI⟩
      rw [← hy, h0, map_zero, map_zero, zero_apply]
    · obtain ⟨s, hs⟩ := not_forall.1 hcomm
      set d := b * inc c s - inc c s * b with hd
      have hdg (g : G) : (basis c).repr d g = (basis c).repr b g * (c.action g s - s) := by
        simp only [hd, map_sub, sub_apply, repr_mul_inc, repr_inc_mul]
        ring
      have hsub : ((basis c).repr d).support ⊆ ((basis c).repr b).support.erase 1 := by
        intro g hg
        rw [Finsupp.mem_support_iff, hdg] at hg
        refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hg)⟩
        rintro rfl
        simp at hg
      have hlt := (Finset.card_le_card hsub).trans_lt
        (Finset.card_erase_lt_of_mem (Finsupp.mem_support_iff.2 hb1))
      exact ih _ (hlt.trans_le hcard) d
        (I.sub_mem (I.mul_mem_right _ _ hbI) (I.mul_mem_left _ _ hbI))
        (sub_ne_zero.2 hs) rfl

/-- If the action of `G` on the commutative coefficient ring `S` is free (for `g ≠ 1`, only `x = 0`
satisfies `x * (g s - s) = 0` for all `s`), then the crossed product is a simple ring if and only
if `S` is nontrivial and each ideal of `S` stable under `G` is `⊥` or `⊤`. -/
theorem isSimpleRing_iff
    (hfree : ∀ g ≠ 1, ∀ x : S, (∀ s, x * (c.action g s - s) = 0) → x = 0) :
    IsSimpleRing (Algebra c) ↔ Nontrivial S ∧
      ∀ J : Ideal S, (∀ g, ∀ s ∈ J, c.action g s ∈ J) → J = ⊥ ∨ J = ⊤ := by
  constructor
  · intro h
    refine ⟨Module.nontrivial S (Algebra c), fun J hJ => ?_⟩
    have hJ' (g : G) (s : S) (hs : s ∈ J.toTwoSided) : c.action g s ∈ J.toTwoSided :=
      Ideal.mem_toTwoSided.2 (hJ g s (Ideal.mem_toTwoSided.1 hs))
    rcases h.simple.eq_bot_or_eq_top (coeffIdeal c J.toTwoSided hJ') with h0 | h1
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun s hs => ?_)
      have hmem : inc c s ∈ coeffIdeal c J.toTwoSided hJ' :=
        (inc_mem_coeffIdeal c).2 (Ideal.mem_toTwoSided.2 hs)
      rw [h0, TwoSidedIdeal.mem_bot] at hmem
      exact inc_injective (hmem.trans (map_zero _).symm)
    · refine Or.inr ((Ideal.eq_top_iff_one J).2 ?_)
      have hmem : (1 : Algebra c) ∈ coeffIdeal c J.toTwoSided hJ' := h1 ▸ TwoSidedIdeal.mem_top _
      rw [← map_one (inc c), inc_mem_coeffIdeal, Ideal.mem_toTwoSided] at hmem
      exact hmem
  · rintro ⟨_, hS⟩
    refine .of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun hI => ?_
    have hstab (g : G) (s : S) (hs : s ∈ I.asIdeal.comap (inc c)) :
        c.action g s ∈ I.asIdeal.comap (inc c) := by
      rw [Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal] at hs ⊢
      have h : inc c (c.action g s) * basis c g ∈ I := by
        rw [← basis_mul_inc]
        exact I.mul_mem_left _ _ hs
      simpa only [RingHom.coe_coe, mul_assoc, (isUnit_basis c g).mul_val_inv, mul_one]
        using I.mul_mem_right _ ↑(isUnit_basis c g).unit⁻¹ h
    obtain ⟨y, hy, hmem⟩ := exists_ne_zero_and_inc_mem c hfree hI
    rcases hS _ hstab with h0 | h1
    · exact absurd ((Submodule.eq_bot_iff _).1 h0 y (TwoSidedIdeal.mem_asIdeal.2 hmem)) hy
    · have h : (1 : S) ∈ I.asIdeal.comap (inc c) := h1 ▸ Submodule.mem_top
      rw [Ideal.mem_comap, map_one, TwoSidedIdeal.mem_asIdeal] at h
      exact I.one_mem_iff.1 h

end CommRing

section Field

variable {k : Type u} {S : Type v} {G : Type w} [CommSemiring k] [Group G] [Field S]
  [_root_.Algebra k S] {c : CrossedSystem k S G}

/-- If the action `c.action` of `G` on the coefficient field `S` is injective, then the crossed
product of `c` is a simple ring. This is the field case of `isSimpleRing_iff`. -/
theorem isSimpleRing_of_injective_action (hc : Function.Injective c.action) :
    IsSimpleRing (Algebra c) := by
  refine (isSimpleRing_iff c fun g hg x hx ↦ ?_).2
    ⟨inferInstance, fun J _ ↦ eq_bot_or_eq_top J⟩
  obtain ⟨y, hy⟩ : ∃ y : S, c.action g y ≠ y := by
    by_contra! hall
    exact hg (hc (by rw [c.action_one]; exact AlgEquiv.ext hall))
  exact (mul_eq_zero.1 (hx y)).resolve_right (sub_ne_zero.2 hy)

end Field

end TauCeti.CrossedSystem.Algebra
