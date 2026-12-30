/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.OreExtension.OrderedSkewMonoid.Basic
public import TauCeti.Algebra.OreExtension.OreSet

import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Monoid algebras of ordered skew monoids

When `(B, ≤)` is a well-ordered set equipped with a `TauCeti.SkewBasisAction`, each initial segment
`M_≤b` of `TauCeti.OrderedSkewMonoid α` gives a ring isomorphism
`R[submonoidLt α b][X; shiftHom α b] ≃+* R[submonoidLe α b]`
(`TauCeti.OrderedSkewMonoid.monoidAlgebraSubmonoidLeEquiv`). Consequently, when `R` is a left Ore
domain (a ring without zero divisors whose nonzero elements form a left Ore set), the monoid
algebra `R[OrderedSkewMonoid α]` is again a left Ore domain
(`TauCeti.OrderedSkewMonoid.noZeroDivisors_monoidAlgebra` and
`TauCeti.OrderedSkewMonoid.oreSetNonZeroDivisors_monoidAlgebra`).

## Main definitions and results

* `TauCeti.OrderedSkewMonoid.monoidAlgebraSubmonoidLeEquiv`: the ring isomorphism
  `R[submonoidLt α b][X; shiftHom α b] ≃+* R[submonoidLe α b]`.
* `TauCeti.OrderedSkewMonoid.noZeroDivisors_monoidAlgebra`: `R[OrderedSkewMonoid α]` has no zero
  divisors when `B` is well-ordered and `R` is a left Ore domain.
* `TauCeti.OrderedSkewMonoid.oreSetNonZeroDivisors_monoidAlgebra`: the nonzero elements of
  `R[OrderedSkewMonoid α]` form a left Ore set (Jategaonkar's Theorem 2.8).

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, §2 (Theorem 2.8, p. 424).
-/

public section

namespace TauCeti.OrderedSkewMonoid

open Cardinal OreLocalization
open scoped nonZeroDivisors

variable {B : Type*} [LinearOrder B] {α : SkewBasisAction B}

private theorem coeff_finset_sum_apply {ι R M : Type*} [Semiring R]
    (s : Finset ι) (g : ι → MonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha, MonoidAlgebra.coeff_add]

private theorem monoidAlgebra_sum_single {R M : Type*} [Semiring R]
    (f : MonoidAlgebra R M) :
    ∑ m ∈ f.coeff.support, MonoidAlgebra.single m (f.coeff m) = f := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext m
  rw [coeff_finset_sum_apply]
  have hsingle (u : M) : (MonoidAlgebra.single u (f.coeff u)).coeff m =
      if m = u then f.coeff u else 0 := by
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [hsingle, Finset.sum_ite_eq, Finsupp.mem_support_iff]
  by_cases h : f.coeff m = 0 <;> simp [h]

private theorem toMonoidAlgebraSubmonoidLe_rel (R : Type*) [Ring R] (b : B)
    (p : MonoidAlgebra R (submonoidLt α b)) :
    MonoidAlgebra.single (ofLe α b) 1 *
        MonoidAlgebra.mapDomainRingHom R (submonoidLtToLe α b) p =
      MonoidAlgebra.mapDomainRingHom R (submonoidLtToLe α b)
          ((MonoidAlgebra.mapDomainRingHom R (shiftHom α b)).toIntAlgHom p) *
        MonoidAlgebra.single (ofLe α b) 1 +
      MonoidAlgebra.mapDomainRingHom R (submonoidLtToLe α b)
        ((0 : SigmaDerivation
          (MonoidAlgebra.mapDomainRingHom R (shiftHom α b)).toIntAlgHom) p) := by
  rw [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, mul_add, hf, hg, map_add, map_add, add_mul]
  | single m r =>
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      RingHom.toIntAlgHom_apply, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 1
    exact Subtype.ext (by
      simp only [Submonoid.coe_mul, coe_ofLe, coe_submonoidLtToLe]
      exact of_mul_eq_shiftHom_mul_of b m)

private noncomputable def toMonoidAlgebraSubmonoidLe (R : Type*) [Ring R] (b : B) :
    OreExtension ((MonoidAlgebra.mapDomainRingHom R (shiftHom α b)).toIntAlgHom) 0 →+*
      MonoidAlgebra R (submonoidLe α b) :=
  OreExtension.lift (MonoidAlgebra.mapDomainRingHom R (submonoidLtToLe α b))
    (MonoidAlgebra.single (ofLe α b) 1) (toMonoidAlgebraSubmonoidLe_rel (α := α) R b)

private theorem toMonoidAlgebraSubmonoidLe_monomial (R : Type*) [Ring R] (b : B)
    (n : ℕ) (m : submonoidLt α b) (r : R) :
    toMonoidAlgebraSubmonoidLe (α := α) R b (OreExtension.monomial n (MonoidAlgebra.single m r)) =
      MonoidAlgebra.single (submonoidLtToLe α b m * ofLe α b ^ n) r := by
  rw [toMonoidAlgebraSubmonoidLe, ← OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    OreExtension.lift_C, OreExtension.lift_X, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.single_mul_single, mul_one]

private theorem coeff_toMonoidAlgebraSubmonoidLe_monomial (R : Type*) [Ring R] (b : B)
    (i n : ℕ) (f : MonoidAlgebra R (submonoidLt α b)) (m : submonoidLt α b) :
    (toMonoidAlgebraSubmonoidLe (α := α) R b (OreExtension.monomial i f)).coeff
      ((submonoidLeEquivProd α b).symm (m, n)) = if i = n then f.coeff m else 0 := by
  classical
  conv_lhs => rw [← monoidAlgebra_sum_single f]
  have hmap :
      OreExtension.monomial
        (σ := (MonoidAlgebra.mapDomainRingHom R (shiftHom α b)).toIntAlgHom)
        (δ := 0) i (∑ u ∈ f.coeff.support, MonoidAlgebra.single u (f.coeff u)) =
      ∑ u ∈ f.coeff.support, OreExtension.monomial i (MonoidAlgebra.single u (f.coeff u)) :=
    map_sum (OreExtension.monomial i) _ _
  rw [hmap, map_sum, coeff_finset_sum_apply]
  have hterm (u : submonoidLt α b) :
      (toMonoidAlgebraSubmonoidLe (α := α) R b
        (OreExtension.monomial i (MonoidAlgebra.single u (f.coeff u)))).coeff
        ((submonoidLeEquivProd α b).symm (m, n)) =
        if u = m ∧ i = n then f.coeff m else 0 := by
    rw [toMonoidAlgebraSubmonoidLe_monomial, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff : (submonoidLeEquivProd α b).symm (m, n) = submonoidLtToLe α b u * ofLe α b ^ i ↔
        u = m ∧ i = n := by
      rw [← submonoidLeEquivProd_symm_apply (α := α) b (u, i),
        (submonoidLeEquivProd α b).symm.injective.eq_iff, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    by_cases h : u = m ∧ i = n
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h.1]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  simp only [hterm]
  by_cases hi : i = n
  · subst hi
    simp only [and_true, ite_true, Finset.sum_ite_eq', Finsupp.mem_support_iff, ite_not]
    by_cases hm : f.coeff m = 0 <;> simp [hm]
  · simp [hi]

/-- The ring isomorphism `R[submonoidLt α b][X; shiftHom α b] ≃+* R[submonoidLe α b]`. -/
noncomputable def monoidAlgebraSubmonoidLeEquiv (R : Type*) [Ring R] (b : B) :
    OreExtension ((MonoidAlgebra.mapDomainRingHom R (shiftHom α b)).toIntAlgHom) 0 ≃+*
      MonoidAlgebra R (submonoidLe α b) :=
  RingEquiv.ofBijective (toMonoidAlgebraSubmonoidLe (α := α) R b) ⟨by
    rw [injective_iff_map_eq_zero]
    intro p hp
    ext n m
    rw [OreExtension.coeff_zero, MonoidAlgebra.coeff_zero, zero_apply]
    have hval := congrArg (fun f : MonoidAlgebra R (submonoidLe α b) ↦
      f.coeff ((submonoidLeEquivProd α b).symm (m, n))) hp
    rw [← OreExtension.sum_monomial_eq p, map_sum, coeff_finset_sum_apply,
      MonoidAlgebra.coeff_zero, zero_apply] at hval
    simp only [coeff_toMonoidAlgebraSubmonoidLe_monomial, Finset.sum_ite_eq',
      Finsupp.mem_support_iff] at hval
    by_cases hn : p.toFinsupp n = 0
    · simp [OreExtension.coeff_def, hn]
    · simpa [hn] using hval,
  fun f ↦ by
    induction f using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add f g hf hg =>
      obtain ⟨pf, rfl⟩ := hf
      obtain ⟨pg, rfl⟩ := hg
      exact ⟨pf + pg, map_add _ _ _⟩
    | single m r =>
      refine ⟨OreExtension.monomial (submonoidLeEquivProd α b m).2
        (MonoidAlgebra.single (submonoidLeEquivProd α b m).1 r), ?_⟩
      rw [toMonoidAlgebraSubmonoidLe_monomial]
      congr 1
      rw [← submonoidLeEquivProd_symm_apply]
      exact (submonoidLeEquivProd α b).symm_apply_apply m⟩

/-! ### Left Ore domains over well-ordered bases -/

private theorem pull_submonoidOfClosed {R : Type*} [Ring R] {S : Set B}
    (hS : ∀ a ∈ S, ∀ b ∈ S, b < a → α.act a b ∈ S)
    {p : MonoidAlgebra R (OrderedSkewMonoid α)}
    (hp : ∀ m ∈ p.coeff.support, ∀ x ∈ m.val, x ∈ S) :
    ∃ p' : MonoidAlgebra R (submonoidOfClosed α S hS),
      MonoidAlgebra.mapDomainRingHom R (submonoidOfClosed α S hS).subtype p' = p := by
  classical
  refine ⟨∑ m ∈ p.coeff.support.attach,
    MonoidAlgebra.single ⟨m.val, mem_submonoidOfClosed.mpr (hp m.val m.property)⟩
      (p.coeff m.val), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← monoidAlgebra_sum_single p, ← Finset.sum_attach p.coeff.support]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

private theorem eq_single_one_of_forall_val_eq_nil {R : Type*} [Ring R]
    {p : MonoidAlgebra R (OrderedSkewMonoid α)} (hp : ∀ m ∈ p.coeff.support, m.val = []) :
    p = MonoidAlgebra.single 1 (p.coeff 1) := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext m
  by_cases hm : m = 1
  · subst hm; simp
  · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hm]
    by_contra h0
    exact hm (OrderedSkewMonoid.ext (hp m (Finsupp.mem_support_iff.mpr h0)))

private theorem pair_mem_submonoidLe_of_lt {R : Type*} [Ring R] {b : B}
    (f g : MonoidAlgebra R (submonoidLt α b)) :
    (∃ (c : B) (hcb : c < b) (f' g' : MonoidAlgebra R (submonoidLe α c)),
      MonoidAlgebra.mapDomainRingHom R
        (Submonoid.inclusion (submonoidLe_le_submonoidLt hcb)) f' = f ∧
      MonoidAlgebra.mapDomainRingHom R
        (Submonoid.inclusion (submonoidLe_le_submonoidLt hcb)) g' = g) ∨
    (f = MonoidAlgebra.single 1 (f.coeff 1) ∧ g = MonoidAlgebra.single 1 (g.coeff 1)) := by
  classical
  let s : Finset (submonoidLt α b) := f.coeff.support ∪ g.coeff.support
  let letters : Finset B := s.biUnion fun m ↦ m.val.val.toFinset
  by_cases hne : letters.Nonempty
  · let c : B := letters.max' hne
    have hcb : c < b := by
      obtain ⟨m, _, hx⟩ := Finset.mem_biUnion.mp (Finset.max'_mem letters hne)
      exact (mem_submonoidLt.mp m.property) _ (List.mem_toFinset.mp hx)
    have hpull (p : MonoidAlgebra R (submonoidLt α b)) (hp : p.coeff.support ⊆ s) :
        ∃ p' : MonoidAlgebra R (submonoidLe α c),
          MonoidAlgebra.mapDomainRingHom R
            (Submonoid.inclusion (submonoidLe_le_submonoidLt hcb)) p' = p := by
      refine ⟨∑ m ∈ p.coeff.support.attach,
        MonoidAlgebra.single ⟨m.val.val, mem_submonoidLe.mpr fun x hx ↦ Finset.le_max' letters x
          (Finset.mem_biUnion.mpr ⟨m.val, hp m.property, List.mem_toFinset.mpr hx⟩)⟩
          (p.coeff m.val), ?_⟩
      rw [map_sum]
      conv_rhs => rw [← monoidAlgebra_sum_single p, ← Finset.sum_attach p.coeff.support]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
      rfl
    obtain ⟨f', hf'⟩ := hpull f Finset.subset_union_left
    obtain ⟨g', hg'⟩ := hpull g Finset.subset_union_right
    exact Or.inl ⟨c, hcb, f', g', hf', hg'⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hconst (p : MonoidAlgebra R (submonoidLt α b)) (hp : p.coeff.support ⊆ s) :
        p = MonoidAlgebra.single 1 (p.coeff 1) := by
      apply MonoidAlgebra.coeff_injective; ext m
      by_cases hm : m = 1
      · subst hm; simp
      · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hm]
        by_contra h0
        have hnil : m.val.val = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
          have : x ∈ letters := Finset.mem_biUnion.mpr ⟨m, hp (Finsupp.mem_support_iff.mpr h0),
            List.mem_toFinset.mpr hx⟩
          simp [hne] at this
        exact hm (Subtype.ext (OrderedSkewMonoid.ext hnil))
    exact Or.inr ⟨hconst f Finset.subset_union_left, hconst g Finset.subset_union_right⟩

private theorem noZeroDivisors_and_oreSet_of_submonoidLt
    {R : Type*} [Ring R] [NoZeroDivisors R] [OreSet R⁰] {b : B}
    (ih : ∀ c < b, NoZeroDivisors (MonoidAlgebra R (submonoidLe α c)) ∧
      Nonempty (OreSet (MonoidAlgebra R (submonoidLe α c))⁰)) :
    NoZeroDivisors (MonoidAlgebra R (submonoidLt α b)) ∧
      Nonempty (OreSet (MonoidAlgebra R (submonoidLt α b))⁰) := by
  have hle_inj (c : B) (hcb : c < b) :
      Function.Injective (MonoidAlgebra.mapDomainRingHom R
        (Submonoid.inclusion (S := submonoidLe α c) (T := submonoidLt α b)
          (submonoidLe_le_submonoidLt hcb))) :=
    MonoidAlgebra.mapDomain_injective fun _ _ h ↦ Subtype.ext (by
      exact congrArg (fun x : submonoidLt α b ↦ x.val) h)
  have hnd : NoZeroDivisors (MonoidAlgebra R (submonoidLt α b)) := ⟨fun {f g} hfg ↦ by
    rcases pair_mem_submonoidLe_of_lt f g with ⟨c, hcb, f', g', rfl, rfl⟩ | ⟨hf, hg⟩
    · have := (ih c hcb).1
      rw [← map_mul, map_eq_zero_iff _ (hle_inj c hcb)] at hfg
      exact (mul_eq_zero.mp hfg).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    · rw [hf, hg] at hfg ⊢
      rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_eq_zero] at hfg
      exact (mul_eq_zero.mp hfg).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩
  have := hnd
  refine ⟨hnd, nonempty_oreSet_iff_of_noZeroDivisors.mpr fun f s ↦ ?_⟩
  rcases pair_mem_submonoidLe_of_lt f s.val with ⟨c, hcb, f', s', rfl, hs'⟩ | ⟨hf, hs'⟩
  · have := (ih c hcb).1; have := (ih c hcb).2.some
    cases subsingleton_or_nontrivial R
    · exact ⟨0, 1, Subsingleton.elim _ _⟩
    have hs'0 : s' ≠ 0 := fun h ↦ nonZeroDivisors.coe_ne_zero s (by rw [← hs', h, map_zero])
    obtain ⟨v', u', huv'⟩ := oreCondition f' ⟨s', mem_nonZeroDivisors_of_ne_zero hs'0⟩
    have hu'0 := (map_ne_zero_iff _ (hle_inj c hcb)).mpr (nonZeroDivisors.coe_ne_zero u')
    exact ⟨_, ⟨_, mem_nonZeroDivisors_of_ne_zero hu'0⟩, by
      rw [← hs', ← map_mul, ← map_mul]; exact congrArg _ huv'⟩
  · cases subsingleton_or_nontrivial R
    · exact ⟨0, 1, Subsingleton.elim _ _⟩
    have hrs0 : s.val.coeff 1 ≠ 0 := fun h ↦
      nonZeroDivisors.coe_ne_zero s (by rw [hs', h, MonoidAlgebra.single_zero])
    obtain ⟨v', u', huv'⟩ := oreCondition (f.coeff 1) ⟨_, mem_nonZeroDivisors_of_ne_zero hrs0⟩
    have hu'0 : MonoidAlgebra.single (1 : submonoidLt α b) (u' : R) ≠ 0 := by
      simp [nonZeroDivisors.coe_ne_zero u']
    exact ⟨MonoidAlgebra.single 1 v', ⟨_, mem_nonZeroDivisors_of_ne_zero hu'0⟩, by
      rw [hf, hs', MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        mul_one, huv']⟩

private theorem noZeroDivisors_and_oreSet_submonoidLe [WellFoundedLT B]
    {R : Type*} [Ring R] [NoZeroDivisors R] [OreSet R⁰] (b : B) :
    NoZeroDivisors (MonoidAlgebra R (submonoidLe α b)) ∧
      Nonempty (OreSet (MonoidAlgebra R (submonoidLe α b))⁰) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    obtain ⟨hnd, ⟨hore⟩⟩ := noZeroDivisors_and_oreSet_of_submonoidLt (α := α) (R := R) ih
    let _ := hnd
    let _ := hore
    have hσ_inj : Function.Injective
        ((MonoidAlgebra.mapDomainRingHom R (shiftHom α b)).toIntAlgHom) :=
      MonoidAlgebra.mapDomain_injective (shiftHom_injective b)
    let e := monoidAlgebraSubmonoidLeEquiv (α := α) R b
    let _ := OreExtension.noZeroDivisors (δ := 0) hσ_inj
    let _ := OreExtension.oreSetNonZeroDivisors (δ := 0) hσ_inj
    have hndLe : NoZeroDivisors (MonoidAlgebra R (submonoidLe α b)) :=
      e.symm.toMulEquiv.injective.noZeroDivisors e.symm e.symm.map_zero e.symm.map_mul
    let _ := hndLe
    refine ⟨hndLe, nonempty_oreSet_iff_of_noZeroDivisors.mpr fun f s ↦ ?_⟩
    cases subsingleton_or_nontrivial R
    · exact ⟨0, 1, Subsingleton.elim _ _⟩
    have h0 : e.symm s.val ≠ 0 := by simp [nonZeroDivisors.coe_ne_zero s]
    obtain ⟨v, u, huv⟩ := oreCondition (e.symm f) ⟨e.symm s.val, mem_nonZeroDivisors_of_ne_zero h0⟩
    refine ⟨e v, ⟨e u.val, mem_nonZeroDivisors_of_ne_zero (by
      simp [nonZeroDivisors.coe_ne_zero u])⟩, ?_⟩
    have := congrArg e huv
    simp only [map_mul, RingEquiv.apply_symm_apply] at this
    exact this

private theorem pair_mem_submonoidLe_or_const {R : Type*} [Ring R]
    (f g : MonoidAlgebra R (OrderedSkewMonoid α)) :
    (∃ (c : B) (f' g' : MonoidAlgebra R (submonoidLe α c)),
      MonoidAlgebra.mapDomainRingHom R (submonoidLe α c).subtype f' = f ∧
      MonoidAlgebra.mapDomainRingHom R (submonoidLe α c).subtype g' = g) ∨
    (f = MonoidAlgebra.single 1 (f.coeff 1) ∧ g = MonoidAlgebra.single 1 (g.coeff 1)) := by
  classical
  let s : Finset (OrderedSkewMonoid α) := f.coeff.support ∪ g.coeff.support
  let letters : Finset B := s.biUnion fun m ↦ m.val.toFinset
  by_cases hne : letters.Nonempty
  · let c : B := letters.max' hne
    have hc : ∀ m ∈ s, ∀ x ∈ m.val, x ≤ c := fun m hm x hx ↦
      Finset.le_max' letters x (Finset.mem_biUnion.mpr ⟨m, hm, List.mem_toFinset.mpr hx⟩)
    have hpull (p : MonoidAlgebra R (OrderedSkewMonoid α)) (hp : p.coeff.support ⊆ s) :
        ∃ p' : MonoidAlgebra R (submonoidLe α c),
          MonoidAlgebra.mapDomainRingHom R (submonoidLe α c).subtype p' = p := by
      refine ⟨∑ m ∈ p.coeff.support.attach,
        MonoidAlgebra.single ⟨m.val, mem_submonoidLe.mpr (hc m.val (hp m.property))⟩
          (p.coeff m.val), ?_⟩
      rw [map_sum]
      conv_rhs => rw [← monoidAlgebra_sum_single p, ← Finset.sum_attach p.coeff.support]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    obtain ⟨f', hf'⟩ := hpull f Finset.subset_union_left
    obtain ⟨g', hg'⟩ := hpull g Finset.subset_union_right
    exact Or.inl ⟨c, f', g', hf', hg'⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hnil (t : Finset (OrderedSkewMonoid α)) (ht : t ⊆ s) :
        ∀ m ∈ t, m.val = [] := fun m hm ↦ List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
      have : x ∈ letters := Finset.mem_biUnion.mpr ⟨m, ht hm, List.mem_toFinset.mpr hx⟩
      simp [hne] at this
    exact Or.inr
      ⟨eq_single_one_of_forall_val_eq_nil (hnil f.coeff.support Finset.subset_union_left),
       eq_single_one_of_forall_val_eq_nil (hnil g.coeff.support Finset.subset_union_right)⟩

/-- Over a well-ordered base `B` and a left Ore domain `R`, `R[OrderedSkewMonoid α]` has no zero
divisors. -/
theorem noZeroDivisors_monoidAlgebra [WellFoundedLT B]
    {R : Type*} [Ring R] [NoZeroDivisors R] [OreSet R⁰] :
    NoZeroDivisors (MonoidAlgebra R (OrderedSkewMonoid α)) := ⟨fun {f g} hfg ↦ by
  rcases pair_mem_submonoidLe_or_const f g with ⟨c, f', g', rfl, rfl⟩ | ⟨hf, hg⟩
  · have := (noZeroDivisors_and_oreSet_submonoidLe (α := α) (R := R) c).1
    have hinj := MonoidAlgebra.mapDomain_injective (R := R) (submonoidLe α c).subtype_injective
    rw [← map_mul, map_eq_zero_iff _ hinj] at hfg
    exact (mul_eq_zero.mp hfg).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  · rw [hf, hg] at hfg ⊢
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_eq_zero] at hfg
    exact (mul_eq_zero.mp hfg).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩

/-- **Jategaonkar's Theorem 2.8 for ordered skew monoids.** Over a well-ordered base `B` and a
left Ore domain `R`, the nonzero elements of `R[OrderedSkewMonoid α]` form a left Ore set. -/
theorem oreSetNonZeroDivisors_monoidAlgebra [WellFoundedLT B]
    {R : Type*} [Ring R] [NoZeroDivisors R] [OreSet R⁰] :
    Nonempty (OreSet (MonoidAlgebra R (OrderedSkewMonoid α))⁰) := by
  let _ := noZeroDivisors_monoidAlgebra (α := α) (R := R)
  refine nonempty_oreSet_iff_of_noZeroDivisors.mpr fun f s ↦ ?_
  cases subsingleton_or_nontrivial R
  · exact ⟨0, 1, Subsingleton.elim _ _⟩
  rcases pair_mem_submonoidLe_or_const f s.val with ⟨c, f', s', rfl, hs'⟩ | ⟨hf, hs'⟩
  · obtain ⟨hnd, ⟨hore⟩⟩ := noZeroDivisors_and_oreSet_submonoidLe (α := α) (R := R) c
    let _ := hnd
    let _ := hore
    have hinj := MonoidAlgebra.mapDomain_injective (R := R) (submonoidLe α c).subtype_injective
    have hs'0 : s' ≠ 0 := fun h ↦ nonZeroDivisors.coe_ne_zero s (by rw [← hs', h, map_zero])
    obtain ⟨v', u', huv'⟩ := oreCondition f' ⟨s', mem_nonZeroDivisors_of_ne_zero hs'0⟩
    have hu'0 : MonoidAlgebra.mapDomainRingHom R (submonoidLe α c).subtype u' ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.coe_ne_zero u')
    exact ⟨MonoidAlgebra.mapDomainRingHom R (submonoidLe α c).subtype v',
      ⟨_, mem_nonZeroDivisors_of_ne_zero hu'0⟩, by
        rw [← hs', ← map_mul, ← map_mul]; exact congrArg _ huv'⟩
  · have hs0 : s.val.coeff 1 ≠ 0 := fun h ↦
      nonZeroDivisors.coe_ne_zero s (by rw [hs', h, MonoidAlgebra.single_zero])
    obtain ⟨v', u', huv'⟩ := oreCondition (f.coeff 1) ⟨_, mem_nonZeroDivisors_of_ne_zero hs0⟩
    have hu'0 : MonoidAlgebra.single (1 : OrderedSkewMonoid α) (u' : R) ≠ 0 := by
      simp [nonZeroDivisors.coe_ne_zero u']
    exact ⟨MonoidAlgebra.single 1 v', ⟨_, mem_nonZeroDivisors_of_ne_zero hu'0⟩, by
      rw [hf, hs', MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        mul_one, huv']⟩

end TauCeti.OrderedSkewMonoid
