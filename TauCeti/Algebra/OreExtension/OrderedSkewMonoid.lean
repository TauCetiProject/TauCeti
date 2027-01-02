/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import TauCeti.Algebra.Group.UniqueProds.Submonoid
public import TauCeti.Algebra.Group.OrderedSkewMonoid
public import TauCeti.Algebra.MonoidAlgebra.OreSet
public import TauCeti.Algebra.OreExtension.OreSet

import Mathlib.Data.Finset.Max

/-!
# Monoid algebras of ordered skew monoids

Let `B` be a linear order equipped with a `TauCeti.SkewBasisAction` `α`. For every `b : B`
and every algebra `R` over a commutative semiring `k`, there is a `k`-algebra isomorphism
`R[submonoidLt α b][X; shiftHom α b] ≃ₐ[k] R[submonoidLe α b]`
(`TauCeti.OrderedSkewMonoid.monoidAlgebraSubmonoidLeEquiv`). Take `k = ℕ` for a semiring `R`.

The monoid `TauCeti.OrderedSkewMonoid α` has unique products, so when `R` has no zero divisors
Mathlib's instance shows that `R[OrderedSkewMonoid α]` has none either, with no further condition on
`R` or `B`. When moreover `B` is well-ordered and the nonzero elements of the ring `R` form a left
Ore set, transfinite induction using these isomorphisms shows that the nonzero elements of
`R[OrderedSkewMonoid α]` form a left Ore set
(`TauCeti.OrderedSkewMonoid.oreSetNonZeroDivisors_monoidAlgebra`).

## Main definitions and results

* `TauCeti.OrderedSkewMonoid.monoidAlgebraSubmonoidLeEquiv`: the algebra isomorphism
  `R[submonoidLt α b][X; shiftHom α b] ≃+* R[submonoidLe α b]`.
* `TauCeti.OrderedSkewMonoid.oreSetNonZeroDivisors_monoidAlgebra`: the nonzero elements of
  `R[OrderedSkewMonoid α]` form a left Ore set (Jategaonkar's Theorem 2.8).

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, §2 (Theorem 2.8, p. 424).
-/

public section

namespace TauCeti.OrderedSkewMonoid

open OreLocalization
open scoped nonZeroDivisors

variable {B : Type*} [LinearOrder B] {α : SkewBasisAction B}

section Comparison

variable (k R : Type*) [CommSemiring k] [Semiring R] [Algebra k R]

private theorem toMonoidAlgebraSubmonoidLe_rel (b : B)
    (p : MonoidAlgebra R (submonoidLt α b)) :
    MonoidAlgebra.single (ofLe α b) 1 *
        MonoidAlgebra.mapDomainAlgHom k R (submonoidLtToLe α b) p =
      MonoidAlgebra.mapDomainAlgHom k R (submonoidLtToLe α b)
          (MonoidAlgebra.mapDomainAlgHom k R (shiftHom α b) p) *
        MonoidAlgebra.single (ofLe α b) 1 +
      MonoidAlgebra.mapDomainAlgHom k R (submonoidLtToLe α b)
        ((0 : SigmaDerivation
          (MonoidAlgebra.mapDomainAlgHom k R (shiftHom α b))) p) := by
  rw [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, mul_add, hf, hg, map_add, map_add, add_mul]
  | single m r =>
    simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 1
    exact Subtype.ext (by
      simp only [Submonoid.coe_mul, coe_ofLe, coe_submonoidLtToLe]
      exact of_mul_eq_shiftHom_mul_of b m)

private noncomputable def toMonoidAlgebraSubmonoidLe (b : B) :
    OreExtension (MonoidAlgebra.mapDomainAlgHom k R (shiftHom α b)) 0 →ₐ[k]
      MonoidAlgebra R (submonoidLe α b) :=
  OreExtension.liftAlgHom (MonoidAlgebra.mapDomainAlgHom k R (submonoidLtToLe α b))
    (MonoidAlgebra.single (ofLe α b) 1) (toMonoidAlgebraSubmonoidLe_rel (α := α) k R b)

private theorem toMonoidAlgebraSubmonoidLe_monomial (b : B)
    (n : ℕ) (m : submonoidLt α b) (r : R) :
    toMonoidAlgebraSubmonoidLe (α := α) k R b (OreExtension.monomial n (MonoidAlgebra.single m r)) =
      MonoidAlgebra.single (submonoidLtToLe α b m * ofLe α b ^ n) r := by
  rw [toMonoidAlgebraSubmonoidLe, ← OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    OreExtension.liftAlgHom_C, OreExtension.liftAlgHom_X, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.single_mul_single, mul_one]

private theorem coeff_toMonoidAlgebraSubmonoidLe_monomial (b : B)
    (i n : ℕ) (f : MonoidAlgebra R (submonoidLt α b)) (m : submonoidLt α b) :
    (toMonoidAlgebraSubmonoidLe (α := α) k R b (OreExtension.monomial i f)).coeff
      ((submonoidLeEquivProd α b).symm (m, n)) = if i = n then f.coeff m else 0 := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  have hmap :
      OreExtension.monomial
        (σ := MonoidAlgebra.mapDomainAlgHom k R (shiftHom α b))
        (δ := 0) i (∑ u ∈ f.coeff.support, MonoidAlgebra.single u (f.coeff u)) =
      ∑ u ∈ f.coeff.support, OreExtension.monomial i (MonoidAlgebra.single u (f.coeff u)) :=
    map_sum (OreExtension.monomial i) _ _
  rw [hmap, map_sum, MonoidAlgebra.coeff_sum, sum_apply]
  have hterm (u : submonoidLt α b) :
      (toMonoidAlgebraSubmonoidLe (α := α) k R b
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

private theorem coeff_toMonoidAlgebraSubmonoidLe (b : B) (n : ℕ)
    (p : OreExtension (MonoidAlgebra.mapDomainAlgHom k R (shiftHom α b)) 0)
    (m : submonoidLt α b) :
    (toMonoidAlgebraSubmonoidLe (α := α) k R b p).coeff ((submonoidLeEquivProd α b).symm (m, n)) =
      (p.coeff n).coeff m := by
  induction p using OreExtension.induction_on with
  | zero => simp
  | add i f p _ _ ih =>
    rw [map_add, MonoidAlgebra.coeff_add, add_apply, ih,
      coeff_toMonoidAlgebraSubmonoidLe_monomial, OreExtension.coeff_add, MonoidAlgebra.coeff_add,
      add_apply, OreExtension.coeff_monomial]
    split_ifs <;> simp

/-- The ring isomorphism `R[submonoidLt α b][X; shiftHom α b] ≃ₐ[k] R[submonoidLe α b]`. -/
noncomputable def monoidAlgebraSubmonoidLeEquiv (b : B) :
    OreExtension (MonoidAlgebra.mapDomainAlgHom k R (shiftHom α b)) 0 ≃ₐ[k]
      MonoidAlgebra R (submonoidLe α b) :=
  AlgEquiv.ofBijective (toMonoidAlgebraSubmonoidLe (α := α) k R b) ⟨by
    intro p q hpq
    ext n m
    have hcoeff := congrArg (fun f : MonoidAlgebra R (submonoidLe α b) ↦
      f.coeff ((submonoidLeEquivProd α b).symm (m, n))) hpq
    simpa only [coeff_toMonoidAlgebraSubmonoidLe] using hcoeff,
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

@[simp]
theorem monoidAlgebraSubmonoidLeEquiv_C (b : B)
    (f : MonoidAlgebra R (submonoidLt α b)) :
    monoidAlgebraSubmonoidLeEquiv k R b (OreExtension.C f) =
      MonoidAlgebra.mapDomainAlgHom k R (submonoidLtToLe α b) f :=
  OreExtension.liftAlgHom_C _ _ (toMonoidAlgebraSubmonoidLe_rel k R b) f

@[simp]
theorem monoidAlgebraSubmonoidLeEquiv_X (b : B) :
    monoidAlgebraSubmonoidLeEquiv (α := α) k R b OreExtension.X =
      MonoidAlgebra.single (ofLe α b) 1 :=
  OreExtension.liftAlgHom_X _ _ (toMonoidAlgebraSubmonoidLe_rel k R b)

@[simp] theorem monoidAlgebraSubmonoidLeEquiv_monomial (b : B)
    (n : ℕ) (m : submonoidLt α b) (r : R) :
    monoidAlgebraSubmonoidLeEquiv k R b (OreExtension.monomial n (MonoidAlgebra.single m r)) =
      MonoidAlgebra.single (submonoidLtToLe α b m * ofLe α b ^ n) r :=
  toMonoidAlgebraSubmonoidLe_monomial k R b n m r

@[simp] theorem coeff_monoidAlgebraSubmonoidLeEquiv (b : B) (n : ℕ)
    (p : OreExtension (MonoidAlgebra.mapDomainAlgHom k R (shiftHom α b)) 0)
    (m : submonoidLt α b) :
    (monoidAlgebraSubmonoidLeEquiv k R b p).coeff ((submonoidLeEquivProd α b).symm (m, n)) =
      (p.coeff n).coeff m :=
  coeff_toMonoidAlgebraSubmonoidLe k R b n p m

theorem monoidAlgebraSubmonoidLeEquiv_symm_single (b : B) (m : submonoidLe α b) (r : R) :
    (monoidAlgebraSubmonoidLeEquiv k R b).symm (MonoidAlgebra.single m r) =
      OreExtension.monomial (submonoidLeEquivProd α b m).2
        (MonoidAlgebra.single (submonoidLeEquivProd α b m).1 r) := by
  rw [AlgEquiv.symm_apply_eq, monoidAlgebraSubmonoidLeEquiv_monomial,
    ← submonoidLeEquivProd_symm_apply, Equiv.symm_apply_apply]

@[simp] theorem monoidAlgebraSubmonoidLeEquiv_symm_single_ofLe (b : B) :
    (monoidAlgebraSubmonoidLeEquiv k R b).symm (MonoidAlgebra.single (ofLe α b) 1) =
      OreExtension.X := by
  rw [AlgEquiv.symm_apply_eq, monoidAlgebraSubmonoidLeEquiv_X]

end Comparison

/-! ### Left Ore domains over well-ordered bases -/

/-- A finite set of sorted lists is contained in `{1}`, or in `submonoidLe α c` where `c` is the
largest letter occurring in one of the lists. -/
private theorem subset_one_or_exists_subset_submonoidLe (s : Finset (OrderedSkewMonoid α)) :
    s ⊆ {1} ∨ ∃ m ∈ s, ∃ c ∈ m.val, ∀ n ∈ s, n ∈ submonoidLe α c := by
  classical
  let letters : Finset B := s.biUnion fun m ↦ m.val.toFinset
  have hletters {m : OrderedSkewMonoid α} (hm : m ∈ s) {x : B} (hx : x ∈ m.val) : x ∈ letters :=
    Finset.mem_biUnion.mpr ⟨m, hm, List.mem_toFinset.mpr hx⟩
  obtain h | h := letters.eq_empty_or_nonempty
  · exact .inl fun m hm ↦ Finset.mem_singleton.mpr <| OrderedSkewMonoid.ext <|
      List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ Finset.notMem_empty x (h ▸ hletters hm hx)
  · obtain ⟨m, hm, hc⟩ := Finset.mem_biUnion.mp (letters.max'_mem h)
    exact .inr ⟨m, hm, _, List.mem_toFinset.mp hc, fun n hn ↦ mem_submonoidLe.mpr fun x hx ↦
      letters.le_max' x (hletters hn hx)⟩

private theorem nonempty_oreSet_submonoidLt {R : Type*} [Ring R] [NoZeroDivisors R] [OreSet R⁰]
    {b : B} (ih : ∀ c < b, Nonempty (OreSet (MonoidAlgebra R (submonoidLe α c))⁰)) :
    Nonempty (OreSet (MonoidAlgebra R (submonoidLt α b))⁰) := by
  classical
  refine nonempty_oreSet_monoidAlgebra_of_cover
    (fun c : {c // c < b} ↦ Submonoid.inclusion (submonoidLe_le_submonoidLt c.property))
    (fun c ↦ Submonoid.inclusion_injective _) (fun s ↦ ?_) fun c ↦ ih c c.property
  obtain h | ⟨m, hm, c, hc, h⟩ := subset_one_or_exists_subset_submonoidLe (s.image Subtype.val)
  · exact .inl fun m hm ↦ Finset.mem_singleton.mpr <| Subtype.ext <|
      Finset.mem_singleton.mp (h (Finset.mem_image_of_mem _ hm))
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hm
    exact .inr ⟨⟨c, mem_submonoidLt.mp m.property c hc⟩, fun n hn ↦
      ⟨⟨n.val, h _ (Finset.mem_image_of_mem _ hn)⟩, rfl⟩⟩

private theorem nonempty_oreSet_submonoidLe [WellFoundedLT B]
    {R : Type*} [Ring R] [NoZeroDivisors R] [OreSet R⁰] (b : B) :
    Nonempty (OreSet (MonoidAlgebra R (submonoidLe α b))⁰) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have := (nonempty_oreSet_submonoidLt ih).some
    have := OreExtension.oreSetNonZeroDivisors (δ := 0)
      (σ := MonoidAlgebra.mapDomainAlgHom ℕ R (shiftHom α b))
      (MonoidAlgebra.mapDomain_injective (shiftHom_injective b))
    let e := monoidAlgebraSubmonoidLeEquiv (α := α) ℕ R b
    refine nonempty_oreSet_iff_of_noZeroDivisors.mpr fun f s ↦ ?_
    cases subsingleton_or_nontrivial R
    · exact ⟨0, 1, Subsingleton.elim _ _⟩
    exact exists_mul_eq_mul_of_mem_range (φ := e.toRingHom) e.injective
      (e.surjective f) (e.surjective s)

/-- **Jategaonkar's Theorem 2.8 for ordered skew monoids.** Over a well-ordered base `B` and a
left Ore domain `R`, the nonzero elements of `R[OrderedSkewMonoid α]` form a left Ore set. -/
@[instance_reducible] noncomputable def oreSetNonZeroDivisors_monoidAlgebra [WellFoundedLT B]
    {R : Type*} [Ring R] [NoZeroDivisors R] [OreSet R⁰] :
    OreSet (MonoidAlgebra R (OrderedSkewMonoid α))⁰ :=
  (nonempty_oreSet_monoidAlgebra_of_cover (fun c ↦ (submonoidLe α c).subtype)
    (fun c ↦ (submonoidLe α c).subtype_injective)
    (fun s ↦ (subset_one_or_exists_subset_submonoidLe s).imp_right fun ⟨_, _, c, _, h⟩ ↦
      ⟨c, fun n hn ↦ ⟨⟨n, h n hn⟩, rfl⟩⟩)
    nonempty_oreSet_submonoidLe).some

end TauCeti.OrderedSkewMonoid
