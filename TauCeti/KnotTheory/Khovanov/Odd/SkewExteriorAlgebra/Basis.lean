/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.BigOperators.Finset.OrderedProd
public import TauCeti.KnotTheory.Khovanov.Odd.SkewExteriorAlgebra.Basic

import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Data.Finset.Card

/-!
# The monomial basis of the skew exterior algebra

Let `R` be a commutative semiring with an element `p`, and let `S` be a linearly ordered type. This
file shows that for `p ^ 2 = 1` the ordered monomials `∏ i ∈ T, gen i`, for `T` a finite subset of
`S`, form a basis of the skew exterior algebra on `S`. In particular the algebra attached to a
resolution with `c` circles is free, and over nontrivial coefficients its rank is `2 ^ c`, for the
odd, the even and the unified theory alike.

The monomials span for every `p`, because a generator can be moved to its place in an ordered
monomial by the relations, which costs a power of `p`. For `p ^ 2 = 1` they are linearly independent
because the resulting formula defines operators on the free module on the finite subsets of `S`, and
these satisfy the relations.

## Main definitions

* `TauCeti.Khovanov.SkewExteriorAlgebra.basis`: the basis of ordered monomials.

## Main results

* `TauCeti.Khovanov.SkewExteriorAlgebra.gen_mul_orderedProd` and
  `TauCeti.Khovanov.SkewExteriorAlgebra.orderedProd_mul_orderedProd`: the multiplication table of
  the ordered monomials.
* `TauCeti.Khovanov.SkewExteriorAlgebra.span_range_orderedProd`: the ordered monomials span, for
  every `p`. So the algebra of finitely many circles is a finite module
  (`TauCeti.Khovanov.SkewExteriorAlgebra.finite`).
* `TauCeti.Khovanov.SkewExteriorAlgebra.free`: for `p ^ 2 = 1` the skew exterior algebra is a free
  module.
* `TauCeti.Khovanov.SkewExteriorAlgebra.finrank_eq`: for `p ^ 2 = 1` and nontrivial coefficients its
  rank is `2 ^ c` on `c` circles.

## References

* J. Migdail, S. Wehrli, *Functoriality of odd and generalized Khovanov homology in `ℝ³ × I`*,
  §3.3.
-/

public section

open Finset

namespace TauCeti.Khovanov.SkewExteriorAlgebra

variable {R : Type*} [CommSemiring R] {p : R} {S : Type*}

section LinearOrder

variable [LinearOrder S]

/-! ### The multiplication table -/

/-- **Multiplication of an ordered monomial by a generator.** The product vanishes if the generator
occurs in the monomial. Otherwise the generator moves past the smaller ones to its place, each of
which contributes a factor `p`. -/
theorem gen_mul_orderedProd (i : S) (T : Finset S) :
    gen R p i * orderedProd (gen R p) T =
      if i ∈ T then 0 else p ^ #{t ∈ T | t < i} • orderedProd (gen R p) (insert i T) := by
  induction T using Finset.induction_on_min with
  | empty => simp
  | insert k T hk ih =>
    obtain h | rfl | h := lt_trichotomy i k
    · -- The generator is already in its place.
      have hi : ∀ t ∈ insert k T, i < t := by simpa [h] using fun t ht ↦ h.trans (hk t ht)
      have hiT : i ∉ insert k T := fun hm ↦ (hi i hm).false
      simp [hiT, filter_false_of_mem fun t ht ↦ (hi t ht).not_gt,
        orderedProd_insert_of_forall_gt _ hi]
    · simp [orderedProd_insert_of_forall_gt _ hk, ← mul_assoc]
    · -- The generator moves past the one at `k`, and then to its place in the monomial of `T`.
      have hkT : k ∉ T := fun hm ↦ (hk k hm).false
      have hkiT : ∀ t ∈ insert i T, k < t := by simpa [h] using hk
      rw [orderedProd_insert_of_forall_gt _ hk, ← mul_assoc, gen_mul_gen, smul_mul_assoc, mul_assoc,
        ih]
      by_cases hi : i ∈ T
      · simp [hi]
      · simp [hi, h, h.ne', hkT, filter_insert, insert_comm i k, smul_smul, pow_succ',
          orderedProd_insert_of_forall_gt _ hkiT]

/-- **The multiplication table of the ordered monomials.** The product of two monomials with a
common generator vanishes. Otherwise it is the monomial of the union, up to a factor `p` for each
pair of generators in the wrong order. -/
theorem orderedProd_mul_orderedProd (T U : Finset S) :
    orderedProd (gen R p) T * orderedProd (gen R p) U =
      if Disjoint T U then
        p ^ #{x ∈ T ×ˢ U | x.2 < x.1} • orderedProd (gen R p) (T ∪ U) else 0 := by
  induction T using Finset.induction_on_min with
  | empty => simp
  | insert k T hk ih =>
    have hkT : k ∉ T := fun h ↦ (hk k h).false
    rw [orderedProd_insert_of_forall_gt _ hk, mul_assoc, ih]
    by_cases hd : Disjoint T U
    · by_cases hkU : k ∈ U
      · simp [hd, hkU, gen_mul_orderedProd]
      · simp [hd, hkU, hkT, gen_mul_orderedProd, filter_union,
          filter_false_of_mem fun t ht ↦ (hk t ht).not_gt, card_filter_insert_product hkT,
          smul_smul, pow_add, mul_comm]
    · have hd' : ¬Disjoint (insert k T) U := fun h ↦ hd (disjoint_insert_left.1 h).2
      simp [hd, hd']

/-- **The ordered monomials span** the skew exterior algebra, for every `p`. -/
theorem span_range_orderedProd :
    Submodule.span R (Set.range (orderedProd (gen R p : S → SkewExteriorAlgebra R p S))) = ⊤ := by
  let N := Submodule.span R (Set.range (orderedProd (gen R p : S → SkewExteriorAlgebra R p S)))
  -- The span contains `1`, so it is enough that it is stable under left multiplication.
  suffices h : ∀ x, ∀ y ∈ N, x * y ∈ N from
    top_unique fun x _ ↦ by simpa using h x 1 (Submodule.subset_span ⟨∅, by simp⟩)
  intro x
  induction x using induction with
  | algebraMap r => exact fun y hy ↦ by simpa [← Algebra.smul_def] using N.smul_mem r hy
  | gen i =>
    refine fun y hy ↦ Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ ?_)
      (fun r y _ hy ↦ ?_) hy
    · rintro _ ⟨T, rfl⟩
      rw [gen_mul_orderedProd]
      split_ifs
      · exact N.zero_mem
      · exact N.smul_mem _ (Submodule.subset_span ⟨insert i T, rfl⟩)
    · simpa only [mul_add] using N.add_mem hy hz
    · simpa only [mul_smul_comm] using N.smul_mem r hy
  | mul x y hx hy => exact fun z hz ↦ by simpa only [mul_assoc] using hx _ (hy z hz)
  | add x y hx hy => exact fun z hz ↦ by simpa only [add_mul] using N.add_mem (hx z hz) (hy z hz)

/-! ### The action on the free module on the finite subsets -/

variable (R p) in
/-- Left multiplication by the generator `i` in the coordinates of the ordered monomials, as an
operator on the free module on the finite subsets of `S`. -/
private noncomputable def genOp (i : S) : Module.End R (Finset S →₀ R) :=
  Finsupp.linearCombination R fun T ↦
    if i ∈ T then 0 else Finsupp.single (insert i T) (p ^ #{t ∈ T | t < i})

private theorem genOp_single (i : S) (T : Finset S) (r : R) :
    genOp R p i (Finsupp.single T r) =
      if i ∈ T then 0 else Finsupp.single (insert i T) (r * p ^ #{t ∈ T | t < i}) := by
  split_ifs with h <;> simp [genOp, h]

private theorem genOp_mul_self (i : S) : genOp R p i * genOp R p i = 0 := by
  ext1 T
  ext1
  by_cases h : i ∈ T <;> simp [genOp_single, h]

/-- For `p ^ 2 = 1` the operators satisfy the commutation relation of the generators. -/
private theorem genOp_mul_genOp (hp : p ^ 2 = 1) (i j : S) :
    genOp R p i * genOp R p j = p • (genOp R p j * genOp R p i) := by
  obtain rfl | hij := eq_or_ne i j
  · simp [genOp_mul_self]
  ext1 T
  ext1
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T <;> simp [genOp_single, hi, hj]
  by_cases hj : j ∈ T
  · simp [genOp_single, hi, hj]
  -- The operators insert `i` and `j` in either order. Only the larger of the two sees the other.
  have hcard (a b : S) (hb : b ∉ T) :
      #{t ∈ insert b T | t < a} = #{t ∈ T | t < a} + if b < a then 1 else 0 := by
    split_ifs with h <;> simp [filter_insert, h, hb]
  simp only [genOp_single, hi, hj, hij, hij.symm, hcard, insert_comm i j T, LinearMap.comp_apply,
    mul_apply_eq_comp, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single,
    smul_eq_mul, mem_insert, or_false, ite_false, not_false_eq_true, one_mul]
  congr 1
  obtain h | h := hij.lt_or_gt
  · simp only [h, h.not_gt, ite_true, ite_false, add_zero]
    calc p ^ #{t ∈ T | t < j} * p ^ #{t ∈ T | t < i}
        = p ^ 2 * (p ^ #{t ∈ T | t < j} * p ^ #{t ∈ T | t < i}) := by rw [hp, one_mul]
      _ = p * (p ^ #{t ∈ T | t < i} * p ^ (#{t ∈ T | t < j} + 1)) := by ring
  · simp only [h, h.not_gt, ite_true, ite_false, add_zero]
    ring

/-- The action of the skew exterior algebra on the free module on the finite subsets. -/
private noncomputable def finsetAction (hp : p ^ 2 = 1) :
    SkewExteriorAlgebra R p S →ₐ[R] Module.End R (Finset S →₀ R) :=
  lift (genOp R p) genOp_mul_self fun i j _ ↦ genOp_mul_genOp hp i j

private theorem finsetAction_gen (hp : p ^ 2 = 1) (i : S) :
    finsetAction hp (gen R p i) = genOp R p i := by
  simp [finsetAction]

/-- The coordinates of an element: its value on the vector of the empty set. -/
private noncomputable def coords (hp : p ^ 2 = 1) :
    SkewExteriorAlgebra R p S →ₗ[R] Finset S →₀ R :=
  (LinearMap.applyₗ (Finsupp.single ∅ 1)).comp (finsetAction hp).toLinearMap

private theorem coords_apply (hp : p ^ 2 = 1) (x : SkewExteriorAlgebra R p S) :
    coords hp x = finsetAction hp x (Finsupp.single ∅ 1) := rfl

private theorem coords_orderedProd (hp : p ^ 2 = 1) (T : Finset S) :
    coords hp (orderedProd (gen R p) T) = Finsupp.single T 1 := by
  induction T using Finset.induction_on_min with
  | empty => simp [coords_apply]
  | insert k T hk ih =>
    have hkT : k ∉ T := fun h ↦ (hk k h).false
    rw [coords_apply] at ih
    simp [orderedProd_insert_of_forall_gt _ hk, coords_apply, -map_orderedProd, ih,
      finsetAction_gen, genOp_single, hkT, filter_false_of_mem fun t ht ↦ (hk t ht).not_gt]

/-! ### The basis -/

/-- **The monomial basis** of the skew exterior algebra for `p ^ 2 = 1`: the vector of a finite
subset `T` is the product of the generators in `T` in increasing order. -/
noncomputable def basis (hp : p ^ 2 = 1) :
    Module.Basis (Finset S) R (SkewExteriorAlgebra R p S) :=
  .mk (v := orderedProd (gen R p))
    (.of_comp (coords hp) (by
      simpa only [Function.comp_def, coords_orderedProd] using
        Finsupp.linearIndependent_single_one R (Finset S)))
    span_range_orderedProd.ge

/-- The basis vector of `T` is the ordered product of the generators in `T`. -/
@[simp]
theorem basis_apply (hp : p ^ 2 = 1) (T : Finset S) :
    basis hp T = orderedProd (gen R p) T :=
  Module.Basis.mk_apply _ _ T

/-- The coordinates of an ordered monomial. -/
@[simp]
theorem basis_repr_orderedProd (hp : p ^ 2 = 1) (T : Finset S) :
    (basis hp).repr (orderedProd (gen R p) T) = Finsupp.single T 1 := by
  rw [← basis_apply hp, Module.Basis.repr_self]

/-- The unit is the basis vector of the empty set. -/
@[simp]
theorem basis_repr_one (hp : p ^ 2 = 1) :
    (basis hp : Module.Basis (Finset S) R (SkewExteriorAlgebra R p S)).repr 1 =
      Finsupp.single ∅ 1 := by
  simpa using basis_repr_orderedProd (R := R) (S := S) hp ∅

/-- A generator is the basis vector of its singleton. -/
@[simp]
theorem basis_repr_gen (hp : p ^ 2 = 1) (i : S) :
    (basis hp).repr (gen R p i) = Finsupp.single {i} 1 := by
  simpa using basis_repr_orderedProd (R := R) hp {i}

end LinearOrder

/-! ### Freeness and rank -/

/-- For `p ^ 2 = 1` the skew exterior algebra is a free module. -/
theorem free (hp : p ^ 2 = 1) : Module.Free R (SkewExteriorAlgebra R p S) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT S
  exact .of_basis (basis hp)

/-- The skew exterior algebra on finitely many generators is a finite module, for every `p`. -/
instance finite [Finite S] : Module.Finite R (SkewExteriorAlgebra R p S) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT S
  have := Fintype.ofFinite S
  refine ⟨?_⟩
  rw [← span_range_orderedProd (S := S)]
  exact Submodule.fg_span (Set.finite_range _)

/-- For `p ^ 2 = 1` and nontrivial coefficients the skew exterior algebra on `c` generators has rank
`2 ^ c`. -/
theorem finrank_eq [Nontrivial R] [Finite S] (hp : p ^ 2 = 1) :
    Module.finrank R (SkewExteriorAlgebra R p S) = 2 ^ Nat.card S := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT S
  have := Fintype.ofFinite S
  rw [Module.finrank_eq_card_basis (basis hp), Fintype.card_finset, Nat.card_eq_fintype_card]

end TauCeti.Khovanov.SkewExteriorAlgebra
