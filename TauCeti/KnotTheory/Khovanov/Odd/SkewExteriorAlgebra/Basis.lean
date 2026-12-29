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

/-!
# The monomial basis of the skew exterior algebra

Let `R` be a commutative semiring with an element `p` such that `p ^ 2 = 1`, and let `S` be a
linearly ordered type. This file shows that the ordered monomials `∏ i ∈ T, gen i`, for `T` a finite
subset of `S`, form a basis of the skew exterior algebra on `S`. In particular the algebra attached
to a resolution with `c` circles is free of rank `2 ^ c` over the coefficient ring, for the odd, the
even and the unified theory alike.

The monomials span because a generator can be moved to its place in an ordered monomial by the
relations, which costs a power of `p`. They are linearly independent because the resulting formula
defines operators on the free module on the finite subsets of `S`, and these satisfy the relations
as soon as `p ^ 2 = 1`.

## Main definitions

* `TauCeti.Khovanov.SkewExteriorAlgebra.basis`: the basis of ordered monomials.

## Main results

* `TauCeti.Khovanov.SkewExteriorAlgebra.gen_mul_orderedProd` and
  `TauCeti.Khovanov.SkewExteriorAlgebra.orderedProd_mul_orderedProd`: the multiplication table of
  the ordered monomials.
* `TauCeti.Khovanov.SkewExteriorAlgebra.free`: the skew exterior algebra is a free module.
* `TauCeti.Khovanov.SkewExteriorAlgebra.finrank_eq`: its rank is `2 ^ c` on `c` circles.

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

/-- A generator commutes with an ordered monomial of length `#T` up to `p ^ #T`. -/
private theorem gen_mul_orderedProd_comm (i : S) (T : Finset S) :
    gen R p i * orderedProd (gen R p) T = p ^ #T • (orderedProd (gen R p) T * gen R p i) := by
  rw [orderedProd_def, gen_mul_prod, length_sort]

/-- **Multiplication of an ordered monomial by a generator.** The product vanishes if the generator
occurs in the monomial. Otherwise the generator moves past the smaller ones to its place, each of
which contributes a factor `p`. -/
theorem gen_mul_orderedProd (i : S) (T : Finset S) :
    gen R p i * orderedProd (gen R p) T =
      if i ∈ T then 0 else p ^ #{t ∈ T | t < i} • orderedProd (gen R p) (insert i T) := by
  have hlt : ∀ a ∈ ({t ∈ T | t < i} : Finset S), ∀ b ∈ ({t ∈ T | i < t} : Finset S), a < b := by
    simp only [mem_filter, and_imp]
    exact fun a _ ha b _ hb ↦ ha.trans hb
  split_ifs with hi
  · have hT : T = {t ∈ T | t < i} ∪ insert i {t ∈ T | i < t} := by
      ext t
      obtain h | rfl | h := lt_trichotomy t i
      · simp [h, h.ne, h.not_gt]
      · simp [hi]
      · simp [h, h.ne', h.not_gt]
    rw [hT, orderedProd_union, orderedProd_insert_of_forall_gt, ← mul_assoc,
      gen_mul_orderedProd_comm, smul_mul_assoc, mul_assoc, ← mul_assoc (gen R p i), gen_mul_self,
      zero_mul, mul_zero, smul_zero]
    · simp
    · simp only [mem_insert, forall_eq_or_imp]
      exact fun a ha ↦ ⟨(mem_filter.1 ha).2, hlt a ha⟩
  · have hT : T = {t ∈ T | t < i} ∪ {t ∈ T | i < t} := by
      ext t
      obtain h | rfl | h := lt_trichotomy t i
      · simp [h, h.not_gt]
      · simp [hi]
      · simp [h, h.not_gt]
    have hT' : insert i T = {t ∈ T | t < i} ∪ insert i {t ∈ T | i < t} := by
      rw [union_insert, ← hT]
    rw [hT', orderedProd_union, orderedProd_insert_of_forall_gt]
    · conv_lhs => rw [hT]
      rw [orderedProd_union _ hlt, ← mul_assoc, gen_mul_orderedProd_comm, smul_mul_assoc, mul_assoc]
    · simp
    · simp only [mem_insert, forall_eq_or_imp]
      exact fun a ha ↦ ⟨(mem_filter.1 ha).2, hlt a ha⟩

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
      · have hcard : #{x ∈ insert k T ×ˢ U | x.2 < x.1} =
            #{t ∈ T ∪ U | t < k} + #{x ∈ T ×ˢ U | x.2 < x.1} := by
          have h₁ : ({t ∈ T ∪ U | t < k} : Finset S) = {u ∈ U | u < k} := by
            rw [filter_union, filter_eq_empty_iff.2 fun t ht ↦ (hk t ht).not_gt, empty_union]
          rw [h₁, insert_eq, union_product, filter_union, card_union_of_disjoint, singleton_product,
            filter_map, card_map]
          · simp
          · refine disjoint_filter_filter (disjoint_product.2 (.inl ?_))
            simpa using hkT
        rw [ite_eq_left hd, ite_eq_left (disjoint_insert_left.2 ⟨hkU, hd⟩), mul_smul_comm,
          gen_mul_orderedProd, ite_eq_right (by simp [hkT, hkU]), smul_smul, insert_union, hcard,
          pow_add, mul_comm (p ^ _)]
    · rw [ite_eq_right hd, ite_eq_right fun h ↦ hd (disjoint_insert_left.1 h).2, mul_zero]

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
private theorem genOp_mul_genOp (hp : p ^ 2 = 1) {i j : S} (hij : i ≠ j) :
    genOp R p i * genOp R p j = p • (genOp R p j * genOp R p i) := by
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
  simp only [LinearMap.comp_apply, mul_apply_eq_comp, LinearMap.smul_apply, Finsupp.lsingle_apply,
    genOp_single, hi, hj, ite_false, mem_insert, hij, hij.symm, or_false, hcard _ _ hi,
    hcard _ _ hj, Finsupp.smul_single, smul_eq_mul, one_mul, insert_comm i j T]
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
  lift (genOp R p) genOp_mul_self fun _ _ ↦ genOp_mul_genOp hp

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
    rw [orderedProd_insert_of_forall_gt _ hk, coords_apply, map_mul, mul_apply_eq_comp, ih,
      finsetAction, lift_gen, genOp_single, ite_eq_right hkT,
      filter_eq_empty_iff.2 fun t ht ↦ (hk t ht).not_gt, card_empty, pow_zero, one_mul]

/-- Summing ordered monomials with given coordinates intertwines the action on the coordinates with
left multiplication. -/
private theorem linearCombination_finsetAction (hp : p ^ 2 = 1) (x : SkewExteriorAlgebra R p S)
    (f : Finset S →₀ R) :
    Finsupp.linearCombination R (orderedProd (gen R p)) (finsetAction hp x f) =
      x * Finsupp.linearCombination R (orderedProd (gen R p)) f := by
  induction x using induction generalizing f with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | gen i =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg, mul_add]
    | single T r =>
      rw [finsetAction, lift_gen, genOp_single, Finsupp.linearCombination_single, mul_smul_comm,
        gen_mul_orderedProd]
      split_ifs <;> simp [mul_smul]
  | mul x y hx hy => rw [map_mul, mul_apply_eq_comp, hx, hy, mul_assoc]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_mul]

/-! ### The basis -/

/-- **The monomial basis** of the skew exterior algebra for `p ^ 2 = 1`: the vector of a finite
subset `T` is the product of the generators in `T` in increasing order. -/
noncomputable def basis (hp : p ^ 2 = 1) :
    Module.Basis (Finset S) R (SkewExteriorAlgebra R p S) :=
  .ofRepr <| .ofLinearMap (coords hp) (Finsupp.linearCombination R (orderedProd (gen R p)))
    (by ext1 T; ext1; simp [coords_orderedProd])
    (by
      ext1 x
      rw [LinearMap.comp_apply, coords_apply, linearCombination_finsetAction]
      simp)

/-- The basis vector of `T` is the ordered product of the generators in `T`. -/
@[simp]
theorem basis_apply (hp : p ^ 2 = 1) (T : Finset S) :
    basis hp T = orderedProd (gen R p) T := by
  rw [Module.Basis.apply_eq_iff]
  exact coords_orderedProd hp T

/-- The coordinates of an ordered monomial. -/
@[simp]
theorem basis_repr_orderedProd (hp : p ^ 2 = 1) (T : Finset S) :
    (basis hp).repr (orderedProd (gen R p) T) = Finsupp.single T 1 := by
  rw [← basis_apply hp, Module.Basis.repr_self]

end LinearOrder

/-! ### Freeness and rank -/

/-- For `p ^ 2 = 1` the skew exterior algebra is a free module. -/
theorem free (hp : p ^ 2 = 1) : Module.Free R (SkewExteriorAlgebra R p S) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT S
  exact .of_basis (basis hp)

/-- For `p ^ 2 = 1` the skew exterior algebra on finitely many generators is a finite module. -/
theorem finite [Finite S] (hp : p ^ 2 = 1) : Module.Finite R (SkewExteriorAlgebra R p S) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT S
  have := Fintype.ofFinite S
  exact .of_basis (basis hp)

/-- For `p ^ 2 = 1` the skew exterior algebra on `c` generators has rank `2 ^ c`. -/
theorem finrank_eq [Nontrivial R] [Finite S] (hp : p ^ 2 = 1) :
    Module.finrank R (SkewExteriorAlgebra R p S) = 2 ^ Nat.card S := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT S
  have := Fintype.ofFinite S
  rw [Module.finrank_eq_card_basis (basis hp), Fintype.card_finset, Nat.card_eq_fintype_card]

/-- For `p ^ 2 = 1` over a nontrivial ring the generators are distinct. -/
theorem gen_injective [Nontrivial R] (hp : p ^ 2 = 1) :
    Function.Injective (gen R p : S → SkewExteriorAlgebra R p S) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT S
  intro i j h
  rw [← orderedProd_singleton (gen R p) i, ← orderedProd_singleton (gen R p) j, ← basis_apply hp,
    ← basis_apply hp] at h
  exact singleton_injective ((basis hp).injective h)

end TauCeti.Khovanov.SkewExteriorAlgebra
