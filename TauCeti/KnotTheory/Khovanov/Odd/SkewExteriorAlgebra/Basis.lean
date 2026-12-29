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

/-- No element of `T` is less than an element `k` which is less than all of them. So moving the
generator at `k` to its place in the ordered monomial of `T` costs no factor `p`. -/
private theorem filter_lt_eq_empty {k : S} {T : Finset S} (hk : ∀ t ∈ T, k < t) :
    ({t ∈ T | t < k} : Finset S) = ∅ :=
  filter_eq_empty_iff.2 fun t ht ↦ (hk t ht).not_gt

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
      simp [hiT, filter_lt_eq_empty hi, orderedProd_insert_of_forall_gt _ hi]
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

/-- The pairs in the wrong order in `insert k T ×ˢ U` are those with first entry `k` and those in
`T ×ˢ U`. -/
private theorem card_filter_insert_product {k : S} {T : Finset S} (hk : k ∉ T) (U : Finset S) :
    #{x ∈ insert k T ×ˢ U | x.2 < x.1} = #{u ∈ U | u < k} + #{x ∈ T ×ˢ U | x.2 < x.1} := by
  simp only [card_filter, sum_product, sum_insert hk]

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
      · simp [hd, hkU, hkT, gen_mul_orderedProd, filter_union, filter_lt_eq_empty hk,
          card_filter_insert_product hkT, smul_smul, pow_add, mul_comm]
    · have hd' : ¬Disjoint (insert k T) U := fun h ↦ hd (disjoint_insert_left.1 h).2
      simp [hd, hd']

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
      finsetAction_gen, genOp_single, hkT, filter_lt_eq_empty hk]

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
      rw [finsetAction_gen, genOp_single, Finsupp.linearCombination_single, mul_smul_comm,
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
