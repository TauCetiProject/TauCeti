/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic
public import TauCeti.Combinatorics.Enumerative.PPartition.GeneratingFunction

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The comajor index polynomial of a labelled poset

Let `P` be a finite poset with `p` elements and an injective labelling `γ : P → L` in a linear
order. The generating function of the `(P, γ)`-partitions by size is rational, and its numerator
over the denominator `∏_(k=1)^p (1 - q^k)` is the polynomial `W_(P,γ) = ∑_w q^(comaj(γ ∘ w))`, the
sum over the linear extensions `w` of `P` (`TauCeti.pPartitionComajPolynomial`). It is the
counterpart for the size of the `(P, γ)`-Eulerian polynomial, which counts the linear extensions by
descents.

Reversing the order of the labels complements the descent set of the word of labels of every linear
extension, so it replaces each comajor index `m` by `C(p, 2) - m`. This reflects the polynomial.

## Main definitions

* `TauCeti.pPartitionComajPolynomial γ`: the polynomial that counts the linear extensions of `P` by
  the comajor index of their words of labels.

## Main results

* `TauCeti.coeff_pPartitionComajPolynomial`: its coefficient at `m` is the number of linear
  extensions with comajor index `m`.
* `TauCeti.pPartitionGenFun_mul_prod_eq_coe_pPartitionComajPolynomial`: it is the numerator of the
  generating function of the `(P, γ)`-partitions.
* `TauCeti.pPartitionComajPolynomial_congr`: it depends on the injective labelling only through the
  `(P, γ)`-partitions.
* `TauCeti.pPartitionComajPolynomial_toDual_comp`: reversing the order of the labels reflects it.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15: Theorem 3.15.7 and
  (3.67). Stanley's P-partitions are order-reversing, so his polynomial uses the major index.
-/

public section

namespace TauCeti

open Finset Polynomial
open Function (Injective)

variable {P L : Type*} [PartialOrder P] [Fintype P] [LinearOrder L] {γ : P → L}

open Classical in
/-- The **comajor index polynomial** `∑_w q^(comaj(γ ∘ w))` of a finite poset `P` labelled by `γ`,
the sum over the linear extensions `w` of `P`. For injective `γ` it is the numerator of the
generating function of the `(P, γ)`-partitions
(`TauCeti.pPartitionGenFun_mul_prod_eq_coe_pPartitionComajPolynomial`). -/
noncomputable def pPartitionComajPolynomial (γ : P → L) : ℤ[X] :=
  ∑ w : LinExt P (Fintype.card P), X ^ comaj (descentSet (γ ∘ w.val)) (Fintype.card P)

open Classical in
/-- The comajor index polynomial as a sum over the linear extensions of `P`. -/
theorem pPartitionComajPolynomial_def (γ : P → L) :
    pPartitionComajPolynomial γ =
      ∑ w : LinExt P (Fintype.card P), X ^ comaj (descentSet (γ ∘ w.val)) (Fintype.card P) := by
  rw [pPartitionComajPolynomial]

/-- The coefficient of the comajor index polynomial at `m` is the number of linear extensions of `P`
whose word of labels has comajor index `m`. -/
theorem coeff_pPartitionComajPolynomial (γ : P → L) (m : ℕ) :
    (pPartitionComajPolynomial γ).coeff m =
      Nat.card {w : LinExt P (Fintype.card P) //
        comaj (descentSet (γ ∘ w.val)) (Fintype.card P) = m} := by
  classical
  simp [pPartitionComajPolynomial_def, coeff_X_pow, eq_comm (a := m), Fintype.card_subtype]

/-- **Stanley's theorem on the generating function of P-partitions**: for an injective labelling of
a poset with `p` elements, `(∑_f q^|f|) · ∏_(k=1)^p (1 - q^k)` is the comajor index polynomial. -/
theorem pPartitionGenFun_mul_prod_eq_coe_pPartitionComajPolynomial (R : Type*) [CommRing R]
    (hγ : Injective γ) :
    pPartitionGenFun R γ * ∏ i ∈ range (Fintype.card P), (1 - PowerSeries.X ^ (i + 1)) =
      ((pPartitionComajPolynomial γ).map (Int.castRingHom R) : PowerSeries R) := by
  rw [pPartitionGenFun_mul_prod_one_sub_X_pow hγ rfl, pPartitionComajPolynomial_def,
    Polynomial.map_sum, ← coeToPowerSeries.ringHom_apply, map_sum]
  simp [coeToPowerSeries.ringHom_apply]

/-- Two injective labellings with the same P-partitions `P → ℕ` have the same comajor index
polynomial. In particular all natural labellings of `P` have the same one. -/
theorem pPartitionComajPolynomial_congr {L' : Type*} [LinearOrder L'] {γ' : P → L'}
    (hγ : Injective γ) (hγ' : Injective γ')
    (h : ∀ f : P → ℕ, IsPPartition γ f ↔ IsPPartition γ' f) :
    pPartitionComajPolynomial γ = pPartitionComajPolynomial γ' := by
  classical
  have hF : pPartitionGenFun ℤ γ = pPartitionGenFun ℤ γ' := by
    ext m
    simp only [coeff_pPartitionGenFun, h]
  have h₁ := pPartitionGenFun_mul_prod_eq_coe_pPartitionComajPolynomial ℤ hγ
  have h₂ := pPartitionGenFun_mul_prod_eq_coe_pPartitionComajPolynomial ℤ hγ'
  rw [hF, h₂] at h₁
  simpa using h₁.symm

/-- The comajor index polynomial of a poset with `p` elements has degree at most `C(p, 2)`. -/
theorem natDegree_pPartitionComajPolynomial_le (γ : P → L) :
    (pPartitionComajPolynomial γ).natDegree ≤ (Fintype.card P).choose 2 := by
  rw [pPartitionComajPolynomial_def]
  exact natDegree_sum_le_of_forall_le _ _ fun w _ =>
    (natDegree_X_pow_le _).trans (Finset.comaj_le_choose_two _ _)

/-- **Reversing the order of the labels reflects the comajor index polynomial**: for an injective
labelling of a poset with `p` elements, the exponents `m` become `C(p, 2) - m`. -/
theorem pPartitionComajPolynomial_toDual_comp (hγ : Injective γ) :
    pPartitionComajPolynomial (OrderDual.toDual ∘ γ) =
      (pPartitionComajPolynomial γ).reflect ((Fintype.card P).choose 2) := by
  classical
  ext i
  rw [coeff_reflect, pPartitionComajPolynomial_def, pPartitionComajPolynomial_def,
    finsetSum_coeff, finsetSum_coeff]
  refine sum_congr rfl fun w _ => ?_
  rw [← coeff_reflect, reflect_monomial, revAt_le (Finset.comaj_le_choose_two _ _),
    Function.comp_assoc, comaj_descentSet_toDual_comp (hγ.comp w.val.injective)]

end TauCeti
