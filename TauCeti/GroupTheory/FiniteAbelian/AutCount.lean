/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Basic

import Mathlib.RingTheory.Ideal.Int
import TauCeti.Algebra.Group.Hom.SurjectionCount
import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.Algebra.Module.Torsion.CyclicPower.AutCount
import TauCeti.Algebra.Module.Torsion.CyclicPower.InjectionCount
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Data.ZMod.Quotient.Ring
import TauCeti.LinearAlgebra.LinearMap.InjectionCount

/-!
# Counting injective homomorphisms and automorphisms of finite abelian `p`-groups

The Cohen–Lenstra weight of a finite abelian `p`-group `A` is proportional to `1 / |Aut A|`. This
file counts the automorphisms of the standard representative
`A_λ = ZMod (p ^ λ₀) × ZMod (p ^ λ₁) × ⋯` of a class `(n, λ)` (`TauCeti.FinAbPGroupClass`), with
the parts `λ₀ ≥ λ₁ ≥ ⋯` of `λ` in decreasing order. More generally it counts the injective
homomorphisms from `A_λ` into any finite abelian group `X`; these are the automorphisms when
`X = A_λ`, since an injective endomorphism of a finite group is bijective.

The count is in terms of the orders of the torsion subgroups `X[p ^ k]` of the target:
`|Inj(A_λ, X)| = ∏ₖ (|X[p ^ λₖ]| - p ^ k · |X[p ^ (λₖ - 1)]|)`. For `X = A_λ`, where
`|A_λ[p ^ k]| = p ^ ∑ⱼ min k λⱼ` (`TauCeti.FinAbPGroupClass.card_torsionBy_pow`), this gives
`|Aut A_λ| = ∏ₖ (p ^ (∑ⱼ min λₖ λⱼ) - p ^ (k + ∑ⱼ min (λₖ - 1) λⱼ))`, an equivalent form of
the formula of Hillar and Rhea: with `d = #{j | λₖ ≤ λⱼ}` the `k`-th factor is
`p ^ (∑ⱼ min (λₖ - 1) λⱼ) · (p ^ d - p ^ k)`. For instance
`|Aut (ZMod (p ^ 2) × ZMod p)| = (p ^ 3 - p ^ 2) (p ^ 2 - p) = p ^ 3 (p - 1) ^ 2`.

Regrouping the factors by the blocks of equal parts gives the form in which the count enters the
Cohen–Lenstra weights: with `λ'` the conjugate partition and `mᵢ` the multiplicity of the part `i`,
`|Aut A_λ| = p ^ (∑ᵢ (λ'ᵢ) ^ 2) · ∏ᵢ (p⁻¹; p⁻¹)_{mᵢ}`, where
`(q; q)_m = (1 - q) (1 - q ^ 2) ⋯ (1 - q ^ m)`. For instance `λ = (2, 1)` has `λ' = (2, 1)` and
`m₁ = m₂ = 1`, giving `p ^ 5 (1 - p⁻¹) ^ 2 = p ^ 3 (p - 1) ^ 2` again.

## Main results

* `TauCeti.natCard_injective_pi_zmod`: the product formula for `Inj(∏ᵢ ZMod (p ^ eᵢ), X)` with
  `e₀ ≥ e₁ ≥ ⋯ ≥ 1`.
* `TauCeti.FinAbPGroupClass.natCard_injective_toGroup`,
  `TauCeti.FinAbPGroupClass.natCard_addEquiv_toGroup`: the counts for the representatives.
* `TauCeti.FinAbPGroupClass.natCard_addEquiv_toGroup_eq_pow_mul_prod_qPochhammer`: the
  automorphism count `p ^ (∑ᵢ (λ'ᵢ) ^ 2) · ∏ᵢ (p⁻¹; p⁻¹)_{mᵢ}` in terms of the conjugate
  partition and the multiplicities of the parts.

## Proof

An abelian group is a `ℤ`-module and `ZMod (p ^ e)` is `ℤ ⧸ (p ^ e)`, so these are the counts of
injective linear maps and of linear automorphisms for finite sums of cyclic modules `R ⧸ (f ^ e)`
at `R = ℤ` and `f = p`:
`TauCeti.natCard_injective_pi_quotient_span_singleton_pow_of_antitone` and
`TauCeti.natCard_linearEquiv_pi_quotient_span_singleton_pow_eq_pow_mul_prod_qPochhammer`.

## References

* C. J. Hillar, D. L. Rhea, *Automorphisms of finite abelian groups*, Amer. Math. Monthly 114
  (2007), Theorem 4.1.
* P. Majumder, *An elementary proof of a power series identity for the weighted sum of all finite
  abelian p-groups*, arXiv:1407.3066, Lemma 3.
-/

public section

open Finset Function

namespace TauCeti

variable {X : Type*} [AddCommGroup X] {p : ℕ}

/-- A product of cyclic groups of `p`-power order as a product of cyclic `ℤ`-modules. -/
private noncomputable def piZModPowEquiv (p : ℕ) {r : ℕ} (e : Fin r → ℕ) :
    (∀ i, ZMod (p ^ e i)) ≃+ ∀ i, ℤ ⧸ Ideal.span {(p : ℤ) ^ e i} :=
  .piCongrRight fun i ↦ ((Ideal.quotEquivOfEq (Ideal.span_singleton_pow _ _).symm).trans
    (Int.quotientSpanNatPowEquivZMod p (e i))).symm.toAddEquiv

/-- **Counting injective homomorphisms out of a product of cyclic `p`-groups.** Let `p` be prime
and `e₀ ≥ e₁ ≥ ⋯ ≥ e_{r-1} ≥ 1`. The injective homomorphisms from
`ZMod (p ^ e₀) × ⋯ × ZMod (p ^ e_{r-1})` to a finite abelian group `X` number
`∏ₖ (|X[p ^ eₖ]| - p ^ k · |X[p ^ (eₖ - 1)]|)`. -/
theorem natCard_injective_pi_zmod [Finite X] (hp : p.Prime) {r : ℕ} (e : Fin r → ℕ)
    (he : Antitone e) (he0 : ∀ i, e i ≠ 0) :
    Nat.card {f : (∀ i, ZMod (p ^ e i)) →+ X // Injective f} =
      ∏ k : Fin r, (Nat.card (AddSubgroup.torsionBy X (p ^ e k : ℕ)) -
        p ^ (k : ℕ) * Nat.card (AddSubgroup.torsionBy X (p ^ (e k - 1) : ℕ))) := by
  have := Fact.mk hp
  have hlin : Nat.card {f : (∀ i, ZMod (p ^ e i)) →+ X // Injective f} =
      Nat.card {φ : (∀ i, ZMod (p ^ e i)) →ₗ[ℤ] X // Injective φ} :=
    Nat.card_congr ((addMonoidHomLequivInt ℤ).toEquiv.subtypeEquiv fun f ↦ by
      rw [LinearEquiv.coe_toEquiv, addMonoidHomLequivInt_apply, AddMonoidHom.coe_toIntLinearMap])
  -- By definition, `AddSubgroup.torsionBy` is the additive subgroup of `Submodule.torsionBy`.
  have htors (n : ℕ) : Nat.card (AddSubgroup.torsionBy X (p ^ n : ℕ)) =
      Nat.card (Submodule.torsionBy ℤ X ((p : ℤ) ^ n)) := by
    rw [Nat.cast_pow]
    exact Nat.card_congr (.refl _)
  rw [hlin, (piZModPowEquiv p e).toIntLinearEquiv.natCard_injective_congr (.refl ℤ X),
    natCard_injective_pi_quotient_span_singleton_pow_of_antitone
      (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero)) e he]
  simp only [htors, ne_eq, he0, not_false_eq_true, filter_true, Int.card_ideal_quot]

namespace FinAbPGroupClass

/-- The injective homomorphisms from the representative of a class `(n, λ)` into a finite
abelian group `X` number `∏ₖ (|X[p ^ λₖ]| - p ^ k · |X[p ^ (λₖ - 1)]|)`, the parts
`λ₀ ≥ λ₁ ≥ ⋯` of `λ` listed in decreasing order. -/
theorem natCard_injective_toGroup [Finite X] (hp : p.Prime) (A : FinAbPGroupClass) :
    Nat.card {f : toGroup p A →+ X // Injective f} =
      ∏ k : Fin (A.2.parts.sort (· ≥ ·)).length,
        (Nat.card (AddSubgroup.torsionBy X (p ^ (A.2.parts.sort (· ≥ ·))[k] : ℕ)) -
          p ^ (k : ℕ) *
            Nat.card (AddSubgroup.torsionBy X (p ^ ((A.2.parts.sort (· ≥ ·))[k] - 1) : ℕ))) :=
  natCard_injective_pi_zmod hp _
    (List.sortedGE_iff_pairwise.2 (Multiset.pairwise_sort _ _)).antitone_get
    fun _ ↦ (A.2.parts_pos ((Multiset.mem_sort _).1 (List.getElem_mem _))).ne'

/-- **Automorphism count of a finite abelian `p`-group.** The representative
`A_λ = ZMod (p ^ λ₀) × ZMod (p ^ λ₁) × ⋯` of a class `(n, λ)`, with parts `λ₀ ≥ λ₁ ≥ ⋯`, has
`∏ₖ (p ^ (∑ⱼ min λₖ λⱼ) - p ^ (k + ∑ⱼ min (λₖ - 1) λⱼ))` additive automorphisms. -/
theorem natCard_addEquiv_toGroup (hp : p.Prime) (A : FinAbPGroupClass) :
    Nat.card (toGroup p A ≃+ toGroup p A) =
      ∏ k : Fin (A.2.parts.sort (· ≥ ·)).length,
        (p ^ (A.2.parts.map (min (A.2.parts.sort (· ≥ ·))[k])).sum -
          p ^ (k + (A.2.parts.map (min ((A.2.parts.sort (· ≥ ·))[k] - 1))).sum)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h : Nat.card {f : toGroup p A →+ toGroup p A // Injective f} =
      Nat.card (toGroup p A ≃+ toGroup p A) := by
    rw [← surjCard_self, surjCard_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finite.injective_iff_surjective)
  rw [← h, natCard_injective_toGroup hp]
  simp only [card_torsionBy_pow, pow_add]

/-- **Automorphism count of a finite abelian `p`-group in terms of the conjugate partition.** The
representative `A_λ` of a class `(n, λ)` has `p ^ (∑ᵢ (λ'ᵢ) ^ 2) · ∏ᵢ (p⁻¹; p⁻¹)_{mᵢ}`
automorphisms, where `λ'` is the conjugate partition, `mᵢ` is the multiplicity of the part `i` of
`λ` and `(q; q)_m = (1 - q) (1 - q ^ 2) ⋯ (1 - q ^ m)`. Equivalently
`|Aut A_λ| = p ^ (∑ᵢ (λ'ᵢ) ^ 2) ∏ᵢ ∏_{s=1}^{mᵢ} (1 - p ^ (-s))`. The identity holds in every field
in which `p` is nonzero. -/
theorem natCard_addEquiv_toGroup_eq_pow_mul_prod_qPochhammer (hp : p.Prime) {K : Type*} [Field K]
    (hpK : (p : K) ≠ 0) (A : FinAbPGroupClass) :
    (Nat.card (toGroup p A ≃+ toGroup p A) : K) =
      (p : K) ^ (A.2.conjugate.parts.map (· ^ 2)).sum *
        ∏ i ∈ A.2.parts.toFinset, qPochhammer (p : K)⁻¹ (p : K)⁻¹ (A.2.parts.count i) := by
  set l := A.2.parts.sort (· ≥ ·)
  have hcoe : (l : Multiset ℕ) = A.2.parts := Multiset.sort_eq _ _
  have hle (i : Fin l.length) : l[i] ≤ A.1 :=
    A.2.le_of_mem_parts ((Multiset.mem_sort _).1 (List.getElem_mem _))
  have := Fact.mk hp
  -- Transport the automorphisms to the product of the `ℤ ⧸ (p ^ λₖ)`.
  let E := piZModPowEquiv p fun i : Fin l.length ↦ l[i]
  let E' : (toGroup p A ≃+ toGroup p A) ≃
      ((∀ i : Fin l.length, ℤ ⧸ Ideal.span {(p : ℤ) ^ l[i]}) ≃ₗ[ℤ]
        ∀ i : Fin l.length, ℤ ⧸ Ideal.span {(p : ℤ) ^ l[i]}) :=
    (AddAut.congr E).toEquiv.trans ((addAutEquivIntLinearEquiv _).toEquiv.trans Additive.toMul)
  have hcard (q : ℕ → Prop) [DecidablePred q] :
      #{i : Fin l.length | q l[i]} = (A.2.parts.filter q).card := by
    have h := List.countP_ofFn (fun i : Fin l.length ↦ l[i]) (fun b ↦ decide (q b))
    simp only [Fin.getElem_fin, List.ofFn_getElem, decide_eq_true_eq] at h
    rw [← Multiset.countP_eq_card_filter]
    exact h.symm.trans ((Multiset.coe_countP _ _).symm.trans (congrArg (Multiset.countP q) hcoe))
  rw [Nat.card_congr E',
    natCard_linearEquiv_pi_quotient_span_singleton_pow_eq_pow_mul_prod_qPochhammer
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero))
    (by rwa [Int.card_ideal_quot]) _ hle, Int.card_ideal_quot,
    A.2.sum_map_conjugate_parts (· ^ 2) rfl fun _ ↦ A.2.le_of_mem_parts]
  have hlt (k : ℕ) := hcard (k < ·)
  have heq (k : ℕ) : #{i : Fin l.length | l[i] = k + 1} = A.2.parts.count (k + 1) := by
    rw [hcard (· = k + 1), ← Multiset.countP_eq_card_filter, Multiset.count]
    simp only [eq_comm]
  simp only [hlt, heq]
  congr 1
  -- The part `0` does not occur, and a number which is not a part contributes an empty product.
  rw [prod_subset (s₂ := range (A.1 + 1)) (fun i hi ↦ mem_range_succ_iff.2
    (A.2.le_of_mem_parts (Multiset.mem_toFinset.1 hi))) fun i _ hi ↦ by
      rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 hi), qPochhammer_zero],
    prod_range_succ', Multiset.count_eq_zero.2 fun h ↦ (A.2.parts_pos h).ne' rfl,
    qPochhammer_zero, mul_one]

end FinAbPGroupClass

end TauCeti
