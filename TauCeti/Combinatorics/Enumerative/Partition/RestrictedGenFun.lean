/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import TauCeti.RingTheory.QCalculus.FormalProgression

/-!
# Partitions with parts in residue classes

The generating series of the partitions whose parts satisfy a predicate `P` is the inverse of the
product of `1 - X^k` over the allowed parts `k`. For parts with remainder in a set `s` modulo a
stride `d`, with `s ⊆ Ioo 0 d`, this product is `TauCeti.formalQPochhammerResidueProduct R s d`.

## Main statements

* `Nat.Partition.powerSeriesMk_card_restricted_mul_eq_one_of_hasProd`: the series of
  `Nat.Partition.restricted` times the product of the factors `1 - X^k` over the allowed parts
  `k ≥ 1` is one.
* `Nat.Partition.powerSeriesMk_card_restricted_mod_eq_invOfUnit`: for `s ⊆ Ioo 0 d`, the series of
  the partitions into parts with remainder in `s` modulo `d` is the inverse with constant
  coefficient one of the residue product.
* `TauCeti.coeff_invOfUnit_formalQPochhammerResidueProduct`: the same statement for each
  coefficient.

## Implementation notes

The proof multiplies the product formula `Nat.Partition.hasProd_powerSeriesMk_card_restricted`
of `Mathlib.Combinatorics.Enumerative.Partition.Glaisher`, whose factors are geometric series,
with the product of the factors `1 - X^k`, as Mathlib's proof of Glaisher's theorem does.
-/

public section

open Finset PowerSeries TauCeti
open scoped PowerSeries.WithPiTopology

namespace Nat.Partition

variable {R : Type*} [CommRing R]

/-- In every topology on `R`, the product of the factors `1 - X^(i + 1)` over the `i` with
`P (i + 1)` converges, and its coefficient of `Xⁿ` is that of the first `n + 1` factors. -/
private theorem hasProd_ite_one_sub_X_pow [TopologicalSpace R] (P : ℕ → Prop) [DecidablePred P] :
    HasProd (fun i : ℕ ↦ if P (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1)
      (PowerSeries.mk fun n ↦ coeff n (∏ i ∈ range (n + 1),
        if P (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1)) := by
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one _ fun n i hi ↦ ?_
  split_ifs
  · rw [sub_sub_cancel_left, dvd_neg]
    exact pow_dvd_pow X (by grind)
  · simp

/-- The series of the partitions with every part in `P` times the coefficientwise product of the
factors `1 - X^k` over the parts `k ≥ 1` in `P` is one. -/
private theorem powerSeriesMk_card_restricted_mul_mk_coeff_prod (P : ℕ → Prop)
    [DecidablePred P] :
    PowerSeries.mk (fun n ↦ (#(restricted n P) : R)) *
      PowerSeries.mk (fun n ↦ coeff n (∏ i ∈ range (n + 1),
        if P (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1)) = 1 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hone : (fun i : ℕ ↦ (if P (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) *
      (if P (i + 1) then 1 - X ^ (i + 1) else 1)) = fun _ ↦ 1 := by
    funext i
    split_ifs
    · simp_rw [pow_mul]
      exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    · exact one_mul 1
  have hmul := (hasProd_powerSeriesMk_card_restricted R P).mul (hasProd_ite_one_sub_X_pow P)
  rw [hone] at hmul
  exact hmul.unique hasProd_one

/-- The series of the partitions with every part in `P` times the product of the factors
`1 - X^k` over the parts `k ≥ 1` in `P` is one. The product may converge in any Hausdorff
topology on `R`. -/
theorem powerSeriesMk_card_restricted_mul_eq_one_of_hasProd [TopologicalSpace R] [T2Space R]
    (P : ℕ → Prop) [DecidablePred P] {G : R⟦X⟧}
    (hG : HasProd (fun i : ℕ ↦ if P (i + 1) then 1 - X ^ (i + 1) else 1) G) :
    PowerSeries.mk (fun n ↦ (#(restricted n P) : R)) * G = 1 := by
  rw [hG.unique (hasProd_ite_one_sub_X_pow P)]
  exact powerSeriesMk_card_restricted_mul_mk_coeff_prod P

/-- For starts `s` strictly between `0` and the stride `d`, the series of the partitions into
parts with remainder in `s` modulo `d` is the inverse with constant coefficient one of the
product of `1 - X^k` over these parts `k`. -/
theorem powerSeriesMk_card_restricted_mod_eq_invOfUnit {s : Finset ℕ} {d : ℕ+}
    (hs : s ⊆ Ioo 0 (d : ℕ)) :
    PowerSeries.mk (fun n ↦ (#(restricted n (· % (d : ℕ) ∈ s)) : R)) =
      (formalQPochhammerResidueProduct R s d).invOfUnit 1 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h0 : 0 ∉ s := fun h ↦ by simpa using hs h
  have hprod := hasProd_ite_formalQPochhammerResidueProduct (R := R)
    fun r hr ↦ (mem_Ioo.mp (hs hr)).2
  rw [← (Function.Injective.hasProd_iff Nat.succ_injective fun k hk ↦ ?_)] at hprod
  -- `hprod` is now a product over `f ∘ Nat.succ`; it matches the factor `1 - X ^ (i + 1)` of
  -- the first argument by unfolding `Function.comp` and `Nat.succ i = i + 1`.
  · exact left_inv_eq_right_inv (powerSeriesMk_card_restricted_mul_eq_one_of_hasProd _ hprod)
      (mul_invOfUnit _ _ (by simp [constantCoeff_formalQPochhammerResidueProduct s d h0]))
  · obtain rfl : k = 0 := by
      by_contra h
      exact hk ⟨k - 1, Nat.succ_pred_eq_of_ne_zero h⟩
    simp [h0]

end Nat.Partition

namespace TauCeti

/-- For starts `s` strictly between `0` and the stride `d`, the coefficient of `Xⁿ` in the
inverse of the residue product is the number of partitions of `n` into parts with remainder in
`s` modulo `d`. -/
theorem coeff_invOfUnit_formalQPochhammerResidueProduct {R : Type*} [CommRing R]
    {s : Finset ℕ} {d : ℕ+} (hs : s ⊆ Ioo 0 (d : ℕ)) (n : ℕ) :
    coeff n ((formalQPochhammerResidueProduct R s d).invOfUnit 1) =
      #(Nat.Partition.restricted n (· % (d : ℕ) ∈ s)) := by
  rw [← Nat.Partition.powerSeriesMk_card_restricted_mod_eq_invOfUnit hs, coeff_mk]

end TauCeti
