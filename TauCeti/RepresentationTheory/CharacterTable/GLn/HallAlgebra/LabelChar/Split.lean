/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Twist

/-!
# Linear-factor decomposition for Green's `labelChar`

Let `k` be a finite field, `K` an extension of `k`, and `T : MulChar K ℂ`. This file evaluates
`TauCeti.HallAlgebra.labelChar T` on products of linear factors `X - C (a i)` and decomposes
`labelChar T c` for a split monic polynomial `c ∈ k[X]` with nonzero constant term into a
Hall-algebra product of rank-one determinant characters `rankPart 1 (χ i).detChar` (with distinct
unit roots and characters when `c` is squarefree and `T` is injective on `(|k| - 1)`-th roots of
unity).

## Main results

* `TauCeti.HallAlgebra.labelChar_prod_X_sub_C`: evaluates `labelChar T (∏ i ∈ s, (X - C (a i)))` as
  the product of rank-one determinant characters obtained by restricting `T.thetaChar` to `k`.
* `TauCeti.HallAlgebra.exists_labelChar_eq_prod_rankPart_detChar_of_splits`: decomposes
  `labelChar T c` as `∏ i, rankPart 1 (χ i).detChar` for any split monic `c ∈ k[X]` with
  `c.coeff 0 ≠ 0`.
* `TauCeti.HallAlgebra.exists_injective_labelChar_eq_prod_rankPart_detChar_of_splits`: strengthens
  the decomposition with `Function.Injective a` and `Function.Injective χ` when `c` is squarefree
  and `T` is injective on `(|k| - 1)`-th roots of unity.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.IsLabel.exists_eq_prod_charName_of_splits` and
  `New.IsLabel.exists_eq_prod_charName_of_root_pow_card_eq`.
-/

public section

open Polynomial

namespace TauCeti.HallAlgebra

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- On a product of linear factors `X - C (a i)`, Green's class function `labelChar T` equals the
Hall-algebra product of rank-one determinant characters obtained by restricting
`T.thetaChar (|k| - 1) (algebraMap k K (a i))` to `k`. -/
theorem labelChar_prod_X_sub_C {ι : Type*} (s : Finset ι) (T : MulChar K ℂ) (a : ι → k) :
    labelChar T (∏ i ∈ s, (X - C (a i))) =
      ∏ i ∈ s, rankPart 1
        ((T.thetaChar (Nat.card k - 1) (algebraMap k K (a i))).compLocalHom
          (algebraMap k K)).detChar := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [labelChar_eq_greenTau T (irreducible_X_sub_C (a i)) (monic_X_sub_C (a i)),
    MulChar.greenTau_X_sub_C T (a i) _ fun _ ↦ MulChar.compLocalHom_apply ..]

/-- If `c ∈ k[X]` is monic, splits over `k`, and has nonzero constant term, then `c` factors as
`∏ i, (X - C (a i))` with `a i : kˣ` and `labelChar T c = ∏ i, rankPart 1 (χ i).detChar`. -/
theorem exists_labelChar_eq_prod_rankPart_detChar_of_splits (T : MulChar K ℂ) {c : k[X]}
    (hc_monic : c.Monic) (hc_splits : c.Splits) (hc_coeff : c.coeff 0 ≠ 0) :
    ∃ (a : Fin c.natDegree → kˣ) (χ : Fin c.natDegree → MulChar k ℂ),
      c = ∏ i, (X - C (a i : k)) ∧
      (∀ i (x : k),
        χ i x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k)) (algebraMap k K x)) ∧
      labelChar T c = ∏ i, rankPart 1 (χ i).detChar := by
  obtain ⟨a, ha⟩ := hc_splits.exists_eq_prod_X_sub_C_units hc_monic hc_coeff.isUnit
  refine ⟨a, fun i ↦ (T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k))).compLocalHom
    (algebraMap k K), ha, fun _ _ ↦ MulChar.compLocalHom_apply .., ?_⟩
  simpa only [ha] using labelChar_prod_X_sub_C Finset.univ T (fun i ↦ (a i : k))

/-- If `c ∈ k[X]` is monic, splits over `k`, is squarefree, and has nonzero constant term, and `T`
is injective on `(|k| - 1)`-th roots of unity, then `c` factors into distinct linear factors
`X - C (a i)` (`a i : kˣ`) and `labelChar T c` decomposes as `∏ i, rankPart 1 (χ i).detChar` with
distinct characters `χ i : MulChar k ℂ`. -/
theorem exists_injective_labelChar_eq_prod_rankPart_detChar_of_splits
    (T : MulChar K ℂ) (hT : Set.InjOn T {x : K | x ^ (Nat.card k - 1) = 1}) {c : k[X]}
    (hc_monic : c.Monic) (hc_splits : c.Splits) (hc_sqfree : Squarefree c)
    (hc_coeff : c.coeff 0 ≠ 0) :
    ∃ (a : Fin c.natDegree → kˣ) (χ : Fin c.natDegree → MulChar k ℂ),
      Function.Injective a ∧ Function.Injective χ ∧
      c = ∏ i, (X - C (a i : k)) ∧
      (∀ i (x : k),
        χ i x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k)) (algebraMap k K x)) ∧
      labelChar T c = ∏ i, rankPart 1 (χ i).detChar := by
  obtain ⟨a, ha_inj, ha⟩ :=
    hc_splits.exists_injective_eq_prod_X_sub_C_units hc_monic hc_sqfree hc_coeff.isUnit
  let χ : Fin c.natDegree → MulChar k ℂ := fun i ↦
    (T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k))).compLocalHom (algebraMap k K)
  have hχ : ∀ i (x : k),
      χ i x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k)) (algebraMap k K x) :=
    fun _ _ ↦ MulChar.compLocalHom_apply ..
  have hlabel : labelChar T c = ∏ i, rankPart 1 (χ i).detChar := by
    simpa only [ha] using labelChar_prod_X_sub_C Finset.univ T (fun i ↦ (a i : k))
  have hχ_inj : Function.Injective χ := fun i j hij ↦ by
    have hpow (u : kˣ) : (algebraMap k K (u : k)) ^ Nat.card kˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
    have hφ : Function.Injective ((algebraMap k K : k →* K).comp (Units.coeHom k)) :=
      (algebraMap k K).injective.comp Units.val_injective
    have heq : algebraMap k K (a i : k) = algebraMap k K (a j : k) :=
      T.eq_of_forall_thetaChar_apply_eq ((algebraMap k K : k →* K).comp (Units.coeHom k))
        hφ (by rwa [Nat.card_units]) (hpow (a i)) (hpow (a j)) fun u ↦ by
          simp only [Nat.card_units, MonoidHom.comp_apply, Units.coeHom_apply,
            MonoidHom.coe_ofClass]
          rw [← hχ i (u : k), hij, hχ j (u : k)]
    exact ha_inj (Units.ext ((algebraMap k K).injective heq))
  exact ⟨a, χ, ha_inj, hχ_inj, ha, hχ, hlabel⟩

end TauCeti.HallAlgebra
