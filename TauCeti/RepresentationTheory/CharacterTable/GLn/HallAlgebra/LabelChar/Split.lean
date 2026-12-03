/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar

import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Twist

/-!
# Splitting criteria and linear-factor decomposition for Green's `labelChar`

Let `k` be a finite field, `K` an extension of `k`, and `T : MulChar K ℂ`. This file characterizes
when `c ∈ k[X]` splits over `k` via the Frobenius fixed-point condition `x ^ |k| = x` on its roots
in `K`, factors a split monic polynomial with nonzero constant term into linear factors over `kˣ`,
and decomposes `TauCeti.HallAlgebra.labelChar T c` as `∏ i, rankPart 1 (χ i).detChar`.

## Main results

* `TauCeti.HallAlgebra.exists_eq_prod_X_sub_C_units_of_splits`: factors a split monic `c ∈ k[X]`
  with `c.coeff 0 ≠ 0` as `∏ i : Fin c.natDegree, (X - C (a i : k))` with `a i : kˣ`.
* `TauCeti.HallAlgebra.splits_of_forall_aeval_eq_zero_pow_natCard_eq`,
  `TauCeti.HallAlgebra.splits_iff_forall_aeval_eq_zero_pow_natCard_eq`: Frobenius fixed-point
  splitting criterion for `c ∈ k[X]` over a finite field `k`.
* `TauCeti.HallAlgebra.exists_labelChar_eq_prod_rankPart_detChar_of_splits`,
  `TauCeti.HallAlgebra.exists_injective_labelChar_eq_prod_rankPart_detChar_of_forall_pow_natCard`:
  linear-factor decomposition of `labelChar T c` into rank-one determinant characters, with
  distinct roots and characters when `c` is squarefree and `T` is injective on `(|k| - 1)`-th
  roots of unity.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.splits_of_forall_root_pow_card_eq`, `New.IsLabel.exists_eq_prod_charName_of_splits`, and
  `New.IsLabel.exists_eq_prod_charName_of_root_pow_card_eq`.
-/

public section

open Polynomial

namespace TauCeti.HallAlgebra

section Splitting

variable {k : Type*} [Field k]

/-- A split monic polynomial `c ∈ k[X]` with nonzero constant term factors as a product of
`c.natDegree` linear factors `X - C (a i : k)` indexed by units `a : Fin c.natDegree → kˣ`. -/
theorem exists_eq_prod_X_sub_C_units_of_splits {c : k[X]} (hc_monic : c.Monic)
    (hc_splits : c.Splits) (hc_coeff : c.coeff 0 ≠ 0) :
    ∃ a : Fin c.natDegree → kˣ, c = ∏ i : Fin c.natDegree, (X - C (a i : k)) := by
  have hcard : c.roots.toList.length = c.natDegree := by
    rw [Multiset.length_toList, hc_splits.natDegree_eq_card_roots]
  have hne (i : Fin c.natDegree) : c.roots.toList[i.val]'(by omega) ≠ 0 := by
    intro h0
    have hmem : (0 : k) ∈ c.roots := h0 ▸ Multiset.mem_toList.mp (List.getElem_mem _)
    exact hc_coeff
      (by simpa [Polynomial.mem_roots hc_monic.ne_zero, coeff_zero_eq_eval_zero] using hmem)
  refine ⟨fun i ↦ Units.mk0 (c.roots.toList[i.val]'(by omega)) (hne i), ?_⟩
  have hprod : (∏ i : Fin c.natDegree, (X - C (c.roots.toList[i.val]'(by omega)))) =
      (c.roots.map fun r ↦ X - C r).prod := by
    conv_rhs => rw [← Multiset.coe_toList c.roots, Multiset.map_coe, Multiset.prod_coe]
    rw [← List.prod_ofFn]
    exact congrArg List.prod (List.ext_getElem (by simp [hcard]) fun n _ _ ↦ by simp)
  simpa [Units.val_mk0, hprod] using hc_splits.eq_prod_roots_of_monic hc_monic

end Splitting

section FrobeniusSplitting

variable {k K : Type*} [Field k] [Finite k] [CommRing K] [IsDomain K] [Algebra k K]

/-- A polynomial `c ∈ k[X]` over a finite field `k` that splits over a domain `K` splits over `k`
if every root `x ∈ K` of `c` satisfies `x ^ |k| = x`. -/
theorem splits_of_forall_aeval_eq_zero_pow_natCard_eq {c : k[X]}
    (hcK : (c.map (algebraMap k K)).Splits)
    (hroots : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) : c.Splits :=
  Splits.of_splits_map_of_injective (algebraMap k K).injective hcK fun x hx ↦
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := k) x).mp
      (hroots x (mem_aroots.mp hx).right)

/-- A nonzero polynomial `c ∈ k[X]` over a finite field `k` that splits over a domain `K` splits
over `k` if and only if every root `x ∈ K` of `c` satisfies `x ^ |k| = x`. -/
theorem splits_iff_forall_aeval_eq_zero_pow_natCard_eq {c : k[X]} (hc : c ≠ 0)
    (hcK : (c.map (algebraMap k K)).Splits) :
    c.Splits ↔ ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x := by
  refine ⟨fun hsplits x hx ↦ ?_, splits_of_forall_aeval_eq_zero_pow_natCard_eq hcK⟩
  have hmem : x ∈ Set.range (algebraMap k K) :=
    hsplits.mem_range_of_isRoot hc (by simpa [IsRoot, eval_map, aeval_def] using hx)
  exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := k) x).mpr hmem

end FrobeniusSplitting

section LabelCharSplit

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- If `c ∈ k[X]` is monic, splits over `k`, and has nonzero constant term, then `c` factors as
`∏ i, (X - C (a i))` with `a i : kˣ` and `labelChar T c = ∏ i, rankPart 1 (χ i).detChar`. -/
theorem exists_labelChar_eq_prod_rankPart_detChar_of_splits (T : MulChar K ℂ) {c : k[X]}
    (hc_monic : c.Monic) (hc_splits : c.Splits) (hc_coeff : c.coeff 0 ≠ 0) :
    ∃ (a : Fin c.natDegree → kˣ) (χ : Fin c.natDegree → MulChar k ℂ),
      c = ∏ i, (X - C (a i : k)) ∧
      (∀ i (x : k),
        χ i x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k)) (algebraMap k K x)) ∧
      labelChar T c = ∏ i, rankPart 1 (χ i).detChar := by
  obtain ⟨a, ha⟩ := exists_eq_prod_X_sub_C_units_of_splits hc_monic hc_splits hc_coeff
  let χ : Fin c.natDegree → MulChar k ℂ := fun i ↦
    { toFun := fun x ↦ T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k)) (algebraMap k K x)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp
      map_nonunit' := fun x hx ↦ by
        rw [isUnit_iff_ne_zero, not_not] at hx; simp [hx, MulChar.map_zero] }
  refine ⟨a, χ, ha, fun i x ↦ rfl, ?_⟩
  conv_lhs => rw [ha]
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [labelChar_eq_greenTau T (irreducible_X_sub_C (a i : k)) (monic_X_sub_C (a i : k)),
    MulChar.greenTau_X_sub_C T (a i : k) (χ i) (fun _ ↦ rfl)]

/-- If `c ∈ k[X]` is monic and squarefree with nonzero constant term, splits over `K`, and has
every root in `K` fixed by `x ↦ x ^ |k|`, and `T` is injective on `(|k| - 1)`-th roots of unity,
then `c` factors into distinct linear factors `X - C (a i)` (`a i : kˣ`) and `labelChar T c`
decomposes as `∏ i, rankPart 1 (χ i).detChar` with distinct characters `χ i : MulChar k ℂ`. -/
theorem exists_injective_labelChar_eq_prod_rankPart_detChar_of_forall_pow_natCard
    (T : MulChar K ℂ) (hT : Set.InjOn T {x : K | x ^ (Nat.card k - 1) = 1}) {c : k[X]}
    (hc_monic : c.Monic) (hc_sqfree : Squarefree c) (hc_coeff : c.coeff 0 ≠ 0)
    (hcK : (c.map (algebraMap k K)).Splits)
    (hroots : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) :
    ∃ (a : Fin c.natDegree → kˣ) (χ : Fin c.natDegree → MulChar k ℂ),
      Function.Injective a ∧ Function.Injective χ ∧
      c = ∏ i, (X - C (a i : k)) ∧
      (∀ i (x : k),
        χ i x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k)) (algebraMap k K x)) ∧
      labelChar T c = ∏ i, rankPart 1 (χ i).detChar := by
  obtain ⟨a, χ, ha, hχ, hlabel⟩ := exists_labelChar_eq_prod_rankPart_detChar_of_splits T hc_monic
    (splits_of_forall_aeval_eq_zero_pow_natCard_eq hcK hroots) hc_coeff
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    by_contra hne
    have hdvd : (X - C (a i : k)) * (X - C (a i : k)) ∣ c := by
      rw [ha]
      have hpair : (X - C (a i : k)) * (X - C (a i : k)) =
          ∏ l ∈ ({i, j} : Finset _), (X - C (a l : k)) := by
        rw [Finset.prod_pair hne, hij]
      rw [hpair]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    exact (irreducible_X_sub_C (a i : k)).not_isUnit (hc_sqfree _ hdvd)
  have hcard_units : Nat.card kˣ = Nat.card k - 1 := by
    have : Fintype k := Fintype.ofFinite k
    have : DecidableEq k := Classical.decEq k
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have hχ_inj : Function.Injective χ := fun i j hij ↦ by
    have hpow (u : kˣ) : (algebraMap k K (u : k)) ^ Nat.card kˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
    have hφ : Function.Injective ((algebraMap k K : k →* K).comp (Units.coeHom k)) :=
      (algebraMap k K).injective.comp Units.val_injective
    have heq : algebraMap k K (a i : k) = algebraMap k K (a j : k) :=
      T.eq_of_forall_thetaChar_apply_eq ((algebraMap k K : k →* K).comp (Units.coeHom k))
        hφ (by rwa [hcard_units]) (hpow (a i)) (hpow (a j)) fun u ↦ by
          rw [hcard_units]
          exact (hχ i (u : k)).symm.trans (by rw [hij, hχ j (u : k)]; rfl)
    exact ha_inj (Units.ext ((algebraMap k K).injective heq))
  exact ⟨a, χ, ha_inj, hχ_inj, ha, hχ, hlabel⟩

end LabelCharSplit

end TauCeti.HallAlgebra
