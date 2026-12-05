/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Zeta.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import TauCeti.FieldTheory.Finite.Irreducible.Count
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.RingTheory.Polynomial.Monic.EulerProduct
import TauCeti.RingTheory.PowerSeries.InvOneSubPow

/-!
# The zeta series of the rational function field

Let `k` be a finite field with `q` elements. The places of the rational function field `k(x)` are
the place at infinity, of degree one, and the finite places of the monic irreducible polynomials,
whose degrees are the degrees of the polynomials. Hence the number of places of degree `d` is the
number of monic irreducible polynomials of degree `d`, plus one when `d = 1`, and Gauss's formula
for the monic irreducibles gives the weighted place count `N_r = q ^ r + 1` for `r ≥ 1`.

The Euler product of the zeta series of `k(x)` is the factor `(1 - T)⁻¹` of the place at infinity
times the Euler product over monic irreducibles, which is `(1 - q T)⁻¹`. So

`Z_{k(x)}(T) = 1 / ((1 - T) (1 - q T))`,

and the number of effective divisors of degree `n` is `1 + q + ⋯ + q ^ n`.

## Main results

* `TauCeti.placeCount_ratFunc`: the places of degree `d` of `k(x)`.
* `TauCeti.pointCount_ratFunc`: `N_r = q ^ r + 1` for `r ≥ 1`.
* `TauCeti.zetaSeries_ratFunc`: `Z_{k(x)}(T) = (1 - T)⁻¹ (1 - q T)⁻¹`.
* `TauCeti.zetaSeries_ratFunc_mul`: `Z_{k(x)}(T) (1 - T) (1 - q T) = 1`.
* `TauCeti.effectiveDivisorCount_ratFunc`: `A_n = ∑_{i ≤ n} q ^ i`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.2.2 (the places of `k(x)`) and Section V.1 (its zeta function).
-/

public section

open Finset PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology

namespace TauCeti

variable (k : Type*) [Field k]

/-- The places of degree `d` of the rational function field `k(x)` are those of the monic
irreducible polynomials of degree `d`, together with the place at infinity when `d = 1`. -/
theorem placeCount_ratFunc [Finite k] (d : ℕ) :
    placeCount k (RatFunc k) d =
      (Polynomial.monicIrreduciblesOfDegree k d).ncard + if d = 1 then 1 else 0 := by
  classical
  let e := Place.ratFuncEquivMonicIrreducible k
  let S : Set {q : k[X] // q.Monic ∧ Irreducible q} := {q | q.val.natDegree = d}
  have hfinite : S.Finite :=
    ((Polynomial.finite_monicIrreduciblesOfDegree k d).preimage Subtype.val_injective.injOn).subset
      fun q hq ↦ Polynomial.mem_monicIrreduciblesOfDegree_iff.mpr ⟨q.property.1, q.property.2, hq⟩
  have hS : (Subtype.val '' S : Set k[X]) = Polynomial.monicIrreduciblesOfDegree k d := by
    ext g
    refine ⟨?_, fun hg ↦ ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact Polynomial.mem_monicIrreduciblesOfDegree_iff.mpr ⟨q.property.1, q.property.2, hq⟩
    · obtain ⟨hm, hi, hd⟩ := Polynomial.mem_monicIrreduciblesOfDegree_iff.mp hg
      exact ⟨⟨g, hm, hi⟩, hd, rfl⟩
  let f : {q : k[X] // q.Monic ∧ Irreducible q} → Place k (RatFunc k) := fun q ↦ e (some q)
  have hf : Function.Injective f := fun _ _ h ↦ Option.some_injective _ (e.injective h)
  -- The place at infinity has degree one, and the place of `q` has degree `deg q`.
  have hsplit : {P : Place k (RatFunc k) | P.degree = d} =
      f '' S ∪ {P | P = e none ∧ d = 1} := by
    ext P
    obtain ⟨o, rfl⟩ := e.surjective P
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, f, EmbeddingLike.apply_eq_iff_eq]
    cases o with
    | none => simp [e, eq_comm]
    | some q => simp [e, S]
  have hdisj : Disjoint (f '' S) {P | P = e none ∧ d = 1} :=
    Set.disjoint_left.mpr fun P ⟨q, _, hq⟩ hP ↦ by
      simp [← hq, f, EmbeddingLike.apply_eq_iff_eq] at hP
  have hfin : {P : Place k (RatFunc k) | P = e none ∧ d = 1}.Finite :=
    (Set.finite_singleton (e none)).subset fun _ hP ↦ hP.1
  rw [placeCount_def, hsplit, Set.ncard_union_eq hdisj (hfinite.image _) hfin,
    Set.ncard_image_of_injective _ hf, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    hS]
  split_ifs with hd <;> simp [hd]

/-- **The weighted place count of the rational function field**: over a field with `q` elements,
`N_r = q ^ r + 1` for `r ≥ 1`, the `q ^ r` coming from the monic irreducibles by Gauss's formula
and the `1` from the place at infinity. -/
theorem pointCount_ratFunc [Finite k] {r : ℕ} (hr : r ≠ 0) :
    pointCount k (RatFunc k) r = Nat.card k ^ r + 1 := by
  rw [pointCount_def, ← Polynomial.sum_divisors_mul_ncard_monicIrreduciblesOfDegree hr]
  simp [placeCount_ratFunc, mul_add, sum_add_distrib, hr]

/-- **The zeta series of the rational function field** over a field with `q` elements is
`(1 - T)⁻¹ (1 - q T)⁻¹`: the factor of the place at infinity times the Euler product over the
monic irreducible polynomials. -/
theorem zetaSeries_ratFunc [Finite k] :
    zetaSeries k (RatFunc k) =
      ↑(invOneSubPow ℤ 1) * rescale (Nat.card k : ℤ) ↑(invOneSubPow ℤ 1) := by
  have hF := IsFunctionField.ratFunc k
  let e := (Equiv.optionEquivSumPUnit.{0} {q : k[X] // q.Monic ∧ Irreducible q}).symm.trans
    (Place.ratFuncEquivMonicIrreducible k)
  have hZ := e.hasProd_iff.mpr (hasProd_zetaSeries hF)
  -- The finite places contribute `(1 - q T)⁻¹` and the place at infinity `(1 - T)⁻¹`.
  have hprod : HasProd (fun x ↦ expand (e x).degree
      (Nat.one_le_iff_ne_zero.mp ((e x).one_le_degree_of_isFunctionField hF))
      (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧))
      (rescale (Nat.card k : ℤ) ↑(invOneSubPow ℤ 1) * ↑(invOneSubPow ℤ 1)) := by
    refine HasProd.sum ?_ ?_
    · have h := hasProd_expand_invOneSubPow_monicIrreducible (F := k) 1
      simp only [zpow_one] at h
      convert h using 2 with q
      have hq : (e (Sum.inl q)).degree = q.val.natDegree := by simp [e]
      simp only [Function.comp_apply, hq]
    · have hinfty : (e (Sum.inr default)).degree = 1 := by simp [e]
      convert hasProd_fintype _ using 1
      rw [Fintype.prod_unique, Function.comp_apply]
      simp only [hinfty, expand_one_apply]
  rw [mul_comm]
  exact hZ.unique hprod

/-- **The zeta series of the rational function field is rational**:
`Z_{k(x)}(T) (1 - T) (1 - q T) = 1` over a field with `q` elements. -/
theorem zetaSeries_ratFunc_mul [Finite k] :
    zetaSeries k (RatFunc k) * ((1 - X) * (1 - C (Nat.card k : ℤ) * X)) = 1 := by
  have h1 : (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧) * (1 - X) = 1 := by
    have h := (invOneSubPow ℤ 1).val_inv
    rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  have h2 : rescale (Nat.card k : ℤ) (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧) *
      (1 - C (Nat.card k : ℤ) * X) = 1 := by
    calc _ = rescale (Nat.card k : ℤ) ((↑(invOneSubPow ℤ 1) : ℤ⟦X⟧) * (1 - X)) := by
          rw [map_mul, map_sub, map_one, rescale_X]
      _ = 1 := by rw [h1, map_one]
  rw [zetaSeries_ratFunc, mul_mul_mul_comm, h1, h2, one_mul]

/-- **The effective divisors of the rational function field**: over a field with `q` elements
there are `1 + q + ⋯ + q ^ n` effective divisors of degree `n` on `k(x)`. -/
theorem effectiveDivisorCount_ratFunc [Finite k] (n : ℕ) :
    effectiveDivisorCount k (RatFunc k) n = ∑ i ∈ range (n + 1), Nat.card k ^ i := by
  have h := congrArg (coeff n) (zetaSeries_ratFunc k)
  rw [mul_comm, coeff_zetaSeries, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
    coeff i (rescale (Nat.card k : ℤ) ↑(invOneSubPow ℤ 1)) * coeff j ↑(invOneSubPow ℤ 1)] at h
  simp only [coeff_rescale, coeff_invOneSubPow_one, mul_one] at h
  exact_mod_cast h

end TauCeti
