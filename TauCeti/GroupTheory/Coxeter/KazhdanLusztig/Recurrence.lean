/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Basis.Polynomial
public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.QPolynomial
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# The descent recurrence of Kazhdan–Lusztig polynomials

Let `cs : CoxeterSystem M W` be a Coxeter system with Kazhdan–Lusztig polynomials `P(u, w)`
(`CoxeterSystem.pPolynomial`). For `u, w : W` the integer `μ(u, w)`
(`CoxeterSystem.kazhdanLusztigMu`) is the coefficient of `q ^ ((ℓ(w) - ℓ(u) - 1) / 2)` in
`P(u, w)` when `ℓ(w) - ℓ(u)` is odd, and zero otherwise. For comparable `u ≤ w` with
`ℓ(w) - ℓ(u)` odd, the degree bound `2 deg P(u, w) < ℓ(w) - ℓ(u)` makes it the coefficient of the
largest power of `q` that `P(u, w)` may contain.

In the Hecke algebra over `ℤ[v, v⁻¹]` with `T_s ^ 2 = (v - v⁻¹) T_s + 1`, the coordinate of the
Kazhdan–Lusztig basis element `C_w` at `T_x` is `v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2)`, so `μ(x, w)` is
its coefficient of `v⁻¹`. This is what makes `μ` appear in the product of `C_w` with
`C_s = T_s + v⁻¹`: if `s` is not a right descent of `w`, then
`C_w C_s = C_(ws) + Σ_(z ≤ w, zs < z) μ(z, w) C_z`.
Indeed, the corrected element `C_w C_s - Σ_(z ≤ w, zs < z) μ(z, w) C_z` is bar-invariant, has
coordinate `1` at `T_(ws)`, and has every other coordinate in `v⁻¹ ℤ[v⁻¹]`, so it is `C_(ws)`:
away from `T_(ws)`, the only coefficients of `v ^ n` with `n ≥ 0` in the coordinates of `C_w C_s`
that can be nonzero are the constant coefficients at the `T_z` with `zs < z`, and these are
exactly the `μ(z, w)` subtracted.

Comparing coordinates gives the recurrence of Kazhdan–Lusztig polynomials along a right descent
`s` of `v`: with `c = 1` if `s` is a right descent of `u` and `c = 0` otherwise,

`P(u, v) = q ^ (1 - c) P(us, vs) + q ^ c P(u, vs)
  - Σ_(u ≤ z ≤ vs, zs < z) μ(z, vs) q ^ ((ℓ(v) - ℓ(z)) / 2) P(u, z)`.

Every `z` with `μ(z, vs) ≠ 0` has `ℓ(vs) - ℓ(z)` odd, so `ℓ(v) - ℓ(z)` is even and the exponent
`(ℓ(v) - ℓ(z)) / 2` is exact.

The coefficients `μ` and their basic API live in
`TauCeti.GroupTheory.Coxeter.KazhdanLusztig.PPolynomial`, and their description as coefficients of
the Kazhdan–Lusztig basis in `TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Basis.Polynomial`.

## Main results

* `CoxeterSystem.kazhdanLusztigBasis_mul_kazhdanLusztigBasis_simple`: the product formula for
  `C_w C_s` when `s` is not a right descent of `w`.
* `CoxeterSystem.pPolynomial_eq_of_isRightDescent`: **the descent recurrence of Kazhdan–Lusztig
  polynomials**.

## References

* D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. 53 (1979), 165–184, proof of Theorem 1.1, for the multiplication formula
  (in its left-handed form) and the coefficients `μ`.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Theorem 5.1.7 and the definition of `μ` preceding it.
-/

public section

open Polynomial LaurentPolynomial CoxeterMatrix.HeckeAlgebra

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The basis `T_w` of the Hecke algebra over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`. -/
local notation "𝒯" => basisTw (T 1 - T (-1) : ℤ[T;T⁻¹])

open scoped Classical in
/-- The coordinates of `C_w C_s - Σ_(z ∈ S) μ(z, w) C_z`. -/
private theorem basisTw_repr_mul_simple_sub_sum (w : W) (i : B) (S : Finset W) (u : W) :
    (𝒯 cs).repr (cs.kazhdanLusztigBasis w * cs.kazhdanLusztigBasis (cs.simple i) -
      ∑ z ∈ S, cs.kazhdanLusztigMu z w • cs.kazhdanLusztigBasis z) u =
      (if cs.IsRightDescent u i then T 1 else T (-1)) *
          (𝒯 cs).repr (cs.kazhdanLusztigBasis w) u +
        (𝒯 cs).repr (cs.kazhdanLusztigBasis w) (u * cs.simple i) -
        ∑ z ∈ S, cs.kazhdanLusztigMu z w • (𝒯 cs).repr (cs.kazhdanLusztigBasis z) u := by
  rw [map_sub, sub_apply, basisTw_repr_mul_kazhdanLusztigBasis_simple, map_sum, sum_apply]
  simp only [map_zsmul, smul_apply]

open scoped Classical in
/-- If `s` is not a right descent of `w`, then the coefficients of `v ^ n` with `n ≥ 0` in the
coordinates of `C_w C_s - Σ_(z ≤ w, zs < z) μ(z, w) C_z` vanish away from `T_(ws)`: the only one
that can survive in `C_w C_s` is that of `v ^ 0` at a `T_x` with `xs < x`, which is `μ(x, w)`. -/
private theorem coeff_basisTw_repr_mul_simple_sub_sum {w : W} {i : B}
    (hw : ¬cs.IsRightDescent w i) {x : W} (hx : x ≠ w * cs.simple i) {n : ℤ} (hn : 0 ≤ n) :
    ((𝒯 cs).repr (cs.kazhdanLusztigBasis w * cs.kazhdanLusztigBasis (cs.simple i) -
      ∑ z ∈ (cs.interval_finite 1 w).toFinset with cs.IsRightDescent z i,
        cs.kazhdanLusztigMu z w • cs.kazhdanLusztigBasis z) x).coeff n = 0 := by
  set S := (cs.interval_finite 1 w).toFinset.filter (cs.IsRightDescent · i) with hSdef
  have hS (z : W) : z ∈ S ↔ cs.BruhatLE z w ∧ cs.IsRightDescent z i := by
    simp [hSdef, cs.one_bruhatLE]
  set p : W → W → ℤ[T;T⁻¹] := fun x y ↦ (𝒯 cs).repr (cs.kazhdanLusztigBasis y) x with hp
  have h1 : ((if cs.IsRightDescent x i then T 1 else T (-1)) * p x w).coeff n =
      if cs.IsRightDescent x i ∧ n = 0 then cs.kazhdanLusztigMu x w else 0 := by
    rw [mul_comm]
    split_ifs with hxi hxn hxn
    · rw [coeff_mul_T, hxn.2, zero_sub, coeff_neg_one_basisTw_repr_kazhdanLusztigBasis]
    · have hxw : x ≠ w := by rintro rfl; exact hw hxi
      rw [coeff_mul_T, coeff_basisTw_repr_kazhdanLusztigBasis_eq_zero_of_ne hxw
        (by have : n ≠ 0 := fun h ↦ hxn ⟨hxi, h⟩; omega)]
    · exact absurd hxn.1 hxi
    · rw [coeff_mul_T]
      by_cases hxw : x = w
      · simp [hp, hxw, LaurentPolynomial.coeff_one]
        omega
      · exact coeff_basisTw_repr_kazhdanLusztigBasis_eq_zero_of_ne hxw (by omega)
  have h2 : (p (x * cs.simple i) w).coeff n = 0 :=
    coeff_basisTw_repr_kazhdanLusztigBasis_eq_zero_of_ne (fun h ↦ hx <| by
      rw [← h, simple_mul_simple_cancel_right]) hn
  have hterm (z : W) (hzx : z ≠ x) : (cs.kazhdanLusztigMu z w • p x z).coeff n = 0 := by
    rw [AddMonoidAlgebra.coeff_smul, smul_apply,
      coeff_basisTw_repr_kazhdanLusztigBasis_eq_zero_of_ne (Ne.symm hzx) hn, smul_zero]
  have h3 : (∑ z ∈ S, cs.kazhdanLusztigMu z w • p x z).coeff n =
      if x ∈ S ∧ n = 0 then cs.kazhdanLusztigMu x w else 0 := by
    rw [AddMonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_ite x fun z _ hzx ↦ hterm z hzx,
      AddMonoidAlgebra.coeff_smul, smul_apply]
    simp only [hp, basisTw_repr_kazhdanLusztigBasis_self, LaurentPolynomial.coeff_one]
    split_ifs <;> simp_all
  rw [basisTw_repr_mul_simple_sub_sum, AddMonoidAlgebra.coeff_sub, sub_apply,
    AddMonoidAlgebra.coeff_add, add_apply, h1, h2, h3, add_zero]
  simp only [hS]
  by_cases hxi : cs.IsRightDescent x i
  · by_cases hxw : cs.BruhatLE x w
    · simp [hxi, hxw]
    · simp [hxi, hxw, kazhdanLusztigMu_eq_zero_of_not_bruhatLE hxw]
  · simp [hxi]

open scoped Classical in
/-- **The product formula for `C_w C_s`.** If `s` is not a right descent of `w`, then
`C_w C_s = C_(ws) + Σ_(z ≤ w, zs < z) μ(z, w) C_z`. -/
theorem kazhdanLusztigBasis_mul_kazhdanLusztigBasis_simple {w : W} {i : B}
    (hw : ¬cs.IsRightDescent w i) :
    cs.kazhdanLusztigBasis w * cs.kazhdanLusztigBasis (cs.simple i) =
      cs.kazhdanLusztigBasis (w * cs.simple i) +
        ∑ z ∈ (cs.interval_finite 1 w).toFinset with cs.IsRightDescent z i,
          cs.kazhdanLusztigMu z w • cs.kazhdanLusztigBasis z := by
  have hS (z : W) (hz : z ∈ (cs.interval_finite 1 w).toFinset.filter (cs.IsRightDescent · i)) :
      cs.BruhatLE z w := by
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
    exact hz.1.2
  have hlen : cs.length (w * cs.simple i) = cs.length w + 1 := cs.not_isRightDescent_iff.mp hw
  have hws : cs.IsRightDescent (w * cs.simple i) i := by
    rwa [cs.isRightDescent_iff_not_isRightDescent_mul, simple_mul_simple_cancel_right]
  have hwle : cs.BruhatLE w (w * cs.simple i) :=
    (cs.bruhatStep_mul_simple i (by omega)).bruhatLE
  -- The difference `C_w C_s - Σ μ(z, w) C_z` satisfies the conditions characterizing `C_(ws)`.
  rw [← sub_eq_iff_eq_add]
  refine IsKazhdanLusztigElement.eq_kazhdanLusztigBasis ⟨?_, ?_, fun x hx ↦ ?_,
    fun x hx n hn ↦ coeff_basisTw_repr_mul_simple_sub_sum hw hx hn⟩
  · simp [map_sum]
  · -- At `T_(ws)` only the term `T_w T_s` of `C_w C_s` contributes.
    rw [basisTw_repr_mul_simple_sub_sum, ite_eq_left hws, simple_mul_simple_cancel_right]
    have hzero (z : W) (hz : cs.BruhatLE z w) :
        (𝒯 cs).repr (cs.kazhdanLusztigBasis z) (w * cs.simple i) = 0 :=
      basisTw_repr_kazhdanLusztigBasis_eq_zero_of_not_bruhatLE fun h ↦ by
        have := h.length_le; have := hz.length_le; omega
    rw [hzero w (cs.bruhatLE_refl w), Finset.sum_eq_zero fun z hz ↦ by
      rw [hzero z (hS z hz), smul_zero]]
    simp
  · -- Every coordinate of `C_w C_s` and of each `C_z` is supported below `ws`.
    have hzero (y : W) (hy : cs.BruhatLE y (w * cs.simple i)) :
        (𝒯 cs).repr (cs.kazhdanLusztigBasis y) x = 0 :=
      basisTw_repr_kazhdanLusztigBasis_eq_zero_of_not_bruhatLE fun h ↦ hx (h.trans hy)
    have hxs : (𝒯 cs).repr (cs.kazhdanLusztigBasis w) (x * cs.simple i) = 0 :=
      basisTw_repr_kazhdanLusztigBasis_eq_zero_of_not_bruhatLE fun h ↦ hx <| by
        simpa using h.mul_simple_of_not_isRightDescent i hw
    rw [basisTw_repr_mul_simple_sub_sum, hzero w hwle, hxs, Finset.sum_eq_zero fun z hz ↦ by
      rw [hzero z ((hS z hz).trans hwle), smul_zero]]
    simp

/-! ### The descent recurrence -/

open scoped Classical in
/-- If `s` is a right descent of `v`, the `μ`-sum in the coordinate at `T_u` of the product
formula for `C_(vs) C_s` is `v ^ (ℓ(u) - ℓ(v))` times the image under `q ↦ v ^ 2` of the `μ`-sum
of the descent recurrence. Each `z` with `μ(z, vs) ≠ 0` has `ℓ(vs) - ℓ(z)` odd, so that
`v ^ (ℓ(u) - ℓ(z)) = v ^ (ℓ(u) - ℓ(v)) (v ^ 2) ^ ((ℓ(v) - ℓ(z)) / 2)`, and the terms at a `z` not
above `u` vanish. -/
private theorem sum_kazhdanLusztigMu_smul_basisTw_repr {v : W} {i : B}
    (hv : cs.IsRightDescent v i) (u : W) :
    ∑ z ∈ (cs.interval_finite 1 (v * cs.simple i)).toFinset with cs.IsRightDescent z i,
        cs.kazhdanLusztigMu z (v * cs.simple i) • (𝒯 cs).repr (cs.kazhdanLusztigBasis z) u =
      T ((cs.length u : ℤ) - cs.length v) * toLaurent (expand ℤ 2
        (∑ z ∈ (cs.interval_finite u (v * cs.simple i)).toFinset with cs.IsRightDescent z i,
          cs.kazhdanLusztigMu z (v * cs.simple i) •
            (X ^ ((cs.length v - cs.length z) / 2) * cs.pPolynomial u z))) := by
  have hlen : cs.length v = cs.length (v * cs.simple i) + 1 :=
    (cs.isRightDescent_iff.mp hv).symm
  have hterm (z : W) (hz : cs.BruhatLE z (v * cs.simple i)) :
      cs.kazhdanLusztigMu z (v * cs.simple i) • (𝒯 cs).repr (cs.kazhdanLusztigBasis z) u =
        T ((cs.length u : ℤ) - cs.length v) *
          toLaurent (expand ℤ 2 (cs.kazhdanLusztigMu z (v * cs.simple i) •
            (X ^ ((cs.length v - cs.length z) / 2) * cs.pPolynomial u z))) := by
    by_cases hμ : cs.kazhdanLusztigMu z (v * cs.simple i) = 0
    · simp [hμ]
    obtain ⟨k, hk⟩ := odd_length_sub_of_kazhdanLusztigMu_ne_zero hμ
    have hzw := hz.length_le
    rw [map_zsmul, map_zsmul, Polynomial.toLaurent_expand_X_pow_mul 2,
      basisTw_repr_kazhdanLusztigBasis, mul_smul_comm, ← mul_assoc, ← T_add]
    congr 3
    omega
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun z hz ↦ (hterm z ?_).symm]
  · refine (Finset.sum_subset (fun z hz ↦ ?_) fun z hz1 hz2 ↦ ?_).symm
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢
      exact ⟨⟨cs.one_bruhatLE z, hz.1.2⟩, hz.2⟩
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz1 hz2
      rw [basisTw_repr_kazhdanLusztigBasis_eq_zero_of_not_bruhatLE
        fun h ↦ hz2 ⟨⟨h, hz1.1.2⟩, hz1.2⟩, smul_zero]
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
    exact hz.1.2

open scoped Classical in
/-- **The descent recurrence of Kazhdan–Lusztig polynomials.** If `s` is a right descent of `v`,
then, with `c = 1` if `s` is a right descent of `u` and `c = 0` otherwise,
`P(u, v) = q ^ (1 - c) P(us, vs) + q ^ c P(u, vs)
  - Σ_(u ≤ z ≤ vs, zs < z) μ(z, vs) q ^ ((ℓ(v) - ℓ(z)) / 2) P(u, z)`. -/
theorem pPolynomial_eq_of_isRightDescent {v : W} {i : B} (hv : cs.IsRightDescent v i) (u : W) :
    cs.pPolynomial u v =
      (if cs.IsRightDescent u i then
          cs.pPolynomial (u * cs.simple i) (v * cs.simple i) +
            X * cs.pPolynomial u (v * cs.simple i)
        else X * cs.pPolynomial (u * cs.simple i) (v * cs.simple i) +
          cs.pPolynomial u (v * cs.simple i)) -
        ∑ z ∈ (cs.interval_finite u (v * cs.simple i)).toFinset with cs.IsRightDescent z i,
          cs.kazhdanLusztigMu z (v * cs.simple i) •
            (X ^ ((cs.length v - cs.length z) / 2) * cs.pPolynomial u z) := by
  set w := v * cs.simple i
  have hw : ¬cs.IsRightDescent w i := cs.isRightDescent_iff_not_isRightDescent_mul.mp hv
  have hwv : w * cs.simple i = v := cs.simple_mul_simple_cancel_right i
  have hlen : cs.length v = cs.length w + 1 := (cs.isRightDescent_iff.mp hv).symm
  -- Compare the coordinates at `T_u` of the product formula for `C_w C_s`, after multiplying
  -- them by `v ^ (ℓ(v) - ℓ(u))` and substituting `q = v ^ 2`.
  have key := congrArg (fun x ↦ (𝒯 cs).repr x u)
    (kazhdanLusztigBasis_mul_kazhdanLusztigBasis_simple (cs := cs) hw)
  simp only [basisTw_repr_mul_kazhdanLusztigBasis_simple, map_add, add_apply, map_sum, sum_apply,
    map_zsmul, smul_apply, hwv] at key
  apply expand_injective two_pos
  apply toLaurent_injective
  apply (isUnit_T ((cs.length u : ℤ) - cs.length v)).mul_right_injective
  dsimp only
  rw [← basisTw_repr_kazhdanLusztigBasis, eq_sub_of_add_eq key.symm,
    sum_kazhdanLusztigMu_smul_basisTw_repr hv, map_sub, map_sub, mul_sub]
  congr 1
  simp only [basisTw_repr_kazhdanLusztigBasis]
  split_ifs with hu
  · have hus : cs.length (u * cs.simple i) + 1 = cs.length u := cs.isRightDescent_iff.mp hu
    simp only [map_add, map_mul, expand_X, toLaurent_X_pow, Nat.cast_ofNat, mul_add, ← mul_assoc,
      ← T_add]
    rw [add_comm]
    congr 3 <;> omega
  · have hus : cs.length (u * cs.simple i) = cs.length u + 1 := cs.not_isRightDescent_iff.mp hu
    simp only [map_add, map_mul, expand_X, toLaurent_X_pow, Nat.cast_ofNat, mul_add, ← mul_assoc,
      ← T_add]
    rw [add_comm]
    congr 3 <;> omega

/-- The Kazhdan–Lusztig polynomial from the identity to an element of length at most three
is one. -/
private theorem pPolynomial_one_eq_one_of_length_le_three {w : W} (hw : cs.length w ≤ 3) :
    cs.pPolynomial 1 w = 1 := by
  classical
  by_cases hsmall : cs.length w ≤ 2
  · exact (cs.one_bruhatLE w).pPolynomial_eq_one_of_length_sub_le_two (by simpa using hsmall)
  have hw₃ : cs.length w = 3 := by omega
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.mp (hω.eq.symm.trans hw₃)
  let v := cs.wordProd [i, j]
  have hk : cs.IsRightDescent (v * cs.simple k) k := by
    simpa only [v, cs.wordProd_append, cs.wordProd_singleton] using
      hω.isRightDescent_wordProd_concat (ω := [i, j]) (a := k)
  have hword : cs.wordProd [i, j, k] = v * cs.simple k := by
    simpa [v] using cs.wordProd_append [i, j] [k]
  have hv : cs.length v = 2 := (hω.take 2).eq
  rw [hword] at hw₃ ⊢
  have hP := (cs.one_bruhatLE v).pPolynomial_eq_one_of_length_sub_le_two (by simp [hv])
  have hfilter : ((cs.interval_finite 1 v).toFinset.filter (cs.IsRightDescent · k)) =
      if cs.BruhatLE (cs.simple k) v then {cs.simple k} else ∅ := by
    ext z
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      cs.one_bruhatLE, true_and]
    -- Any descent in the prefix interval must occur at length one.
    have hz : cs.BruhatLE z v → cs.IsRightDescent z k → z = cs.simple k := by
      intro hz hd
      have hlt : cs.length z < 2 := by
        by_contra! h
        have heq := hz.eq_of_length_le (by omega)
        have := cs.isRightDescent_iff.mp (heq ▸ hd)
        omega
      have hdlen := cs.isRightDescent_iff.mp hd
      have hmul : z * cs.simple k = 1 := cs.length_eq_zero_iff.mp (by omega)
      exact mul_right_cancel (hmul.trans (cs.simple_mul_simple_self k).symm)
    split_ifs with h
    · exact ⟨fun ⟨hle, hd⟩ => Finset.mem_singleton.mpr (hz hle hd), fun hz => by
        rw [Finset.mem_singleton.mp hz]
        simp [h, IsRightDescent]⟩
    · simp only [Finset.notMem_empty, iff_false]
      exact fun ⟨hle, hd⟩ => h (hz hle hd ▸ hle)
  rw [cs.pPolynomial_eq_of_isRightDescent hk, ite_eq_right (cs.not_isRightDescent_one k),
    one_mul, simple_mul_simple_cancel_right, hfilter, hP]
  split_ifs with h
  · rw [Finset.sum_singleton, h.pPolynomial_eq_one_of_length_sub_le_two (by simp [hv]),
      cs.kazhdanLusztigMu_eq_one h (by simp [hv]),
      (cs.one_bruhatLE (cs.simple k)).pPolynomial_eq_one_of_length_sub_le_two (by simp)]
    simp [hw₃]
  · simp [cs.pPolynomial_eq_zero_iff.mpr h]

/-- The Kazhdan–Lusztig polynomial on a Bruhat interval with upper endpoint of length
at most three is one. -/
theorem BruhatLE.pPolynomial_eq_one_of_length_le_three {u v : W} (huv : cs.BruhatLE u v)
    (hv : cs.length v ≤ 3) : cs.pPolynomial u v = 1 := by
  by_cases hlen : cs.length v - cs.length u ≤ 2
  · exact huv.pPolynomial_eq_one_of_length_sub_le_two hlen
  have hu : u = 1 := cs.length_eq_zero_iff.mp (by omega)
  rw [hu]
  exact pPolynomial_one_eq_one_of_length_le_three hv

/-- The inverse Kazhdan–Lusztig polynomial on a Bruhat interval with upper endpoint of
length at most three is one. -/
theorem BruhatLE.qPolynomial_eq_one_of_length_le_three [DecidableEq W] {u v : W}
    (huv : cs.BruhatLE u v) (hv : cs.length v ≤ 3) : cs.qPolynomial u v = 1 :=
  cs.qPolynomial_eq_one_of_forall_pPolynomial_eq_one huv
    (fun _ _ _ hab hbv => hab.pPolynomial_eq_one_of_length_le_three (hbv.length_le.trans hv))

end CoxeterSystem
