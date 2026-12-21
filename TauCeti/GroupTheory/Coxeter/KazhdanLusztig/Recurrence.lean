/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Basis.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The μ-coefficients and the descent recurrence of Kazhdan–Lusztig polynomials

Let `cs : CoxeterSystem M W` be a Coxeter system with Kazhdan–Lusztig polynomials `P(u, w)`
(`CoxeterSystem.pPolynomial`). For `u, w : W` the integer `μ(u, w)`
(`CoxeterSystem.kazhdanLusztigMu`) is the coefficient of `q ^ ((ℓ(w) - ℓ(u) - 1) / 2)` in
`P(u, w)` when `ℓ(w) - ℓ(u)` is odd, and zero otherwise. By the degree bound
`2 deg P(u, w) < ℓ(w) - ℓ(u)` it is the coefficient of the largest power of `q` that `P(u, w)`
may contain.

In the Hecke algebra over `ℤ[v, v⁻¹]` with `T_s ^ 2 = (v - v⁻¹) T_s + 1`, the coordinate of the
Kazhdan–Lusztig basis element `C_w` at `T_x` is `v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2)`, so `μ(x, w)` is
its coefficient of `v⁻¹`. This is what makes `μ` appear in the product of `C_w` with
`C_s = T_s + v⁻¹`: if `s` is not a right descent of `w`, then
`C_w C_s = C_(ws) + Σ_(z ≤ w, zs < z) μ(z, w) C_z`.
The right-hand side is the unique correction of `C_w C_s` that is bar-invariant and has every
coordinate other than the top one in `v⁻¹ ℤ[v⁻¹]`, the coordinates `v ^ 0` of `C_w C_s` being
exactly the coefficients `μ(z, w)` at the `z < w` with `zs < z`.

Comparing coordinates gives the recurrence of Kazhdan–Lusztig polynomials along a right descent
`s` of `v`: with `c = 1` if `s` is a right descent of `u` and `c = 0` otherwise,

`P(u, v) = q ^ (1 - c) P(us, vs) + q ^ c P(u, vs)
  - Σ_(u ≤ z ≤ vs, zs < z) μ(z, vs) q ^ ((ℓ(v) - ℓ(z)) / 2) P(u, z)`.

Every `z` with `μ(z, vs) ≠ 0` has `ℓ(vs) - ℓ(z)` odd, so `ℓ(v) - ℓ(z)` is even and the exponent
`(ℓ(v) - ℓ(z)) / 2` is exact.

## Main definitions

* `CoxeterSystem.kazhdanLusztigMu`: the coefficient `μ(u, w)`.

## Main results

* `CoxeterSystem.kazhdanLusztigMu_eq_one`: `μ(u, w) = 1` on Bruhat covers.
* `CoxeterSystem.coeff_neg_one_basisTw_repr_kazhdanLusztigBasis`: `μ(x, w)` is the coefficient of
  `v⁻¹` in the coordinate of `C_w` at `T_x`.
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

/-- The bar involution of the Hecke algebra over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`, over the
inversion `v ↦ v⁻¹`. -/
local notation "barKL" =>
  bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one

/-! ### The coefficients `μ` -/

variable (cs) in
/-- The Kazhdan–Lusztig coefficient `μ(u, w)`: the coefficient of `q ^ ((ℓ(w) - ℓ(u) - 1) / 2)` in
the Kazhdan–Lusztig polynomial `P(u, w)` when `ℓ(w) - ℓ(u)` is odd, and zero otherwise. -/
noncomputable def kazhdanLusztigMu (u w : W) : ℤ :=
  if Odd (cs.length w - cs.length u) then
    (cs.pPolynomial u w).coeff ((cs.length w - cs.length u) / 2)
  else 0

/-- When `ℓ(w) - ℓ(u)` is odd, `μ(u, w)` is the coefficient of `q ^ ((ℓ(w) - ℓ(u) - 1) / 2)`
in `P(u, w)`. -/
theorem kazhdanLusztigMu_of_odd {u w : W} (h : Odd (cs.length w - cs.length u)) :
    cs.kazhdanLusztigMu u w = (cs.pPolynomial u w).coeff ((cs.length w - cs.length u) / 2) :=
  ite_eq_left h

/-- When `ℓ(w) - ℓ(u)` is even, `μ(u, w)` vanishes. -/
theorem kazhdanLusztigMu_of_even {u w : W} (h : Even (cs.length w - cs.length u)) :
    cs.kazhdanLusztigMu u w = 0 :=
  ite_eq_right (Nat.not_odd_iff_even.mpr h)

/-- `μ(w, w) = 0`. -/
@[simp]
theorem kazhdanLusztigMu_self (w : W) : cs.kazhdanLusztigMu w w = 0 :=
  kazhdanLusztigMu_of_even (by simp)

/-- `μ(u, w)` vanishes unless `u ≤ w` in Bruhat order. -/
theorem kazhdanLusztigMu_eq_zero_of_not_bruhatLE {u w : W} (h : ¬cs.BruhatLE u w) :
    cs.kazhdanLusztigMu u w = 0 := by
  simp [kazhdanLusztigMu, cs.pPolynomial_eq_zero_of_not_bruhatLE h]

/-- A nonzero `μ(u, w)` forces `u ≤ w` in Bruhat order. -/
theorem bruhatLE_of_kazhdanLusztigMu_ne_zero {u w : W} (h : cs.kazhdanLusztigMu u w ≠ 0) :
    cs.BruhatLE u w := by
  by_contra h'
  exact h (kazhdanLusztigMu_eq_zero_of_not_bruhatLE h')

/-- A nonzero `μ(u, w)` forces `ℓ(w) - ℓ(u)` to be odd. -/
theorem odd_length_sub_of_kazhdanLusztigMu_ne_zero {u w : W}
    (h : cs.kazhdanLusztigMu u w ≠ 0) : Odd (cs.length w - cs.length u) := by
  by_contra h'
  exact h (ite_eq_right h')

/-- On a Bruhat cover, that is `u ≤ w` with `ℓ(w) = ℓ(u) + 1`, `μ(u, w) = 1`: it is the constant
coefficient of `P(u, w)`. -/
theorem kazhdanLusztigMu_eq_one {u w : W} (h : cs.BruhatLE u w)
    (hlen : cs.length w = cs.length u + 1) : cs.kazhdanLusztigMu u w = 1 := by
  rw [kazhdanLusztigMu_of_odd (by rw [hlen, Nat.add_sub_cancel_left]; exact odd_one),
    show (cs.length w - cs.length u) / 2 = 0 by omega, cs.pPolynomial_coeff_zero h]

/-- **`μ` as a coefficient of the Kazhdan–Lusztig basis**: `μ(x, w)` is the coefficient of `v⁻¹`
in the coordinate of `C_w` at `T_x`. -/
theorem coeff_neg_one_basisTw_repr_kazhdanLusztigBasis (x w : W) :
    ((𝒯 cs).repr (cs.kazhdanLusztigBasis w) x).coeff (-1) = cs.kazhdanLusztigMu x w := by
  rw [basisTw_repr_kazhdanLusztigBasis, mul_comm, coeff_mul_T]
  rcases le_or_gt (cs.length w) (cs.length x) with h | h
  · rw [coeff_toLaurent_eq_zero_of_neg _ (by omega),
      kazhdanLusztigMu_of_even (by simp [Nat.sub_eq_zero_of_le h])]
  · rw [show (-1 - ((cs.length x : ℤ) - cs.length w)) =
        ((cs.length w - cs.length x - 1 : ℕ) : ℤ) by omega,
      coeff_toLaurent_natCast, coeff_expand two_pos, kazhdanLusztigMu]
    by_cases hd : 2 ∣ cs.length w - cs.length x - 1
    · rw [ite_eq_left hd, ite_eq_left (Nat.odd_iff.mpr (by omega))]
      congr 1
      omega
    · rw [ite_eq_right hd, ite_eq_right fun h' ↦ hd (by have := Nat.odd_iff.mp h'; omega)]

/-! ### Right multiplication by `C_s` -/

open scoped Classical in
/-- The coordinates of a product `x C_s` with `C_s = T_s + v⁻¹`: the coordinate at `T_u` is
`v` or `v⁻¹` times that of `x` at `T_u`, according as `s` is or is not a right descent of `u`,
plus the coordinate of `x` at `T_(us)`. -/
theorem basisTw_repr_mul_kazhdanLusztigBasis_simple
    (x : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) (i : B) (u : W) :
    (𝒯 cs).repr (x * cs.kazhdanLusztigBasis (cs.simple i)) u =
      (if cs.IsRightDescent u i then T 1 else T (-1)) * (𝒯 cs).repr x u +
        (𝒯 cs).repr x (u * cs.simple i) := by
  rw [kazhdanLusztigBasis_simple, mul_add, ← Algebra.commutes, ← Algebra.smul_def, map_add,
    add_apply, basisTw_repr_mul_T, map_smul, smul_apply, smul_eq_mul]
  split_ifs <;> ring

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
    rw [AddMonoidAlgebra.coeff_sum, sum_apply]
    by_cases hxS : x ∈ S
    · rw [Finset.sum_eq_single_of_mem x hxS fun z _ hzx ↦ hterm z hzx,
        AddMonoidAlgebra.coeff_smul, smul_apply]
      simp only [hp]
      rw [basisTw_repr_kazhdanLusztigBasis_self, LaurentPolynomial.coeff_one]
      split_ifs <;> simp_all
    · rw [Finset.sum_eq_zero fun z hz ↦ hterm z (by rintro rfl; exact hxS hz)]
      simp [hxS]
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
    rw [show (cs.length v - cs.length z) / 2 = k + 1 by omega, map_zsmul, map_zsmul, map_mul,
      map_mul, map_pow, map_pow, expand_X, toLaurent_X_pow, T_pow,
      basisTw_repr_kazhdanLusztigBasis, mul_smul_comm, ← mul_assoc, ← T_add]
    congr 3
    push_cast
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
  have hLX : toLaurent (expand ℤ 2 X) = T 2 := by simp [toLaurent_X_pow]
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
    rw [map_add, map_add, map_mul, map_mul, hLX, mul_add, ← mul_assoc, ← mul_assoc, ← T_add,
      ← T_add, add_comm, show (cs.length (u * cs.simple i) : ℤ) - cs.length w =
        cs.length u - cs.length v by omega,
      show (1 : ℤ) + (cs.length u - cs.length w) = cs.length u - cs.length v + 2 by omega]
  · have hus : cs.length (u * cs.simple i) = cs.length u + 1 := cs.not_isRightDescent_iff.mp hu
    rw [map_add, map_add, map_mul, map_mul, hLX, mul_add, ← mul_assoc, ← mul_assoc, ← T_add,
      ← T_add, add_comm, show (cs.length (u * cs.simple i) : ℤ) - cs.length w =
        cs.length u - cs.length v + 2 by omega,
      show (-1 : ℤ) + (cs.length u - cs.length w) = cs.length u - cs.length v by omega]

end CoxeterSystem
