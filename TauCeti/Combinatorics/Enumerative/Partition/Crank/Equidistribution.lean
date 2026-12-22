/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Combinatorics.Enumerative.Partition.RankCrank
public import TauCeti.Combinatorics.Enumerative.Partition.ResidueCount
public import TauCeti.Combinatorics.Enumerative.Partition.VectorPartition
public import TauCeti.RingTheory.PowerSeries.Cartier
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Combinatorics.Enumerative.Partition.CharacterFilter
import TauCeti.Combinatorics.Enumerative.Partition.Crank.GenFun
import TauCeti.Combinatorics.Enumerative.Partition.RamanujanCongruence
import TauCeti.RingTheory.QCalculus.Jacobi.QPochhammer
import TauCeti.RingTheory.QCalculus.RootOfUnity

/-!
# The crank modulo `5` and `7`

For every `n`, the crank of Andrews and Garvan splits the partitions of `5 n + 4` into five
classes of equal size according to its residue modulo `5`, and the partitions of `7 n + 5` into
seven classes of equal size according to its residue modulo `7`. This is the combinatorial
explanation of Ramanujan's congruences `5 ∣ p(5 n + 4)` and `7 ∣ p(7 n + 5)` that Dyson asked
for.

The proof evaluates the vector crank series
`V(z; X) = (X; X)_∞ / ((z X; X)_∞ (z⁻¹ X; X)_∞)` at a primitive `ℓ`-th root of unity `ζ`, for
`ℓ = 5, 7`, and shows that its coefficients at the exponents `ℓ n + δ` vanish, `δ = 4, 5`. In the
notation of the `ℓ`-dissection `V(ζ; X) = ∑_{r < ℓ} X ^ r D_r(X ^ ℓ)` this says `D_δ = 0`; here
`D_δ` is the Cartier component `PowerSeries.cartier K ℓ δ` of `V(ζ; X)`. Multiplying by
`∏_{j < ℓ} (ζ ^ j X; X)_∞ = (X ^ ℓ; X ^ ℓ)_∞` (`TauCeti.prod_formalQPochhammerTail_pow_mul`),
which passes through the Cartier operator, turns `V(ζ; X)` into

* for `ℓ = 5`: `(X; X)_∞ · (X; X)_∞ (ζ² X; X)_∞ (ζ⁻² X; X)_∞`,
* for `ℓ = 7`: `(X; X)_∞ (ζ² X; X)_∞ (ζ⁻² X; X)_∞ · (X; X)_∞ (ζ³ X; X)_∞ (ζ⁻³ X; X)_∞`,

up to the nonzero constants `1 - ζ⁻²` and `(1 - ζ⁻²)(1 - ζ⁻³)`. By Jacobi's triple product each
factor `(X; X)_∞ (u X; X)_∞ (u⁻¹ X; X)_∞` has its support on the triangular exponents
`m (m + 1) / 2` with `u ^ (2 m + 1) ≠ 1`
(`TauCeti.coeff_pentagonalSeries_mul_formalQPochhammerTail_mul_formalQPochhammer_eq_zero`), and
`(X; X)_∞` has its support on the pentagonal numbers. The same residue computations as in
Ramanujan's congruences show that a pair of exponents adding up to `5 n + 4`, respectively
`7 n + 5`, forces `ℓ ∣ 2 m + 1`, so the relevant coefficient vanishes.

Away from size one the crank series is the vector crank series, so the character sum
`∑_r M(r, ℓ, ℓ n + δ) ζ ^ r` of the crank residue counts vanishes in every domain containing a
primitive `ℓ`-th root of unity. Over `ℂ` the only integral relation among `1, ζ, …, ζ ^ (ℓ - 1)`
is the vanishing of their sum, so all the counts are equal.

## Main results

* `Nat.VectorPartition.cartier_five_four_map_eval₂_genFun_eq_zero`,
  `Nat.VectorPartition.cartier_seven_five_map_eval₂_genFun_eq_zero`: the dissection components
  `D_4` of `V(ζ₅; X)` and `D_5` of `V(ζ₇; X)` vanish.
* `Nat.Partition.sum_residueCount_crank_five_mul_add_four_mul_pow_eq_zero`,
  `Nat.Partition.sum_residueCount_crank_seven_mul_add_five_mul_pow_eq_zero`: the crank character
  sums vanish.
* `Nat.Partition.residueCount_crank_five_mul_add_four_eq`,
  `Nat.Partition.residueCount_crank_seven_mul_add_five_eq`: equidistribution of the crank.

## References

* F. G. Garvan, *New combinatorial interpretations of Ramanujan's partition congruences mod 5, 7
  and 11*, Trans. Amer. Math. Soc. 305 (1988), 47–77, §§3–5.
* G. E. Andrews and F. G. Garvan, *Dyson's crank of a partition*, Bull. Amer. Math. Soc. 18
  (1988), 167–171, Theorem 2.
-/

public section

open Finset LaurentPolynomial PowerSeries
open TauCeti (formalQPochhammer formalQPochhammerTail)

namespace Nat

namespace VectorPartition

variable {K : Type*} [CommRing K]

/-- At a unit `ζ`, the vector crank series times `(ζ X; X)_∞ (ζ⁻¹ X; X)_∞` is Euler's product. -/
private theorem map_eval₂_genFun_mul (ζ : Kˣ) :
    map (eval₂ (RingHom.id K) ζ) (genFun K) *
      (formalQPochhammerTail (ζ : K) * formalQPochhammerTail (↑ζ⁻¹ : K)) = pentagonalSeries K := by
  set D := formalQPochhammerTail (T 1 : K[T;T⁻¹]) * formalQPochhammerTail (T (-1))
  have hD := congrArg (map (eval₂ (RingHom.id K) ζ)) (mul_invOfUnit D 1 (by simp [D]))
  rw [map_mul, map_one] at hD
  rw [genFun_eq_formalQPochhammerTail_mul_invOfUnit, map_mul]
  simp only [D, map_mul, TauCeti.map_formalQPochhammerTail, eval₂_T, map_pentagonalSeries,
    TauCeti.formalQPochhammerTail_one, zpow_one, zpow_neg_one] at hD ⊢
  linear_combination pentagonalSeries K * hD

/-- A nonzero coefficient of Jacobi's series `(X; X)_∞ (u X; X)_∞ (u⁻¹; X)_∞` sits at a triangular
number `m (m + 1) / 2` with `u ^ (2 m + 1) ≠ 1`. -/
private theorem exists_triangle_of_coeff_ne_zero (u : Kˣ) {j : ℕ}
    (hj : coeff j (pentagonalSeries K * formalQPochhammerTail (u : K) *
      formalQPochhammer (↑u⁻¹ : K)) ≠ 0) :
    ∃ m, m * (m + 1) / 2 = j ∧ u ^ (2 * m + 1) ≠ 1 := by
  by_contra! h
  exact hj (TauCeti.coeff_pentagonalSeries_mul_formalQPochhammerTail_mul_formalQPochhammer_eq_zero
    u h)

/-- If `ζ ^ p = 1` and `b + a = p`, then `(ζ ^ a)⁻¹ = ζ ^ b`. -/
private theorem val_pow_inv_eq_pow {ζ : Kˣ} {p a b : ℕ} (hζ : ζ ^ p = 1) (h : b + a = p) :
    (↑(ζ ^ a)⁻¹ : K) = (ζ : K) ^ b := by
  rw [← Units.val_pow_eq_pow_val, ← eq_inv_of_mul_eq_one_left (a := ζ ^ b) (by
    rw [← pow_add, h, hζ])]

variable [IsDomain K]

/-- If `C c (X ^ ℓ; X ^ ℓ)_∞ V = W` with `c ≠ 0` and the Cartier component `(ℓ, r)` of `W`
vanishes, then so does that of `V`: the Euler factor in `X ^ ℓ` passes through the Cartier operator
and is not a zero divisor. -/
private theorem cartier_eq_zero_of_C_mul_expand_mul_eq {ℓ r : ℕ} (hℓ : ℓ ≠ 0) (hr : r < ℓ)
    {c : K} (hc : c ≠ 0) {V W : K⟦X⟧}
    (h : PowerSeries.C c * (expand ℓ hℓ (pentagonalSeries K) * V) = W) (hW : cartier K ℓ r W = 0) :
    cartier K ℓ r V = 0 := by
  rw [← h, ← PowerSeries.smul_eq_C_mul, map_smul, cartier_expand_mul ℓ r hℓ hr,
    PowerSeries.smul_eq_C_mul, ← mul_assoc] at hW
  refine (_root_.mul_eq_zero.1 hW).resolve_left (_root_.mul_ne_zero ?_ ?_)
  · exact fun h0 ↦ hc (PowerSeries.C_injective (h0.trans (map_zero PowerSeries.C).symm))
  · intro h0
    simpa using congrArg constantCoeff h0

/-- **The vanishing `5`-dissection component of the vector crank series.** At a primitive fifth
root of unity `ζ`, the coefficients of `V(ζ; X)` at the exponents `5 n + 4` vanish. -/
theorem cartier_five_four_map_eval₂_genFun_eq_zero {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) 5) :
    cartier K 5 4 (map (eval₂ (RingHom.id K) ζ) (genFun K)) = 0 := by
  have hζu := IsPrimitiveRoot.coe_units_iff.1 hζ
  have h5 : ζ ^ 5 = 1 := hζu.pow_eq_one
  -- The products of the tails over the fifth roots of unity, and the vector crank product.
  have hprod := TauCeti.prod_formalQPochhammerTail_pow_mul hζ (by norm_num) 1
  simp only [mul_one, one_pow, TauCeti.formalQPochhammerTail_one, prod_range_succ,
    prod_range_zero, one_mul, pow_zero, pow_one] at hprod
  have hV := map_eval₂_genFun_mul ζ
  set z : K := ↑ζ
  set E := pentagonalSeries K
  set V := map (eval₂ (RingHom.id K) ζ) (genFun K)
  have hinv : (↑ζ⁻¹ : K) = z ^ 4 := by simpa using val_pow_inv_eq_pow (a := 1) (b := 4) h5 rfl
  have hinv₂ : (↑(ζ ^ 2)⁻¹ : K) = z ^ 3 := val_pow_inv_eq_pow h5 rfl
  have hc : 1 - z ^ 3 ≠ 0 := sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt (by norm_num)
    (by norm_num)).symm
  refine cartier_eq_zero_of_C_mul_expand_mul_eq (by norm_num) (by norm_num) hc
    (W := E * (E * formalQPochhammerTail (↑(ζ ^ 2) : K) * formalQPochhammer (↑(ζ ^ 2)⁻¹ : K)))
    ?_ (cartier_mul_eq_zero_of_forall fun i j n hij hi hj ↦ ?_)
  · rw [hinv₂, Units.val_pow_eq_pow_val,
      TauCeti.formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail, map_sub, map_one]
    rw [hinv] at hV
    linear_combination (-((1 - PowerSeries.C (z ^ 3)) * V)) * hprod +
      ((1 - PowerSeries.C (z ^ 3)) * E * formalQPochhammerTail (z ^ 2) *
        formalQPochhammerTail (z ^ 3)) * hV
  -- A pentagonal and a triangular exponent adding up to `5 n + 4` force `5 ∣ 2 m + 1`.
  obtain ⟨k, rfl⟩ : i ∈ Set.range pentagonal := by
    by_contra hk
    exact hi ((coeff_pentagonalSeries_eq_zero_iff K).2 hk)
  obtain ⟨m, rfl, hm⟩ := exists_triangle_of_coeff_ne_zero (ζ ^ 2) hj
  rw [pow_right_comm, (hζu.pow_eq_one_iff_dvd _).2
    (TauCeti.five_dvd_two_mul_add_one_of_triangle_add_pentagonal_eq (by rw [add_comm]; exact hij)),
    one_pow] at hm
  exact hm rfl

/-- **The vanishing `7`-dissection component of the vector crank series.** At a primitive seventh
root of unity `ζ`, the coefficients of `V(ζ; X)` at the exponents `7 n + 5` vanish. -/
theorem cartier_seven_five_map_eval₂_genFun_eq_zero {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) 7) :
    cartier K 7 5 (map (eval₂ (RingHom.id K) ζ) (genFun K)) = 0 := by
  have hζu := IsPrimitiveRoot.coe_units_iff.1 hζ
  have h7 : ζ ^ 7 = 1 := hζu.pow_eq_one
  -- The products of the tails over the seventh roots of unity, and the vector crank product.
  have hprod := TauCeti.prod_formalQPochhammerTail_pow_mul hζ (by norm_num) 1
  simp only [mul_one, one_pow, TauCeti.formalQPochhammerTail_one, prod_range_succ,
    prod_range_zero, one_mul, pow_zero, pow_one] at hprod
  have hV := map_eval₂_genFun_mul ζ
  set z : K := ↑ζ
  set E := pentagonalSeries K
  set V := map (eval₂ (RingHom.id K) ζ) (genFun K)
  have hinv : (↑ζ⁻¹ : K) = z ^ 6 := by simpa using val_pow_inv_eq_pow (a := 1) (b := 6) h7 rfl
  have hinv₂ : (↑(ζ ^ 2)⁻¹ : K) = z ^ 5 := val_pow_inv_eq_pow h7 rfl
  have hinv₃ : (↑(ζ ^ 3)⁻¹ : K) = z ^ 4 := val_pow_inv_eq_pow h7 rfl
  have hc : (1 - z ^ 5) * (1 - z ^ 4) ≠ 0 := _root_.mul_ne_zero
    (sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)).symm)
    (sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)).symm)
  refine cartier_eq_zero_of_C_mul_expand_mul_eq (by norm_num) (by norm_num) hc
    (W := (E * formalQPochhammerTail (↑(ζ ^ 2) : K) * formalQPochhammer (↑(ζ ^ 2)⁻¹ : K)) *
      (E * formalQPochhammerTail (↑(ζ ^ 3) : K) * formalQPochhammer (↑(ζ ^ 3)⁻¹ : K)))
    ?_ (cartier_mul_eq_zero_of_forall fun i j n hij hi hj ↦ ?_)
  · rw [hinv₂, hinv₃, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      TauCeti.formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail,
      TauCeti.formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail, map_mul, map_sub, map_sub,
      map_one]
    rw [hinv] at hV
    linear_combination
      (-((1 - PowerSeries.C (z ^ 5)) * (1 - PowerSeries.C (z ^ 4)) * V)) * hprod +
      ((1 - PowerSeries.C (z ^ 5)) * (1 - PowerSeries.C (z ^ 4)) * E *
        formalQPochhammerTail (z ^ 2) * formalQPochhammerTail (z ^ 3) *
        formalQPochhammerTail (z ^ 4) * formalQPochhammerTail (z ^ 5)) * hV
  -- Two triangular exponents adding up to `7 n + 5` force `7 ∣ 2 a + 1`.
  obtain ⟨b, rfl, -⟩ := exists_triangle_of_coeff_ne_zero (ζ ^ 3) hj
  obtain ⟨a, rfl, ha⟩ := exists_triangle_of_coeff_ne_zero (ζ ^ 2) hi
  rw [pow_right_comm, (hζu.pow_eq_one_iff_dvd _).2
    (TauCeti.seven_dvd_two_mul_add_one_of_triangle_add_triangle_eq hij), one_pow] at ha
  exact ha rfl

end VectorPartition

namespace Partition

variable {K : Type*} [CommRing K] [IsDomain K]

/-- **The crank character sum modulo `5`.** At a primitive fifth root of unity `ζ` in a domain,
`∑_r M(r, 5, 5 n + 4) ζ ^ r = 0`, where `M(r, 5, 5 n + 4)` counts the partitions of `5 n + 4`
with crank `≡ r (mod 5)`. -/
theorem sum_residueCount_crank_five_mul_add_four_mul_pow_eq_zero {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) 5) (n : ℕ) :
    ∑ r : ZMod 5, (residueCount (crank (n := 5 * n + 4)) 5 r : K) * (ζ : K) ^ r.val = 0 := by
  rw [← coeff_map_eval₂_crankGenFun_eq_sum_residueCount ζ
    (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, coeff_map,
    coeff_crankGenFun_of_ne_one (by omega), ← coeff_map, ← coeff_cartier,
    VectorPartition.cartier_five_four_map_eval₂_genFun_eq_zero hζ, map_zero]

/-- **The crank character sum modulo `7`.** At a primitive seventh root of unity `ζ` in a domain,
`∑_r M(r, 7, 7 n + 5) ζ ^ r = 0`, where `M(r, 7, 7 n + 5)` counts the partitions of `7 n + 5`
with crank `≡ r (mod 7)`. -/
theorem sum_residueCount_crank_seven_mul_add_five_mul_pow_eq_zero {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) 7) (n : ℕ) :
    ∑ r : ZMod 7, (residueCount (crank (n := 7 * n + 5)) 7 r : K) * (ζ : K) ^ r.val = 0 := by
  rw [← coeff_map_eval₂_crankGenFun_eq_sum_residueCount ζ
    (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, coeff_map,
    coeff_crankGenFun_of_ne_one (by omega), ← coeff_map, ← coeff_cartier,
    VectorPartition.cartier_seven_five_map_eval₂_genFun_eq_zero hζ, map_zero]

/-- **The crank is equidistributed modulo `5` on the partitions of `5 n + 4`**: the residue
classes of the crank modulo `5` all contain `p(5 n + 4) / 5` partitions of `5 n + 4`. -/
theorem residueCount_crank_five_mul_add_four_eq (n : ℕ) (r s : ZMod 5) :
    residueCount (crank (n := 5 * n + 4)) 5 r = residueCount (crank (n := 5 * n + 4)) 5 s := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hζ := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  exact residueCount_eq_of_sum_residueCount_mul_pow_eq_zero hζ _
    (sum_residueCount_crank_five_mul_add_four_mul_pow_eq_zero
      (ζ := (hζ.isUnit (by norm_num)).unit) hζ n) r s

/-- **The crank is equidistributed modulo `7` on the partitions of `7 n + 5`**: the residue
classes of the crank modulo `7` all contain `p(7 n + 5) / 7` partitions of `7 n + 5`. -/
theorem residueCount_crank_seven_mul_add_five_eq (n : ℕ) (r s : ZMod 7) :
    residueCount (crank (n := 7 * n + 5)) 7 r = residueCount (crank (n := 7 * n + 5)) 7 s := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hζ := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  exact residueCount_eq_of_sum_residueCount_mul_pow_eq_zero hζ _
    (sum_residueCount_crank_seven_mul_add_five_mul_pow_eq_zero
      (ζ := (hζ.isUnit (by norm_num)).unit) hζ n) r s

end Partition

end Nat
