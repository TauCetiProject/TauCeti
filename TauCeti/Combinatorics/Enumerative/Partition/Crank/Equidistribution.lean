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
`D_δ` is the Cartier component `PowerSeries.cartier K ℓ δ` of `V(ζ; X)`. Since
`∏_{j < ℓ} (ζ ^ j X; X)_∞ = (X ^ ℓ; X ^ ℓ)_∞`
(`IsPrimitiveRoot.prod_formalQPochhammerTail_pow_mul`), the product `V(ζ; X) · (X ^ ℓ; X ^ ℓ)_∞`
equals

* for `ℓ = 5`: `(X; X)_∞ · (X; X)_∞ (ζ² X; X)_∞ (ζ⁻² X; X)_∞`,
* for `ℓ = 7`: `(X; X)_∞ (ζ² X; X)_∞ (ζ⁻² X; X)_∞ · (X; X)_∞ (ζ³ X; X)_∞ (ζ⁻³ X; X)_∞`,

and the factor `(X ^ ℓ; X ^ ℓ)_∞` passes through the Cartier operator
(`Nat.VectorPartition.cartier_map_eval₂_genFun_eq_zero_iff`). To match Jacobi's form, each
`(u⁻¹ X; X)_∞` is written as the full product `(u⁻¹; X)_∞ = (1 - u⁻¹)(u⁻¹ X; X)_∞`; this
multiplies the products above by the nonzero constants `1 - ζ⁻²` and `(1 - ζ⁻²)(1 - ζ⁻³)`,
which do not affect whether a component vanishes. By Jacobi's triple product each factor
`(X; X)_∞ (u X; X)_∞ (u⁻¹; X)_∞` has its support on the triangular exponents
`m (m + 1) / 2` with `u ^ (2 m + 1) ≠ 1`
(`Units.exists_triangular_eq_of_coeff_jacobiTripleProduct_triangular_ne_zero`), and
`(X; X)_∞` has its support on the pentagonal numbers. The same residue computations as in
Ramanujan's congruences show that a pair of exponents adding up to `5 n + 4`, respectively
`7 n + 5`, forces `ℓ ∣ 2 m + 1`, so the relevant coefficient vanishes.

Away from size one the crank series is the vector crank series, so the character sum
`∑_r M(r, ℓ, ℓ n + δ) ζ ^ r` of the crank residue counts vanishes with `D_δ`
(`Nat.Partition.sum_residueCount_crank_mul_pow_eq_zero_of_cartier_eq_zero`), hence in every
domain containing a primitive `ℓ`-th root of unity. Over `ℂ` the only integral relation among
`1, ζ, …, ζ ^ (ℓ - 1)` is the vanishing of their sum, so all the counts are equal.

## Main results

* `Nat.VectorPartition.cartier_map_eval₂_genFun_eq_zero_iff`: at a primitive `ℓ`-th root of
  unity, `D_δ` of `V(ζ; X)` vanishes exactly when `D_δ` of
  `(X; X)_∞ · (X; X)_∞ · ∏_{2 ≤ j < ℓ - 1} (ζ ^ j X; X)_∞` does.
* `Nat.VectorPartition.cartier_five_four_map_eval₂_genFun_eq_zero`,
  `Nat.VectorPartition.cartier_seven_five_map_eval₂_genFun_eq_zero`: the dissection components
  `D_4` of `V(ζ₅; X)` and `D_5` of `V(ζ₇; X)` vanish.
* `Nat.Partition.sum_residueCount_crank_mul_pow_eq_zero_of_cartier_eq_zero`: a vanishing
  dissection component `D_δ` of `V(ζ; X)` makes the crank character sums at `ℓ n + δ` vanish.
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

variable {K : Type*} [CommRing K] [IsDomain K]

/-- **Cancelling `(X ^ ℓ; X ^ ℓ)_∞` from a dissection component of the vector crank series.** At a
primitive `ℓ`-th root of unity `ζ` with `3 ≤ ℓ`,
`V(ζ; X) · (X ^ ℓ; X ^ ℓ)_∞ = (X; X)_∞ · (X; X)_∞ · ∏_{2 ≤ j < ℓ - 1} (ζ ^ j X; X)_∞`, and the
nonzero factor `(X ^ ℓ; X ^ ℓ)_∞` passes through the Cartier operator. So the Cartier component
`D_δ` of `V(ζ; X)` vanishes exactly when the same component of the right-hand product does. -/
theorem cartier_map_eval₂_genFun_eq_zero_iff {ℓ δ : ℕ} {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) ℓ)
    (hℓ : 3 ≤ ℓ) (hδ : δ < ℓ) :
    cartier K ℓ δ (map (eval₂ (RingHom.id K) ζ) (genFun K)) = 0 ↔
      cartier K ℓ δ (pentagonalSeries K * pentagonalSeries K *
        ∏ j ∈ Ico 2 (ℓ - 1), formalQPochhammerTail ((ζ : K) ^ j)) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hprod := hζ.prod_formalQPochhammerTail_pow_mul (by omega) 1
  simp only [mul_one, one_pow, TauCeti.formalQPochhammerTail_one] at hprod
  have hV := map_eval₂_genFun_mul_formalQPochhammerTail_mul_formalQPochhammerTail ζ
  rw [inv_eq_of_mul_eq_one_left (a := ζ ^ (k + 2))
    (by rw [← pow_succ, (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one]),
    Units.val_pow_eq_pow_val] at hV
  set E := pentagonalSeries K
  set P := ∏ j ∈ Ico 2 (k + 3 - 1), formalQPochhammerTail ((ζ : K) ^ j)
  -- Split off the factors `j = 0, 1, ℓ - 1` of `∏_{j < ℓ} (ζ ^ j X; X)_∞ = (X ^ ℓ; X ^ ℓ)_∞`.
  have key : expand (k + 3) (by omega) E * map (eval₂ (RingHom.id K) ζ) (genFun K) = E * E * P := by
    rw [← hprod, prod_range_succ, range_eq_Ico, prod_eq_prod_Ico_succ_bot (by omega),
      prod_eq_prod_Ico_succ_bot (by omega)]
    simp only [zero_add, Nat.reduceAdd, pow_zero, pow_one, TauCeti.formalQPochhammerTail_one, P,
      show k + 3 - 1 = k + 2 by omega]
    linear_combination (E * ∏ j ∈ Ico 2 (k + 2), formalQPochhammerTail ((ζ : K) ^ j)) * hV
  rw [← key, cartier_expand_mul_eq_zero_iff (by omega) hδ
    fun h0 ↦ by simpa [E] using congrArg constantCoeff h0]

/-- **The vanishing `5`-dissection component of the vector crank series.** At a primitive fifth
root of unity `ζ`, the coefficients of `V(ζ; X)` at the exponents `5 n + 4` vanish. -/
theorem cartier_five_four_map_eval₂_genFun_eq_zero {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) 5) :
    cartier K 5 4 (map (eval₂ (RingHom.id K) ζ) (genFun K)) = 0 := by
  have hζu := IsPrimitiveRoot.coe_units_iff.1 hζ
  have hinv : (ζ ^ 2)⁻¹ = ζ ^ (5 - 2) := by rw [pow_sub ζ (by norm_num), hζu.pow_eq_one, one_mul]
  have hc : 1 - (ζ : K) ^ 3 ≠ 0 :=
    sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)).symm
  set E := pentagonalSeries K
  -- Multiply `(X; X)_∞ · (X; X)_∞ (ζ² X; X)_∞ (ζ³ X; X)_∞` by the nonzero constant `1 - ζ³`
  -- to reach the Jacobi form `(X; X)_∞ · (X; X)_∞ (ζ² X; X)_∞ (ζ⁻²; X)_∞`.
  rw [cartier_map_eval₂_genFun_eq_zero_iff hζ (by norm_num) (by norm_num),
    ← cartier_expand_mul_eq_zero_iff (F := PowerSeries.C (1 - (ζ : K) ^ 3)) (by norm_num)
      (by norm_num) ((map_ne_zero_iff _ PowerSeries.C_injective).2 hc), expand_C,
    show PowerSeries.C (1 - (ζ : K) ^ 3) *
        (E * E * ∏ j ∈ Ico 2 (5 - 1), formalQPochhammerTail ((ζ : K) ^ j)) =
      E * (E * formalQPochhammerTail (↑(ζ ^ 2) : K) * formalQPochhammer (↑(ζ ^ 2)⁻¹ : K)) by
    rw [hinv, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      TauCeti.formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail]
    simp only [Nat.reduceSub, prod_Ico_eq_prod_range, prod_range_succ, prod_range_zero, one_mul,
      Nat.reduceAdd, add_zero, map_sub, map_one]
    ring]
  refine cartier_mul_eq_zero_of_forall fun i j n hij hi hj ↦ ?_
  -- A pentagonal and a triangular exponent adding up to `5 n + 4` force `5 ∣ 2 m + 1`.
  obtain ⟨k, rfl⟩ : i ∈ Set.range pentagonal := by
    by_contra hk
    exact hi ((coeff_pentagonalSeries_eq_zero_iff K).2 hk)
  obtain ⟨m, rfl, hm⟩ :=
    (ζ ^ 2).exists_triangular_eq_of_coeff_jacobiTripleProduct_triangular_ne_zero hj
  rw [pow_right_comm, (hζu.pow_eq_one_iff_dvd _).2
    (TauCeti.five_dvd_two_mul_add_one_of_triangular_add_pentagonal_eq
      (by rw [add_comm]; exact hij)), one_pow] at hm
  exact hm rfl

/-- **The vanishing `7`-dissection component of the vector crank series.** At a primitive seventh
root of unity `ζ`, the coefficients of `V(ζ; X)` at the exponents `7 n + 5` vanish. -/
theorem cartier_seven_five_map_eval₂_genFun_eq_zero {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) 7) :
    cartier K 7 5 (map (eval₂ (RingHom.id K) ζ) (genFun K)) = 0 := by
  have hζu := IsPrimitiveRoot.coe_units_iff.1 hζ
  have hinv₂ : (ζ ^ 2)⁻¹ = ζ ^ (7 - 2) := by rw [pow_sub ζ (by norm_num), hζu.pow_eq_one, one_mul]
  have hinv₃ : (ζ ^ 3)⁻¹ = ζ ^ (7 - 3) := by rw [pow_sub ζ (by norm_num), hζu.pow_eq_one, one_mul]
  have hc : (1 - (ζ : K) ^ 5) * (1 - (ζ : K) ^ 4) ≠ 0 := _root_.mul_ne_zero
    (sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)).symm)
    (sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)).symm)
  set E := pentagonalSeries K
  -- Multiply `(X; X)_∞ · (X; X)_∞ ∏_{2 ≤ j < 6} (ζ ^ j X; X)_∞` by the nonzero constant
  -- `(1 - ζ⁵)(1 - ζ⁴)` to reach the product of the two Jacobi forms at `u = ζ²` and `u = ζ³`.
  rw [cartier_map_eval₂_genFun_eq_zero_iff hζ (by norm_num) (by norm_num),
    ← cartier_expand_mul_eq_zero_iff (F := PowerSeries.C ((1 - (ζ : K) ^ 5) * (1 - (ζ : K) ^ 4)))
      (by norm_num) (by norm_num) ((map_ne_zero_iff _ PowerSeries.C_injective).2 hc), expand_C,
    show PowerSeries.C ((1 - (ζ : K) ^ 5) * (1 - (ζ : K) ^ 4)) *
        (E * E * ∏ j ∈ Ico 2 (7 - 1), formalQPochhammerTail ((ζ : K) ^ j)) =
      (E * formalQPochhammerTail (↑(ζ ^ 2) : K) * formalQPochhammer (↑(ζ ^ 2)⁻¹ : K)) *
        (E * formalQPochhammerTail (↑(ζ ^ 3) : K) * formalQPochhammer (↑(ζ ^ 3)⁻¹ : K)) by
    simp only [hinv₂, hinv₃, Units.val_pow_eq_pow_val, Nat.reduceSub]
    rw [TauCeti.formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail,
      TauCeti.formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail]
    simp only [Nat.reduceSub, prod_Ico_eq_prod_range, prod_range_succ, prod_range_zero, one_mul,
      Nat.reduceAdd, add_zero, map_mul, map_sub, map_one]
    ring]
  refine cartier_mul_eq_zero_of_forall fun i j n hij hi hj ↦ ?_
  -- Two triangular exponents adding up to `7 n + 5` force `7 ∣ 2 a + 1`.
  obtain ⟨b, rfl, -⟩ :=
    (ζ ^ 3).exists_triangular_eq_of_coeff_jacobiTripleProduct_triangular_ne_zero hj
  obtain ⟨a, rfl, ha⟩ :=
    (ζ ^ 2).exists_triangular_eq_of_coeff_jacobiTripleProduct_triangular_ne_zero hi
  rw [pow_right_comm, (hζu.pow_eq_one_iff_dvd _).2
    (TauCeti.seven_dvd_two_mul_add_one_of_triangular_add_triangular_eq hij), one_pow] at ha
  exact ha rfl

end VectorPartition

namespace Partition

variable {K : Type*} [CommRing K]

/-- **Crank character sums from a vanishing dissection component.** If the Cartier component
`(ℓ, δ)` of the vector crank series `V(ζ; X)` vanishes at an `ℓ`-th root of unity `ζ`, then
`∑_r M(r, ℓ, ℓ n + δ) ζ ^ r = 0` whenever `ℓ n + δ ≠ 1`, where `M(r, ℓ, m)` counts the
partitions of `m` with crank `≡ r (mod ℓ)`. Away from size one the crank series is the vector
crank series. -/
theorem sum_residueCount_crank_mul_pow_eq_zero_of_cartier_eq_zero {ℓ δ : ℕ} [NeZero ℓ] {ζ : Kˣ}
    (hζ : ζ ^ ℓ = 1)
    (h : cartier K ℓ δ (map (eval₂ (RingHom.id K) ζ) (VectorPartition.genFun K)) = 0) (n : ℕ)
    (hn : ℓ * n + δ ≠ 1) :
    ∑ r : ZMod ℓ, (residueCount (crank (n := ℓ * n + δ)) ℓ r : K) * (ζ : K) ^ r.val = 0 := by
  rw [← coeff_map_eval₂_crankGenFun_eq_sum_residueCount ζ hζ, coeff_map,
    coeff_crankGenFun_of_ne_one hn, ← coeff_map, ← coeff_cartier, h, map_zero]

variable [IsDomain K]

/-- **The crank character sum modulo `5`.** At a primitive fifth root of unity `ζ` in a domain,
`∑_r M(r, 5, 5 n + 4) ζ ^ r = 0`, where `M(r, 5, 5 n + 4)` counts the partitions of `5 n + 4`
with crank `≡ r (mod 5)`. -/
theorem sum_residueCount_crank_five_mul_add_four_mul_pow_eq_zero {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) 5) (n : ℕ) :
    ∑ r : ZMod 5, (residueCount (crank (n := 5 * n + 4)) 5 r : K) * (ζ : K) ^ r.val = 0 :=
  sum_residueCount_crank_mul_pow_eq_zero_of_cartier_eq_zero
    (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one
    (VectorPartition.cartier_five_four_map_eval₂_genFun_eq_zero hζ) n (by omega)

/-- **The crank character sum modulo `7`.** At a primitive seventh root of unity `ζ` in a domain,
`∑_r M(r, 7, 7 n + 5) ζ ^ r = 0`, where `M(r, 7, 7 n + 5)` counts the partitions of `7 n + 5`
with crank `≡ r (mod 7)`. -/
theorem sum_residueCount_crank_seven_mul_add_five_mul_pow_eq_zero {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) 7) (n : ℕ) :
    ∑ r : ZMod 7, (residueCount (crank (n := 7 * n + 5)) 7 r : K) * (ζ : K) ^ r.val = 0 :=
  sum_residueCount_crank_mul_pow_eq_zero_of_cartier_eq_zero
    (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one
    (VectorPartition.cartier_seven_five_map_eval₂_genFun_eq_zero hζ) n (by omega)

/-- **The crank is equidistributed modulo `5` on the partitions of `5 n + 4`**: the residue
classes of the crank modulo `5` all have the same size. -/
theorem residueCount_crank_five_mul_add_four_eq (n : ℕ) (r s : ZMod 5) :
    residueCount (crank (n := 5 * n + 4)) 5 r = residueCount (crank (n := 5 * n + 4)) 5 s := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hζ := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  exact residueCount_eq_of_sum_residueCount_mul_pow_eq_zero hζ _
    (sum_residueCount_crank_five_mul_add_four_mul_pow_eq_zero
      (ζ := (hζ.isUnit (by norm_num)).unit) hζ n) r s

/-- **The crank is equidistributed modulo `7` on the partitions of `7 n + 5`**: the residue
classes of the crank modulo `7` all have the same size. -/
theorem residueCount_crank_seven_mul_add_five_eq (n : ℕ) (r s : ZMod 7) :
    residueCount (crank (n := 7 * n + 5)) 7 r = residueCount (crank (n := 7 * n + 5)) 7 s := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hζ := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  exact residueCount_eq_of_sum_residueCount_mul_pow_eq_zero hζ _
    (sum_residueCount_crank_seven_mul_add_five_mul_pow_eq_zero
      (ζ := (hζ.isUnit (by norm_num)).unit) hζ n) r s

end Partition

end Nat
