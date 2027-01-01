/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantumInteger.QuantumOrder
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.QuantumGroups.QuantumInteger.Torsion

/-!
# Modules with short strings

Let `U_k` be the specialized integral form over a field `k`, at an arbitrary `q ∈ kˣ`, and let
`qᵢ = q^(dᵢ)`. Let `rᵢ` (`stringBound D k i`) be the least `n ≥ 1` with `[n]_(qᵢ) = 0` in `k`, or
`∞` if there is none. It is at least `2`. If `qᵢ² ≠ 1` it is the order of `qᵢ²`, or `∞` if that
order is infinite, and if `qᵢ² = 1` it is the characteristic of `k`, or `∞` in characteristic
zero.

For `n < rᵢ` the divided power `Eᵢ^(n)` is `Eᵢⁿ / [n]ᵢ!`, so it is determined by `Eᵢ`. A
`U_k`-module has *short strings* if `Eᵢ^(n)` and `Fᵢ^(n)` act on it by `0` for every `i` and every
`n ≥ rᵢ`. In such a module, a vector killed by `Eᵢ` is killed by all `Eᵢ^(n)`, `n ≥ 1`. No weight
spaces are needed for this.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.stringBound`: the number `rᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.HasShortStrings`: modules with short strings.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `stringBound_eq_orderOf`, `stringBound_eq_top_of_not_isOfFinOrder`, `stringBound_eq_char`,
  `stringBound_eq_top_of_charZero`: the values of `rᵢ`.
* `specializedDividedE_eq_inv_smul_pow`, `specializedDividedF_eq_inv_smul_pow`: below `rᵢ` the
  divided powers are `Eᵢⁿ / [n]ᵢ!` and `Fᵢⁿ / [n]ᵢ!`.
* `specializedDividedE_smul_eq_zero_of_not_dvd`, `specializedDividedF_smul_eq_zero_of_not_dvd`: a
  vector killed by `Eᵢ` or `Fᵢ` is killed by `Eᵢ^(n)` or `Fᵢ^(n)` for every `n` that is not a
  multiple of `rᵢ`.
* `HasShortStrings.of_injective`, `HasShortStrings.of_surjective`: short strings pass to submodules
  and quotients.
* `HasShortStrings.dividedE_smul_eq_zero`, `HasShortStrings.dividedF_smul_eq_zero`: with short
  strings, a vector killed by `Eᵢ` or `Fᵢ` is killed by all `Eᵢ^(n)` or `Fᵢ^(n)`, `n ≥ 1`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

/-! ### The bound `rᵢ` and the divided powers below it -/

variable (D k) in
/-- The number `rᵢ`: the least `n ≥ 1` with `[n]_(qᵢ) = 0` in `k`, or `∞` if there is none. -/
noncomputable def stringBound (i : ι) : ℕ∞ :=
  quantumOrder (((laurentParameterUnit k ^ D.symmetrizer i : kˣ) : k) +
    ((laurentParameterUnit k ^ D.symmetrizer i)⁻¹ : kˣ))

variable (D k) in
/-- `rᵢ` is the quantum order of `qᵢ + qᵢ⁻¹`. -/
theorem stringBound_def (i : ι) : stringBound D k i =
    quantumOrder (((laurentParameterUnit k ^ D.symmetrizer i : kˣ) : k) +
      ((laurentParameterUnit k ^ D.symmetrizer i)⁻¹ : kˣ)) :=
  (rfl)

variable (D k) in
/-- `rᵢ ≥ 2`, for every `q`. -/
theorem one_lt_stringBound (i : ι) : 1 < stringBound D k i :=
  one_lt_quantumOrder _

/-- `rᵢ` is the order of `qᵢ²` if `qᵢ² ≠ 1` and `qᵢ` is a root of unity. -/
theorem stringBound_eq_orderOf {i : ι} (hq : (laurentParameterUnit k ^ D.symmetrizer i) ^ 2 ≠ 1)
    (hfin : IsOfFinOrder (laurentParameterUnit k ^ D.symmetrizer i)) :
    stringBound D k i = orderOf ((laurentParameterUnit k ^ D.symmetrizer i) ^ 2) :=
  quantumOrder_add_inv_eq_orderOf_sq (fun h => hq (by rw [h, one_pow]))
    (fun h => hq (by rw [h, neg_one_sq])) hfin

/-- `rᵢ = ∞` if `qᵢ` is not a root of unity. -/
theorem stringBound_eq_top_of_not_isOfFinOrder {i : ι}
    (hq : ¬ IsOfFinOrder (laurentParameterUnit k ^ D.symmetrizer i)) : stringBound D k i = ⊤ :=
  (quantumOrder_add_inv_eq_top_iff (fun h => hq (by rw [h]; exact IsOfFinOrder.one))
    (fun h => hq (by rw [h]; exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, neg_one_sq⟩))).mpr
    hq

/-- `rᵢ = p` if `qᵢ² = 1` and `k` has characteristic `p > 0`. -/
theorem stringBound_eq_char {i : ι} (p : ℕ) [CharP k p] (hp : 0 < p)
    (hq : (laurentParameterUnit k ^ D.symmetrizer i) ^ 2 = 1) : stringBound D k i = p := by
  rw [stringBound_def, quantumOrder_add_inv_of_sq_eq_one hq, quantumOrder_two_eq_char p hp]

/-- `rᵢ = ∞` if `qᵢ² = 1` and `k` has characteristic zero. -/
theorem stringBound_eq_top_of_charZero [CharZero k] {i : ι}
    (hq : (laurentParameterUnit k ^ D.symmetrizer i) ^ 2 = 1) : stringBound D k i = ⊤ := by
  rw [stringBound_def, quantumOrder_add_inv_of_sq_eq_one hq, quantumOrder_two]

/-- `[n]ᵢ! = 0` in `k` exactly when `n ≥ rᵢ`. -/
theorem stringBound_le_iff {i : ι} {n : ℕ} : stringBound D k i ≤ n ↔
    laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
      (laurentQuantumFactorial n) = 0 :=
  Units.quantumOrder_add_inv_le_iff _ n

variable [DecidableEq ι]

/-- **`Eᵢ^(n) = Eᵢⁿ / [n]ᵢ!`** in `U_k` for `n < rᵢ`. -/
theorem specializedDividedE_eq_inv_smul_pow {i : ι} {n : ℕ} (hn : n < stringBound D k i) :
    specializedDividedE D k i n =
      (laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (laurentQuantumFactorial n))⁻¹ • specializedDividedE D k i 1 ^ n := by
  rw [specializedDividedE_one_pow, algebraMap_laurentEval_genericUnit_pow,
    inv_smul_smul₀ (stringBound_le_iff.not.mp hn.not_ge)]

/-- **`Fᵢ^(n) = Fᵢⁿ / [n]ᵢ!`** in `U_k` for `n < rᵢ`. -/
theorem specializedDividedF_eq_inv_smul_pow {i : ι} {n : ℕ} (hn : n < stringBound D k i) :
    specializedDividedF D k i n =
      (laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (laurentQuantumFactorial n))⁻¹ • specializedDividedF D k i 1 ^ n := by
  rw [specializedDividedF_one_pow, algebraMap_laurentEval_genericUnit_pow,
    inv_smul_smul₀ (stringBound_le_iff.not.mp hn.not_ge)]

variable {M : Type*} [AddCommGroup M] [Module (IntegralFormBaseChange D k) M]

/-- A vector killed by `Eᵢ` is killed by `Eᵢ^(n)` for `0 < n < rᵢ`. -/
theorem specializedDividedE_smul_eq_zero_of_lt {i : ι} {x : M}
    (hx : specializedDividedE D k i 1 • x = 0) {n : ℕ} (hn₀ : n ≠ 0)
    (hn : n < stringBound D k i) : specializedDividedE D k i n • x = 0 := by
  rw [specializedDividedE_eq_inv_smul_pow hn,
    ← smul_one_mul _ (specializedDividedE D k i 1 ^ n), mul_smul,
    pow_smul_eq_zero_of_le (Nat.one_le_iff_ne_zero.mpr hn₀) (by rwa [pow_one]), smul_zero]

/-- A vector killed by `Fᵢ` is killed by `Fᵢ^(n)` for `0 < n < rᵢ`. -/
theorem specializedDividedF_smul_eq_zero_of_lt {i : ι} {x : M}
    (hx : specializedDividedF D k i 1 • x = 0) {n : ℕ} (hn₀ : n ≠ 0)
    (hn : n < stringBound D k i) : specializedDividedF D k i n • x = 0 := by
  rw [specializedDividedF_eq_inv_smul_pow hn,
    ← smul_one_mul _ (specializedDividedF D k i 1 ^ n), mul_smul,
    pow_smul_eq_zero_of_le (Nat.one_le_iff_ne_zero.mpr hn₀) (by rwa [pow_one]), smul_zero]

omit [DecidableEq ι] in
/-- `[n + 1]ᵢ`, as the binomial `[n + 1 choose n]ᵢ`, is nonzero in `k` if `rᵢ` does not divide
`n + 1`. -/
private theorem algebraMap_laurentQuantumBinomialAt_succ_self_ne_zero {i : ι} {n : ℕ}
    (hn : ∀ r : ℕ, stringBound D k i = r → ¬ r ∣ n + 1) :
    algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i (n + 1) n) ≠ 0 := fun h0 => by
  rw [laurentQuantumBinomialAt_def, algebraMap_laurentEval_T,
    ← laurentQuantumBinomial_symm (Nat.le_add_right n 1), Nat.add_sub_cancel_left,
    laurentQuantumBinomial_one_right, ← qInt_add_inv_eq_laurentEval] at h0
  obtain ⟨r, hr⟩ := exists_quantumOrder_eq_of_qInt_eq_zero n.succ_pos h0
  exact hn r ((stringBound_def D k i).trans hr) ((qInt_eq_zero_iff_of_quantumOrder_eq hr _).1 h0)

/-- A vector killed by `Eᵢ` is killed by `Eᵢ^(n)`, `n ≠ 0`, unless `n` is a multiple of `rᵢ`. If
`rᵢ = ∞` there is no exception. -/
theorem specializedDividedE_smul_eq_zero_of_not_dvd {i : ι} {x : M}
    (hx : specializedDividedE D k i 1 • x = 0) {n : ℕ} (hn₀ : n ≠ 0)
    (hn : ∀ r : ℕ, stringBound D k i = r → ¬ r ∣ n) : specializedDividedE D k i n • x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn₀
  have h1 := specializedDividedE_mul_specializedDividedE D k i n 1
  rw [← inv_smul_eq_iff₀ (algebraMap_laurentQuantumBinomialAt_succ_self_ne_zero hn)] at h1
  rw [← h1, ← smul_one_mul _ (specializedDividedE D k i n * _), mul_smul, mul_smul, hx,
    smul_zero, smul_zero]

/-- A vector killed by `Fᵢ` is killed by `Fᵢ^(n)`, `n ≠ 0`, unless `n` is a multiple of `rᵢ`. If
`rᵢ = ∞` there is no exception. -/
theorem specializedDividedF_smul_eq_zero_of_not_dvd {i : ι} {x : M}
    (hx : specializedDividedF D k i 1 • x = 0) {n : ℕ} (hn₀ : n ≠ 0)
    (hn : ∀ r : ℕ, stringBound D k i = r → ¬ r ∣ n) : specializedDividedF D k i n • x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn₀
  have h1 := specializedDividedF_mul_specializedDividedF D k i n 1
  rw [← inv_smul_eq_iff₀ (algebraMap_laurentQuantumBinomialAt_succ_self_ne_zero hn)] at h1
  rw [← h1, ← smul_one_mul _ (specializedDividedF D k i n * _), mul_smul, mul_smul, hx,
    smul_zero, smul_zero]

section Subspace

variable [Module k M] [IsScalarTower k (IntegralFormBaseChange D k) M]

/-- A subspace that is stable under `Eᵢ` is stable under `Eᵢ^(n)` for every `n < rᵢ`. -/
theorem specializedDividedE_smul_mem_of_lt {S : Submodule k M} {i : ι}
    (hS : ∀ s ∈ S, specializedDividedE D k i 1 • s ∈ S) {n : ℕ} (hn : n < stringBound D k i)
    {s : M} (hs : s ∈ S) : specializedDividedE D k i n • s ∈ S := by
  rw [specializedDividedE_eq_inv_smul_pow hn, smul_assoc]
  refine S.smul_mem _ ?_
  simpa [← map_pow] using S.le_comap_pow_of_le_comap
    (f := Algebra.lsmul k k M (specializedDividedE D k i 1)) (fun s hs => hS s hs) n hs

/-- A subspace that is stable under `Fᵢ` is stable under `Fᵢ^(n)` for every `n < rᵢ`. -/
theorem specializedDividedF_smul_mem_of_lt {S : Submodule k M} {i : ι}
    (hS : ∀ s ∈ S, specializedDividedF D k i 1 • s ∈ S) {n : ℕ} (hn : n < stringBound D k i)
    {s : M} (hs : s ∈ S) : specializedDividedF D k i n • s ∈ S := by
  rw [specializedDividedF_eq_inv_smul_pow hn, smul_assoc]
  refine S.smul_mem _ ?_
  simpa [← map_pow] using S.le_comap_pow_of_le_comap
    (f := Algebra.lsmul k k M (specializedDividedF D k i 1)) (fun s hs => hS s hs) n hs

end Subspace

/-! ### Modules with short strings -/

variable (D k) in
/-- A `U_k`-module has *short strings* if `Eᵢ^(n)` and `Fᵢ^(n)` act on it by `0` for every `i` and
every `n ≥ rᵢ`. -/
structure HasShortStrings (M : Type*) [AddCommGroup M] [Module (IntegralFormBaseChange D k) M] :
    Prop where
  dividedE_smul (i : ι) {n : ℕ} (hn : stringBound D k i ≤ n) (x : M) :
    specializedDividedE D k i n • x = 0
  dividedF_smul (i : ι) {n : ℕ} (hn : stringBound D k i ≤ n) (x : M) :
    specializedDividedF D k i n • x = 0

/-- In a module with short strings, a vector killed by `Eᵢ` is killed by every `Eᵢ^(n)`, `n ≥ 1`. -/
theorem HasShortStrings.dividedE_smul_eq_zero (hM : HasShortStrings D k M) {i : ι} {x : M}
    (hx : specializedDividedE D k i 1 • x = 0) {n : ℕ} (hn : n ≠ 0) :
    specializedDividedE D k i n • x = 0 :=
  (lt_or_ge _ _).elim (specializedDividedE_smul_eq_zero_of_lt hx hn)
    fun h => hM.dividedE_smul i h x

/-- In a module with short strings, a vector killed by `Fᵢ` is killed by every `Fᵢ^(n)`, `n ≥ 1`. -/
theorem HasShortStrings.dividedF_smul_eq_zero (hM : HasShortStrings D k M) {i : ι} {x : M}
    (hx : specializedDividedF D k i 1 • x = 0) {n : ℕ} (hn : n ≠ 0) :
    specializedDividedF D k i n • x = 0 :=
  (lt_or_ge _ _).elim (specializedDividedF_smul_eq_zero_of_lt hx hn)
    fun h => hM.dividedF_smul i h x

variable {M' : Type*} [AddCommGroup M'] [Module (IntegralFormBaseChange D k) M']

/-- A module that embeds in a module with short strings has short strings. -/
theorem HasShortStrings.of_injective (hM : HasShortStrings D k M)
    (g : M' →ₗ[IntegralFormBaseChange D k] M) (hg : Function.Injective g) :
    HasShortStrings D k M' where
  dividedE_smul i _ hn x := hg (by rw [map_smul, hM.dividedE_smul i hn, map_zero])
  dividedF_smul i _ hn x := hg (by rw [map_smul, hM.dividedF_smul i hn, map_zero])

/-- A quotient of a module with short strings has short strings. -/
theorem HasShortStrings.of_surjective (hM : HasShortStrings D k M)
    (g : M →ₗ[IntegralFormBaseChange D k] M') (hg : Function.Surjective g) :
    HasShortStrings D k M' where
  dividedE_smul i _ hn x := by
    obtain ⟨y, rfl⟩ := hg x
    rw [← map_smul, hM.dividedE_smul i hn, map_zero]
  dividedF_smul i _ hn x := by
    obtain ⟨y, rfl⟩ := hg x
    rw [← map_smul, hM.dividedF_smul i hn, map_zero]

end QuantizedEnvelopingAlgebra

end TauCeti
