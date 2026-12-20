/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.FactorialRatio
public import TauCeti.FieldTheory.RatFunc.BivariateShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Proper hypergeometric terms and their shift ratios

A *proper hypergeometric term* is an expression
`F(n, k) = P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ` with a polynomial `P`,
integers `aᵢ, bᵢ, uⱼ, vⱼ` and constants `cᵢ, wⱼ, z`. Over a general ring the factorials have no
values, so a term is represented by its data. The data determine the *shift ratios*
`F(n + s, k + t) / F(n, k)` for `s, t ∈ ℕ` as rational functions of `n` and `k`, since the
quotients of factorials are the factorial ratios `TauCeti.factorialRatio`.

In characteristic zero the shift ratios form a cocycle: shifting by `(s, t)` and then by
`(s', t')` is shifting by `(s + s', t + t')`. In every characteristic, shifting by `(s, t)` and by
`(s', t')` in either order gives the same quotient; in particular the shift quotients
`F(n + 1, k) / F(n, k)` and `F(n, k + 1) / F(n, k)` are compatible.

## Main definitions

* `TauCeti.ProperHypergeometricTerm K`: the data `P`, `(aᵢ, bᵢ, cᵢ)`, `(uⱼ, vⱼ, wⱼ)`, `z`.
* `TauCeti.ProperHypergeometricTerm.linearForm (a, b, c)`: the polynomial `a n + b k + c`.
* `TauCeti.ProperHypergeometricTerm.shiftRatio F s t`: the rational function
  `F(n + s, k + t) / F(n, k)`.

## Main results

* `TauCeti.ProperHypergeometricTerm.shiftRatio_add`: the cocycle identity of the shift ratios.
* `TauCeti.ProperHypergeometricTerm.shift_shiftRatio_mul_comm`: the compatibility of shift ratios.
* `TauCeti.ProperHypergeometricTerm.shiftRatio_eq_zero_iff`,
  `TauCeti.ProperHypergeometricTerm.shiftRatio_ne_zero`: a shift ratio vanishes only if `P = 0`,
  or if `z = 0` and `t ≠ 0`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, (4.4.1), p. 64.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, pp. 93–94.

Adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
`COMB/Hypergeometric/ProperHypergeometric.lean` and `COMB/Hypergeometric/ShiftRatio.lean`.
-/

public section

open MvPolynomial

namespace TauCeti

/-- The data of a *proper hypergeometric term*
`F(n, k) = P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ` over `K`: a polynomial
`P` in `n = X 0` and `k = X 1`, the lists of the triples `(aᵢ, bᵢ, cᵢ)` and `(uⱼ, vⱼ, wⱼ)`, whose
first two entries are integers, and the base `z`
(Petkovšek–Wilf–Zeilberger, *A = B*, (4.4.1), p. 64). -/
structure ProperHypergeometricTerm (K : Type*) [CommSemiring K] where
  /-- The polynomial factor `P(n, k)`. -/
  poly : MvPolynomial (Fin 2) K
  /-- The arguments `(aᵢ, bᵢ, cᵢ)` of the factorials in the numerator. -/
  num : List (ℤ × ℤ × K)
  /-- The arguments `(uⱼ, vⱼ, wⱼ)` of the factorials in the denominator. -/
  den : List (ℤ × ℤ × K)
  /-- The base `z` of the geometric factor `zᵏ`. -/
  base : K

namespace ProperHypergeometricTerm

section LinearForm

variable {K : Type*} [CommRing K]

/-- The affine form `a n + b k + c` in `n = X 0` and `k = X 1`. -/
noncomputable def linearForm (abc : ℤ × ℤ × K) : MvPolynomial (Fin 2) K :=
  abc.1 • X 0 + abc.2.1 • X 1 + C abc.2.2

/-- The defining formula of `linearForm`. -/
theorem linearForm_def (abc : ℤ × ℤ × K) :
    linearForm abc = abc.1 • X 0 + abc.2.1 • X 1 + C abc.2.2 := (rfl)

/-- The value of `a n + b k + c` at a point. -/
@[simp]
theorem eval_linearForm (x : Fin 2 → K) (abc : ℤ × ℤ × K) :
    eval x (linearForm abc) = abc.1 * x 0 + abc.2.1 * x 1 + abc.2.2 := by
  simp [linearForm_def]

/-- The shift of an affine form: `ℓ(n + s, k + t) = ℓ(n, k) + (a s + b t)`. -/
theorem polyShift_linearForm (s t : ℤ) (abc : ℤ × ℤ × K) :
    RatFunc₂.polyShift s t (linearForm abc) =
      linearForm abc + ((abc.1 * s + abc.2.1 * t : ℤ) : MvPolynomial (Fin 2) K) := by
  simp only [linearForm_def, zsmul_eq_mul, map_add, map_mul, map_intCast,
    RatFunc₂.polyShift_X_zero, RatFunc₂.polyShift_X_one, algHom_C, algebraMap_eq]
  push_cast
  ring

/-- An affine form `a n + b k + c` such that `a` or `b` is not zero in `K` is not an integer, as a
rational function of `n` and `k`. -/
theorem algebraMap_linearForm_add_intCast_ne_zero {abc : ℤ × ℤ × K}
    (h : (abc.1 : K) ≠ 0 ∨ (abc.2.1 : K) ≠ 0) (m : ℤ) :
    algebraMap _ (RatFunc₂ K) (linearForm abc) + m ≠ 0 := by
  rw [← map_intCast (algebraMap (MvPolynomial (Fin 2) K) (RatFunc₂ K)), ← map_add,
    map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h0
  -- Compare the values at the points `(0, 0)`, `(1, 0)` and `(0, 1)`.
  have key (x : Fin 2 → K) : (abc.1 : K) * x 0 + abc.2.1 * x 1 + abc.2.2 + m = 0 := by
    simpa using congrArg (eval x) h0
  have e00 := key ![0, 0]
  have e10 := key ![1, 0]
  have e01 := key ![0, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e00 e10 e01
  refine h.elim (fun ha ↦ ha ?_) (fun hb ↦ hb ?_)
  · linear_combination e10 - e00
  · linear_combination e01 - e00

end LinearForm

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The shift of an affine form as a rational function:
`ℓ(n + s, k + t) = ℓ(n, k) + (a s + b t)`. -/
theorem shift_algebraMap_linearForm (s t : ℤ) (abc : ℤ × ℤ × K) :
    RatFunc₂.shift s t (algebraMap _ (RatFunc₂ K) (linearForm abc)) =
      algebraMap _ (RatFunc₂ K) (linearForm abc) +
        ((abc.1 * s + abc.2.1 * t : ℤ) : RatFunc₂ K) := by
  rw [RatFunc₂.shift_algebraMap, polyShift_linearForm, map_add, map_intCast]

/-- The shift of a factorial ratio of an affine form `ℓ = a n + b k + c` is the factorial ratio of
the shifted form. -/
theorem shift_factorialRatio_linearForm (s t : ℤ) (abc : ℤ × ℤ × K) (d : ℤ) :
    RatFunc₂.shift s t (factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) d) =
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc) +
        ((abc.1 * s + abc.2.1 * t : ℤ) : RatFunc₂ K)) d := by
  rw [← shift_algebraMap_linearForm]
  exact map_factorialRatio (RatFunc₂.shift (K := K) s t).toRingHom _ _

/-- In characteristic zero, the factorial ratios `(ℓ + a s + b t)! / ℓ!` of an affine form
`ℓ = a n + b k + c` do not vanish. -/
theorem factorialRatio_linearForm_ne_zero [CharZero K] (abc : ℤ × ℤ × K) (s t : ℤ) :
    factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
      (abc.1 * s + abc.2.1 * t) ≠ 0 := by
  by_cases h : abc.1 ≠ 0 ∨ abc.2.1 ≠ 0
  · exact factorialRatio_ne_zero _ (algebraMap_linearForm_add_intCast_ne_zero
      (by exact_mod_cast h)) _
  · push Not at h
    simp [h.1, h.2]

/-- The cocycle identity for the factorial ratios of an affine form `ℓ = a n + b k + c`: the ratio
for the shift by `(s + s', t + t')` is the one for `(s', t')`, shifted by `(s, t)`, times the one
for `(s, t)`, provided the last one is not zero. -/
theorem factorialRatio_linearForm_add {abc : ℤ × ℤ × K} {s t : ℤ}
    (h : factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
      (abc.1 * s + abc.2.1 * t) ≠ 0) (s' t' : ℤ) :
    factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
        (abc.1 * (s + s') + abc.2.1 * (t + t')) =
      RatFunc₂.shift s t (factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
        (abc.1 * s' + abc.2.1 * t')) *
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) (abc.1 * s + abc.2.1 * t) := by
  have hd : abc.1 * (s + s') + abc.2.1 * (t + t') =
      (abc.1 * s + abc.2.1 * t) + (abc.1 * s' + abc.2.1 * t') := by ring
  rw [hd, factorialRatio_add_of_ne_zero h, mul_comm, shift_factorialRatio_linearForm]

/-- The compatibility of the factorial ratios of an affine form `ℓ = a n + b k + c`, in every
characteristic: shifting by `(s, t)` and by `(s', t')` in either order gives the same quotient. -/
theorem shift_factorialRatio_linearForm_mul_comm (abc : ℤ × ℤ × K) (s t s' t' : ℤ) :
    RatFunc₂.shift s t (factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
        (abc.1 * s' + abc.2.1 * t')) *
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) (abc.1 * s + abc.2.1 * t) =
    RatFunc₂.shift s' t' (factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
        (abc.1 * s + abc.2.1 * t)) *
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
        (abc.1 * s' + abc.2.1 * t') := by
  by_cases h : (abc.1 : K) ≠ 0 ∨ (abc.2.1 : K) ≠ 0
  · -- `ℓ` is not an integer, and both sides are the ratio for `(s + s', t + t')`.
    have h0 := factorialRatio_ne_zero _ (algebraMap_linearForm_add_intCast_ne_zero h)
    rw [← factorialRatio_linearForm_add (h0 _), ← factorialRatio_linearForm_add (h0 _),
      add_comm s, add_comm t]
  · -- `ℓ` is a constant, which the shifts fix.
    push Not at h
    have hz (u v : ℤ) : ((abc.1 * u + abc.2.1 * v : ℤ) : RatFunc₂ K) = 0 := by
      rw [← map_intCast (algebraMap K (RatFunc₂ K))]
      simp [h.1, h.2]
    simp only [shift_factorialRatio_linearForm, hz, add_zero]
    exact mul_comm _ _

/-- The product of the factorial ratios `(ℓᵢ + aᵢ s + bᵢ t)! / ℓᵢ!` over a list of affine forms
`ℓᵢ = aᵢ n + bᵢ k + cᵢ` is not zero. -/
private theorem prod_factorialRatio_ne_zero [CharZero K] (l : List (ℤ × ℤ × K)) (s t : ℤ) :
    (l.map fun abc ↦ factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
      (abc.1 * s + abc.2.1 * t)).prod ≠ 0 := by
  refine List.prod_ne_zero fun h ↦ ?_
  obtain ⟨abc, -, habc⟩ := List.mem_map.1 h
  exact factorialRatio_linearForm_ne_zero abc s t habc

/-- The cocycle identity for the products of factorial ratios over a list of affine forms. -/
private theorem prod_factorialRatio_add [CharZero K] (l : List (ℤ × ℤ × K)) (s t s' t' : ℤ) :
    (l.map fun abc ↦ factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
        (abc.1 * (s + s') + abc.2.1 * (t + t'))).prod =
      RatFunc₂.shift s t (l.map fun abc ↦
        factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
          (abc.1 * s' + abc.2.1 * t')).prod *
      (l.map fun abc ↦ factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
        (abc.1 * s + abc.2.1 * t)).prod := by
  rw [map_list_prod, List.map_map, ← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left fun abc _ ↦
    factorialRatio_linearForm_add (factorialRatio_linearForm_ne_zero abc s t) s' t')

/-- The compatibility of the products of factorial ratios over a list of affine forms. -/
private theorem shift_prod_factorialRatio_mul_comm (l : List (ℤ × ℤ × K)) (s t s' t' : ℤ) :
    RatFunc₂.shift s t (l.map fun abc ↦
        factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
          (abc.1 * s' + abc.2.1 * t')).prod *
      (l.map fun abc ↦ factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
        (abc.1 * s + abc.2.1 * t)).prod =
    RatFunc₂.shift s' t' (l.map fun abc ↦
        factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
          (abc.1 * s + abc.2.1 * t)).prod *
      (l.map fun abc ↦ factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
        (abc.1 * s' + abc.2.1 * t')).prod := by
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map, ← List.prod_map_mul,
    ← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left fun abc _ ↦
    shift_factorialRatio_linearForm_mul_comm abc s t s' t')

/-- The shift ratio `F(n + s, k + t) / F(n, k)` of a proper hypergeometric term, a rational
function of `n` and `k`:
`P(n + s, k + t) / P(n, k) · ∏ᵢ (ℓᵢ + aᵢ s + bᵢ t)! / ℓᵢ! / ∏ⱼ (mⱼ + uⱼ s + vⱼ t)! / mⱼ! · zᵗ`
with `ℓᵢ = aᵢ n + bᵢ k + cᵢ` and `mⱼ = uⱼ n + vⱼ k + wⱼ`. It is `0` if `P = 0`. -/
noncomputable def shiftRatio (F : ProperHypergeometricTerm K) (s t : ℕ) : RatFunc₂ K :=
  algebraMap _ (RatFunc₂ K) (RatFunc₂.polyShift s t F.poly) / algebraMap _ _ F.poly *
    (F.num.map fun abc ↦ factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
      (abc.1 * s + abc.2.1 * t)).prod /
    (F.den.map fun abc ↦ factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
      (abc.1 * s + abc.2.1 * t)).prod *
    algebraMap K (RatFunc₂ K) F.base ^ t

/-- The defining formula of `shiftRatio`. -/
theorem shiftRatio_def (F : ProperHypergeometricTerm K) (s t : ℕ) :
    F.shiftRatio s t =
      algebraMap _ (RatFunc₂ K) (RatFunc₂.polyShift s t F.poly) / algebraMap _ _ F.poly *
        (F.num.map fun abc ↦ factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
          (abc.1 * s + abc.2.1 * t)).prod /
        (F.den.map fun abc ↦ factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc))
          (abc.1 * s + abc.2.1 * t)).prod *
        algebraMap K (RatFunc₂ K) F.base ^ t := (rfl)

/-- Every shift ratio is `0` if the polynomial factor `P` is zero. -/
theorem shiftRatio_of_poly_eq_zero {F : ProperHypergeometricTerm K} (hF : F.poly = 0) (s t : ℕ) :
    F.shiftRatio s t = 0 := by
  simp [shiftRatio_def, hF]

/-- `F(n, k) / F(n, k) = 1` if the polynomial factor `P` is not zero. -/
theorem shiftRatio_zero_zero {F : ProperHypergeometricTerm K} (hF : F.poly ≠ 0) :
    F.shiftRatio 0 0 = 1 := by
  have h0 : algebraMap _ (RatFunc₂ K) F.poly ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hF
  simp [shiftRatio_def, h0]

/-- The **cocycle identity** of the shift ratios: the ratio for the shift by `(s + s', t + t')` is
the one for `(s', t')`, shifted by `(s, t)`, times the one for `(s, t)`. -/
theorem shiftRatio_add [CharZero K] (F : ProperHypergeometricTerm K) (s t s' t' : ℕ) :
    F.shiftRatio (s + s') (t + t') =
      RatFunc₂.shift s t (F.shiftRatio s' t') * F.shiftRatio s t := by
  by_cases hF : F.poly = 0
  · simp [shiftRatio_of_poly_eq_zero hF]
  have h0 : RatFunc₂.shift s t (algebraMap _ (RatFunc₂ K) F.poly) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hF)
  rw [shiftRatio_def, shiftRatio_def, shiftRatio_def]
  simp only [Nat.cast_add, prod_factorialRatio_add, ← RatFunc₂.polyShift_polyShift,
    ← RatFunc₂.shift_algebraMap, map_mul, map_div₀, map_pow, AlgHom.commutes, pow_add]
  generalize RatFunc₂.shift s t (algebraMap _ (RatFunc₂ K) F.poly) = p at h0 ⊢
  -- The remaining identity cancels `p = P(n + s, k + t)` in a product of quotients.
  rw [← div_mul_div_cancel₀ h0]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The **compatibility** of the shift ratios, in every characteristic: shifting by `(s, t)` and by
`(s', t')` in either order gives the same quotient. For `(s, t) = (0, 1)` and `(s', t') = (1, 0)`
this is the compatibility condition for the two shift quotients of a bivariate hypergeometric
term. -/
theorem shift_shiftRatio_mul_comm (F : ProperHypergeometricTerm K) (s t s' t' : ℕ) :
    RatFunc₂.shift s t (F.shiftRatio s' t') * F.shiftRatio s t =
      RatFunc₂.shift s' t' (F.shiftRatio s t) * F.shiftRatio s' t' := by
  by_cases hF : F.poly = 0
  · simp [shiftRatio_of_poly_eq_zero hF]
  have h0 (u v : ℤ) : RatFunc₂.shift u v (algebraMap _ (RatFunc₂ K) F.poly) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hF)
  have hn := shift_prod_factorialRatio_mul_comm F.num s t s' t'
  have hd := shift_prod_factorialRatio_mul_comm F.den s t s' t'
  -- Cancel the intermediate polynomial factor and collect the numerators and the denominators.
  have key {p q r x x' y y' z z' : RatFunc₂ K} (hq : q ≠ 0) :
      p / q * x' / y' * z' * (q / r * x / y * z) = p / r * (x' * x) / (y' * y) * (z * z') := by
    field_simp
  rw [shiftRatio_def, shiftRatio_def]
  simp only [← RatFunc₂.shift_algebraMap, map_mul, map_div₀, map_pow, AlgHom.commutes]
  rw [key (h0 s t), key (h0 s' t'), hn, hd, RatFunc₂.shift_shift, RatFunc₂.shift_shift,
    add_comm (s : ℤ), add_comm (t : ℤ)]
  congr 1
  exact mul_comm _ _

/-- In characteristic zero, the shift ratio for `(s, t)` vanishes exactly if the polynomial factor
is zero, or the base is zero and `t ≠ 0`. -/
theorem shiftRatio_eq_zero_iff [CharZero K] {F : ProperHypergeometricTerm K} {s t : ℕ} :
    F.shiftRatio s t = 0 ↔ F.poly = 0 ∨ F.base = 0 ∧ t ≠ 0 := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K) (RatFunc₂ K)
  have hK : Function.Injective (algebraMap K (RatFunc₂ K)) :=
    FaithfulSMul.algebraMap_injective _ _
  simp only [shiftRatio_def, ← RatFunc₂.shift_algebraMap, mul_eq_zero, div_eq_zero_iff,
    prod_factorialRatio_ne_zero, map_eq_zero, map_eq_zero_iff _ hinj, pow_eq_zero_iff',
    map_eq_zero_iff _ hK, or_self, or_false]

/-- In characteristic zero, the shift ratio for `(s, t)` is not zero if the polynomial factor is
not zero and either the base is not zero or `t = 0`. -/
theorem shiftRatio_ne_zero [CharZero K] (F : ProperHypergeometricTerm K) (hF : F.poly ≠ 0)
    (s t : ℕ) (hz : F.base ≠ 0 ∨ t = 0) : F.shiftRatio s t ≠ 0 := by
  rw [Ne, shiftRatio_eq_zero_iff]
  tauto

end ProperHypergeometricTerm

end TauCeti
