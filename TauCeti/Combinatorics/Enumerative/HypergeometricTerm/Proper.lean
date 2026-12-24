/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.FactorialRatio
public import TauCeti.FieldTheory.RatFunc.BivariateShift

/-!
# Proper hypergeometric terms and their shift ratios

A *proper hypergeometric term* is a function of the form
`F(n, k) = P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ` with a polynomial `P`,
integers `aᵢ, bᵢ, uⱼ, vⱼ` and constants `cᵢ, wⱼ, z` (Petkovšek–Wilf–Zeilberger, *A = B*, (4.4.1),
p. 64). Factorials of non-integral arguments do not exist over a general field, so such a term is
given here by its data, and it is studied through its *shift ratios*
`ρ(s, t) = F(n + s, k + t) / F(n, k)`, which are rational functions of `n` and `k`: each factorial
contributes the factorial ratio `(ℓ + a s + b t)! / ℓ!` with `ℓ = a n + b k + c`. These are the
objects on which Sister Celine's and Zeilberger's theorems operate. For a function
`F : ℕ → ℤ → K`, `ρ(1, 0)` and `ρ(0, 1)` are the intended shift quotients `u` and `v` in the
hypothesis `TauCeti.HasShiftQuotients F u v`.

## Main definitions

* `TauCeti.ProperHypergeometricTerm K`: the data `(P, (aᵢ, bᵢ, cᵢ)ᵢ, (uⱼ, vⱼ, wⱼ)ⱼ, z)` of a proper
  hypergeometric term.
* `TauCeti.ProperHypergeometricTerm.linearForm abc`: the affine form `a n + b k + c`.
* `TauCeti.ProperHypergeometricTerm.factorialShiftRatio abc s t`: the ratio
  `(ℓ(n + s, k + t))! / ℓ(n, k)!` for `ℓ = a n + b k + c`.
* `TauCeti.ProperHypergeometricTerm.shiftRatio F s t`: the shift ratio
  `F(n + s, k + t) / F(n, k)` for `s t : ℕ`.

## Main results

* `TauCeti.ProperHypergeometricTerm.shiftRatio_add`: in characteristic zero the shift ratios form
  a cocycle, `ρ(s + s', t + t') = ρ(s', t')(n + s, k + t) ρ(s, t)`.
* `TauCeti.ProperHypergeometricTerm.shiftRatio_eq_zero_iff`: in characteristic zero, `ρ(s, t)`
  vanishes exactly when `P = 0`, or `z = 0` and `t ≠ 0`.
* `TauCeti.ProperHypergeometricTerm.shiftRatio_zero_zero`: `ρ(0, 0) = 1` when `P ≠ 0`.
* `TauCeti.ProperHypergeometricTerm.shiftRatio_add_of_forall`: in every characteristic, the
  cocycle identity holds as soon as it holds for each factorial.
* `TauCeti.ProperHypergeometricTerm.shift_shiftRatio_mul_comm`: in every characteristic, two
  arbitrary shifts give the same product of ratios in either order.
* `TauCeti.ProperHypergeometricTerm.shiftRatio_compat`: in every characteristic, the shift
  quotients `ρ(1, 0)` and `ρ(0, 1)` are compatible,
  `ρ(1, 0)(n, k + 1) ρ(0, 1) = ρ(0, 1)(n + 1, k) ρ(1, 0)`.
* `TauCeti.ProperHypergeometricTerm.shiftRatio_eq_prod`: in every characteristic, `ρ(j, 0)` is the
  product of the shifts `ρ(1, 0)(n + i, k)`, `i < j`, when `P ≠ 0`.

## Implementation notes

The factorials are indexed by multisets, since their order does not matter. The shift ratios are
defined for `s t : ℕ` only: with `z = 0` the factor `zᵗ` would break the cocycle identity for
negative `t`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, (4.4.1), p. 64.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Texts and Monographs in Symbolic Computation,
  Springer, 2011, p. 94.

A prior formalization of the data and of the cocycle identity is in B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), files `COMB/Hypergeometric/ProperHypergeometric.lean`
and `COMB/Hypergeometric/ShiftRatio.lean`.
-/

public section

open MvPolynomial

namespace TauCeti

/-- The data of a *proper hypergeometric term*
`F(n, k) = P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ`
(Petkovšek–Wilf–Zeilberger, (4.4.1), p. 64), with integers `aᵢ, bᵢ, uⱼ, vⱼ` and `cᵢ, wⱼ, z ∈ K`. -/
@[ext]
structure ProperHypergeometricTerm (K : Type*) [CommRing K] where
  /-- The polynomial factor `P(n, k)`. -/
  poly : MvPolynomial (Fin 2) K
  /-- The arguments `(aᵢ, bᵢ, cᵢ)` of the factorials `(aᵢ n + bᵢ k + cᵢ)!` in the numerator. -/
  num : Multiset (ℤ × ℤ × K)
  /-- The arguments `(uⱼ, vⱼ, wⱼ)` of the factorials `(uⱼ n + vⱼ k + wⱼ)!` in the denominator. -/
  den : Multiset (ℤ × ℤ × K)
  /-- The base `z` of the geometric factor `zᵏ`. -/
  base : K

namespace ProperHypergeometricTerm

section CommRing

variable {K : Type*} [CommRing K]

/-- The affine form `a n + b k + c` of `(a, b, c)`, with `n = X 0` and `k = X 1`. -/
noncomputable def linearForm (abc : ℤ × ℤ × K) : MvPolynomial (Fin 2) K :=
  (abc.1 : MvPolynomial (Fin 2) K) * X 0 + (abc.2.1 : MvPolynomial (Fin 2) K) * X 1 + C abc.2.2

/-- The defining formula of `linearForm`. -/
theorem linearForm_def (abc : ℤ × ℤ × K) :
    linearForm abc =
      (abc.1 : MvPolynomial (Fin 2) K) * X 0 + (abc.2.1 : MvPolynomial (Fin 2) K) * X 1 +
        C abc.2.2 := (rfl)

/-- The value of `a n + b k + c` at `x` is `a x₀ + b x₁ + c`. -/
@[simp]
theorem eval_linearForm (x : Fin 2 → K) (abc : ℤ × ℤ × K) :
    eval x (linearForm abc) = abc.1 * x 0 + abc.2.1 * x 1 + abc.2.2 := by
  simp [linearForm]

/-- Shifting `ℓ = a n + b k + c` by `(s, t)` adds `a s + b t`. -/
@[simp]
theorem polyShift_linearForm (s t : ℤ) (abc : ℤ × ℤ × K) :
    RatFunc₂.polyShift s t (linearForm abc) = linearForm abc + ((abc.1 * s + abc.2.1 * t : ℤ) :
      MvPolynomial (Fin 2) K) := by
  simp only [linearForm, map_add, map_mul, map_intCast, RatFunc₂.polyShift_X_zero,
    RatFunc₂.polyShift_X_one, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, Int.cast_add,
    Int.cast_mul]
  ring

/-- If `a` or `b` is nonzero in `K` (in characteristic zero: if `(a, b) ≠ (0, 0)`), the affine
form `ℓ = a n + b k + c` is not an integer among the rational functions: `ℓ + m ≠ 0` for every
`m : ℤ`. This is the hypothesis of `TauCeti.factorialRatio_add` and
`TauCeti.factorialRatio_ne_zero`. -/
theorem algebraMap_linearForm_add_intCast_ne_zero {abc : ℤ × ℤ × K}
    (h : (abc.1 : K) ≠ 0 ∨ (abc.2.1 : K) ≠ 0) (m : ℤ) :
    algebraMap _ (RatFunc₂ K) (linearForm abc) + m ≠ 0 := by
  rw [← map_intCast (algebraMap (MvPolynomial (Fin 2) K) (RatFunc₂ K)), ← map_add, Ne,
    IsFractionRing.to_map_eq_zero_iff]
  intro h0
  -- Evaluating at `(0, 0)`, `(1, 0)` and `(0, 1)` gives `c + m = 0`, `a = 0` and `b = 0`.
  have e (x : Fin 2 → K) := congrArg (eval x) h0
  have e₀ := e ![0, 0]
  have e₁ := e ![1, 0]
  have e₂ := e ![0, 1]
  simp only [map_add, eval_linearForm, map_intCast, map_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add] at e₀ e₁ e₂
  rcases h with h | h
  · exact h (by linear_combination e₁ - e₀)
  · exact h (by linear_combination e₂ - e₀)

end CommRing

section IsDomain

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
theorem factorialRatio_linearForm_add_of_ne_zero {abc : ℤ × ℤ × K} {s t : ℤ}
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
    rw [← factorialRatio_linearForm_add_of_ne_zero (h0 _),
      ← factorialRatio_linearForm_add_of_ne_zero (h0 _),
      add_comm s, add_comm t]
  · -- `ℓ` is a constant, which the shifts fix.
    push Not at h
    have hz (u v : ℤ) : ((abc.1 * u + abc.2.1 * v : ℤ) : RatFunc₂ K) = 0 := by
      rw [← map_intCast (algebraMap K (RatFunc₂ K))]
      simp [h.1, h.2]
    simp only [shift_factorialRatio_linearForm, hz, add_zero]
    exact mul_comm _ _

/-- The ratio `ℓ(n + s, k + t)! / ℓ(n, k)!` for `ℓ = a n + b k + c`: the factorial ratio
`(ℓ + a s + b t)! / ℓ!` in the field of rational functions of `n` and `k`. -/
noncomputable def factorialShiftRatio (abc : ℤ × ℤ × K) (s t : ℕ) : RatFunc₂ K :=
  factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) (abc.1 * s + abc.2.1 * t)

/-- The defining formula of `factorialShiftRatio`. -/
theorem factorialShiftRatio_def (abc : ℤ × ℤ × K) (s t : ℕ) :
    factorialShiftRatio abc s t =
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) (abc.1 * s + abc.2.1 * t) :=
  (rfl)

/-- The ratio of a factorial at the shift `(0, 0)` is `1`. -/
@[simp]
theorem factorialShiftRatio_zero_zero (abc : ℤ × ℤ × K) : factorialShiftRatio abc 0 0 = 1 := by
  simp [factorialShiftRatio]

/-- The shift of a factorial ratio: `ℓ(n + s, k + t)` is `ℓ + a s + b t`. -/
theorem shift_factorialShiftRatio (s t : ℤ) (abc : ℤ × ℤ × K) (s' t' : ℕ) :
    RatFunc₂.shift s t (factorialShiftRatio abc s' t') =
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc) + (abc.1 * s + abc.2.1 * t : ℤ))
        (abc.1 * s' + abc.2.1 * t') := by
  exact shift_factorialRatio_linearForm s t abc _

/-- In characteristic zero the ratio of a factorial does not vanish. -/
@[simp]
theorem factorialShiftRatio_ne_zero [CharZero K] (abc : ℤ × ℤ × K) (s t : ℕ) :
    factorialShiftRatio abc s t ≠ 0 := by
  exact factorialRatio_linearForm_ne_zero abc s t

/-- The cocycle identity for one factorial: in characteristic zero,
`ℓ(n + s + s', k + t + t')! / ℓ! = (ℓ(n + s + s', k + t + t')! / ℓ(n + s, k + t)!) ·
(ℓ(n + s, k + t)! / ℓ!)`. -/
theorem factorialShiftRatio_add [CharZero K] (abc : ℤ × ℤ × K) (s t s' t' : ℕ) :
    factorialShiftRatio abc (s + s') (t + t') =
      RatFunc₂.shift s t (factorialShiftRatio abc s' t') * factorialShiftRatio abc s t := by
  simp only [factorialShiftRatio, Nat.cast_add]
  exact factorialRatio_linearForm_add_of_ne_zero (abc := abc) (s := s) (t := t)
    (factorialShiftRatio_ne_zero abc s t) s' t'

/-- The cocycle identity for one factorial holds in every characteristic when the two steps
`a s + b t` and `a s' + b t'` have the same sign. -/
theorem factorialShiftRatio_add_of_mul_nonneg {abc : ℤ × ℤ × K} {s t s' t' : ℕ}
    (h : 0 ≤ (abc.1 * s + abc.2.1 * t) * (abc.1 * s' + abc.2.1 * t')) :
    factorialShiftRatio abc (s + s') (t + t') =
      RatFunc₂.shift s t (factorialShiftRatio abc s' t') * factorialShiftRatio abc s t := by
  rw [shift_factorialShiftRatio, factorialShiftRatio, factorialShiftRatio,
    Nat.cast_add, Nat.cast_add, mul_add, mul_add, add_add_add_comm,
    factorialRatio_add_of_mul_nonneg _ h, mul_comm]

/-- The shift quotients of one factorial are compatible, in every characteristic:
`ℓ(n + 1, k + 1)! / ℓ(n, k + 1)! · ℓ(n, k + 1)! / ℓ! = ℓ(n + 1, k + 1)! / ℓ(n + 1, k)! ·
ℓ(n + 1, k)! / ℓ!`. -/
theorem factorialShiftRatio_compat (abc : ℤ × ℤ × K) :
    RatFunc₂.shift 0 1 (factorialShiftRatio abc 1 0) * factorialShiftRatio abc 0 1 =
      RatFunc₂.shift 1 0 (factorialShiftRatio abc 0 1) * factorialShiftRatio abc 1 0 := by
  exact shift_factorialRatio_linearForm_mul_comm abc 0 1 1 0

/-- The shift ratio `ρ(s, t) = F(n + s, k + t) / F(n, k)` of a proper hypergeometric term, for
`s t : ℕ`: the rational function
`P(n + s, k + t) / P(n, k) · ∏ᵢ (ℓᵢ + aᵢ s + bᵢ t)! / ℓᵢ! / ∏ⱼ (mⱼ + uⱼ s + vⱼ t)! / mⱼ! · zᵗ`
with `ℓᵢ = aᵢ n + bᵢ k + cᵢ` and `mⱼ = uⱼ n + vⱼ k + wⱼ`. -/
noncomputable def shiftRatio (F : ProperHypergeometricTerm K) (s t : ℕ) : RatFunc₂ K :=
  algebraMap _ (RatFunc₂ K) (RatFunc₂.polyShift s t F.poly) / algebraMap _ _ F.poly *
    (F.num.map fun abc ↦ factorialShiftRatio abc s t).prod /
    (F.den.map fun abc ↦ factorialShiftRatio abc s t).prod *
    algebraMap K (RatFunc₂ K) F.base ^ t

/-- The defining formula of `shiftRatio`. -/
theorem shiftRatio_def (F : ProperHypergeometricTerm K) (s t : ℕ) :
    F.shiftRatio s t =
      algebraMap _ (RatFunc₂ K) (RatFunc₂.polyShift s t F.poly) / algebraMap _ _ F.poly *
        (F.num.map fun abc ↦ factorialShiftRatio abc s t).prod /
        (F.den.map fun abc ↦ factorialShiftRatio abc s t).prod *
        algebraMap K (RatFunc₂ K) F.base ^ t :=
  (rfl)

/-- Every shift ratio is `0` if the polynomial factor `P` is zero. -/
theorem shiftRatio_eq_zero_of_poly_eq_zero {F : ProperHypergeometricTerm K} (hF : F.poly = 0)
    (s t : ℕ) :
    F.shiftRatio s t = 0 := by
  simp [shiftRatio_def, hF]

/-- The two steps `F(n, k) → F(n + s, k + t) → F(n + s + s', k + t + t')`: the product
`ρ(s', t')(n + s, k + t) · ρ(s, t)` is the shift ratio formula for `(s + s', t + t')` in which
each factorial contributes the product of its own two steps. -/
private theorem shift_shiftRatio_mul_shiftRatio (F : ProperHypergeometricTerm K) (s t s' t' : ℕ) :
    RatFunc₂.shift s t (F.shiftRatio s' t') * F.shiftRatio s t =
      algebraMap _ (RatFunc₂ K) (RatFunc₂.polyShift ↑(s + s') ↑(t + t') F.poly) /
          algebraMap _ _ F.poly *
        (F.num.map fun abc ↦
          RatFunc₂.shift s t (factorialShiftRatio abc s' t') * factorialShiftRatio abc s t).prod /
        (F.den.map fun abc ↦
          RatFunc₂.shift s t (factorialShiftRatio abc s' t') * factorialShiftRatio abc s t).prod *
        algebraMap K (RatFunc₂ K) F.base ^ (t + t') := by
  rcases eq_or_ne F.poly 0 with hP | hP
  · simp [shiftRatio_eq_zero_of_poly_eq_zero hP, hP]
  have hP' : algebraMap _ (RatFunc₂ K) (RatFunc₂.polyShift s t F.poly) ≠ 0 := by
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff, RatFunc₂.polyShift_eq_zero_iff]
  symm
  simp only [shiftRatio, Multiset.prod_map_mul, map_mul, map_div₀, map_pow, map_multiset_prod,
    Multiset.map_map, Function.comp_def, AlgHom.commutes, RatFunc₂.shift_algebraMap,
    RatFunc₂.polyShift_polyShift, Nat.cast_add]
  rw [← div_mul_div_cancel₀ (c := algebraMap _ (RatFunc₂ K) F.poly) hP', pow_add]
  ring

/-- The cocycle identity `ρ(s + s', t + t') = ρ(s', t')(n + s, k + t) · ρ(s, t)` of the shift
ratios holds, in every characteristic, as soon as it holds for each factorial. -/
theorem shiftRatio_add_of_forall (F : ProperHypergeometricTerm K) {s t s' t' : ℕ}
    (h : ∀ abc ∈ F.num + F.den, factorialShiftRatio abc (s + s') (t + t') =
      RatFunc₂.shift s t (factorialShiftRatio abc s' t') * factorialShiftRatio abc s t) :
    F.shiftRatio (s + s') (t + t') =
      RatFunc₂.shift s t (F.shiftRatio s' t') * F.shiftRatio s t := by
  rw [shift_shiftRatio_mul_shiftRatio, shiftRatio_def,
    Multiset.map_congr rfl fun abc habc ↦ h abc (Multiset.mem_add.2 (.inl habc)),
    Multiset.map_congr rfl fun abc habc ↦ h abc (Multiset.mem_add.2 (.inr habc))]

/-- The **cocycle identity** of the shift ratios: in characteristic zero,
`ρ(s + s', t + t') = ρ(s', t')(n + s, k + t) · ρ(s, t)`, the two steps
`F(n, k) → F(n + s, k + t) → F(n + s + s', k + t + t')`. -/
theorem shiftRatio_add [CharZero K] (F : ProperHypergeometricTerm K) (s t s' t' : ℕ) :
    F.shiftRatio (s + s') (t + t') =
      RatFunc₂.shift s t (F.shiftRatio s' t') * F.shiftRatio s t :=
  F.shiftRatio_add_of_forall fun abc _ ↦ factorialShiftRatio_add abc s t s' t'

/-- In characteristic zero, the shift ratio `ρ(s, t)` vanishes exactly when `P = 0`, or when
`z = 0` and `t ≠ 0`. -/
@[simp]
theorem shiftRatio_eq_zero_iff [CharZero K] {F : ProperHypergeometricTerm K} {s t : ℕ} :
    F.shiftRatio s t = 0 ↔ F.poly = 0 ∨ F.base = 0 ∧ t ≠ 0 := by
  have hnum : (F.num.map fun abc ↦ factorialShiftRatio abc s t).prod ≠ 0 :=
    Multiset.prod_ne_zero (by simp)
  have hden : (F.den.map fun abc ↦ factorialShiftRatio abc s t).prod ≠ 0 :=
    Multiset.prod_ne_zero (by simp)
  simp [shiftRatio, hnum, hden, pow_eq_zero_iff', FaithfulSMul.algebraMap_eq_zero_iff]

/-- In characteristic zero, the shift ratios of a term with `P ≠ 0` do not vanish, provided
`z ≠ 0` or `t = 0`. -/
theorem shiftRatio_ne_zero [CharZero K] {F : ProperHypergeometricTerm K} (hF : F.poly ≠ 0)
    {s t : ℕ} (hz : F.base ≠ 0 ∨ t = 0) : F.shiftRatio s t ≠ 0 := by
  rw [Ne, shiftRatio_eq_zero_iff]
  tauto

/-- The shift ratio `ρ(0, 0)` of a term with `P ≠ 0` is `1`. -/
@[simp]
theorem shiftRatio_zero_zero {F : ProperHypergeometricTerm K} (hF : F.poly ≠ 0) :
    F.shiftRatio 0 0 = 1 := by
  simp [shiftRatio, hF]

/-- The **compatibility** of the shift ratios, in every characteristic: shifting by `(s, t)` and by
`(s', t')` in either order gives the same quotient. For `(s, t) = (0, 1)` and `(s', t') = (1, 0)`
this is the compatibility condition for the two shift quotients of a bivariate hypergeometric
term. -/
theorem shift_shiftRatio_mul_comm (F : ProperHypergeometricTerm K) (s t s' t' : ℕ) :
    RatFunc₂.shift s t (F.shiftRatio s' t') * F.shiftRatio s t =
      RatFunc₂.shift s' t' (F.shiftRatio s t) * F.shiftRatio s' t' := by
  have comm (abc : ℤ × ℤ × K) :
      RatFunc₂.shift s t (factorialShiftRatio abc s' t') * factorialShiftRatio abc s t =
        RatFunc₂.shift s' t' (factorialShiftRatio abc s t) * factorialShiftRatio abc s' t' :=
    shift_factorialRatio_linearForm_mul_comm abc s t s' t'
  rw [shift_shiftRatio_mul_shiftRatio, shift_shiftRatio_mul_shiftRatio,
    add_comm s, add_comm t]
  simp only [comm]

/-- The shift quotients `u = ρ(1, 0)` and `v = ρ(0, 1)` of a proper hypergeometric term are
compatible, in every characteristic: `u(n, k + 1) v(n, k) = v(n + 1, k) u(n, k)`. In
characteristic zero both sides are `ρ(1, 1)`, by `shiftRatio_add`. -/
theorem shiftRatio_compat (F : ProperHypergeometricTerm K) :
    RatFunc₂.shift 0 1 (F.shiftRatio 1 0) * F.shiftRatio 0 1 =
      RatFunc₂.shift 1 0 (F.shiftRatio 0 1) * F.shiftRatio 1 0 := by
  exact F.shift_shiftRatio_mul_comm 0 1 1 0

/-- In every characteristic, for a term with `P ≠ 0`, the shift ratio `ρ(j, 0)` is the product
`∏_{i < j} ρ(1, 0)(n + i, k)` of the shifts of `ρ(1, 0)`. -/
theorem shiftRatio_eq_prod {F : ProperHypergeometricTerm K} (hF : F.poly ≠ 0) (j : ℕ) :
    F.shiftRatio j 0 = ∏ i ∈ Finset.range j, RatFunc₂.shift i 0 (F.shiftRatio 1 0) := by
  refine (Finset.prod_range_induction _ (fun i ↦ F.shiftRatio i 0) (shiftRatio_zero_zero hF) j
    fun i _ ↦ ?_).symm
  -- The two steps `a i` and `a` of each factorial have the same sign.
  have h := F.shiftRatio_add_of_forall (s := i) (t := 0) (s' := 1) (t' := 0) fun abc _ ↦
    factorialShiftRatio_add_of_mul_nonneg (by push_cast; nlinarith [mul_self_nonneg abc.1])
  simpa [mul_comm] using h

end IsDomain

end ProperHypergeometricTerm

end TauCeti
