/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.NumberTheory.Computational.Phi.Expansion
import TauCeti.Algebra.Polynomial.Coeff.IntDiv
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# A finite negative `φ`-Newton side and its residual polynomial

Let `p` be a natural number, `φ ∈ ℤ[X]` and `f ∈ ℤ[X]`. Write `aᵢ = phiExpansion φ f i` for the
coefficients of `f` in base `φ` and `vᵢ = coefficientValuation p aᵢ` (`⊤` for `aᵢ = 0`).

`IsPhiNewtonSide p φ f s u e h d` says that the segment from `(s, u)` to `(s + e * d, u - h * d)`,
of slope `-h / e`, is a full side of the `φ`-Newton polygon of `f`: `e`, `h` and `d` are positive,
`e` and `h` are coprime, `h * d ≤ u`, the two endpoints are points `(i, vᵢ)` of the polygon, every
point `(i, vᵢ)` with `vᵢ` finite lies on or above the line `e * v + h * i = e * u + h * s`, and
every point on that line has `s ≤ i ≤ s + e * d`.

The residual polynomial of the side is `∑_{j ≤ d} c_j Y ^ j`, where the residual coefficient
`c_j = phiResidualCoeff p φ a_{s + e * j} (u - h * j)` reduces the integer quotients
`(coefficients of a_{s + e * j}) / p ^ (u - h * j)` modulo `p` and then modulo `φ mod p`, in
`AdjoinRoot (φ mod p)`. On a side, `p ^ (u - h * j)` divides every coefficient of
`a_{s + e * j}` for every `j`, so the divisions are exact. A side forces `p ≠ 1` and `φ` monic.
A point strictly above the side gives a zero residual coefficient.
On a side, the residual coefficients at the two endpoints `j = 0` and `j = d` are not zero, so
the residual polynomial has degree exactly `d` and is not divisible by `Y`. This does not need
that `p` is prime or that `φ mod p` is irreducible.

## Main definitions

* `TauCeti.Computational.IsPhiNewtonSide`: the side from `(s, u)` to `(s + e * d, u - h * d)`.
* `TauCeti.Computational.phiResidualCoeff`: the reduction in `AdjoinRoot (φ mod p)` of the
  coefficientwise quotient of `a ∈ ℤ[X]` by `p ^ N`.
* `TauCeti.Computational.phiResidualPolynomial`: the residual polynomial of the side data.

## Main statements

* `TauCeti.Computational.IsPhiNewtonSide.e_pos`,
  `TauCeti.Computational.IsPhiNewtonSide.e_mul_d_pos`,
  `TauCeti.Computational.IsPhiNewtonSide.phiExpansion_left_ne_zero`: the slope denominator and
  the horizontal length are positive, and the left endpoint coefficient is not zero.
* `TauCeti.Computational.not_isPhiNewtonSide_zero`: the zero polynomial has no side.
* `TauCeti.Computational.IsPhiNewtonSide.ne_one`, `TauCeti.Computational.IsPhiNewtonSide.monic`:
  a side exists only for `p ≠ 1` and monic `φ`.
* `TauCeti.Computational.IsPhiNewtonSide.pow_dvd_coeff`: on a side, `p ^ (u - h * j)` divides
  every coefficient of `phiExpansion φ f (s + e * j)`.
* `TauCeti.Computational.coeff_phiResidualPolynomial`,
  `TauCeti.Computational.natDegree_phiResidualPolynomial_le`: the coefficients of the residual
  polynomial, and its degree is at most `d`.
* `TauCeti.Computational.phiResidualCoeff_eq_zero_of_lt`,
  `TauCeti.Computational.coeff_phiResidualPolynomial_eq_zero_of_lt`: a point strictly above the
  side gives a zero residual coefficient.
* `TauCeti.Computational.IsPhiNewtonSide.coeff_zero_phiResidualPolynomial_ne_zero`,
  `TauCeti.Computational.IsPhiNewtonSide.natDegree_phiResidualPolynomial`: on a side, the
  constant coefficient is not zero and the degree is exactly `d`.

## References

* J. Guàrdia, J. Montes and E. Nart, *Newton polygons of higher order in algebraic number
  theory*, arXiv:0807.2620v2, Definitions 1.6 to 1.9, pp. 7-8.
-/

public section

open Polynomial Finset

namespace TauCeti.Computational

/-- The segment from `(s, u)` to `(s + e * d, u - h * d)`, of slope `-h / e`, is a full finite
side of the `φ`-Newton polygon of `f` with respect to `p`. The points of the polygon are
`(i, coefficientValuation p (phiExpansion φ f i))`; a zero coefficient has valuation `⊤` and
gives no point. -/
def IsPhiNewtonSide (p : ℕ) (φ f : ℤ[X]) (s u e h d : ℕ) : Prop :=
  0 < e ∧ 0 < h ∧ 0 < d ∧ Nat.Coprime e h ∧ h * d ≤ u ∧
    coefficientValuation p (phiExpansion φ f s) = u ∧
    coefficientValuation p (phiExpansion φ f (s + e * d)) = (u - h * d : ℕ) ∧
    ∀ i, ∀ v : ℕ, coefficientValuation p (phiExpansion φ f i) = v →
      e * u + h * s ≤ e * v + h * i ∧ (e * v + h * i = e * u + h * s → s ≤ i ∧ i ≤ s + e * d)

/-- Unfolding lemma for `IsPhiNewtonSide`. -/
theorem isPhiNewtonSide_iff {p : ℕ} {φ f : ℤ[X]} {s u e h d : ℕ} :
    IsPhiNewtonSide p φ f s u e h d ↔
      0 < e ∧ 0 < h ∧ 0 < d ∧ Nat.Coprime e h ∧ h * d ≤ u ∧
        coefficientValuation p (phiExpansion φ f s) = u ∧
        coefficientValuation p (phiExpansion φ f (s + e * d)) = (u - h * d : ℕ) ∧
        ∀ i, ∀ v : ℕ, coefficientValuation p (phiExpansion φ f i) = v →
          e * u + h * s ≤ e * v + h * i ∧
            (e * v + h * i = e * u + h * s → s ≤ i ∧ i ≤ s + e * d) :=
  Iff.rfl

namespace IsPhiNewtonSide

variable {p : ℕ} {φ f : ℤ[X]} {s u e h d : ℕ}

/-- The slope denominator `e` of a side is positive. -/
theorem e_pos (hS : IsPhiNewtonSide p φ f s u e h d) : 0 < e :=
  (isPhiNewtonSide_iff.1 hS).1

/-- The slope numerator `h` of a side is positive. -/
theorem h_pos (hS : IsPhiNewtonSide p φ f s u e h d) : 0 < h :=
  (isPhiNewtonSide_iff.1 hS).2.1

/-- The degree `d` of a side is positive. -/
theorem d_pos (hS : IsPhiNewtonSide p φ f s u e h d) : 0 < d :=
  (isPhiNewtonSide_iff.1 hS).2.2.1

/-- The slope `-h / e` of a side is in lowest terms. -/
theorem coprime (hS : IsPhiNewtonSide p φ f s u e h d) : Nat.Coprime e h :=
  (isPhiNewtonSide_iff.1 hS).2.2.2.1

/-- The right endpoint of a side has a nonnegative ordinate: `h * d ≤ u`. -/
theorem h_mul_d_le (hS : IsPhiNewtonSide p φ f s u e h d) : h * d ≤ u :=
  (isPhiNewtonSide_iff.1 hS).2.2.2.2.1

/-- The left endpoint `(s, u)` of a side is a point of the polygon. -/
theorem coefficientValuation_left (hS : IsPhiNewtonSide p φ f s u e h d) :
    coefficientValuation p (phiExpansion φ f s) = u :=
  (isPhiNewtonSide_iff.1 hS).2.2.2.2.2.1

/-- The right endpoint `(s + e * d, u - h * d)` of a side is a point of the polygon. -/
theorem coefficientValuation_right (hS : IsPhiNewtonSide p φ f s u e h d) :
    coefficientValuation p (phiExpansion φ f (s + e * d)) = (u - h * d : ℕ) :=
  (isPhiNewtonSide_iff.1 hS).2.2.2.2.2.2.1

/-- Every point of the polygon lies on or above the line of a side. -/
theorem le_of_coefficientValuation_eq (hS : IsPhiNewtonSide p φ f s u e h d) {i v : ℕ}
    (hv : coefficientValuation p (phiExpansion φ f i) = v) :
    e * u + h * s ≤ e * v + h * i :=
  ((isPhiNewtonSide_iff.1 hS).2.2.2.2.2.2.2 i v hv).1

/-- Every point of the polygon on the line of a side lies between the two endpoints. -/
theorem le_and_le_of_mul_add_eq (hS : IsPhiNewtonSide p φ f s u e h d) {i v : ℕ}
    (hv : coefficientValuation p (phiExpansion φ f i) = v)
    (heq : e * v + h * i = e * u + h * s) : s ≤ i ∧ i ≤ s + e * d :=
  ((isPhiNewtonSide_iff.1 hS).2.2.2.2.2.2.2 i v hv).2 heq

/-- A side has positive horizontal length `e * d`. -/
theorem e_mul_d_pos (hS : IsPhiNewtonSide p φ f s u e h d) : 0 < e * d :=
  Nat.mul_pos hS.e_pos hS.d_pos

/-- The coefficient at the left endpoint of a side is not zero. -/
theorem phiExpansion_left_ne_zero (hS : IsPhiNewtonSide p φ f s u e h d) :
    phiExpansion φ f s ≠ 0 := fun h0 ↦ by
  simpa [h0] using hS.coefficientValuation_left

/-- The coefficient at the right endpoint of a side is not zero. -/
theorem phiExpansion_right_ne_zero (hS : IsPhiNewtonSide p φ f s u e h d) :
    phiExpansion φ f (s + e * d) ≠ 0 := fun h0 ↦ by
  simpa [h0] using hS.coefficientValuation_right

/-- A side exists only for `p ≠ 1`. -/
theorem ne_one (hS : IsPhiNewtonSide p φ f s u e h d) : p ≠ 1 := by
  -- This uses the junk value `padicValInt 1 c = 0`.
  -- For `p = 1` every coefficient valuation of a nonzero polynomial is `0`, while the left
  -- endpoint has ordinate `u ≥ h * d > 0`.
  rintro rfl
  obtain ⟨i, hi⟩ : ∃ i, (phiExpansion φ f s).coeff i ≠ 0 := by
    by_contra! h0
    exact hS.phiExpansion_left_ne_zero
      (AddMonoidAlgebra.coeff_injective (Finsupp.ext fun i ↦ by simp [h0 i]))
  have hle := coefficientValuation_le (p := 1) hi
  rw [hS.coefficientValuation_left] at hle
  have hu : u = 0 := by simpa [padicValInt] using hle
  have := Nat.mul_pos hS.h_pos hS.d_pos
  have := hS.h_mul_d_le
  omega

/-- On a side, the coefficient of index `s + e * j` has valuation at least `u - h * j`, the
ordinate of the line of the side at that index. -/
theorem sub_le_coefficientValuation (hS : IsPhiNewtonSide p φ f s u e h d) (j : ℕ) :
    ((u - h * j : ℕ) : WithTop ℕ) ≤ coefficientValuation p (phiExpansion φ f (s + e * j)) := by
  generalize hw : coefficientValuation p (phiExpansion φ f (s + e * j)) = w
  induction w using WithTop.recTopCoe with
  | top => exact le_top
  | coe v =>
    have h1 := hS.le_of_coefficientValuation_eq (hw.trans (Nat.cast_withTop v).symm)
    have h2 : e * v + h * (s + e * j) = e * (v + h * j) + h * s := by ring
    have h3 : e * u ≤ e * (v + h * j) := by omega
    have h4 := Nat.le_of_mul_le_mul_left h3 hS.e_pos
    rw [← Nat.cast_withTop, Nat.cast_le]
    omega

/-- A side exists only for monic `φ`. -/
theorem monic (hS : IsPhiNewtonSide p φ f s u e h d) : φ.Monic := by
  -- This uses the junk values of `%ₘ` and `/ₘ` for a divisor that is not monic: `%ₘ` is the
  -- identity and `/ₘ` is `0`.
  -- For `φ` not monic the coefficient of index `s + e * d` is the coefficient of index `s`
  -- divided by `φ ^ (e * d)`, and this division keeps the divisibility of all coefficients by
  -- `p ^ u`; so the right endpoint would have valuation at least `u > u - h * d`.
  by_contra hφ
  have hp := hS.ne_one
  have hexp (i : ℕ) : phiExpansion φ f i = f /ₘ φ ^ i := by
    rw [phiExpansion_def, modByMonic_eq_of_not_monic _ hφ]
  have hs : (φ ^ s).Monic := by
    by_contra h
    exact hS.phiExpansion_left_ne_zero (by rw [hexp, divByMonic_eq_of_not_monic _ h])
  have hu := hS.coefficientValuation_left.ge
  rw [hexp, le_coefficientValuation_iff hp] at hu
  obtain ⟨b, hb⟩ := (C_dvd_iff_dvd_coeff _ _).2 hu
  have hr : (u : WithTop ℕ) ≤ coefficientValuation p (phiExpansion φ f (s + e * d)) := by
    rw [hexp, pow_add, ← divByMonic_divByMonic hs, hb, ← smul_eq_C_mul, smul_divByMonic,
      le_coefficientValuation_iff hp]
    intro i
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  rw [hS.coefficientValuation_right, Nat.cast_le] at hr
  have := Nat.mul_pos hS.h_pos hS.d_pos
  have := hS.h_mul_d_le
  omega

/-- **The divisions are exact.** On a side, `p ^ (u - h * j)` divides every coefficient of
`phiExpansion φ f (s + e * j)`. -/
theorem pow_dvd_coeff (hS : IsPhiNewtonSide p φ f s u e h d) (j n : ℕ) :
    (p : ℤ) ^ (u - h * j) ∣ (phiExpansion φ f (s + e * j)).coeff n :=
  (le_coefficientValuation_iff hS.ne_one).1 (hS.sub_le_coefficientValuation j) n

end IsPhiNewtonSide

/-- The zero polynomial has no finite `φ`-Newton side. -/
@[simp]
theorem not_isPhiNewtonSide_zero (p : ℕ) (φ : ℤ[X]) (s u e h d : ℕ) :
    ¬IsPhiNewtonSide p φ 0 s u e h d :=
  fun hS ↦ hS.phiExpansion_left_ne_zero (phiExpansion_zero_poly φ s)

/-- The residual coefficient of `a ∈ ℤ[X]` at the ordinate `N`: divide each coefficient of `a` by
`p ^ N`, reduce modulo `p`, and take the class in `AdjoinRoot (φ mod p)`. -/
noncomputable def phiResidualCoeff (p : ℕ) (φ a : ℤ[X]) (N : ℕ) :
    AdjoinRoot (φ.map (Int.castRingHom (ZMod p))) :=
  AdjoinRoot.mk (φ.map (Int.castRingHom (ZMod p)))
    ((∑ i ∈ a.support, monomial i (a.coeff i / (p : ℤ) ^ N)).map (Int.castRingHom (ZMod p)))

/-- Unfolding lemma for `phiResidualCoeff`. -/
theorem phiResidualCoeff_def (p : ℕ) (φ a : ℤ[X]) (N : ℕ) :
    phiResidualCoeff p φ a N = AdjoinRoot.mk (φ.map (Int.castRingHom (ZMod p)))
      ((∑ i ∈ a.support, monomial i (a.coeff i / (p : ℤ) ^ N)).map (Int.castRingHom (ZMod p))) :=
  (rfl)

/-- The residual coefficient of `0` is `0`. -/
@[simp]
theorem phiResidualCoeff_zero (p : ℕ) (φ : ℤ[X]) (N : ℕ) : phiResidualCoeff p φ 0 N = 0 := by
  simp [phiResidualCoeff_def]

/-- The residual coefficient of a constant `C c` is the class of `c / p ^ N`. -/
theorem phiResidualCoeff_C (p : ℕ) (φ : ℤ[X]) (c : ℤ) (N : ℕ) :
    phiResidualCoeff p φ (C c) N = AdjoinRoot.of _ ((c / (p : ℤ) ^ N : ℤ) : ZMod p) := by
  have hC : ∑ i ∈ (C c).support, monomial i ((C c).coeff i / (p : ℤ) ^ N) =
      C (c / (p : ℤ) ^ N) := by
    ext n
    rw [coeff_sum_monomial_coeff_div, coeff_C, coeff_C]
    split_ifs <;> simp
  rw [phiResidualCoeff_def, hC, map_C, AdjoinRoot.mk_C, eq_intCast]

/-- The residual coefficient of an integer `c`, as a constant polynomial, is the class of
`c / p ^ N`. This is the simp normal form of `phiResidualCoeff_C`, since `simp` rewrites `C c` to
`(c : ℤ[X])`. -/
@[simp]
theorem phiResidualCoeff_intCast (p : ℕ) (φ : ℤ[X]) (c : ℤ) (N : ℕ) :
    phiResidualCoeff p φ (c : ℤ[X]) N = AdjoinRoot.of _ ((c / (p : ℤ) ^ N : ℤ) : ZMod p) := by
  rw [← eq_intCast C c, phiResidualCoeff_C]

/-- **A point strictly above the side gives zero.** If `N` is strictly below the coefficient
valuation of `a`, then the residual coefficient of `a` at `N` is zero. -/
theorem phiResidualCoeff_eq_zero_of_lt {p : ℕ} (φ : ℤ[X]) {a : ℤ[X]} {N : ℕ}
    (ha : (N : WithTop ℕ) < coefficientValuation p a) : phiResidualCoeff p φ a N = 0 := by
  rcases eq_or_ne p 1 with rfl | hp
  · -- Over `ZMod 1` every polynomial is `0`.
    rw [phiResidualCoeff_def]
    exact (congrArg (AdjoinRoot.mk _) (Subsingleton.elim (α := (ZMod 1)[X]) _ 0)).trans (map_zero _)
  have hdvd : ∀ n, (p : ℤ) ^ (N + 1) ∣ a.coeff n := by
    refine (le_coefficientValuation_iff hp).1 ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact ENat.natCast_add_one_le_iff.symm.1 ha
  have hg : (∑ i ∈ a.support, monomial i (a.coeff i / (p : ℤ) ^ N)).map
      (Int.castRingHom (ZMod p)) = 0 := by
    ext n
    rw [coeff_map, coeff_sum_monomial_coeff_div, coeff_zero, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact EuclideanDomain.dvd_div_of_mul_dvd (by rw [← pow_succ]; exact hdvd n)
  rw [phiResidualCoeff_def, hg, map_zero]

/-- **Nonvanishing of a residual coefficient.** Let `p ≠ 1`, let `φ` be monic and let `a` be of
degree below `φ`. If the coefficient valuation of `a` is exactly `N`, then the residual
coefficient of `a` at `N` is not zero. -/
theorem phiResidualCoeff_ne_zero {p : ℕ} (hp : p ≠ 1) {φ : ℤ[X]} (hφ : φ.Monic) {a : ℤ[X]}
    (hdeg : a.degree < φ.degree) {N : ℕ} (ha : coefficientValuation p a = N) :
    phiResidualCoeff p φ a N ≠ 0 := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.2 hp
  set g := (∑ i ∈ a.support, monomial i (a.coeff i / (p : ℤ) ^ N)).map (Int.castRingHom (ZMod p))
  have hg (n : ℕ) : g.coeff n = ((a.coeff n / (p : ℤ) ^ N : ℤ) : ZMod p) := by
    rw [coeff_map, coeff_sum_monomial_coeff_div, eq_intCast]
  have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at ha
  obtain ⟨hdvd, i, hi⟩ := (coefficientValuation_eq_iff hp).1 ha
  have hN : (p : ℤ) ^ N ∣ a.coeff i := hdvd i
  have hg0 : g ≠ 0 := fun h0 ↦ hi <| by
    have hc := hg i
    rw [h0, coeff_zero, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
    rw [pow_succ, ← Int.mul_ediv_cancel' hN]
    exact mul_dvd_mul_left _ hc
  have hgdeg : g.natDegree ≤ a.natDegree := natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ by
    rw [hg, coeff_eq_zero_of_natDegree_lt hn, Int.zero_ediv, Int.cast_zero]
  rw [phiResidualCoeff_def]
  refine AdjoinRoot.mk_ne_zero_of_natDegree_lt (hφ.map _) hg0 ?_
  rw [hφ.natDegree_map]
  exact hgdeg.trans_lt (natDegree_lt_natDegree ha0 hdeg)

/-- The residual polynomial of the side data `(s, u, e, h, d)`: its coefficient at `Y ^ j`, for
`j ≤ d`, is the reduction in `AdjoinRoot (φ mod p)` of the coefficientwise quotient of
`phiExpansion φ f (s + e * j)` by `p ^ (u - h * j)`. -/
noncomputable def phiResidualPolynomial (p : ℕ) (φ f : ℤ[X]) (s u e h d : ℕ) :
    Polynomial (AdjoinRoot (φ.map (Int.castRingHom (ZMod p)))) :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j
    (AdjoinRoot.mk (φ.map (Int.castRingHom (ZMod p)))
      ((∑ i ∈ (phiExpansion φ f (s + e * j)).support, Polynomial.monomial i
        ((phiExpansion φ f (s + e * j)).coeff i / (p : ℤ) ^ (u - h * j))).map
          (Int.castRingHom (ZMod p))))

/-- The residual polynomial is `∑_{j ≤ d} phiResidualCoeff p φ a_{s + e * j} (u - h * j) * Y ^ j`,
with `a_i = phiExpansion φ f i`. -/
theorem phiResidualPolynomial_def (p : ℕ) (φ f : ℤ[X]) (s u e h d : ℕ) :
    phiResidualPolynomial p φ f s u e h d = ∑ j ∈ range (d + 1),
      monomial j (phiResidualCoeff p φ (phiExpansion φ f (s + e * j)) (u - h * j)) :=
  (rfl)

/-- The coefficient of the residual polynomial at `Y ^ j` is the residual coefficient of
`phiExpansion φ f (s + e * j)` at `u - h * j` for `j ≤ d`, and `0` for `d < j`. -/
@[simp]
theorem coeff_phiResidualPolynomial (p : ℕ) (φ f : ℤ[X]) (s u e h d j : ℕ) :
    (phiResidualPolynomial p φ f s u e h d).coeff j =
      if j ≤ d then phiResidualCoeff p φ (phiExpansion φ f (s + e * j)) (u - h * j) else 0 := by
  rw [phiResidualPolynomial_def, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', mem_range,
    Nat.lt_succ_iff]

/-- For `j ≤ d`, the coefficient of the residual polynomial at `Y ^ j` is the residual
coefficient of `phiExpansion φ f (s + e * j)` at `u - h * j`. -/
theorem coeff_phiResidualPolynomial_of_le (p : ℕ) (φ f : ℤ[X]) (s u e h : ℕ) {d j : ℕ}
    (hj : j ≤ d) : (phiResidualPolynomial p φ f s u e h d).coeff j =
      phiResidualCoeff p φ (phiExpansion φ f (s + e * j)) (u - h * j) := by
  simp [coeff_phiResidualPolynomial, hj]

/-- For `d < j`, the coefficient of the residual polynomial at `Y ^ j` is `0`. -/
theorem coeff_phiResidualPolynomial_of_lt (p : ℕ) (φ f : ℤ[X]) (s u e h : ℕ) {d j : ℕ}
    (hj : d < j) : (phiResidualPolynomial p φ f s u e h d).coeff j = 0 := by
  simp [coeff_phiResidualPolynomial, not_le.2 hj]

/-- A point strictly above the side gives a zero coefficient: if `u - h * j` is strictly below
the coefficient valuation of `phiExpansion φ f (s + e * j)`, then the coefficient of the residual
polynomial at `Y ^ j` is zero. -/
theorem coeff_phiResidualPolynomial_eq_zero_of_lt {p : ℕ} (φ f : ℤ[X]) (s u e h d : ℕ) {j : ℕ}
    (hlt : ((u - h * j : ℕ) : WithTop ℕ) < coefficientValuation p (phiExpansion φ f (s + e * j))) :
    (phiResidualPolynomial p φ f s u e h d).coeff j = 0 := by
  rw [coeff_phiResidualPolynomial, phiResidualCoeff_eq_zero_of_lt φ hlt, ite_self]

/-- The residual polynomial has degree at most `d`. -/
theorem natDegree_phiResidualPolynomial_le (p : ℕ) (φ f : ℤ[X]) (s u e h d : ℕ) :
    (phiResidualPolynomial p φ f s u e h d).natDegree ≤ d := by
  rw [phiResidualPolynomial_def]
  exact natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hj))

/-- The residual polynomial of the zero polynomial is zero. -/
@[simp]
theorem phiResidualPolynomial_zero_poly (p : ℕ) (φ : ℤ[X]) (s u e h d : ℕ) :
    phiResidualPolynomial p φ 0 s u e h d = 0 := by
  simp [phiResidualPolynomial_def]

namespace IsPhiNewtonSide

variable {p : ℕ} {φ f : ℤ[X]} {s u e h d : ℕ}

/-- **The left endpoint gives a nonzero constant coefficient.** The residual polynomial of a side
has a nonzero constant coefficient. -/
theorem coeff_zero_phiResidualPolynomial_ne_zero
    (hS : IsPhiNewtonSide p φ f s u e h d) :
    (phiResidualPolynomial p φ f s u e h d).coeff 0 ≠ 0 := by
  rw [coeff_phiResidualPolynomial_of_le p φ f s u e h (Nat.zero_le d), mul_zero, add_zero,
    mul_zero, Nat.sub_zero]
  exact phiResidualCoeff_ne_zero hS.ne_one hS.monic (degree_phiExpansion_lt hS.monic f s)
    hS.coefficientValuation_left

/-- The residual polynomial of a side has a nonzero coefficient at `Y ^ d`. -/
theorem coeff_phiResidualPolynomial_self_ne_zero
    (hS : IsPhiNewtonSide p φ f s u e h d) :
    (phiResidualPolynomial p φ f s u e h d).coeff d ≠ 0 := by
  rw [coeff_phiResidualPolynomial_of_le p φ f s u e h le_rfl]
  exact phiResidualCoeff_ne_zero hS.ne_one hS.monic (degree_phiExpansion_lt hS.monic f _)
    hS.coefficientValuation_right

/-- **The residual degree is `d`.** The residual polynomial of a side has degree exactly `d`. -/
theorem natDegree_phiResidualPolynomial (hS : IsPhiNewtonSide p φ f s u e h d) :
    (phiResidualPolynomial p φ f s u e h d).natDegree = d :=
  le_antisymm (natDegree_phiResidualPolynomial_le p φ f s u e h d)
    (le_natDegree_of_ne_zero (hS.coeff_phiResidualPolynomial_self_ne_zero))

/-- `Y` does not divide the residual polynomial of a side. -/
theorem not_X_dvd_phiResidualPolynomial (hS : IsPhiNewtonSide p φ f s u e h d) :
    ¬X ∣ phiResidualPolynomial p φ f s u e h d := by
  rw [X_dvd_iff]
  exact hS.coeff_zero_phiResidualPolynomial_ne_zero

end IsPhiNewtonSide

end TauCeti.Computational
