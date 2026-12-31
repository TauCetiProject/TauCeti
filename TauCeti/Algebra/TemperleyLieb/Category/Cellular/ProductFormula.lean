/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Branching
public import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Gram
import TauCeti.QuantumGroups.QuantumInteger.Indeterminate
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Gram determinants of the Temperley–Lieb cell forms

The Gram determinant of the cell form of `TL_n` with `k` through strands is the value at `δ` of
one integral polynomial `TauCeti.TLAlg.gramPoly n k`. We compute it: with
`m_j = halfCount n (k + 2 j)`,

`gramPoly n k * ∏ j ∈ [1, (n - k) / 2], [j] ^ m_j = ∏ j ∈ [1, (n - k) / 2], [k + j + 1] ^ m_j`

in `ℤ[X]`, where no quantum integer `[j]` with `1 ≤ j` vanishes, so that the identity determines
the polynomial. The identity follows from the branching recursion of
`TauCeti.Algebra.TemperleyLieb.Category.Cellular.Branching`, which over `ℤ[X]` is read in the field
of fractions. Both the recursion, with its denominator cleared, and the product formula then hold at
every loop value of every commutative ring. There they are weaker than the polynomial identity: at
`δ = 0`, `n = 4` and `k = 0` both sides of the product formula vanish.

## Main results

* `TauCeti.TLCat.qInt_pow_mul_det_halfGram_succ_succ`: the branching recursion over every ring.
* `TauCeti.TLCat.det_halfGram_succ_succ`: the recursion solved for the larger determinant, when
  `[k + 2]` is a unit.
* `TauCeti.TLAlg.gramPoly_mul_prod_qInt`: the product formula.
* `TauCeti.TLAlg.eq_gramPoly_iff`: the product formula determines the Gram polynomial.
* `TauCeti.TLAlg.det_gramMatrix_cellularBasis_mul_prod_qInt`: the product formula at a loop value.
* `TauCeti.TLAlg.gramPoly_four_zero`, `TauCeti.TLAlg.gramPoly_five_one`: two examples in which the
  product formula has a denominator.

## References

* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, Theorem 4.7.
* B. W. Westbury, *The representation theory of the Temperley–Lieb algebras*, Math. Z. 219 (1995),
  539–565.
-/

public section

open Polynomial

namespace TauCeti

namespace TLCat

/-- The branching recursion at the indeterminate loop value. -/
private theorem qInt_pow_mul_det_halfGram_X (n k : ℕ) :
    qInt ℤ[X] X (k + 2) ^ halfCount n (k + 2) * (halfGram (X : ℤ[X]) (n + 1) (k + 1)).det =
      qInt ℤ[X] X (k + 3) ^ halfCount n (k + 2) *
        ((halfGram (X : ℤ[X]) n k).det * (halfGram (X : ℤ[X]) n (k + 2)).det) := by
  let φ := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hφ : Function.Injective φ := IsFractionRing.injective ℤ[X] (FractionRing ℤ[X])
  have hu {j : ℕ} (hj : j ≠ 0) : IsUnit (qInt (FractionRing ℤ[X]) (φ X) j) := by
    rw [← RingHom.map_qInt, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff φ hφ).mpr (qInt_X_ne_zero ℤ hj)
  refine hφ ?_
  simp only [map_mul, map_pow, RingHom.map_qInt, RingHom.map_det, RingHom.mapMatrix_apply,
    map_halfGram]
  rw [det_halfGram_succ_succ_of_forall_isUnit n fun j hj ↦
    hu (by have := (Finset.mem_Icc.mp hj).1; omega), mul_pow]
  have hc : qInt (FractionRing ℤ[X]) (φ X) (k + 2) ^ halfCount n (k + 2) *
      Ring.inverse (qInt (FractionRing ℤ[X]) (φ X) (k + 2)) ^ halfCount n (k + 2) = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ (hu (by omega)), one_pow]
  linear_combination (qInt (FractionRing ℤ[X]) (φ X) (k + 3) ^ halfCount n (k + 2) *
    ((halfGram (φ X) n k).det * (halfGram (φ X) n (k + 2)).det)) * hc

/-- **The branching recursion for the Gram determinants**, with its denominator cleared, at every
loop value. -/
theorem qInt_pow_mul_det_halfGram_succ_succ {R : Type*} [CommRing R] (δ : R) (n k : ℕ) :
    qInt R δ (k + 2) ^ halfCount n (k + 2) * (halfGram δ (n + 1) (k + 1)).det =
      qInt R δ (k + 3) ^ halfCount n (k + 2) *
        ((halfGram δ n k).det * (halfGram δ n (k + 2)).det) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ[X] →+* R, φ X = δ := ⟨eval₂RingHom (Int.castRingHom R) δ, by simp⟩
  simpa only [map_mul, map_pow, RingHom.map_qInt, RingHom.map_det, RingHom.mapMatrix_apply,
    map_halfGram, hφ] using congrArg φ (qInt_pow_mul_det_halfGram_X n k)

/-- **The branching recursion for the Gram determinants with defects**, when `[k + 2]` is a unit. -/
theorem det_halfGram_succ_succ {R : Type*} [CommRing R] {δ : R} (n : ℕ) {k : ℕ}
    (h : IsUnit (qInt R δ (k + 2))) :
    (halfGram δ (n + 1) (k + 1)).det = (halfGram δ n k).det *
      ((qInt R δ (k + 3) * Ring.inverse (qInt R δ (k + 2))) ^ halfCount n (k + 2) *
        (halfGram δ n (k + 2)).det) := by
  have hc : qInt R δ (k + 2) ^ halfCount n (k + 2) *
      Ring.inverse (qInt R δ (k + 2)) ^ halfCount n (k + 2) = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ h, one_pow]
  rw [mul_pow]
  linear_combination Ring.inverse (qInt R δ (k + 2)) ^ halfCount n (k + 2) *
    qInt_pow_mul_det_halfGram_succ_succ δ n k - (halfGram δ (n + 1) (k + 1)).det * hc

/-- A product of powers of consecutive quantum integers, with its first factor split off. -/
private theorem qInt_pow_mul_prod_halfCount (a b n N : ℕ) (h : n < b + 2 * N) :
    qInt ℤ[X] X a ^ halfCount n b *
        ∏ j ∈ Finset.range N, qInt ℤ[X] X (a + 1 + j) ^ halfCount n (b + 2 + 2 * j) =
      ∏ j ∈ Finset.range N, qInt ℤ[X] X (a + j) ^ halfCount n (b + 2 * j) := by
  have hs := Finset.prod_range_succ' (fun j ↦ qInt ℤ[X] X (a + j) ^ halfCount n (b + 2 * j)) N
  rw [Finset.prod_range_succ, halfCount_eq_zero_of_lt h, pow_zero, mul_one] at hs
  refine (mul_comm _ _).trans (Eq.trans (congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ ?_))
    hs.symm)
  rw [show a + 1 + j = a + (j + 1) by omega, show b + 2 + 2 * j = b + 2 * (j + 1) by omega]

/-- The product formula for `n` points and `k` defects with `N` factors on each side. -/
private def HasProductFormula (n k N : ℕ) : Prop :=
  (halfGram (X : ℤ[X]) n k).det *
      ∏ j ∈ Finset.range N, qInt ℤ[X] X (1 + j) ^ halfCount n (k + 2 + 2 * j) =
    ∏ j ∈ Finset.range N, qInt ℤ[X] X (k + 2 + j) ^ halfCount n (k + 2 + 2 * j)

private theorem hasProductFormula_zero (k N : ℕ) : HasProductFormula 0 k N := by
  have hdet : (halfGram (X : ℤ[X]) 0 k).det = 1 := by
    rcases k with _ | k
    · exact (congrArg Matrix.det (TLAlg.gramMatrix_cellularBasis_eq_halfGram (Fin.last 0))).symm
        |>.trans (TLAlg.det_gramMatrix_cellularBasis_last X)
    · have : IsEmpty (HalfDiagram 0 (k + 1)) := Fintype.card_eq_zero_iff.mp
        ((card_halfDiagram 0 (k + 1)).trans (halfCount_zero_succ k))
      exact Matrix.det_isEmpty
  have hc (j : ℕ) : halfCount 0 (k + 2 + 2 * j) = 0 := halfCount_eq_zero_of_lt (by omega)
  simp only [HasProductFormula, hdet, hc, pow_zero, Finset.prod_const_one, mul_one]

/-- The step without defects: the recursion has one factor `[2]` for every half-diagram with one
defect. -/
private theorem HasProductFormula.succ_zero {n N : ℕ} (h : HasProductFormula n 1 N)
    (hN : n < 1 + 2 * N) : HasProductFormula (n + 1) 0 N := by
  have ha := qInt_pow_mul_prod_halfCount 1 1 n N hN
  have hb := qInt_pow_mul_prod_halfCount 2 1 n N hN
  have hc (j : ℕ) : halfCount (n + 1) (0 + 2 + 2 * j) =
      halfCount n (1 + 2 * j) + halfCount n (1 + 2 + 2 * j) := by
    rw [show 0 + 2 + 2 * j = 1 + 2 * j + 1 by omega, halfCount_succ_succ,
      show 1 + 2 * j + 2 = 1 + 2 + 2 * j by omega]
  have key {b D d₀ d r P Q : ℤ[X]} (h : D * d = r) (ha : Q = d₀) (hb : b * r = P) :
      b * D * (d₀ * d) = P * Q := by
    linear_combination b * Q * h + Q * hb - b * D * d * ha
  rw [qInt_one, one_pow, one_mul] at ha
  rw [qInt_two] at hb
  simp only [HasProductFormula, hc, pow_add, Finset.prod_mul_distrib, det_halfGram_succ_zero]
  exact key h ha hb

/-- The step with defects: the denominator of the recursion cancels. -/
private theorem HasProductFormula.succ_succ {n k N : ℕ} (h₁ : HasProductFormula n k N)
    (h₂ : HasProductFormula n (k + 2) N) (hN : n < k + 2 + 2 * N) :
    HasProductFormula (n + 1) (k + 1) N := by
  have ha := qInt_pow_mul_prod_halfCount (k + 2) (k + 2) n N hN
  have hb := qInt_pow_mul_prod_halfCount (k + 3) (k + 2) n N hN
  have hr := qInt_pow_mul_det_halfGram_X n k
  have hc (j : ℕ) : halfCount (n + 1) (k + 1 + 2 + 2 * j) =
      halfCount n (k + 2 + 2 * j) + halfCount n (k + 2 + 2 + 2 * j) := by
    rw [show k + 1 + 2 + 2 * j = k + 2 + 2 * j + 1 by omega, halfCount_succ_succ,
      show k + 2 + 2 * j + 2 = k + 2 + 2 + 2 * j by omega]
  have key {a b G D₁ D₂ d₁ d₂ r₁ r₂ P Q : ℤ[X]} (hr : a * G = b * (D₁ * D₂)) (h₁ : D₁ * d₁ = r₁)
      (h₂ : D₂ * d₂ = r₂) (ha : a * Q = r₁) (hb : b * r₂ = P) :
      a * (G * (d₁ * d₂)) = a * (P * Q) := by
    linear_combination d₁ * d₂ * hr + b * D₂ * d₂ * h₁ + b * r₁ * h₂ - b * r₂ * ha + a * Q * hb
  simp only [HasProductFormula, hc, pow_add, Finset.prod_mul_distrib]
  exact mul_left_cancel₀ (pow_ne_zero (halfCount n (k + 2))
    (qInt_X_ne_zero ℤ (n := k + 2) (by omega))) (key hr h₁ h₂ ha hb)

/-- The product formula with any sufficiently large number of factors. -/
private theorem hasProductFormula (n : ℕ) :
    ∀ {k N : ℕ}, n ≤ k + 2 * N + 1 → HasProductFormula n k N := by
  induction n with
  | zero => exact fun _ ↦ hasProductFormula_zero _ _
  | succ n ih =>
    rintro (_ | k) N hN
    · exact (ih (by omega)).succ_zero (by omega)
    · exact (ih (by omega)).succ_succ (ih (by omega)) (by omega)

end TLCat

namespace TLAlg

/-- **The Gram determinant formula** for the cell of `TL_n` with `k` through strands, as an identity
of integral polynomials in the loop value. The quantum integers on the left do not vanish, so it
determines `gramPoly n k`; see `TauCeti.TLAlg.eq_gramPoly_iff`. For `n - k` odd the cell is empty,
and both sides are `1`. -/
theorem gramPoly_mul_prod_qInt (n : ℕ) (k : Fin (n + 1)) :
    gramPoly n k * ∏ j ∈ Finset.Icc 1 ((n - k) / 2), qInt ℤ[X] X j ^ halfCount n (k + 2 * j) =
      ∏ j ∈ Finset.Icc 1 ((n - k) / 2), qInt ℤ[X] X (k + j + 1) ^ halfCount n (k + 2 * j) := by
  have hi (f : ℕ → ℤ[X]) (N : ℕ) :
      ∏ j ∈ Finset.Icc 1 N, f j = ∏ j ∈ Finset.range N, f (1 + j) :=
    (Finset.prod_congr (Finset.ext fun j ↦ by rw [Finset.mem_Icc, Finset.mem_Ico]; omega)
      fun _ _ ↦ rfl).trans (Finset.prod_Ico_eq_prod_range f 1 (N + 1))
  rw [gramPoly_def, gramMatrix_cellularBasis_eq_halfGram, hi, hi]
  simp only [show ∀ j, (k : ℕ) + 2 * (1 + j) = k + 2 + 2 * j by intro j; omega,
    show ∀ j, (k : ℕ) + (1 + j) + 1 = k + 2 + j by intro j; omega]
  exact TLCat.hasProductFormula n (by omega)

/-- The Gram determinant formula determines the Gram polynomial. -/
theorem eq_gramPoly_iff {n : ℕ} {k : Fin (n + 1)} {p : ℤ[X]} :
    p = gramPoly n k ↔
      p * ∏ j ∈ Finset.Icc 1 ((n - k) / 2), qInt ℤ[X] X j ^ halfCount n (k + 2 * j) =
        ∏ j ∈ Finset.Icc 1 ((n - k) / 2), qInt ℤ[X] X (k + j + 1) ^ halfCount n (k + 2 * j) := by
  rw [← gramPoly_mul_prod_qInt]
  refine (mul_left_inj' (Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ ?_)).symm
  exact qInt_X_ne_zero ℤ (by have := (Finset.mem_Icc.mp hj).1; omega)

/-- The Gram determinant formula at a loop value. When some `[j]` with `1 ≤ j ≤ (n - k) / 2`
vanishes both sides can be zero, and the determinant is the value of `gramPoly n k` instead
(`TauCeti.TLAlg.eval₂_gramPoly`). -/
theorem det_gramMatrix_cellularBasis_mul_prod_qInt {R : Type*} [CommRing R] (δ : R) {n : ℕ}
    (k : Fin (n + 1)) :
    ((cellularBasis R δ n).gramMatrix k).det *
        ∏ j ∈ Finset.Icc 1 ((n - k) / 2), qInt R δ j ^ halfCount n (k + 2 * j) =
      ∏ j ∈ Finset.Icc 1 ((n - k) / 2), qInt R δ (k + j + 1) ^ halfCount n (k + 2 * j) := by
  have h := congrArg (eval₂RingHom (Int.castRingHom R) δ) (gramPoly_mul_prod_qInt n k)
  simpa only [map_mul, map_prod, map_pow, RingHom.map_qInt, coe_eval₂RingHom, eval₂_X,
    eval₂_gramPoly] using h

/-- The Gram polynomial of the defect-free cell on four strands is `[2]² [3]`. -/
theorem gramPoly_four_zero : gramPoly 4 0 = X ^ 2 * (X ^ 2 - 1) := by
  refine (eq_gramPoly_iff.mpr ?_).symm
  have h₂ : halfCount 4 2 = 3 := by simp [halfCount_succ_succ, halfCount_succ_zero]
  simp [show Finset.Icc 1 2 = {1, 2} by rfl, h₂, qInt_add_two X 1]
  ring

/-- The Gram polynomial of the one-defect cell on five strands is `[3]⁴ (X² - 2)`. -/
theorem gramPoly_five_one : gramPoly 5 1 = (X ^ 2 - 1) ^ 4 * (X ^ 2 - 2) := by
  refine (eq_gramPoly_iff.mpr ?_).symm
  have h₃ : halfCount 5 3 = 4 := by simp [halfCount_succ_succ, halfCount_succ_zero]
  simp [show Finset.Icc 1 2 = {1, 2} by rfl, h₃, qInt_add_two X 1, qInt_add_two X 2]
  ring

-- The formula agrees with the determinants computed directly on two and three strands, and gives
-- `[4]` for the cell with two defects on four strands.
example : gramPoly 2 0 = X :=
  (eq_gramPoly_iff.mpr (by simp)).symm

example : gramPoly 3 1 = X ^ 2 - 1 :=
  (eq_gramPoly_iff.mpr (by simp [qInt_add_two X 1, sq])).symm

example : gramPoly 4 2 = X ^ 3 - 2 * X :=
  (eq_gramPoly_iff.mpr (by
    simp [qInt_add_two X 1, qInt_add_two X 2]
    ring)).symm

-- At `δ = 0` the determinant for `n = 5`, `k = 1` is `-2`, although `[2] = 0`.
example {R : Type*} [CommRing R] : ((cellularBasis R 0 5).gramMatrix 1).det = -2 := by
  rw [← eval₂_gramPoly, gramPoly_five_one, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_sub]
  norm_num

end TLAlg

end TauCeti
