/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.NumberTheory.Dioph.Rat.SemilocalTrace
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Ring.PythagorasNumber.Rat
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.Padics.RatCast
import TauCeti.NumberTheory.Quaternion.Ramification.Prime

/-!
# Koenigsmann's two-universal-variable definition of `ℤ` in `ℚ`

This file proves Koenigsmann's explicit `∀²∃⁷` first-order definition of the integers inside `ℚ`.
Using zero-based tuples `u : Fin 4 → ℚ` and `v : Fin 3 → ℚ`, set
```text
A = u₀² + u₁² + u₂² + u₃²,
B = a u₁² + b u₂² - a b u₃²,
C = a v₀² + b v₁² - a b v₂²,
F(a, b, t, u, v) = (a + A)(b + A)((u₀² - B - 1)² + ((t - 2 u₀)² - 4 C - 4)²).
```
For every `t : ℚ`, `t ∈ ℤ` if and only if for all `a, b : ℚ` there exist `u : Fin 4 → ℚ` and
`v : Fin 3 → ℚ` with `F(a, b, t, u, v) = 0`. When `a ≤ 0` or `b ≤ 0`, Lagrange's four-square
theorem kills one of the guard factors `(a + A)` or `(b + A)`. When `a > 0` and `b > 0`, both
guard factors are strictly positive, so `F = 0` cuts out the semilocal trace set
`T_{a,b} = S_{a,b} + S_{a,b}`. Intersecting over all positive pairs `(a, b)` recovers `ℤ` by
`TauCeti.mem_semilocalTraceSet_iff_of_pos`, since every prime `p` ramifies in some `ℍ[ℚ,a,b]`
with `a, b > 0`.

## Main definitions

* `TauCeti.twoUniversalIntegerPolynomial`: the explicit rational polynomial function `F`.
* `TauCeti.twoUniversalIntegerMvPolynomial`: `F` as a multivariate integer polynomial in
  `Fin 3 ⊕ Fin 4 ⊕ Fin 3` variables (`a, b, t`, `u`, `v`).
* `TauCeti.twoUniversalIntegerExistentialMvPolynomial`: the specialization of `F` at fixed
  `a, b, t : ℚ`, as a polynomial in the seven existential variables `u, v`.

## Main results

* `TauCeti.twoUniversalIntegerPolynomial_eq_zero_iff_of_pos` and
  `TauCeti.exists_twoUniversalIntegerPolynomial_eq_zero_iff_mem_semilocalTraceSet`: for `a, b > 0`,
  solvability of `F = 0` characterizes membership in `T_{a,b}`.
* `TauCeti.exists_pos_pos_isRamifiedAtPrime`: every rational prime ramifies in `ℍ[ℚ,a,b]` for some
  positive `a, b ∈ ℚˣ`.
* `TauCeti.two_universal_integer_formula`: `t ∈ Set.range ((↑) : ℤ → ℚ)` if and only if
  `∀ a b : ℚ, ∃ u v, F(a, b, t, u, v) = 0`.
* `TauCeti.totalDegree_twoUniversalIntegerExistentialMvPolynomial_le`: degree in the seven
  existential variables is at most `8`.
* `TauCeti.coeff_twoUniversalIntegerMvPolynomial_top` and
  `TauCeti.totalDegree_twoUniversalIntegerMvPolynomial`: the monomial `a² b² u₃⁸` has coefficient
  `1` and the total degree of `F` is `12`.

## References

* J. Koenigsmann, *Defining `ℤ` in `ℚ`*, Ann. of Math. 183 (2016), Step 1, p. 79, and
  Introduction, p. 75.
-/

public section

namespace TauCeti

/-- Koenigsmann's explicit polynomial in two universal parameters `a, b`, the rational `t`, and
seven existential coordinates `u : Fin 4 → ℚ` and `v : Fin 3 → ℚ`. -/
def twoUniversalIntegerPolynomial (a b t : ℚ) (u : Fin 4 → ℚ) (v : Fin 3 → ℚ) : ℚ :=
  let A := ∑ i, u i ^ 2
  let B := a * u 1 ^ 2 + b * u 2 ^ 2 - a * b * u 3 ^ 2
  let C := a * v 0 ^ 2 + b * v 1 ^ 2 - a * b * v 2 ^ 2
  (a + A) * (b + A) * ((u 0 ^ 2 - B - 1) ^ 2 + ((t - 2 * u 0) ^ 2 - 4 * C - 4) ^ 2)

/-- If the first guard factor `a + ∑ i, u i ^ 2` vanishes, then `F = 0` for all `b, t, v`. -/
theorem twoUniversalIntegerPolynomial_eq_zero_of_add_sum_sq_eq_zero_left {a : ℚ} (b t : ℚ)
    {u : Fin 4 → ℚ} (v : Fin 3 → ℚ) (h : a + ∑ i, u i ^ 2 = 0) :
    twoUniversalIntegerPolynomial a b t u v = 0 := by
  simp [twoUniversalIntegerPolynomial, h]

/-- If the second guard factor `b + ∑ i, u i ^ 2` vanishes, then `F = 0` for all `a, t, v`. -/
theorem twoUniversalIntegerPolynomial_eq_zero_of_add_sum_sq_eq_zero_right (a : ℚ) {b : ℚ} (t : ℚ)
    {u : Fin 4 → ℚ} (v : Fin 3 → ℚ) (h : b + ∑ i, u i ^ 2 = 0) :
    twoUniversalIntegerPolynomial a b t u v = 0 := by
  simp [twoUniversalIntegerPolynomial, h]

/-- For positive `a` and `b`, `F = 0` if and only if both norm-one residuals vanish. -/
theorem twoUniversalIntegerPolynomial_eq_zero_iff_of_pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (t : ℚ) (u : Fin 4 → ℚ) (v : Fin 3 → ℚ) :
    twoUniversalIntegerPolynomial a b t u v = 0 ↔
      u 0 ^ 2 - a * u 1 ^ 2 - b * u 2 ^ 2 + a * b * u 3 ^ 2 = 1 ∧
        (t / 2 - u 0) ^ 2 - a * v 0 ^ 2 - b * v 1 ^ 2 + a * b * v 2 ^ 2 = 1 := by
  have hA : 0 ≤ ∑ i : Fin 4, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
  have hga : a + ∑ i : Fin 4, u i ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg ha hA).ne'
  have hgb : b + ∑ i : Fin 4, u i ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hb hA).ne'
  rw [twoUniversalIntegerPolynomial]
  simp only [mul_eq_zero, hga, hgb, or_self, false_or, sq_add_sq_eq_zero]
  have hsq : (t - 2 * u 0) ^ 2 = 4 * (t / 2 - u 0) ^ 2 := by ring
  rw [hsq]
  exact and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For positive `a` and `b`, `F(a, b, t, u, v) = 0` has a rational solution `(u, v)` if and only
if `t ∈ T_{a,b}`. -/
theorem exists_twoUniversalIntegerPolynomial_eq_zero_iff_mem_semilocalTraceSet {a b : ℚ}
    (ha : 0 < a) (hb : 0 < b) (t : ℚ) :
    (∃ (u : Fin 4 → ℚ) (v : Fin 3 → ℚ), twoUniversalIntegerPolynomial a b t u v = 0) ↔
      t ∈ semilocalTraceSet a b := by
  simp_rw [twoUniversalIntegerPolynomial_eq_zero_iff_of_pos ha hb, mem_semilocalTraceSet_iff,
    mem_quaternionTraceSet_iff_exists_coords]
  constructor
  · rintro ⟨u, v, hu, hv⟩
    exact ⟨2 * u 0, ⟨u 0, u 1, u 2, u 3, rfl, hu⟩,
      t - 2 * u 0, ⟨t / 2 - u 0, v 0, v 1, v 2, by ring, hv⟩, by ring⟩
  · rintro ⟨s₁, ⟨x₁, x₂, x₃, x₄, rfl, hx⟩, s₂, ⟨y₁, y₂, y₃, y₄, rfl, hy⟩, hsum⟩
    have hy₁ : y₁ = t / 2 - x₁ := by linarith
    exact ⟨![x₁, x₂, x₃, x₄], ![y₂, y₃, y₄], by simpa using hx, by simpa [hy₁] using hy⟩

private theorem exists_sum_four_sq_eq_of_nonneg {q : ℚ} (hq : 0 ≤ q) :
    ∃ u : Fin 4 → ℚ, ∑ i, u i ^ 2 = q := by
  have hsum : IsSumSq q := by
    have hnum : ((q.num.toNat : ℕ) : ℚ) = q.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
    rw [← Rat.num_div_den q, ← hnum, isSumSq_div_iff_isSumSq_mul]
    exact (IsSumSq.natCast _).mul (IsSumSq.natCast _)
  obtain ⟨u, hu⟩ := (pythagorasNumber_le_iff.mp pythagorasNumber_rat.le) q hsum
  exact ⟨u, hu.symm⟩

/-- When `a ≤ 0`, the first guard factor kills `F = 0` for every `b` and `t`. -/
theorem exists_twoUniversalIntegerPolynomial_eq_zero_of_nonpos_left {a : ℚ} (ha : a ≤ 0) (b t : ℚ) :
    ∃ (u : Fin 4 → ℚ) (v : Fin 3 → ℚ), twoUniversalIntegerPolynomial a b t u v = 0 := by
  obtain ⟨u, hu⟩ := exists_sum_four_sq_eq_of_nonneg (neg_nonneg.mpr ha)
  exact ⟨u, 0, twoUniversalIntegerPolynomial_eq_zero_of_add_sum_sq_eq_zero_left b t 0
    (by rw [hu, add_neg_cancel])⟩

/-- When `b ≤ 0`, the second guard factor kills `F = 0` for every `a` and `t`. -/
theorem exists_twoUniversalIntegerPolynomial_eq_zero_of_nonpos_right (a : ℚ) {b : ℚ} (hb : b ≤ 0)
    (t : ℚ) :
    ∃ (u : Fin 4 → ℚ) (v : Fin 3 → ℚ), twoUniversalIntegerPolynomial a b t u v = 0 := by
  obtain ⟨u, hu⟩ := exists_sum_four_sq_eq_of_nonneg (neg_nonneg.mpr hb)
  exact ⟨u, 0, twoUniversalIntegerPolynomial_eq_zero_of_add_sum_sq_eq_zero_right a t 0
    (by rw [hu, add_neg_cancel])⟩

/-- Every rational prime `p` ramifies in `ℍ[ℚ,a,b]` for some positive `a, b ∈ ℚˣ`. -/
theorem exists_pos_pos_isRamifiedAtPrime (p : ℕ) [Fact p.Prime] :
    ∃ a b : ℚˣ, 0 < (a : ℚ) ∧ 0 < (b : ℚ) ∧ QuaternionAlgebra.IsRamifiedAtPrime a b p := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨Units.mk0 2 (by norm_num), Units.mk0 5 (by norm_num), by norm_num, by norm_num, ?_⟩
    rw [QuaternionAlgebra.isRamifiedAtPrime_def]
    convert hilbertSymbol_two_five_padicTwo using 2 <;> ext <;> simp
  · have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare hchar
    have hr0 : r ≠ 0 := fun h0 ↦ hr (h0.symm ▸ IsSquare.zero)
    have hrv_pos : 0 < r.val := ZMod.val_pos.mpr hr0
    have hndvd_r : ¬(p : ℤ) ∣ (r.val : ℤ) := by
      rw [Int.natCast_dvd_natCast]; exact Nat.not_dvd_of_pos_of_lt hrv_pos (ZMod.val_lt r)
    let a : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let b : ℚˣ := Units.mk0 (r.val : ℚ) (Nat.cast_ne_zero.mpr hrv_pos.ne')
    refine ⟨a, b, Nat.cast_pos.mpr (Fact.out : p.Prime).pos, Nat.cast_pos.mpr hrv_pos, ?_⟩
    rw [QuaternionAlgebra.isRamifiedAtPrime_iff_of_ne_two hp (α := 1) (β := 0) (m := 1) (n := r.val)
      (by exact_mod_cast (Fact.out : p.Prime).not_dvd_one) hndvd_r (by simp [a]) (by simp [b])]
    have hleg : legendreSym p (r.val : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hr
    simp only [mul_zero, zero_mul, pow_zero, mul_one, pow_one, legendreSym.at_one, one_mul, hleg]

/-- **Koenigsmann's explicit `∀²∃⁷` definition of `ℤ` in `ℚ`.** A rational number `t` is an
integer if and only if for all `a, b ∈ ℚ` there exist `u ∈ ℚ⁴` and `v ∈ ℚ³` such that
`twoUniversalIntegerPolynomial a b t u v = 0`. -/
theorem two_universal_integer_formula (t : ℚ) :
    t ∈ Set.range ((↑) : ℤ → ℚ) ↔
      ∀ a b : ℚ, ∃ (u : Fin 4 → ℚ) (v : Fin 3 → ℚ),
        twoUniversalIntegerPolynomial a b t u v = 0 := by
  constructor
  · rintro ⟨n, rfl⟩ a b
    by_cases ha : a ≤ 0
    · exact exists_twoUniversalIntegerPolynomial_eq_zero_of_nonpos_left ha b n
    by_cases hb : b ≤ 0
    · exact exists_twoUniversalIntegerPolynomial_eq_zero_of_nonpos_right a hb n
    push Not at ha hb
    rw [exists_twoUniversalIntegerPolynomial_eq_zero_iff_mem_semilocalTraceSet ha hb]
    let au : ℚˣ := Units.mk0 a ha.ne'
    let bu : ℚˣ := Units.mk0 b hb.ne'
    exact (mem_semilocalTraceSet_iff_of_pos au bu (Or.inl ha) n).mpr fun p _ _ ↦ by
      rw [Rat.cast_intCast]; exact Padic.norm_int_le_one n
  · intro h
    have hden : t.den = 1 := Padic.forall_norm_rat_le_one_iff_den_eq_one.mp fun p ↦ by
      have : Fact p.val.Prime := ⟨p.property⟩
      obtain ⟨a, b, ha, hb, hram⟩ := exists_pos_pos_isRamifiedAtPrime p.val
      have ht : t ∈ semilocalTraceSet (a : ℚ) b :=
        (exists_twoUniversalIntegerPolynomial_eq_zero_iff_mem_semilocalTraceSet ha hb t).mp (h a b)
      exact (mem_semilocalTraceSet_iff_of_pos a b (Or.inl ha) t).mp ht p.val hram
    exact ⟨t.num, Rat.intCast_num_of_den_eq_one hden⟩

/-! ### Multivariate polynomial syntax and degree bounds -/

/-- `twoUniversalIntegerPolynomial` as a multivariate polynomial over `ℤ` in the three universal
variables `a, b, t` (`Fin 3`) and the seven existential variables `u : Fin 4`, `v : Fin 3`. -/
noncomputable def twoUniversalIntegerMvPolynomial :
    MvPolynomial (Fin 3 ⊕ Fin 4 ⊕ Fin 3) ℤ :=
  let a : MvPolynomial (Fin 3 ⊕ Fin 4 ⊕ Fin 3) ℤ := MvPolynomial.X (.inl 0)
  let b : MvPolynomial (Fin 3 ⊕ Fin 4 ⊕ Fin 3) ℤ := MvPolynomial.X (.inl 1)
  let t : MvPolynomial (Fin 3 ⊕ Fin 4 ⊕ Fin 3) ℤ := MvPolynomial.X (.inl 2)
  let u : Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 4 ⊕ Fin 3) ℤ := fun i ↦ MvPolynomial.X (.inr (.inl i))
  let v : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 4 ⊕ Fin 3) ℤ := fun i ↦ MvPolynomial.X (.inr (.inr i))
  let A := ∑ i, u i ^ 2
  let B := a * u 1 ^ 2 + b * u 2 ^ 2 - a * b * u 3 ^ 2
  let C := a * v 0 ^ 2 + b * v 1 ^ 2 - a * b * v 2 ^ 2
  (a + A) * (b + A) * ((u 0 ^ 2 - B - 1) ^ 2 + ((t - 2 * u 0) ^ 2 - 4 * C - 4) ^ 2)

/-- Evaluating `twoUniversalIntegerMvPolynomial` in `ℚ` agrees with
`twoUniversalIntegerPolynomial`. -/
@[simp]
theorem eval₂_twoUniversalIntegerMvPolynomial (a b t : ℚ) (u : Fin 4 → ℚ) (v : Fin 3 → ℚ) :
    MvPolynomial.eval₂ (Int.castRingHom ℚ) (Sum.elim ![a, b, t] (Sum.elim u v))
        twoUniversalIntegerMvPolynomial =
      twoUniversalIntegerPolynomial a b t u v := by
  simp [twoUniversalIntegerMvPolynomial, twoUniversalIntegerPolynomial]

/-- Specialization of `twoUniversalIntegerMvPolynomial` at fixed `a, b, t : ℚ`, as a polynomial
in the seven existential variables `u : Fin 4`, `v : Fin 3`. -/
noncomputable def twoUniversalIntegerExistentialMvPolynomial (a b t : ℚ) :
    MvPolynomial (Fin 4 ⊕ Fin 3) ℚ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℚ))
    (Sum.elim (fun i ↦ MvPolynomial.C (![a, b, t] i)) MvPolynomial.X)
    twoUniversalIntegerMvPolynomial

/-- Evaluating `twoUniversalIntegerExistentialMvPolynomial` agrees with
`twoUniversalIntegerPolynomial`. -/
@[simp]
theorem eval_twoUniversalIntegerExistentialMvPolynomial (a b t : ℚ)
    (u : Fin 4 → ℚ) (v : Fin 3 → ℚ) :
    MvPolynomial.eval (Sum.elim u v) (twoUniversalIntegerExistentialMvPolynomial a b t) =
      twoUniversalIntegerPolynomial a b t u v := by
  rw [twoUniversalIntegerExistentialMvPolynomial, MvPolynomial.eval, MvPolynomial.map_eval₂Hom,
    MvPolynomial.coe_eval₂Hom]
  have hf : (MvPolynomial.eval₂Hom (RingHom.id ℚ) (Sum.elim u v)).comp
      (MvPolynomial.C.comp (Int.castRingHom ℚ)) = Int.castRingHom ℚ := by ext; simp
  have hg : (fun x ↦ MvPolynomial.eval₂Hom (RingHom.id ℚ) (Sum.elim u v)
      (Sum.elim (fun i ↦ MvPolynomial.C (![a, b, t] i)) MvPolynomial.X x)) =
      Sum.elim ![a, b, t] (Sum.elim u v) := by
    funext x; rcases x with i | j <;> simp
  rw [hf, hg]
  exact eval₂_twoUniversalIntegerMvPolynomial a b t u v

private theorem totalDegree_koenigsmannForm_le {σ R : Type*} [CommRing R]
    {a b t u₀ A B C : MvPolynomial σ R} {d : ℕ} (hd : 2 ≤ d)
    (ha : a.totalDegree ≤ 2) (hb : b.totalDegree ≤ 2)
    (ht : t.totalDegree ≤ 1) (hu₀ : u₀.totalDegree ≤ 1)
    (hA : A.totalDegree ≤ 2) (hB : B.totalDegree ≤ d) (hC : C.totalDegree ≤ d) :
    ((a + A) * (b + A) *
      ((u₀ ^ 2 - B - 1) ^ 2 + ((t - 2 * u₀) ^ 2 - 4 * C - 4) ^ 2)).totalDegree ≤
      4 + 2 * d := by
  have hga : (a + A).totalDegree ≤ 2 := (MvPolynomial.totalDegree_add _ _).trans (max_le ha hA)
  have hgb : (b + A).totalDegree ≤ 2 := (MvPolynomial.totalDegree_add _ _).trans (max_le hb hA)
  have hu₀2 : (u₀ ^ 2).totalDegree ≤ 2 := (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  have hres1 : ((u₀ ^ 2 - B - 1) ^ 2).totalDegree ≤ 2 * d := by
    have h1 : (u₀ ^ 2 - B - 1).totalDegree ≤ d := by
      rw [show (1 : MvPolynomial σ R) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm]
      exact (MvPolynomial.totalDegree_sub_C_le _ 1).trans
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hu₀2.trans hd) hB))
    exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  have hres2 : (((t - 2 * u₀) ^ 2 - 4 * C - 4) ^ 2).totalDegree ≤ 2 * d := by
    have h2u : (2 * u₀).totalDegree ≤ 1 := by
      rw [show (2 : MvPolynomial σ R) * u₀ = (2 : R) • u₀ by
        rw [MvPolynomial.smul_eq_C_mul, map_ofNat]]
      exact (MvPolynomial.totalDegree_smul_le (2 : R) u₀).trans hu₀
    have ht2u : (t - 2 * u₀).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le ht h2u)
    have hsqt : ((t - 2 * u₀) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
    have h4C : (4 * C).totalDegree ≤ d := by
      rw [show (4 : MvPolynomial σ R) * C = (4 : R) • C by
        rw [MvPolynomial.smul_eq_C_mul, map_ofNat]]
      exact (MvPolynomial.totalDegree_smul_le (4 : R) C).trans hC
    have h2 : ((t - 2 * u₀) ^ 2 - 4 * C - 4).totalDegree ≤ d := by
      rw [show (4 : MvPolynomial σ R) = MvPolynomial.C 4 from
        (map_ofNat MvPolynomial.C 4).symm]
      exact (MvPolynomial.totalDegree_sub_C_le _ 4).trans
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hsqt.trans hd) h4C))
    exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
    ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hga hgb))
    ((MvPolynomial.totalDegree_add _ _).trans (max_le hres1 hres2)))

/-- In the seven existential variables, `twoUniversalIntegerPolynomial` has total degree at most
`8`. -/
theorem totalDegree_twoUniversalIntegerExistentialMvPolynomial_le (a b t : ℚ) :
    (twoUniversalIntegerExistentialMvPolynomial a b t).totalDegree ≤ 8 := by
  let u : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 3) ℚ := fun i ↦ MvPolynomial.X (.inl i)
  let v : Fin 3 → MvPolynomial (Fin 4 ⊕ Fin 3) ℚ := fun i ↦ MvPolynomial.X (.inr i)
  let C' : ℚ →+* MvPolynomial (Fin 4 ⊕ Fin 3) ℚ := MvPolynomial.C
  let A := ∑ i, u i ^ 2
  let B := C' a * u 1 ^ 2 + C' b * u 2 ^ 2 - C' (a * b) * u 3 ^ 2
  let C := C' a * v 0 ^ 2 + C' b * v 1 ^ 2 - C' (a * b) * v 2 ^ 2
  have hadd {p q : MvPolynomial (Fin 4 ⊕ Fin 3) ℚ} (hp : p.totalDegree ≤ 2)
      (hq : q.totalDegree ≤ 2) : (p + q).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)
  have hsub {p q : MvPolynomial (Fin 4 ⊕ Fin 3) ℚ} (hp : p.totalDegree ≤ 2)
      (hq : q.totalDegree ≤ 2) : (p - q).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)
  have hmulC (r : ℚ) (x : Fin 4 ⊕ Fin 3) : (C' r * MvPolynomial.X x ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [C', MvPolynomial.totalDegree_C])
  have hA : A.totalDegree ≤ 2 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      (MvPolynomial.totalDegree_X_pow (R := ℚ) (Sum.inl i) 2).le
  have hB : B.totalDegree ≤ 2 := hsub (hadd (hmulC a _) (hmulC b _)) (hmulC (a * b) _)
  have hC : C.totalDegree ≤ 2 := hsub (hadd (hmulC a _) (hmulC b _)) (hmulC (a * b) _)
  have heq : twoUniversalIntegerExistentialMvPolynomial a b t =
      (C' a + A) * (C' b + A) *
        ((u 0 ^ 2 - B - 1) ^ 2 + ((C' t - 2 * u 0) ^ 2 - 4 * C - 4) ^ 2) := by
    simp [twoUniversalIntegerExistentialMvPolynomial, twoUniversalIntegerMvPolynomial,
      A, B, C, C', u, v]
  rw [heq]
  exact totalDegree_koenigsmannForm_le (d := 2) le_rfl (by simp [C']) (by simp [C'])
    (by simp [C']) (by simp [u]) hA hB hC

private abbrev TopVar := Fin 3 ⊕ Fin 4 ⊕ Fin 3

private def topIncl : Fin 3 → TopVar := ![.inl 0, .inl 1, .inr (.inl 3)]

private theorem topIncl_injective : Function.Injective topIncl := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp [topIncl] at h ⊢

private theorem killCompl_twoUniversalIntegerMvPolynomial :
    MvPolynomial.killCompl topIncl_injective twoUniversalIntegerMvPolynomial =
      (MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2) * (MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2) *
        ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 - 1) ^ 2 + 16) := by
  have hnot (x : TopVar) (hx : ∀ j : Fin 3, topIncl j ≠ x) : x ∉ Set.range topIncl := by
    simpa only [Set.mem_range, not_exists] using hx
  simp only [twoUniversalIntegerMvPolynomial, Fin.sum_univ_four, map_mul, map_add, map_sub,
    map_pow, map_one, map_ofNat,
    show (.inl 0 : TopVar) = topIncl 0 from rfl,
    show (.inl 1 : TopVar) = topIncl 1 from rfl,
    show (.inr (.inl 3) : TopVar) = topIncl 2 from rfl,
    MvPolynomial.killCompl_X topIncl_injective,
    MvPolynomial.killCompl_X_of_notMem_range topIncl_injective
      (hnot (.inl 2) fun j ↦ by fin_cases j <;> simp [topIncl]),
    MvPolynomial.killCompl_X_of_notMem_range topIncl_injective
      (hnot (.inr (.inl 0)) fun j ↦ by fin_cases j <;> simp [topIncl]),
    MvPolynomial.killCompl_X_of_notMem_range topIncl_injective
      (hnot (.inr (.inl 1)) fun j ↦ by fin_cases j <;> simp [topIncl]),
    MvPolynomial.killCompl_X_of_notMem_range topIncl_injective
      (hnot (.inr (.inl 2)) fun j ↦ by fin_cases j <;> simp [topIncl]),
    MvPolynomial.killCompl_X_of_notMem_range topIncl_injective
      (hnot (.inr (.inr 0)) fun j ↦ by fin_cases j <;> simp [topIncl]),
    MvPolynomial.killCompl_X_of_notMem_range topIncl_injective
      (hnot (.inr (.inr 1)) fun j ↦ by fin_cases j <;> simp [topIncl]),
    MvPolynomial.killCompl_X_of_notMem_range topIncl_injective
      (hnot (.inr (.inr 2)) fun j ↦ by fin_cases j <;> simp [topIncl])]
  ring

/-- The coefficient of `a² b² u₃⁸` in `twoUniversalIntegerMvPolynomial` is `1`. -/
theorem coeff_twoUniversalIntegerMvPolynomial_top :
    twoUniversalIntegerMvPolynomial.coeff
      (Finsupp.single (.inl 0) 2 + Finsupp.single (.inl 1) 2 + Finsupp.single (.inr (.inl 3)) 8) =
      1 := by
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 8
  have hd : d.mapDomain topIncl =
      Finsupp.single (.inl 0) 2 + Finsupp.single (.inl 1) 2 + Finsupp.single (.inr (.inl 3)) 8 := by
    simp [d, topIncl, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  rw [← hd, ← MvPolynomial.coeff_killCompl topIncl_injective,
    killCompl_twoUniversalIntegerMvPolynomial]
  let m (i j k : ℕ) : MvPolynomial (Fin 3) ℤ := ∏ l : Fin 3, MvPolynomial.X l ^ ![i, j, k] l
  have hexp :
      (MvPolynomial.X (R := ℤ) (0 : Fin 3) + MvPolynomial.X 2 ^ 2) *
        (MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2) *
        ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 - 1) ^ 2 + 16) =
      MvPolynomial.C 1 * m 3 3 4 + MvPolynomial.C 1 * m 3 2 6 + MvPolynomial.C 1 * m 2 3 6 +
      MvPolynomial.C 1 * m 2 2 8 - MvPolynomial.C 2 * m 2 2 2 - MvPolynomial.C 2 * m 2 1 4 -
      MvPolynomial.C 2 * m 1 2 4 - MvPolynomial.C 2 * m 1 1 6 + MvPolynomial.C 17 * m 1 1 0 +
      MvPolynomial.C 17 * m 1 0 2 + MvPolynomial.C 17 * m 0 1 2 + MvPolynomial.C 17 * m 0 0 4 := by
    simp only [m, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_one, map_ofNat]
    ring
  rw [hexp]
  simp only [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_sub, sub_apply,
    MvPolynomial.coeff_C_mul, m, MvPolynomial.coeff_prod_univ_X_pow, d, Finsupp.single_apply]
  decide

private theorem totalDegree_ternary_le (a b x y z : TopVar) :
    (MvPolynomial.X (R := ℤ) a * MvPolynomial.X x ^ 2 +
      MvPolynomial.X b * MvPolynomial.X y ^ 2 -
      MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X z ^ 2).totalDegree ≤ 4 := by
  have hX (w : TopVar) : (MvPolynomial.X (R := ℤ) w).totalDegree = 1 :=
    MvPolynomial.totalDegree_X w
  have hterm1 (u v : TopVar) :
      (MvPolynomial.X (R := ℤ) u * MvPolynomial.X v ^ 2).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      have := hX u; have := (MvPolynomial.totalDegree_X_pow (R := ℤ) v 2).le; omega)
  have hterm2 :
      (MvPolynomial.X (R := ℤ) a * MvPolynomial.X b * MvPolynomial.X z ^ 2).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      have := (MvPolynomial.totalDegree_mul (MvPolynomial.X (R := ℤ) a) (MvPolynomial.X b)).trans
        (by rw [hX, hX])
      have := (MvPolynomial.totalDegree_X_pow (R := ℤ) z 2).le; omega)
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((hterm1 _ _).trans (by norm_num)) ((hterm1 _ _).trans (by norm_num)))) hterm2)

private theorem totalDegree_twoUniversalIntegerMvPolynomial_le :
    twoUniversalIntegerMvPolynomial.totalDegree ≤ 12 := by
  have hX (x : TopVar) : (MvPolynomial.X (R := ℤ) x).totalDegree = 1 := MvPolynomial.totalDegree_X x
  exact totalDegree_koenigsmannForm_le (d := 4) (by decide)
    (by rw [hX]; norm_num) (by rw [hX]; norm_num) (by rw [hX]) (by rw [hX])
    (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X_pow _ 2).le)
    (totalDegree_ternary_le _ _ _ _ _) (totalDegree_ternary_le _ _ _ _ _)

/-- The total degree of `twoUniversalIntegerMvPolynomial` in all ten variables `(a, b, t, u, v)`
is `12`. -/
theorem totalDegree_twoUniversalIntegerMvPolynomial :
    twoUniversalIntegerMvPolynomial.totalDegree = 12 := by
  refine le_antisymm totalDegree_twoUniversalIntegerMvPolynomial_le ?_
  let d : TopVar →₀ ℕ :=
    Finsupp.single (.inl 0) 2 + Finsupp.single (.inl 1) 2 + Finsupp.single (.inr (.inl 3)) 8
  have hne : twoUniversalIntegerMvPolynomial.coeff d ≠ 0 := by
    rw [coeff_twoUniversalIntegerMvPolynomial_top]; norm_num
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  have hsum : d.sum (fun _ e ↦ e) = 12 := by
    simp [d, Finsupp.sum_add_index', Finsupp.sum_single_index]
  exact hsum ▸ hle

end TauCeti
