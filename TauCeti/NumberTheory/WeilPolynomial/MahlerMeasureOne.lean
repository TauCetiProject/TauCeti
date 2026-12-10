/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.NumberTheory.MahlerMeasure
import TauCeti.NumberTheory.WeilPolynomial.Cyclotomic

/-!
# Integer polynomials of Mahler measure one

This file proves that the integer polynomials of Mahler measure `1` are exactly the polynomials
`± X ^ k * ∏ Φₙ`, where each `Φₙ = cyclotomic n ℤ` has `0 < n`.

The main step is Kronecker's theorem for the closed unit disc: a monic `f ∈ ℤ[X]` with
`f.coeff 0 ≠ 0` all of whose complex roots lie in the closed unit disc is a product of cyclotomic
polynomials. Its Mahler measure is `1`, so each root is a root of unity
(`Polynomial.pow_eq_one_of_mahlerMeasure_eq_one`), hence on the unit circle, and Kronecker's
theorem for the unit circle (`TauCeti.IsWeilPolynomial.exists_eq_prod_cyclotomic`) applies.

## Main statements

* `Polynomial.mahlerMeasure_X_pow`: the Mahler measure of `X ^ k` is `1`.
* `Polynomial.mahlerMeasure_map_prod_cyclotomic`: the Mahler measure of a product of
  cyclotomic polynomials is `1`.
* `Polynomial.norm_eq_one_of_mem_aroots_of_norm_le_one`: if `f ∈ ℤ[X]` is monic with
  `f.coeff 0 ≠ 0` and all its complex roots lie in the closed unit disc, then all its complex
  roots have norm `1`.
* `Polynomial.Monic.exists_eq_prod_cyclotomic_of_norm_le_one`: Kronecker's theorem for the
  closed unit disc.
* `Polynomial.mahlerMeasure_eq_one_iff`: `f ∈ ℤ[X]` has Mahler measure `1` if and only if
  `f = C ε * X ^ k * ∏ Φₙ` with `ε = 1` or `ε = -1` and each `0 < n`.

## References

* F. Brunault and W. Zudilin, *Many Variations of Mahler Measures: A Lasting Symphony*,
  Australian Mathematical Society Lecture Series 28, Cambridge University Press, 2020, p. 8.
* P. Borwein, *Computational Excursions in Analysis and Number Theory*, CMS Books in
  Mathematics, Springer, 2002, p. 15 and p. 43.
* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  Theorem 4.5.4(a), p. 175.
-/

public section

namespace Polynomial

/-- The Mahler measure of a power of `X` is `1`. -/
@[simp]
theorem mahlerMeasure_X_pow (k : ℕ) : ((X : ℂ[X]) ^ k).mahlerMeasure = 1 := by
  have hX : (X : ℂ[X]).mahlerMeasure = 1 := by simpa using mahlerMeasure_X_sub_C 0
  induction k with
  | zero => rw [pow_zero, mahlerMeasure_one]
  | succ k ih => rw [pow_succ, mahlerMeasure_mul, ih, hX, one_mul]

/-- The Mahler measure of a product of cyclotomic polynomials is `1`. -/
theorem mahlerMeasure_map_prod_cyclotomic (s : Multiset ℕ) :
    ((s.map fun n ↦ cyclotomic n ℤ).prod.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
  rw [Polynomial.map_multiset_prod, prod_mahlerMeasure_eq_mahlerMeasure_prod,
    Multiset.map_map, Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  obtain ⟨n, -, rfl⟩ := Multiset.mem_map.mp hx
  simpa [algebraMap_int_eq] using cyclotomic_mahlerMeasure_eq_one (R := ℤ) n

/-- If a monic `f ∈ ℤ[X]` with `f.coeff 0 ≠ 0` has all its complex roots in the closed unit
disc, then all its complex roots lie on the unit circle. -/
theorem norm_eq_one_of_mem_aroots_of_norm_le_one {f : ℤ[X]} (hf : f.Monic) (h0 : f.coeff 0 ≠ 0)
    (hroots : ∀ z ∈ f.aroots ℂ, ‖z‖ ≤ 1) : ∀ z ∈ f.aroots ℂ, ‖z‖ = 1 := by
  -- The Mahler measure of `f` is the product of `max 1 ‖z‖` over the roots, that is `1`.
  have hM : (f.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hf.map _).leadingCoeff, norm_one, one_mul]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact max_eq_left (hroots z (by rwa [aroots_def, algebraMap_int_eq]))
  intro z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [mem_aroots', ← coeff_zero_eq_aeval_zero'] at hz
    exact h0 (by simpa using hz.2)
  obtain ⟨n, hn, hzn⟩ := pow_eq_one_of_mahlerMeasure_eq_one hM hz0 hz
  exact Complex.norm_eq_one_of_pow_eq_one hzn hn.ne'

/-- **Kronecker's theorem for the closed unit disc**: a monic `f ∈ ℤ[X]` with `f.coeff 0 ≠ 0`
all of whose complex roots lie in the closed unit disc is a product of cyclotomic polynomials
`cyclotomic n ℤ` with `0 < n`. -/
theorem Monic.exists_eq_prod_cyclotomic_of_norm_le_one {f : ℤ[X]} (hf : f.Monic)
    (h0 : f.coeff 0 ≠ 0) (hroots : ∀ z ∈ f.aroots ℂ, ‖z‖ ≤ 1) :
    ∃ s : Multiset ℕ, (∀ n ∈ s, 0 < n) ∧ f = (s.map fun n ↦ cyclotomic n ℤ).prod :=
  TauCeti.IsWeilPolynomial.exists_eq_prod_cyclotomic ⟨hf, fun z hz ↦ by
    rw [Nat.cast_one, Real.sqrt_one]
    exact norm_eq_one_of_mem_aroots_of_norm_le_one hf h0 hroots z hz⟩

/-- **Integer polynomials of Mahler measure one**: a polynomial `f ∈ ℤ[X]` has Mahler measure
`1` if and only if `f = ± X ^ k * ∏ Φₙ` for cyclotomic polynomials `Φₙ = cyclotomic n ℤ` with
`0 < n`. -/
theorem mahlerMeasure_eq_one_iff {f : ℤ[X]} :
    (f.map (Int.castRingHom ℂ)).mahlerMeasure = 1 ↔
      ∃ (ε : ℤ) (k : ℕ) (s : Multiset ℕ), (ε = 1 ∨ ε = -1) ∧ (∀ n ∈ s, 0 < n) ∧
        f = C ε * X ^ k * (s.map fun n ↦ cyclotomic n ℤ).prod := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hf0 : f ≠ 0 := by
      rintro rfl
      simp at h
    -- Write `f = X ^ k * g` with `X ∤ g`; then `M(g) = 1`.
    obtain ⟨g, hfg, hXg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
    rw [C_0, sub_zero] at hfg hXg
    generalize f.rootMultiplicity 0 = k at hfg
    subst hfg
    have hg : (g.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      rwa [Polynomial.map_mul, mahlerMeasure_mul, Polynomial.map_pow, map_X, mahlerMeasure_X_pow,
        one_mul] at h
    -- The leading coefficient `ε` of `g` is `± 1`, so `C ε * g` is monic of Mahler measure `1`.
    have hε := (abs_eq zero_le_one).mp (abs_leadingCoeff_eq_one_of_mahlerMeasure_eq_one hg)
    have hεε : g.leadingCoeff * g.leadingCoeff = 1 := by
      rcases hε with hε | hε <;> rw [hε] <;> norm_num
    have hmonic : (C g.leadingCoeff * g).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, hεε]
    have h0 : (C g.leadingCoeff * g).coeff 0 ≠ 0 := by
      rw [coeff_C_mul]
      refine mul_ne_zero (leadingCoeff_ne_zero.mpr ?_) (mt X_dvd_iff.mpr hXg)
      rintro rfl
      simp at hg
    have hM : ((C g.leadingCoeff * g).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      rw [Polynomial.map_mul, mahlerMeasure_mul, hg, map_C, mahlerMeasure_const, mul_one]
      rcases hε with hε | hε <;> simp [hε]
    obtain ⟨s, hs, hgs⟩ := hmonic.exists_eq_prod_cyclotomic_of_norm_le_one h0
      fun z hz ↦ norm_root_le_one_of_mahlerMeasure_eq_one hM hz
    refine ⟨g.leadingCoeff, k, s, hε, hs, ?_⟩
    rw [← hgs]
    have hC : C g.leadingCoeff * C g.leadingCoeff = 1 := by rw [← C_mul, hεε, C_1]
    linear_combination (-(X ^ k * g)) * hC
  · rintro ⟨ε, k, s, hε, -, rfl⟩
    rw [Polynomial.map_mul, Polynomial.map_mul, mahlerMeasure_mul, mahlerMeasure_mul,
      mahlerMeasure_map_prod_cyclotomic, map_C, mahlerMeasure_const]
    rcases hε with rfl | rfl <;> simp

end Polynomial
