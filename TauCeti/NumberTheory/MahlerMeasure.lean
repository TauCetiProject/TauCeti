/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MahlerMeasure
public import TauCeti.NumberTheory.WeilPolynomial.Basic
import TauCeti.Analysis.Polynomial.MahlerMeasure
import TauCeti.NumberTheory.WeilPolynomial.Cyclotomic
import TauCeti.NumberTheory.WeilPolynomial.MahlerMeasure

/-!
# Mahler measure of integer polynomials

For a real number `r` and a natural number `n`, only finitely many monic polynomials in `ℤ[X]`
of degree at most `n` have all their complex roots of absolute value at most `r`
(`Polynomial.finite_monic_norm_aroots_le`). The Mahler measure of such a polynomial is the product
of `max 1 ‖z‖` over its roots `z`, counted with multiplicity, so it is at most `max 1 r ^ n`, and
Northcott's theorem for the Mahler measure (`Polynomial.finite_mahlerMeasure_le`) leaves finitely
many candidates.

The case of roots of absolute value exactly `r` (`Polynomial.finite_monic_norm_aroots_eq`) is the
finiteness of Weil polynomials: with `r = q ^ (w / 2)` it says that there are only finitely many
monic integer polynomials of bounded degree whose roots are Weil `q`-numbers of weight `w`. By
Weil's bound, the characteristic polynomial of a Frobenius element at a place `v` of good
reduction, acting on the Tate module of an abelian variety of dimension `g` over a number field,
is such a polynomial of degree `2 g` with `r = (N v) ^ (1 / 2)`, so for fixed `g` and `v` it takes
only finitely many values; this is the finiteness step in Faltings' proof that there are only
finitely many isogeny classes of abelian varieties with good reduction outside a finite set of
places.

The degree must be bounded: every root of `X ^ n - 1` has absolute value `1`, for every `n`.

The integer polynomials of Mahler measure `1` are exactly the polynomials `± X ^ k * ∏ Φₙ`, where
each `Φₙ = cyclotomic n ℤ` has `0 < n` (`Polynomial.mahlerMeasure_eq_one_iff`). The main step is
Kronecker's theorem for the closed unit disc: a monic `f ∈ ℤ[X]` with `f.coeff 0 ≠ 0` all of whose
complex roots lie in the closed unit disc is a product of cyclotomic polynomials. Its Mahler
measure is `1`, so each root is a root of unity (`Polynomial.pow_eq_one_of_mahlerMeasure_eq_one`),
hence on the unit circle, and Kronecker's theorem for the unit circle
(`TauCeti.IsWeilPolynomial.exists_eq_prod_cyclotomic`) applies.

## Main results

* `Polynomial.finite_monic_norm_aroots_le`: finitely many monic integer polynomials of degree at
  most `n` have all complex roots of absolute value at most `r`.
* `Polynomial.finite_monic_norm_aroots_eq`: finitely many monic integer polynomials of degree at
  most `n` have all complex roots of absolute value `r`.
* `TauCeti.finite_setOf_isWeilPolynomial_natDegree_eq`: for every `q` and `n`, there are only
  finitely many Weil `q`-polynomials of degree `n`.
* `Polynomial.pow_eq_one_of_isUnit_coeff_zero_of_one_le_norm`: Kronecker's theorem for an
  integer polynomial with constant coefficient `±1` and no complex root inside the open unit
  disc: every complex root is a root of unity.
* `Polynomial.exists_pow_eq_one_of_dvd`: if every complex root of `f ∈ ℤ[X]` has absolute value
  at least `1`, a factor of positive degree with constant coefficient `±1` gives a complex root
  of `f` that is a root of unity.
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

* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. 73
  (1983), §6, proof of Satz 5.
* J. S. Milne, *Abelian varieties*, course notes (2008), Chapter IV, proof of Theorem 3.10.
* F. Brunault and W. Zudilin, *Many Variations of Mahler Measures: A Lasting Symphony*,
  Australian Mathematical Society Lecture Series 28, Cambridge University Press, 2020, p. 8.
* P. Borwein, *Computational Excursions in Analysis and Number Theory*, CMS Books in
  Mathematics, Springer, 2002, p. 15 and p. 43.
* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  Theorem 4.5.4(a), p. 175.

Compare B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, Apache-2.0), file
`POLY/IntegerPolynomial/Kronecker.lean`, which proves `mahlerMeasure_map_prod_cyclotomic`,
`exists_eq_prod_cyclotomic_of_norm_le_one` and `mahlerMeasure_eq_one_iff` in other forms.
-/

public section

namespace Polynomial

/-- There are only finitely many monic integer polynomials of degree at most `n` all of whose
complex roots have absolute value at most `r`. -/
theorem finite_monic_norm_aroots_le (n : ℕ) (r : ℝ) :
    {P : ℤ[X] | P.Monic ∧ P.natDegree ≤ n ∧ ∀ z ∈ P.aroots ℂ, ‖z‖ ≤ r}.Finite := by
  refine (finite_mahlerMeasure_le n (max 1 r ^ n).toNNReal).subset ?_
  rintro P ⟨hmon, hdeg, hroots⟩
  rw [aroots_def, algebraMap_int_eq] at hroots
  refine ⟨hdeg, ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    (hmon.map _).leadingCoeff, norm_one, one_mul]
  -- Each root contributes a factor `max 1 ‖z‖ ≤ max 1 r`, and there are at most `n` roots.
  calc ((P.map (Int.castRingHom ℂ)).roots.map fun z ↦ max 1 ‖z‖).prod
      ≤ ((P.map (Int.castRingHom ℂ)).roots.map fun _ ↦ max 1 r).prod :=
        Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity)
          fun z hz ↦ max_le_max_left 1 (hroots z hz)
    _ = max 1 r ^ Multiset.card (P.map (Int.castRingHom ℂ)).roots := by
        rw [Multiset.map_const', Multiset.prod_replicate]
    _ ≤ max 1 r ^ n :=
        pow_le_pow_right₀ (le_max_left 1 r) ((card_roots' _).trans (natDegree_map_le.trans hdeg))

/-- **Finiteness of Weil polynomials.** There are only finitely many monic integer polynomials of
degree at most `n` all of whose complex roots have absolute value `r`. -/
theorem finite_monic_norm_aroots_eq (n : ℕ) (r : ℝ) :
    {P : ℤ[X] | P.Monic ∧ P.natDegree ≤ n ∧ ∀ z ∈ P.aroots ℂ, ‖z‖ = r}.Finite :=
  (finite_monic_norm_aroots_le n r).subset fun _ ⟨hmon, hdeg, hroots⟩ ↦
    ⟨hmon, hdeg, fun z hz ↦ (hroots z hz).le⟩

/-- **Kronecker's theorem for a unit constant coefficient.** If the constant coefficient of
`P ∈ ℤ[X]` is `±1` and every complex root of `P` has absolute value at least `1`, then every
complex root of `P` is a root of unity. -/
theorem pow_eq_one_of_isUnit_coeff_zero_of_one_le_norm {P : ℤ[X]} (h0 : IsUnit (P.coeff 0))
    (hroots : ∀ z ∈ P.aroots ℂ, 1 ≤ ‖z‖) {z : ℂ} (hz : z ∈ P.aroots ℂ) :
    ∃ n, 0 < n ∧ z ^ n = 1 := by
  have hz₀ : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le (hroots z hz))
  rw [aroots_def, algebraMap_int_eq] at hroots
  have h1 : |(P.coeff 0 : ℝ)| = 1 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.isUnit_iff_natAbs_eq.1 h0, Nat.cast_one,
      Int.cast_one]
  have hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    simpa [Complex.norm_intCast, h1] using mahlerMeasure_eq_norm_coeff_zero_of_one_le_norm hroots
  exact pow_eq_one_of_mahlerMeasure_eq_one hM hz₀ hz

/-- A factor `g` of positive degree of `f ≠ 0` with `g(0) = ±1` gives a complex root of `f` that
is a root of unity, when all complex roots of `f` have absolute value at least `1`. -/
theorem exists_pow_eq_one_of_dvd {f g : ℤ[X]} (hf : f ≠ 0) (hgf : g ∣ f)
    (hdeg : g.natDegree ≠ 0) (h1 : IsUnit (g.coeff 0))
    (hone : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, 1 ≤ ‖z‖) :
    ∃ z ∈ (f.map (Int.castRingHom ℂ)).roots, ∃ k, 0 < k ∧ z ^ k = 1 := by
  have hinj := (Int.castRingHom ℂ).injective_int
  have hsub : ∀ z ∈ (g.map (Int.castRingHom ℂ)).roots, z ∈ (f.map (Int.castRingHom ℂ)).roots :=
    fun z hz ↦ Multiset.subset_of_le
      (roots.le_of_dvd ((Polynomial.map_ne_zero_iff hinj).2 hf) (Polynomial.map_dvd _ hgf)) hz
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits (g.map (Int.castRingHom ℂ))).exists_eval_eq_zero
    (by
      rw [degree_map_eq_of_injective hinj]
      exact (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hdeg)).ne')
  have hz : z ∈ (g.map (Int.castRingHom ℂ)).roots := (mem_roots
    ((Polynomial.map_ne_zero_iff hinj).2 (ne_zero_of_dvd_ne_zero hf hgf))).2 hz
  refine ⟨z, hsub z hz, pow_eq_one_of_isUnit_coeff_zero_of_one_le_norm h1 (fun w hw ↦ ?_) ?_⟩
  · rw [aroots_def, algebraMap_int_eq] at hw
    exact hone w (hsub w hw)
  · rwa [aroots_def, algebraMap_int_eq]

/-- The Mahler measure of a product of cyclotomic polynomials is `1`. -/
theorem mahlerMeasure_map_prod_cyclotomic (s : Multiset ℕ) :
    ((s.map fun n ↦ cyclotomic n ℤ).prod.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
  simpa using (TauCeti.isWeilPolynomial_multiset_prod_cyclotomic s).mahlerMeasure_map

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
      simpa [mahlerMeasure_mul] using h
    -- The leading coefficient `ε` of `g` is `± 1`, so `C ε * g` is monic of Mahler measure `1`.
    have habs := abs_leadingCoeff_eq_one_of_mahlerMeasure_eq_one hg
    have hε := (abs_eq zero_le_one).mp habs
    have hεε : g.leadingCoeff * g.leadingCoeff = 1 := by rw [← abs_mul_abs_self, habs, one_mul]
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

namespace TauCeti

open Polynomial

/-- **Finiteness of Weil polynomials.** For every `q` and `n`, there are only finitely many Weil
`q`-polynomials of degree `n`: all their complex roots have absolute value `√q`
(`Polynomial.finite_monic_norm_aroots_eq`). -/
theorem finite_setOf_isWeilPolynomial_natDegree_eq (q n : ℕ) :
    {P : ℤ[X] | IsWeilPolynomial q P ∧ P.natDegree = n}.Finite :=
  (Polynomial.finite_monic_norm_aroots_eq n (Real.sqrt q)).subset fun _ ⟨hP, hn⟩ ↦
    ⟨hP.monic, hn.le, fun _ hz ↦ hP.norm_eq_of_mem_aroots hz⟩

end TauCeti
