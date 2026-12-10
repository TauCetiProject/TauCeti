/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MahlerMeasure
import TauCeti.Analysis.Polynomial.MahlerMeasure

/-!
# Monic integer polynomials with roots of bounded absolute value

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

## Main results

* `Polynomial.finite_monic_norm_aroots_le`: finitely many monic integer polynomials of degree at
  most `n` have all complex roots of absolute value at most `r`.
* `Polynomial.finite_monic_norm_aroots_eq`: finitely many monic integer polynomials of degree at
  most `n` have all complex roots of absolute value `r`.
* `Polynomial.pow_eq_one_of_isUnit_coeff_zero_of_one_le_norm`: Kronecker's theorem for an
  integer polynomial with constant coefficient `±1` and no complex root inside the open unit
  disc: every complex root is a root of unity.
* `Polynomial.exists_pow_eq_one_of_dvd`: if every complex root of `f ∈ ℤ[X]` has absolute value
  at least `1`, a factor of positive degree with constant coefficient `±1` gives a complex root
  of `f` that is a root of unity.

## References

* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. 73
  (1983), §6, proof of Satz 5.
* J. S. Milne, *Abelian varieties*, course notes (2008), Chapter IV, proof of Theorem 3.10.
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

end Polynomial
