/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.NumberTheory.MahlerMeasure

/-!
# Osada's irreducibility criterion

Let `f = Xⁿ + aₙ₋₁Xⁿ⁻¹ + ⋯ + a₁X + a₀ ∈ ℤ[X]` be monic with `a₀ = ±p`. At a complex root `z` with
`‖z‖ ≤ 1`, the identity `-a₀ = z (zⁿ⁻¹ + aₙ₋₁zⁿ⁻² + ⋯ + a₁)` gives
`p ≤ ‖z‖ (1 + |a₁| + ⋯ + |aₙ₋₁|)`. Hence:

* if `1 + |a₁| + ⋯ + |aₙ₋₁| < p`, every complex root satisfies `1 < ‖z‖`;
* if `1 + |a₁| + ⋯ + |aₙ₋₁| ≤ p`, every complex root satisfies `1 ≤ ‖z‖`.

If moreover `p` is prime and `f = g h` with `g`, `h` monic of positive degree, then one factor,
say `g`, has `|g(0)| = 1`. All complex roots of `g` are roots of `f`, so they have absolute value
at least `1`, and by Kronecker's theorem they are roots of unity
(`Polynomial.pow_eq_one_of_isUnit_coeff_zero_of_one_le_norm`). So `f` is irreducible as soon as
no complex root of `f` is a root of unity, and in particular under the strict inequality.

## Main statements

* `Polynomial.Monic.one_lt_norm_of_osada`: under `1 + |a₁| + ⋯ + |aₙ₋₁| < p`, every complex
  root of `f` has absolute value greater than `1`.
* `Polynomial.Monic.one_le_norm_of_osada_of_le`: under `1 + |a₁| + ⋯ + |aₙ₋₁| ≤ p`, every
  complex root of `f` has absolute value at least `1`.
* `Polynomial.Monic.irreducible_of_osada_of_le`: the equality case of Osada's criterion, for `p`
  prime and `f` without a complex root that is a root of unity.
* `Polynomial.Monic.irreducible_of_osada`: Osada's criterion, for `p` prime and the strict
  inequality.

## References

* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  Theorem 2.2.7, p. 58.
-/

public section

namespace Polynomial

/-- At a complex root `z` with `‖z‖ ≤ 1` of a monic integer polynomial `f` with `f(0) = ±p`, the
bound `p ≤ ‖z‖ (1 + |a₁| + ⋯ + |aₙ₋₁|)` holds. -/
private theorem natCast_le_norm_mul_of_mem_roots {f : ℤ[X]} (hf : f.Monic) {p : ℕ}
    (h0 : f.coeff 0 = p ∨ f.coeff 0 = -p) {z : ℂ}
    (hz : z ∈ (f.map (Int.castRingHom ℂ)).roots) (hz1 : ‖z‖ ≤ 1) :
    (p : ℝ) ≤ ‖z‖ * ((1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| : ℤ) : ℝ) := by
  have hdeg : 0 < f.natDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    simp [hf.natDegree_eq_zero.1 h] at hz
  have hsum : ∑ i ∈ Finset.Ioc 0 f.natDegree, ‖(f.map (Int.castRingHom ℂ)).coeff i‖ =
      ((1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| : ℤ) : ℝ) := by
    rw [← Finset.insert_right_Ioo hdeg, Finset.sum_insert Finset.right_notMem_Ioo]
    simp [hf.coeff_natDegree, Complex.norm_intCast]
  have key := norm_coeff_zero_le_norm_mul_l1Norm_divX (isRoot_of_mem_roots hz) hz1
  rw [l1Norm_divX, hf.natDegree_map, hsum] at key
  have habs : |(f.coeff 0 : ℝ)| = p := by
    rcases h0 with h0 | h0 <;> simp [h0]
  simpa [Complex.norm_intCast, habs] using key

/-- **Osada's root location** (proof of Prasolov's Theorem 2.2.7, p. 58): if `|a₀| = p` exceeds
`1 + |a₁| + ⋯ + |aₙ₋₁|` for a monic `f ∈ ℤ[X]`, every complex root lies outside the closed unit
disc. -/
theorem Monic.one_lt_norm_of_osada {f : ℤ[X]} (hf : f.Monic) {p : ℕ}
    (h0 : f.coeff 0 = p ∨ f.coeff 0 = -p)
    (h : 1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| < p) :
    ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖ := by
  intro z hz
  by_contra! hz1
  have key := natCast_le_norm_mul_of_mem_roots hf h0 hz hz1
  have hS : (0 : ℝ) ≤ ((1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| : ℤ) : ℝ) := by
    positivity
  have hlt : ((1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| : ℤ) : ℝ) < p := by
    exact_mod_cast h
  linarith [mul_le_of_le_one_left hS hz1]

/-- Under the weak inequality `1 + |a₁| + ⋯ + |aₙ₋₁| ≤ p = |a₀|`, every complex root of a monic
`f ∈ ℤ[X]` lies outside the open unit disc. -/
theorem Monic.one_le_norm_of_osada_of_le {f : ℤ[X]} (hf : f.Monic) {p : ℕ}
    (h0 : f.coeff 0 = p ∨ f.coeff 0 = -p)
    (h : 1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| ≤ p) :
    ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, 1 ≤ ‖z‖ := by
  intro z hz
  by_contra! hz1
  have key := natCast_le_norm_mul_of_mem_roots hf h0 hz hz1.le
  have hS : (0 : ℝ) < ((1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| : ℤ) : ℝ) := by
    positivity
  have hle : ((1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| : ℤ) : ℝ) ≤ p := by
    exact_mod_cast h
  linarith [mul_lt_of_lt_one_left hS hz1]

/-- A factor `g` of positive degree of `f ≠ 0` with `g(0) = ±1` gives a complex root of `f` that
is a root of unity, when all complex roots of `f` have absolute value at least `1`. -/
private lemma exists_pow_eq_one_of_dvd {f g : ℤ[X]} (hf : f ≠ 0) (hgf : g ∣ f)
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

/-- **Osada's criterion with equality** (Prasolov, Theorem 2.2.7(b), p. 58): for a monic
`f ∈ ℤ[X]` with `f(0) = ±p`, `p` prime and `1 + |a₁| + ⋯ + |aₙ₋₁| ≤ p`, `f` is irreducible if no
complex root of `f` is a root of unity. -/
theorem Monic.irreducible_of_osada_of_le {f : ℤ[X]} (hf : f.Monic) {p : ℕ} (hp : p.Prime)
    (h0 : f.coeff 0 = p ∨ f.coeff 0 = -p)
    (h : 1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| ≤ p)
    (hroot : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, ∀ k : ℕ, 0 < k → z ^ k ≠ 1) :
    Irreducible f := by
  have hone := hf.one_le_norm_of_osada_of_le h0 h
  have hnat : (f.coeff 0).natAbs = p := by
    rcases h0 with h0 | h0 <;> simp [h0]
  refine hf.irreducible_iff_natDegree.mpr ⟨?_, fun g k _ _ hgk ↦ ?_⟩
  · rintro rfl
    exact hp.one_lt.ne (by simpa using hnat)
  · by_contra! hdeg
    rw [← hgk, mul_coeff_zero, Int.natAbs_mul] at hnat
    rw [← hnat] at hp
    obtain ⟨q, hqf, hqdeg, hq1⟩ : ∃ q : ℤ[X], q ∣ f ∧ q.natDegree ≠ 0 ∧ IsUnit (q.coeff 0) := by
      rcases Nat.prime_mul_iff.1 hp with ⟨-, hk1⟩ | ⟨-, hg1⟩
      · exact ⟨k, Dvd.intro_left g hgk, hdeg.2, Int.isUnit_iff_natAbs_eq.2 hk1⟩
      · exact ⟨g, Dvd.intro k hgk, hdeg.1, Int.isUnit_iff_natAbs_eq.2 hg1⟩
    obtain ⟨z, hz, n, hn, hzn⟩ := exists_pow_eq_one_of_dvd hf.ne_zero hqf hqdeg hq1 hone
    exact hroot z hz n hn hzn

/-- **Osada's criterion** (Prasolov, Theorem 2.2.7(a), p. 58): a monic `f ∈ ℤ[X]` with
`f(0) = ±p`, `p` prime and `1 + |a₁| + ⋯ + |aₙ₋₁| < p` is irreducible. It follows from
`Polynomial.Monic.irreducible_of_osada_of_le`, since a root of absolute value greater than `1` is
not a root of unity. -/
theorem Monic.irreducible_of_osada {f : ℤ[X]} (hf : f.Monic) {p : ℕ} (hp : p.Prime)
    (h0 : f.coeff 0 = p ∨ f.coeff 0 = -p)
    (h : 1 + ∑ i ∈ Finset.Ioo 0 f.natDegree, |f.coeff i| < p) : Irreducible f := by
  refine hf.irreducible_of_osada_of_le hp h0 h.le fun z hz k hk hzk ↦ ?_
  have h2 : ‖z‖ ^ k = 1 := by rw [← norm_pow, hzk, norm_one]
  exact (one_lt_pow₀ (hf.one_lt_norm_of_osada h0 h z hz) hk.ne').ne' h2

end Polynomial
