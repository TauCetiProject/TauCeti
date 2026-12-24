/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MkOfDetNeZero
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Binary cubic forms with a repeated factor

A binary cubic form `f = a u³ + b u² v + c u v² + d v³` is divisible by `v²` exactly when
`a = b = 0` (`Cubic.X_one_sq_dvd_homogenize_toPoly_iff`): the point `(1 : 0)` of the projective line
is then a multiple zero of `f`. Over a field `K`, a nonzero form has a repeated irreducible factor,
that is the splitting symbol `(1²1)` or `(1³)`, exactly when some translate under the twisted action
of `GL₂(K)` has `a = b = 0` (`Cubic.exists_smul_a_eq_zero_and_smul_b_eq_zero_iff`): a repeated
factor has degree one, since its square divides a form of degree three, so it vanishes at a point
of `ℙ¹(K)`, and a matrix moving this point to `(1 : 0)` turns the factor into a multiple of `v`.
The multiple zero is unique: when `a = b = 0` for a nonzero `f`, the translates by `g` with
`a = b = 0` are exactly those with `g₀₁ = 0`, the matrices fixing `(1 : 0)`
(`Cubic.smul_a_eq_zero_and_smul_b_eq_zero_iff`).

Davenport and Heilbronn decide the maximality at `p` of the cubic ring of an integral form whose
reduction modulo `p` has the symbol `(1²1)` or `(1³)` after moving its multiple zero to `(1 : 0)`;
these statements put a form in that position, and say that the position is unique up to the
stabilizer of `(1 : 0)`.

## Main results

* `Cubic.X_one_sq_dvd_homogenize_toPoly_iff`: `v² ∣ f` exactly when `a = b = 0`.
* `Cubic.splittingSymbol_eq_or_of_a_eq_zero_of_b_eq_zero`: a nonzero form with `a = b = 0` has
  the splitting symbol `(1²1)` or `(1³)`.
* `Cubic.exists_smul_a_eq_zero_and_smul_b_eq_zero_iff`: a nonzero form has the splitting symbol
  `(1²1)` or `(1³)` exactly when some `GL₂(K)`-translate has `a = b = 0`.
* `Cubic.smul_a_eq_zero_and_smul_b_eq_zero_iff`: for a nonzero form with `a = b = 0`, the
  translate by `g` has `a = b = 0` exactly when `g₀₁ = 0`.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. **193** (2013), 439–499, proof of Lemma 18.
-/

public section

open MvPolynomial Matrix

namespace Cubic

/-- The square of the second variable divides the binary cubic form `a u³ + b u² v + c u v² + d v³`
exactly when `a = b = 0`; the form is then `v² (c u + d v)`. -/
theorem X_one_sq_dvd_homogenize_toPoly_iff {R : Type*} [CommSemiring R] {P : Cubic R} :
    X 1 ^ 2 ∣ P.toPoly.homogenize 3 ↔ P.a = 0 ∧ P.b = 0 := by
  constructor
  · -- Dehomogenize at `u = 1`: `X²` divides `a + b X + c X² + d X³`.
    intro h
    have h' := map_dvd (aeval ![(1 : Polynomial R), Polynomial.X]) h
    simp only [homogenize_toPoly, map_pow, map_add, map_mul, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq, one_pow,
      mul_one] at h'
    rw [Polynomial.X_pow_dvd_iff] at h'
    exact ⟨by simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X] using h' 0 (by norm_num),
      by simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X] using h' 1 (by norm_num)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨C P.c * X 0 + C P.d * X 1, by rw [homogenize_toPoly, ha, hb]; simp only [map_zero]; ring⟩

variable {K : Type*} [Field K]

/-- **Forms with a multiple zero at `(1 : 0)`.** A nonzero binary cubic form with `a = b = 0`,
that is `v² (c u + d v)`, has the splitting symbol `(1²1)` or `(1³)`. -/
theorem splittingSymbol_eq_or_of_a_eq_zero_of_b_eq_zero {P : Cubic K} (hP : P ≠ 0)
    (ha : P.a = 0) (hb : P.b = 0) :
    P.splittingSymbol = {(1, 2), (1, 1)} ∨ P.splittingSymbol = {(1, 3)} := by
  have hF : P.toPoly.homogenize 3 ≠ 0 := homogenize_toPoly_eq_zero_iff.not.mpr hP
  have hX : Irreducible (X 1 : MvPolynomial (Fin 2) K) := prime_X.irreducible
  have hdvd := X_one_sq_dvd_homogenize_toPoly_iff.mpr ⟨ha, hb⟩
  -- `v` is an irreducible factor of multiplicity at least two.
  have hmul : 2 ≤ multiplicity (X 1) (P.toPoly.homogenize 3) :=
    (FiniteMultiplicity.of_not_isUnit hX.not_isUnit hF).le_multiplicity_of_pow_dvd hdvd
  have hmem : ((X 1 : MvPolynomial (Fin 2) K).totalDegree,
      multiplicity (X 1) (P.toPoly.homogenize 3)) ∈ P.splittingSymbol :=
    splittingSymbol_eq_factorizationType P ▸
      (mem_factorizationType_iff hF).mpr ⟨_, hX, (dvd_pow_self _ two_ne_zero).trans hdvd, rfl⟩
  rcases splittingSymbol_eq_or hP with h | h | h | h | h
  · simp only [h, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      or_self, Prod.ext_iff] at hmem
    omega
  · simp only [h, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Prod.ext_iff] at hmem
    omega
  · simp only [h, Multiset.mem_singleton, Prod.ext_iff] at hmem
    omega
  · exact Or.inl h
  · exact Or.inr h

/-- Over a field, a nonzero row vector `(u, w)` is the first row of an invertible matrix. -/
private theorem exists_eq_and_eq_of_ne_zero {u w : K} (h : u ≠ 0 ∨ w ≠ 0) :
    ∃ g : GL (Fin 2) K, g 0 0 = u ∧ g 0 1 = w := by
  by_cases hu : u = 0
  · have hw : w ≠ 0 := h.resolve_left (not_not.mpr hu)
    exact ⟨GeneralLinearGroup.mkOfDetNeZero !![u, w; 1, 0] (by simp [det_fin_two, hw]),
      rfl, rfl⟩
  · exact ⟨GeneralLinearGroup.mkOfDetNeZero !![u, w; 0, 1] (by simp [det_fin_two, hu]),
      rfl, rfl⟩

/-- A form with the splitting symbol `(1²1)` or `(1³)` has a repeated linear factor; moving its
zero to `(1 : 0)` gives a translate with `a = b = 0`. -/
private theorem exists_smul_a_eq_zero_and_smul_b_eq_zero_of_splittingSymbol {P : Cubic K}
    (h : P.splittingSymbol = {(1, 2), (1, 1)} ∨ P.splittingSymbol = {(1, 3)}) :
    ∃ g : GL (Fin 2) K, (g • P).a = 0 ∧ (g • P).b = 0 := by
  have hP : P ≠ 0 := by
    rintro rfl
    rcases h with h | h <;> simp at h
  have hF : P.toPoly.homogenize 3 ≠ 0 := homogenize_toPoly_eq_zero_iff.not.mpr hP
  -- An irreducible factor `q` of degree one with `q² ∣ f`.
  obtain ⟨x, hx, hx1, hx2⟩ : ∃ x ∈ P.splittingSymbol, x.1 = 1 ∧ 2 ≤ x.2 := by
    rcases h with h | h <;> rw [h] <;> simp
  rw [splittingSymbol_eq_factorizationType] at hx
  obtain ⟨q, hq, hqF, hqx⟩ := (mem_factorizationType_iff hF).mp hx
  simp only [Prod.ext_iff] at hqx
  obtain ⟨s, hs⟩ : q ^ 2 ∣ P.toPoly.homogenize 3 :=
    pow_dvd_of_le_multiplicity (hqx.2.symm ▸ hx2)
  -- A factor of a binary form is a binary form, so `q = c₀ u + c₁ v`.
  have hqhom : q.IsHomogeneous 1 := by
    obtain ⟨r, hr⟩ := hqF
    have hFr := Polynomial.isHomogeneous_homogenize (n := 3) P.toPoly
    rw [hr] at hFr
    have hq₁ := hFr.of_mul_left (right_ne_zero_of_mul (hr ▸ hF))
    rwa [hqx.1, hx1] at hq₁
  have hspan : q ∈ Submodule.span K (Set.range (X : Fin 2 → MvPolynomial (Fin 2) K)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hqhom
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hspan
  rw [Fin.sum_univ_two] at hc
  have hc0 : c 1 ≠ 0 ∨ -c 0 ≠ 0 := by
    by_contra! h0
    rw [neg_eq_zero] at h0
    exact hq.ne_zero (by rw [← hc, h0.1, h0.2, zero_smul, zero_smul, add_zero])
  -- Move the zero `(c₁ : -c₀)` of `q` to `(1 : 0)`; then `q` becomes a multiple of `v`.
  obtain ⟨g, hg0, hg1⟩ := exists_eq_and_eq_of_ne_zero hc0
  refine ⟨g, X_one_sq_dvd_homogenize_toPoly_iff.mp ?_⟩
  have hq' : linearSubst (g : Matrix (Fin 2) (Fin 2) K)ᵀ q =
      C (c 0 * g 1 0 + c 1 * g 1 1) * X 1 := by
    rw [← hc]
    simp only [smul_eq_C_mul, map_add, map_mul, algHom_C, algebraMap_eq, linearSubst_X,
      Fin.sum_univ_two, transpose_apply, hg0, hg1, map_neg]
    ring
  rw [homogenize_toPoly_smul, hs, map_mul, map_pow, hq', mul_pow]
  exact ⟨C (↑(GeneralLinearGroup.det g)⁻¹ : K) * C (c 0 * g 1 0 + c 1 * g 1 1) ^ 2 *
    linearSubst (g : Matrix (Fin 2) (Fin 2) K)ᵀ s, by ring⟩

/-- **Forms with a repeated factor.** A nonzero binary cubic form over a field has the splitting
symbol `(1²1)` or `(1³)` exactly when some translate under the twisted action of `GL₂(K)` has
`a = b = 0`, that is a multiple zero at `(1 : 0)`. -/
theorem exists_smul_a_eq_zero_and_smul_b_eq_zero_iff {P : Cubic K} (hP : P ≠ 0) :
    (∃ g : GL (Fin 2) K, (g • P).a = 0 ∧ (g • P).b = 0) ↔
      P.splittingSymbol = {(1, 2), (1, 1)} ∨ P.splittingSymbol = {(1, 3)} := by
  refine ⟨fun ⟨g, ha, hb⟩ ↦ ?_, exists_smul_a_eq_zero_and_smul_b_eq_zero_of_splittingSymbol⟩
  rw [← splittingSymbol_smul g]
  exact splittingSymbol_eq_or_of_a_eq_zero_of_b_eq_zero ((smul_eq_zero_iff g).not.mpr hP) ha hb

/-- **Uniqueness of the multiple zero.** For a nonzero form `v² (c u + d v)`, the translate by
`g` again has `a = b = 0` exactly when `g₀₁ = 0`, that is when `g` fixes the point `(1 : 0)`. -/
theorem smul_a_eq_zero_and_smul_b_eq_zero_iff {P : Cubic K} (hP : P ≠ 0) (ha : P.a = 0)
    (hb : P.b = 0) (g : GL (Fin 2) K) : (g • P).a = 0 ∧ (g • P).b = 0 ↔ g 0 1 = 0 := by
  have hdet : (↑(GeneralLinearGroup.det g)⁻¹ : K) ≠ 0 := Units.ne_zero _
  refine ⟨fun ⟨h₁, h₂⟩ ↦ by_contra fun h01 ↦ hP ?_, fun h01 ↦ ?_⟩
  · simp only [smul_a, smul_b, ha, hb, zero_mul, zero_add, mul_eq_zero, hdet,
      false_or] at h₁ h₂
    -- `g` kills the vector `(c, d)`, so `c = d = 0` since `det g ≠ 0`.
    have e₁ : P.c * g 0 0 + P.d * g 0 1 = 0 := by
      have : g 0 1 ^ 2 * (P.c * g 0 0 + P.d * g 0 1) = 0 := by linear_combination h₁
      simpa [h01] using this
    have e₂ : P.c * g 1 0 + P.d * g 1 1 = 0 := by
      have : g 0 1 ^ 2 * (P.c * g 1 0 + P.d * g 1 1) = 0 := by
        linear_combination h₂ - 2 * g 0 1 * g 1 1 * e₁
      simpa [h01] using this
    have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
      rw [← det_fin_two]
      exact g.det_ne_zero
    have hc : P.c = 0 := by
      have : P.c * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 0 := by
        linear_combination g 1 1 * e₁ - g 0 1 * e₂
      simpa [hg] using this
    have hd : P.d = 0 := by
      have : P.d * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 0 := by
        linear_combination g 0 0 * e₂ - g 1 0 * e₁
      simpa [hg] using this
    exact Cubic.ext ha hb hc hd
  · simp [ha, hb, h01]

end Cubic
