/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# The `φ`-adic expansion of a polynomial and the coefficient valuation

Let `φ` be a monic polynomial of positive degree `m` over a commutative ring. Every polynomial
`f` is a finite sum `f = ∑ aᵢ * φ ^ i` with `deg aᵢ < m`, and the coefficients are unique. They
are computed by repeated division with remainder: `aᵢ = (f /ₘ φ ^ i) %ₘ φ`, which is
`phiExpansion φ f i`. Dividing by `φ ^ i` and then by `φ` is dividing by `φ ^ (i + 1)`
(`Polynomial.divByMonic_divByMonic`), so `f /ₘ φ ^ i = aᵢ + φ * (f /ₘ φ ^ (i + 1))`, and
induction gives `f = ∑_{i < n} aᵢ * φ ^ i + φ ^ n * (f /ₘ φ ^ n)` for every `n`. The quotient
`f /ₘ φ ^ n` vanishes once `n * m > deg f`, which gives the reconstruction and the vanishing of
the coefficients beyond `deg f / m`. For uniqueness, the remainder and the quotient of
`a + φ * g` by `φ` are `a` and `g` when `deg a < m`.

For `a ∈ ℤ[X]`, `coefficientValuation p a` is the least `padicValInt p` of a nonzero coefficient
of `a`, and `⊤` for `a = 0`; for prime `p` this is the Gauss valuation. The zero coefficients are
left out, so the junk value `padicValInt p 0 = 0` never enters the minimum. For `p ≠ 1`, `p ^ N`
divides every coefficient of `a` exactly when `N ≤ coefficientValuation p a`.

## Main definitions

* `TauCeti.Computational.phiExpansion`: the `i`-th coefficient of `f` in base `φ`.
* `TauCeti.Computational.coefficientValuation`: the least `padicValInt p` of a nonzero coefficient
  of an integer polynomial; for prime `p`, its Gauss valuation.

## Main results

* `TauCeti.Computational.phiExpansion_zero`, `TauCeti.Computational.phiExpansion_succ`: the
  coefficient of index `0` is `f %ₘ φ`, and the coefficient of index `i + 1` is the coefficient of
  index `i` of `f /ₘ φ`.
* `TauCeti.Computational.sum_phiExpansion_mul_pow`: the reconstruction
  `∑_{i ≤ deg f / deg φ} phiExpansion φ f i * φ ^ i = f`.
* `TauCeti.Computational.degree_phiExpansion_lt`,
  `TauCeti.Computational.natDegree_phiExpansion_lt`: the coefficients have degree below `deg φ`.
* `TauCeti.Computational.phiExpansion_eq_zero_of_lt`: the coefficients beyond `deg f / deg φ`
  vanish.
* `TauCeti.Computational.phiExpansion_sum_mul_pow`: uniqueness of the expansion.
* `TauCeti.Computational.phiExpansion_X`: for `φ = X` the coefficients are `C (f.coeff i)`.
* `TauCeti.Computational.phiExpansion_comp`,
  `TauCeti.Computational.eq_comp_iff_phiExpansion_eq`: `f = g.comp φ` exactly when the
  coefficients of `f` in base `φ` are the constants `C (g.coeff i)`.
* `TauCeti.Computational.le_coefficientValuation_iff`: `N ≤ coefficientValuation p a` exactly
  when `p ^ N` divides every coefficient of `a`.
* `TauCeti.Computational.coefficientValuation_eq_iff`: `coefficientValuation p a = N` exactly
  when `p ^ N` divides every coefficient of `a` and `p ^ (N + 1)` does not divide some coefficient.
* `TauCeti.Computational.coefficientValuation_C_eq`: `C c` has coefficient valuation `N` when
  `p ^ N` divides `c` and `p ^ (N + 1)` does not.
* `TauCeti.Computational.coefficientValuation_le`: a nonzero coefficient bounds the coefficient
  valuation from above.
* `TauCeti.Computational.coefficientValuation_C`,
  `TauCeti.Computational.coefficientValuation_intCast`: a nonzero constant `c` has coefficient
  valuation `padicValInt p c`.
* `TauCeti.Computational.coefficientValuation_eq_top_iff`: the coefficient valuation is `⊤` only
  for `a = 0`.

The file ends with computed checks: over `ℤ`, `X ^ 2 = 1 + 2 (X - 1) + (X - 1) ^ 2`, `3 X + 9`
has `3`-adic coefficient valuation `1`, and `X ^ 2` has coefficient valuation `0`.

## References

* J. Guàrdia, J. Montes and E. Nart, *Newton polygons of higher order in algebraic number
  theory*, arXiv:0807.2620v2, §1.2, Definition 1.6, p. 7.
-/

public section

open Polynomial Finset

namespace TauCeti.Computational

variable {R : Type*} [CommRing R] {φ : R[X]}

/-- The `i`-th coefficient of `f` in base `φ`: `(f /ₘ φ ^ i) %ₘ φ`. -/
noncomputable def phiExpansion (φ f : R[X]) (i : ℕ) : R[X] :=
  (f /ₘ φ ^ i) %ₘ φ

/-- The least `padicValInt p` of a nonzero coefficient of `a`, and `⊤` for the zero polynomial.
For prime `p` this is the Gauss valuation of `a`. -/
noncomputable def coefficientValuation (p : ℕ) (a : ℤ[X]) : WithTop ℕ :=
  a.support.inf fun i => ((padicValInt p (a.coeff i) : ℕ) : WithTop ℕ)

theorem phiExpansion_def (φ f : R[X]) (i : ℕ) : phiExpansion φ f i = (f /ₘ φ ^ i) %ₘ φ :=
  (rfl)

theorem coefficientValuation_def (p : ℕ) (a : ℤ[X]) :
    coefficientValuation p a =
      a.support.inf fun i => ((padicValInt p (a.coeff i) : ℕ) : WithTop ℕ) :=
  (rfl)

/-- Every coefficient of the expansion of `0` is `0`. -/
@[simp]
theorem phiExpansion_zero_poly (φ : R[X]) (i : ℕ) : phiExpansion φ 0 i = 0 := by
  simp [phiExpansion_def]

/-- The coefficient of index `0` of `f` in base `φ` is the remainder `f %ₘ φ`. -/
@[simp]
theorem phiExpansion_zero (φ f : R[X]) : phiExpansion φ f 0 = f %ₘ φ := by
  rw [phiExpansion_def, pow_zero, divByMonic_one]

/-- The `(i + 1)`-st coefficient of `f` in base `φ` is the `i`-th coefficient of `f /ₘ φ`. -/
theorem phiExpansion_succ (hφ : φ.Monic) (f : R[X]) (i : ℕ) :
    phiExpansion φ f (i + 1) = phiExpansion φ (f /ₘ φ) i := by
  rw [phiExpansion_def, phiExpansion_def, divByMonic_divByMonic hφ, ← pow_succ']

/-- After `n` steps of the expansion, `f` is the partial sum of the first `n` terms plus
`φ ^ n * (f /ₘ φ ^ n)`. -/
theorem sum_phiExpansion_mul_pow_add (hφ : φ.Monic) (f : R[X]) (n : ℕ) :
    ∑ i ∈ range n, phiExpansion φ f i * φ ^ i + φ ^ n * (f /ₘ φ ^ n) = f := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [← ih, ← modByMonic_add_div (f /ₘ φ ^ n) φ,
      divByMonic_divByMonic (hφ.pow n), ← pow_succ]
    rw [sum_range_succ, phiExpansion_def]
    ring

/-- **Reconstruction.** For `φ` monic of positive degree, `f` is the sum of its coefficients in
base `φ` times the powers of `φ`, up to the index `f.natDegree / φ.natDegree`. -/
theorem sum_phiExpansion_mul_pow (hφ : φ.Monic) (hm : 0 < φ.natDegree) (f : R[X]) :
    ∑ i ∈ range (f.natDegree / φ.natDegree + 1), phiExpansion φ f i * φ ^ i = f := by
  have h := sum_phiExpansion_mul_pow_add hφ f (f.natDegree / φ.natDegree + 1)
  rwa [hφ.divByMonic_pow_eq_zero_of_div_lt hm (Nat.lt_succ_self _), mul_zero, add_zero] at h

/-- Every coefficient in base a monic `φ` has degree below the degree of `φ`. -/
theorem degree_phiExpansion_lt [Nontrivial R] (hφ : φ.Monic) (f : R[X]) (i : ℕ) :
    (phiExpansion φ f i).degree < φ.degree :=
  degree_modByMonic_lt _ hφ

/-- For `φ` monic of positive degree, every coefficient in base `φ` has `natDegree` below
`φ.natDegree`. -/
theorem natDegree_phiExpansion_lt (hφ : φ.Monic) (hm : 0 < φ.natDegree) (f : R[X]) (i : ℕ) :
    (phiExpansion φ f i).natDegree < φ.natDegree :=
  natDegree_modByMonic_lt _ hφ fun h ↦ by simp [h] at hm

/-- The coefficients of `f` in base a monic `φ` vanish beyond the index
`f.natDegree / φ.natDegree`. -/
theorem phiExpansion_eq_zero_of_lt (hφ : φ.Monic) {f : R[X]} {i : ℕ}
    (hi : f.natDegree / φ.natDegree < i) : phiExpansion φ f i = 0 := by
  nontriviality R
  rcases Nat.eq_zero_or_pos φ.natDegree with hm | hm
  · simp [phiExpansion_def, eq_one_of_monic_natDegree_zero hφ hm]
  rw [phiExpansion_def, hφ.divByMonic_pow_eq_zero_of_div_lt hm hi, zero_modByMonic]

/-- **Uniqueness.** If `a j` has degree below the degree of a monic `φ` for every `j < n`, then
for `i < n` the `i`-th coefficient of `∑ j ∈ range n, a j * φ ^ j` in base `φ` is `a i`. -/
theorem phiExpansion_sum_mul_pow (hφ : φ.Monic) {a : ℕ → R[X]} {n : ℕ}
    (ha : ∀ j < n, (a j).degree < φ.degree) {i : ℕ} (hi : i < n) :
    phiExpansion φ (∑ j ∈ range n, a j * φ ^ j) i = a i := by
  nontriviality R
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have hsum : ∑ j ∈ range (n + 1), a j * φ ^ j = φ * ∑ j ∈ range n, a (j + 1) * φ ^ j + a 0 := by
      rw [sum_range_succ', mul_sum, pow_zero, mul_one]
      exact congrArg (· + a 0) (sum_congr rfl fun j _ ↦ by ring)
    rw [hsum]
    rcases i with _ | i
    · rw [phiExpansion_zero, hφ.modByMonic_mul_add, (modByMonic_eq_self_iff hφ).2 (ha 0 (by omega))]
    · rw [phiExpansion_succ hφ, hφ.divByMonic_mul_add,
        (divByMonic_eq_zero_iff hφ).2 (ha 0 (by omega)), add_zero]
      exact ih (a := fun j ↦ a (j + 1)) (fun j hj ↦ ha (j + 1) (by omega)) (by omega)

/-- In base `X`, the coefficients of `f` are the constant polynomials `C (f.coeff i)`. -/
@[simp]
theorem phiExpansion_X (f : R[X]) (i : ℕ) : phiExpansion X f i = C (f.coeff i) := by
  nontriviality R
  have h := phiExpansion_sum_mul_pow monic_X (a := fun j ↦ C (f.coeff j))
    (n := f.natDegree + i + 1) (i := i) (fun j _ ↦ degree_C_le.trans_lt (by simp)) (by omega)
  rwa [← as_sum_range_C_mul_X_pow' f (by omega)] at h

/-- For `φ` monic of positive degree, the coefficients of `g.comp φ` in base `φ` are the constant
polynomials `C (g.coeff i)`. -/
theorem phiExpansion_comp (hφ : φ.Monic) (hm : 0 < φ.natDegree) (g : R[X]) (i : ℕ) :
    phiExpansion φ (g.comp φ) i = C (g.coeff i) := by
  have h := phiExpansion_sum_mul_pow hφ (a := fun j ↦ C (g.coeff j)) (n := g.natDegree + i + 1)
    (fun j _ ↦ degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hm)) (by omega : i < _)
  rwa [← eval₂_eq_sum_range' C (by omega : g.natDegree < g.natDegree + i + 1), ← comp] at h

/-- **Reading off the left component of a composite.** For `φ` monic of positive degree,
`f = g.comp φ` exactly when the `i`-th coefficient of `f` in base `φ` is the constant
`C (g.coeff i)` for every `i`. -/
theorem eq_comp_iff_phiExpansion_eq (hφ : φ.Monic) (hm : 0 < φ.natDegree) (f g : R[X]) :
    f = g.comp φ ↔ ∀ i, phiExpansion φ f i = C (g.coeff i) := by
  refine ⟨fun hf i ↦ hf ▸ phiExpansion_comp hφ hm g i, fun H ↦ ?_⟩
  have hg : g.natDegree < f.natDegree / φ.natDegree + 1 := Nat.lt_succ_of_le <|
    natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦
      C_eq_zero.1 ((H i).symm.trans (phiExpansion_eq_zero_of_lt hφ hi))
  rw [comp, eval₂_eq_sum_range' C hg]
  exact (sum_phiExpansion_mul_pow hφ hm f).symm.trans (by simp only [H])

/-- The coefficient valuation of `0` is `⊤`. -/
@[simp]
theorem coefficientValuation_zero (p : ℕ) : coefficientValuation p 0 = ⊤ := by
  simp [coefficientValuation_def]

/-- The coefficient valuation is `⊤` only for the zero polynomial. -/
@[simp]
theorem coefficientValuation_eq_top_iff {p : ℕ} {a : ℤ[X]} :
    coefficientValuation p a = ⊤ ↔ a = 0 := by
  rw [coefficientValuation_def, Finset.inf_eq_top_iff, ← support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]
  simp

/-- A nonzero coefficient of `a` bounds the coefficient valuation of `a` from above. -/
theorem coefficientValuation_le {p : ℕ} {a : ℤ[X]} {i : ℕ} (h : a.coeff i ≠ 0) :
    coefficientValuation p a ≤ padicValInt p (a.coeff i) := by
  rw [coefficientValuation_def]
  exact Finset.inf_le (mem_support_iff.2 h)

/-- The coefficient valuation of a nonzero constant `c` is `padicValInt p c`. -/
theorem coefficientValuation_C (p : ℕ) {c : ℤ} (hc : c ≠ 0) :
    coefficientValuation p (C c) = padicValInt p c := by
  rw [coefficientValuation_def, support_C hc, Finset.inf_singleton, coeff_C_zero]

/-- The coefficient valuation of a nonzero integer `c`, as a constant polynomial, is
`padicValInt p c`. This is the simp normal form of `coefficientValuation_C`, since `simp` rewrites
`C c` to `(c : ℤ[X])`. -/
@[simp]
theorem coefficientValuation_intCast (p : ℕ) {c : ℤ} (hc : c ≠ 0) :
    coefficientValuation p (c : ℤ[X]) = padicValInt p c := by
  rw [← eq_intCast C c, coefficientValuation_C p hc]

/-- For `p ≠ 1`, `N` is at most the coefficient valuation of `a` exactly when `p ^ N` divides
every coefficient of `a`. -/
theorem le_coefficientValuation_iff {p : ℕ} (hp : p ≠ 1) {N : ℕ} {a : ℤ[X]} :
    (N : WithTop ℕ) ≤ coefficientValuation p a ↔ ∀ i, (p : ℤ) ^ N ∣ a.coeff i := by
  simp only [coefficientValuation_def, Finset.le_inf_iff, mem_support_iff, Nat.cast_le]
  refine forall_congr' fun i ↦ ?_
  rw [padicValInt_dvd_iff_of_ne_one hp]
  tauto

/-- For `p ≠ 1`, the coefficient valuation of `a` is `N` exactly when `p ^ N` divides every
coefficient of `a` and `p ^ (N + 1)` does not divide some coefficient of `a`. -/
theorem coefficientValuation_eq_iff {p : ℕ} (hp : p ≠ 1) {N : ℕ} {a : ℤ[X]} :
    coefficientValuation p a = N ↔
      (∀ i, (p : ℤ) ^ N ∣ a.coeff i) ∧ ∃ i, ¬(p : ℤ) ^ (N + 1) ∣ a.coeff i := by
  have hsucc := le_coefficientValuation_iff hp (N := N + 1) (a := a)
  rw [← le_coefficientValuation_iff hp]
  constructor
  · intro h
    refine ⟨h.ge, ?_⟩
    by_contra! h'
    have h1 := hsucc.2 h'
    rw [h, Nat.cast_le] at h1
    omega
  · rintro ⟨h1, i, hi⟩
    refine le_antisymm (not_lt.1 fun h ↦ ?_) h1
    rw [Nat.cast_add, Nat.cast_one] at hsucc
    exact hi (hsucc.1 (ENat.natCast_add_one_le_iff.2 h) i)

/-- If `p ^ N` divides `c` and `p ^ (N + 1)` does not, then the constant `C c` has coefficient
valuation `N`. -/
theorem coefficientValuation_C_eq {p : ℕ} {c : ℤ} {N : ℕ} (h1 : (p : ℤ) ^ N ∣ c)
    (h2 : ¬(p : ℤ) ^ (N + 1) ∣ c) : coefficientValuation p (C c) = N := by
  rcases eq_or_ne p 1 with rfl | hp
  · simp at h2
  refine (coefficientValuation_eq_iff hp).2 ⟨fun i ↦ ?_, 0, by simpa using h2⟩
  rw [coeff_C]
  split_ifs
  · simpa using h1
  · exact dvd_zero _

example : phiExpansion (X - 1) (X ^ 2 : ℤ[X]) 0 = 1 ∧ phiExpansion (X - 1) (X ^ 2 : ℤ[X]) 1 = 2 ∧
    phiExpansion (X - 1) (X ^ 2 : ℤ[X]) 2 = 1 := by
  have hφ : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have hdeg : (X - 1 : ℤ[X]).degree = 1 := by simpa using degree_X_sub_C (1 : ℤ)
  have ha : ∀ j < 3, (C (Nat.choose 2 j : ℤ)).degree < (X - 1 : ℤ[X]).degree :=
    fun _ _ ↦ degree_C_le.trans_lt (by rw [hdeg]; exact zero_lt_one)
  have hsum : ∑ j ∈ range 3, C (Nat.choose 2 j : ℤ) * (X - 1) ^ j = (X ^ 2 : ℤ[X]) := by
    simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat]
    ring
  have h (i : ℕ) (hi : i < 3) := phiExpansion_sum_mul_pow hφ ha hi
  simp only [hsum] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa using h 0 (by norm_num)
  · simpa using h 1 (by norm_num)
  · simpa using h 2 (by norm_num)

example : coefficientValuation 3 (C 3 * X + C 9) = 1 := by
  have h1 : ((1 : ℕ) : WithTop ℕ) ≤ coefficientValuation 3 (C 3 * X + C 9) := by
    rw [le_coefficientValuation_iff (by norm_num)]
    intro i
    rcases i with _ | _ | i <;> simp
  have h2 : ¬ ((2 : ℕ) : WithTop ℕ) ≤ coefficientValuation 3 (C 3 * X + C 9) := by
    rw [le_coefficientValuation_iff (by norm_num)]
    intro h
    have := h 1
    norm_num [coeff_C] at this
  generalize coefficientValuation 3 (C 3 * X + C 9) = v at h1 h2
  induction v using WithTop.recTopCoe with
  | top => simp at h2
  | coe v =>
    have h1' : 1 ≤ v := WithTop.coe_le_coe.1 h1
    have h2' : ¬ 2 ≤ v := fun h ↦ h2 (WithTop.coe_le_coe.2 h)
    obtain rfl : v = 1 := by omega
    exact WithTop.coe_one

example (p : ℕ) : coefficientValuation p (X ^ 2) = 0 := by
  have h := coefficientValuation_le (p := p) (a := (X ^ 2 : ℤ[X])) (i := 2) (by simp)
  rw [coeff_X_pow_self, padicValInt.one, Nat.cast_zero] at h
  exact le_antisymm h zero_le

end TauCeti.Computational
