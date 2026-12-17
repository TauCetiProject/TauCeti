/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Algebra.Polynomial.NormalDecomposition
public import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.Polynomial.Identities
import TauCeti.NumberTheory.Computational.Phi.Expansion

/-!
# The Kozen–Landau procedure

Let `R` be a commutative ring and let `r` be a natural number that is a unit in `R`. The procedure
of Kozen and Landau decides whether a polynomial `f` over `R` has a normal decomposition `f = g ∘ h`
with left degree `r`, and finds it. With `s = deg f / r`, the reversal of `h` is the `r`-th root of
the reversal of `f` modulo `X ^ s`, which is computed one coefficient at a time, and the
coefficients of `g` are the constant terms of the coefficients of `f` in base `h`
(`TauCeti.Computational.phiExpansion`).
The candidate `(g, h)` is returned if it is a normal decomposition of `f`.

## Main definitions

* `Polynomial.powRootApprox u r j`: the `r`-th root of `u` with constant term `1` modulo
  `X ^ (j + 1)`.
* `Polynomial.kozenLandau f r`: the procedure.

## Main results

* `Polynomial.powRootApprox_spec`: correctness of the root.
* `Polynomial.kozenLandau_eq_some_iff`: `kozenLandau f r = some (g, h)` exactly when `f = g ∘ h` is
  a normal decomposition with left degree `r`.
* `Polynomial.kozenLandau_eq_none_iff`: failure means that there is no normal decomposition.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, Exercise 20.3 (iv), p. 581, and Algorithm 20.4, p. 582.

Adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/Composition/Decomposition.lean`.
-/

public section

open TauCeti.Computational (phiExpansion eq_comp_iff_phiExpansion_eq)

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The `r`-th root of `u` with constant term `1` modulo `X ^ (j + 1)`, computed coefficient by
coefficient: the coefficient of `X ^ (j + 1)` is `r⁻¹` times the difference of the coefficients of
`u` and of the `r`-th power of the previous approximation. -/
noncomputable def powRootApprox (u : R[X]) (r : ℕ) : ℕ → R[X]
  | 0 => 1
  | j + 1 =>
    powRootApprox u r j + C (Ring.inverse (r : R) *
      (u.coeff (j + 1) - (powRootApprox u r j ^ r).coeff (j + 1))) * X ^ (j + 1)

/-- The approximation of the `r`-th root starts at `1`. -/
@[simp]
theorem powRootApprox_zero (u : R[X]) (r : ℕ) : powRootApprox u r 0 = 1 := by
  rw [powRootApprox]

/-- The recursion step of `powRootApprox`. -/
theorem powRootApprox_succ (u : R[X]) (r j : ℕ) :
    powRootApprox u r (j + 1) = powRootApprox u r j + C (Ring.inverse (r : R) *
      (u.coeff (j + 1) - (powRootApprox u r j ^ r).coeff (j + 1))) * X ^ (j + 1) := by
  rw [powRootApprox]

/-- The approximation `powRootApprox u r j` has degree at most `j`. -/
theorem natDegree_powRootApprox_le (u : R[X]) (r j : ℕ) : (powRootApprox u r j).natDegree ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [powRootApprox_succ]
    exact natDegree_add_le_of_degree_le (ih.trans j.le_succ) (natDegree_C_mul_X_pow_le _ _)

/-- The approximation `powRootApprox u r j` has constant term `1`. -/
@[simp]
theorem coeff_zero_powRootApprox (u : R[X]) (r j : ℕ) : (powRootApprox u r j).coeff 0 = 1 := by
  induction j with
  | zero => simp
  | succ j ih => simp [powRootApprox_succ, ih]

/-- **The `r`-th root modulo `X ^ (j + 1)`**: if `r` is a unit and `u(0) = 1`, then
`powRootApprox u r j` has degree at most `j`, constant term `1`, and its `r`-th power is congruent
to `u` modulo `X ^ (j + 1)`. -/
theorem powRootApprox_spec {u : R[X]} {r : ℕ} (hr : IsUnit (r : R)) (hu : u.coeff 0 = 1) (j : ℕ) :
    (powRootApprox u r j).natDegree ≤ j ∧ (powRootApprox u r j).coeff 0 = 1 ∧
      X ^ (j + 1) ∣ powRootApprox u r j ^ r - u := by
  refine ⟨natDegree_powRootApprox_le u r j, coeff_zero_powRootApprox u r j, ?_⟩
  induction j with
  | zero => simp [X_dvd_iff, hu]
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    rw [powRootApprox_succ]
    have hk0 := coeff_zero_powRootApprox u r j
    set k := powRootApprox u r j
    set c := Ring.inverse (r : R) * (u.coeff (j + 1) - (k ^ r).coeff (j + 1)) with hc
    have hw0 : w.coeff 0 + r * c = 0 := by
      have hcoeff := congrArg (fun p ↦ p.coeff (j + 1)) hw
      simp only [coeff_sub, coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at hcoeff
      rw [hc, ← mul_assoc, Ring.mul_inverse_cancel _ hr, one_mul, ← hcoeff]
      ring
    obtain ⟨z, hz⟩ := add_pow_expansion k (C c * X ^ (j + 1)) r
    have hfac : (k + C c * X ^ (j + 1)) ^ r - u =
        X ^ (j + 1) * (w + (r : R[X]) * k ^ (r - 1) * C c + z * C c ^ 2 * X ^ (j + 1)) := by
      rw [hz]
      linear_combination hw
    rw [hfac, pow_succ X (j + 1)]
    refine mul_dvd_mul_left _ (X_dvd_iff.mpr ?_)
    have hkr : (k ^ (r - 1)).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hk0, one_pow]
    simpa [mul_coeff_zero, hkr] using hw0

open Classical in
/-- The **Kozen–Landau procedure**: with `s = deg f / r`, the candidate `h` is the reversal of the
`r`-th root of the reversal of `f` modulo `X ^ s`, the candidate `g` has the constant terms of the
digits of `f` in powers of `h` as coefficients, and `(g, h)` is returned if it is a normal
decomposition of `f` with left degree `r`. -/
noncomputable def kozenLandau (f : R[X]) (r : ℕ) : Option (R[X] × R[X]) :=
  let s := f.natDegree / r
  let h := (powRootApprox f.reverse r (s - 1)).reflect s
  let g := ∑ i ∈ Finset.range (r + 1), C ((phiExpansion h f i).coeff 0) * X ^ i
  if IsNormalDecomposition f r g h then some (g, h) else none

/-- The right component of a normal decomposition is computed by the root of the reversal. -/
theorem IsNormalDecomposition.reflect_powRootApprox_eq {f g h : R[X]} {r : ℕ} (hr : IsUnit (r : R))
    (H : IsNormalDecomposition f r g h) :
    (powRootApprox f.reverse r (f.natDegree / r - 1)).reflect (f.natDegree / r) = h := by
  nontriviality R
  have hs : f.natDegree / r = h.natDegree := H.natDegree_div_eq (by rintro rfl; simp at hr)
  have hpos := H.natDegree_right_pos
  obtain ⟨hdeg, h0, hdvd⟩ := powRootApprox_spec hr
    (by rw [coeff_zero_reverse, H.monic.leadingCoeff]) (f.natDegree / r - 1)
  rw [Nat.sub_add_cancel (by omega)] at hdvd
  rw [(H.dvd_pow_sub_reverse_iff hr (by omega) h0).mp hdvd, hs, reverse, reflect_reflect]

/-- **Correctness of the Kozen–Landau procedure**: if `r` is a unit of `R`, the procedure returns
`(g, h)` exactly when `f = g ∘ h` is a normal decomposition with left degree `r`. It is not assumed
that `r ∣ deg f` or that `f` is monic: both hold if `f` has a normal decomposition. -/
theorem kozenLandau_eq_some_iff {f : R[X]} {r : ℕ} (hr : IsUnit (r : R)) (g h : R[X]) :
    kozenLandau f r = some (g, h) ↔ IsNormalDecomposition f r g h := by
  unfold kozenLandau
  dsimp only
  refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · split_ifs at H with hdec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj H)
    exact hdec
  · have hg : ∑ i ∈ Finset.range (r + 1), C ((phiExpansion h f i).coeff 0) * X ^ i = g := by
      nontriviality R
      have hd := (eq_comp_iff_phiExpansion_eq H.monic_right H.natDegree_right_pos f g).mp H.eq_comp
      simp only [hd, coeff_C_zero]
      exact (as_sum_range_C_mul_X_pow' g (by rw [H.natDegree_left]; omega)).symm
    rw [H.reflect_powRootApprox_eq hr, hg, ite_eq_left H]

/-- The Kozen–Landau procedure fails exactly when there is no normal decomposition with left
degree `r`. -/
theorem kozenLandau_eq_none_iff {f : R[X]} {r : ℕ} (hr : IsUnit (r : R)) :
    kozenLandau f r = none ↔ ∀ g h : R[X], ¬IsNormalDecomposition f r g h := by
  simp only [Option.eq_none_iff_forall_ne_some, Prod.forall, ne_eq, kozenLandau_eq_some_iff hr]

end Polynomial
