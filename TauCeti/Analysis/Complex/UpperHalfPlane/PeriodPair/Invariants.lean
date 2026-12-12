/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# The lattice sums of `ℤ τ + ℤ` are Eisenstein series

For `τ` in the upper half-plane, the Eisenstein sums `G k = ∑' λ⁻ᵏ` of the lattice `ℤ τ + ℤ` are
Eisenstein series: `G k = 2 ζ(k) E_k(τ)` for `k ≥ 3`, by Mathlib's
`tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries`. As `ζ(4) = π⁴ / 90` and `ζ(6) = π⁶ / 945`,
the lattice invariants `g₂ = 60 G 4` and `g₃ = 140 G 6` are `(4 π⁴ / 3) E₄(τ)` and
`(8 π⁶ / 27) E₆(τ)`. In particular they are holomorphic in `τ`.

## Main results

* `UpperHalfPlane.G_periodPair`: `G k (ℤ τ + ℤ) = 2 ζ(k) E_k(τ)` for `k ≥ 3`.
* `UpperHalfPlane.g₂_periodPair`, `UpperHalfPlane.g₃_periodPair`: `g₂(ℤ τ + ℤ) = (4 π⁴ / 3) E₄(τ)`
  and `g₃(ℤ τ + ℤ) = (8 π⁶ / 27) E₆(τ)`.
* `UpperHalfPlane.mdifferentiable_G_periodPair`: `G k (ℤ τ + ℤ)` is holomorphic in `τ` for `k ≥ 3`;
  hence so are `g₂(ℤ τ + ℤ)` and `g₃(ℤ τ + ℤ)` (`UpperHalfPlane.mdifferentiable_g₂_periodPair`,
  `UpperHalfPlane.mdifferentiable_g₃_periodPair`).

## References

* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973,
  §VII.2.3 and §VII.4.
-/

public noncomputable section

open Complex ModularForm UpperHalfPlane

open scoped Real

namespace UpperHalfPlane

/-- For `k ≥ 3` the lattice sum `G k` of `ℤ τ + ℤ` is the Eisenstein series `2 ζ(k) E_k(τ)`. -/
lemma G_periodPair (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    τ.periodPair.G k = 2 * riemannZeta k * E hk τ := by
  have h := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
  rw [PeriodPair.G,
    ← ((finTwoArrowEquiv ℤ).trans τ.periodPair.latticeEquivProd.symm.toEquiv).tsum_eq]
  -- Mathlib has no evaluation lemma for `E`, which is `(1 / 2) • eisensteinSeriesSIF` by
  -- definition; Mathlib's `EisensteinSeries.q_expansion_riemannZeta` unfolds it the same way.
  have hE : E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := rfl
  rw [hE, mul_comm 2, mul_assoc, ← mul_assoc 2, mul_one_div_cancel two_ne_zero, one_mul, ← h]
  refine tsum_congr fun v ↦ ?_
  simp [EisensteinSeries.eisSummand, PeriodPair.latticeEquiv_symm_apply]

/-- `g₂(ℤ τ + ℤ) = (4 π⁴ / 3) E₄(τ)`. -/
lemma g₂_periodPair (τ : ℍ) : τ.periodPair.g₂ = 4 * π ^ 4 / 3 * E₄ τ := by
  rw [PeriodPair.g₂, G_periodPair τ (by norm_num), Nat.cast_ofNat, riemannZeta_four]
  ring

/-- `g₃(ℤ τ + ℤ) = (8 π⁶ / 27) E₆(τ)`. -/
lemma g₃_periodPair (τ : ℍ) : τ.periodPair.g₃ = 8 * π ^ 6 / 27 * E₆ τ := by
  have hζ : riemannZeta 6 = π ^ 6 / 945 := by
    have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
    norm_num [bernoulli_six, Nat.factorial] at h
    rw [h]
    ring
  rw [PeriodPair.g₃, G_periodPair τ (by norm_num), Nat.cast_ofNat, hζ]
  ring

open scoped Manifold in
/-- For `k ≥ 3`, the lattice Eisenstein series `G_k(ℤ τ + ℤ)` is holomorphic in `τ`. -/
lemma mdifferentiable_G_periodPair {k : ℕ} (hk : 3 ≤ k) : MDiff fun τ : ℍ ↦ τ.periodPair.G k := by
  simp only [fun τ : ℍ ↦ G_periodPair τ hk]
  exact mdifferentiable_const.mul (ModularFormClass.holo (E hk))

open scoped Manifold in
/-- The lattice invariant `g₂(ℤ τ + ℤ)` is holomorphic in `τ`. -/
lemma mdifferentiable_g₂_periodPair : MDiff fun τ : ℍ ↦ τ.periodPair.g₂ := by
  simp only [PeriodPair.g₂]
  exact mdifferentiable_const.mul (mdifferentiable_G_periodPair (by norm_num))

open scoped Manifold in
/-- The lattice invariant `g₃(ℤ τ + ℤ)` is holomorphic in `τ`. -/
lemma mdifferentiable_g₃_periodPair : MDiff fun τ : ℍ ↦ τ.periodPair.g₃ := by
  simp only [PeriodPair.g₃]
  exact mdifferentiable_const.mul (mdifferentiable_G_periodPair (by norm_num))

end UpperHalfPlane
