/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ScalarElectrodynamics.Legendre
import Mathlib.Tactic.Ring

/-!
# The interaction correction in scalar electrodynamics

All comparisons are at the same field and spatial derivatives. The free
Lagrangian uses zero potential, and its inverse velocity is `conj π`. The change
in the Hamiltonian at fixed real covector equals the negative interaction
Lagrangian at this **free** velocity plus `e² A₀² |φ|²`.

The free current in a direction with ordinary derivative `v` is
`i (conj φ v − conj v φ)`. Spatial components acquire a minus sign on raising the index.
This keeps the factor `i` omitted in the printed derivative bilinear on
p. 41 of *Quantum Field Theory -UNSW.pdf* (62-page edition).
-/

public section

noncomputable section

open ComplexConjugate
open Complex (I)

namespace TauCeti.ScalarElectrodynamics

/-- The free current with a lower index, expressed through the canonical charge. -/
theorem charge_conj (φ v : ℂ) :
    (charge φ (conj v) : ℂ) = I * (conj φ * v - conj v * φ) := by
  rw [charge_eq, starRingEnd_self_apply, mul_comm φ]

/-- The covariant kinetic energy splits into the free energy, the linear coupling to the
free current and a term quadratic in the potential. -/
theorem norm_covariantDeriv_sq (e a : ℝ) (φ v : ℂ) :
    ‖covariantDeriv e a φ v‖ ^ 2 = ‖v‖ ^ 2 - e * a * charge φ (conj v) +
      e ^ 2 * a ^ 2 * ‖φ‖ ^ 2 := by
  simp only [covariantDeriv_eq, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, charge_def, Complex.conj_re, Complex.conj_im]
  ring

variable {ι : Type*} [Fintype ι] (e m a : ℝ) (A : ι → ℝ) (u : ι → ℂ)

/-- At fixed derivatives, the scalar interaction consists of a current coupling
and a quadratic term in the potential. -/
theorem lagrangian_sub_free (φ v : ℂ) :
    lagrangian e m a A u (φ, v) - lagrangian e m 0 0 u (φ, v) =
      -e * (a * charge φ (conj v) - ∑ i, A i * charge φ (conj (u i))) +
        e ^ 2 * (a ^ 2 - ∑ i, A i ^ 2) * ‖φ‖ ^ 2 := by
  have hs : ∑ i, ‖covariantDeriv e (A i) φ (u i)‖ ^ 2 =
      (∑ i, ‖u i‖ ^ 2) - e * (∑ i, A i * charge φ (conj (u i))) +
        e ^ 2 * (∑ i, A i ^ 2) * ‖φ‖ ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, mul_assoc, norm_covariantDeriv_sq]
  rw [lagrangian_apply, lagrangian_apply, hs, norm_covariantDeriv_sq]
  simp only [covariantDeriv_eq, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  ring

/-- **Interaction at fixed momentum.** Substitution of the free velocity into
the interaction Lagrangian requires a correction from the time component. -/
theorem legendreHamiltonian_sub_free (φ : ℂ) (p : StrongDual ℝ ℂ) :
    legendreHamiltonian (lagrangian e m a A u) (velocity e a) (φ, p) -
        legendreHamiltonian (lagrangian e m 0 0 u) (velocity e 0) (φ, p) =
      -(lagrangian e m a A u (φ, conj (momentum p)) -
        lagrangian e m 0 0 u (φ, conj (momentum p))) + e ^ 2 * a ^ 2 * ‖φ‖ ^ 2 := by
  rw [legendreHamiltonian_eq, legendreHamiltonian_eq, lagrangian_apply, lagrangian_apply,
    norm_covariantDeriv_sq, starRingEnd_self_apply]
  simp only [covariantDeriv_eq, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
    Complex.norm_conj]
  ring

/-- The uncorrected equality at a point holds precisely when the temporal
coupling vanishes there. -/
theorem legendreHamiltonian_sub_free_eq_neg_iff (φ : ℂ) (p : StrongDual ℝ ℂ) :
    legendreHamiltonian (lagrangian e m a A u) (velocity e a) (φ, p) -
        legendreHamiltonian (lagrangian e m 0 0 u) (velocity e 0) (φ, p) =
      -(lagrangian e m a A u (φ, conj (momentum p)) -
        lagrangian e m 0 0 u (φ, conj (momentum p))) ↔
      e = 0 ∨ a = 0 ∨ φ = 0 := by
  rw [legendreHamiltonian_sub_free]
  simp [mul_eq_zero, or_assoc]

/-- Varying the temporal potential at fixed canonical momentum extracts
the charge density, including the coupling constant. -/
theorem legendreHamiltonian_sub_temporal (φ : ℂ) (p : StrongDual ℝ ℂ) (s : ℝ) :
    legendreHamiltonian (lagrangian e m (a + s) A u) (velocity e (a + s)) (φ, p) -
        legendreHamiltonian (lagrangian e m a A u) (velocity e a) (φ, p) =
      s * (e * charge φ (momentum p)) := by
  rw [legendreHamiltonian_eq, legendreHamiltonian_eq]
  ring

end TauCeti.ScalarElectrodynamics
