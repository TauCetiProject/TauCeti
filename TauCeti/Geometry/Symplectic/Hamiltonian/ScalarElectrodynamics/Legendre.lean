/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The scalar Legendre map in an electromagnetic potential

Fix a spatial first jet of a complex scalar field and a real potential with
lower components `a = A₀` and `Aᵢ`. Only the complex scalar velocity is varied.
The base and velocity spaces in `TauCeti.linearLegendreMap` are both `ℂ` **over
the reals**. A real covector `p` is encoded by `π = (p 1 - i p i)/2` so that its
value on `h` is `π h + conj π conj h`. The factor of two in the real kinetic derivative
cancels this denominator.

The sign convention is `D = ∂ + i e A`, with positive time signature. The
time component of the potential shifts the inverse velocity and contributes
a term linear in the canonical charge to the Hamiltonian. No gauge condition
is imposed.

## References

* *Quantum Field Theory -UNSW.pdf* (62-page edition), p. 41, for the interaction
  Hamiltonian of a charged scalar field in an electromagnetic potential.
-/

public section

noncomputable section

open ComplexConjugate
open Complex (I)

namespace TauCeti.ScalarElectrodynamics

/-- The complex momentum representing a real canonical covector. -/
def momentum : StrongDual ℝ ℂ ≃ₗ[ℝ] ℂ :=
  (StrongDual.extendRCLikeₗ (𝕜 := ℂ)).trans <|
    (ContinuousLinearMap.toSpanSingletonLE ℂ ℝ ℂ).symm.trans
      ((Units.mk0 (2 : ℂ) two_ne_zero).mulRightLinearEquiv ℝ).symm

private theorem momentum_eq_extend (p : StrongDual ℝ ℂ) :
    momentum p = (p.extendRCLike 1 : ℂ) / 2 := by
  simp [momentum, StrongDual.extendRCLikeₗ_apply, div_eq_mul_inv]

theorem momentum_eq (p : StrongDual ℝ ℂ) :
    momentum p = ((p 1 : ℂ) - I * (p I : ℂ)) / 2 := by
  simp [momentum_eq_extend, StrongDual.extendRCLike_apply]

@[simp] theorem momentum_zero : momentum 0 = 0 :=
  map_zero momentum

@[simp] theorem momentum_add (p q : StrongDual ℝ ℂ) :
    momentum (p + q) = momentum p + momentum q :=
  map_add momentum p q

@[simp↓] theorem momentum_smul (r : ℝ) (p : StrongDual ℝ ℂ) :
    momentum (r • p) = r • momentum p :=
  map_smul momentum r p

/-- The real canonical pairing in complex coordinates. -/
theorem apply_eq_two_mul_re (p : StrongDual ℝ ℂ) (h : ℂ) :
    p h = 2 * (momentum p * h).re := by
  let L : StrongDual ℂ ℂ := p.extendRCLike
  have hr : (L h).re = p h := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) p h
  have hl : L h = 2 * (momentum p * h) := by
    rw [momentum_eq_extend]
    calc
      L h = L (h • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
      _ = h * L 1 := map_smul L h 1
      _ = 2 * (L 1 / 2 * h) := by ring
  rw [hl] at hr
  simpa using hr.symm

/-- Pairing the momentum with the field variation and its conjugate recovers
the real covector without a factor of two. -/
theorem momentum_pairing (p : StrongDual ℝ ℂ) (h : ℂ) :
    momentum p * h + conj (momentum p) * conj h = (p h : ℂ) := by
  rw [← map_mul, Complex.add_conj, apply_eq_two_mul_re]

theorem momentum_injective : Function.Injective momentum :=
  momentum.injective

/-- The doubled Riesz covector has the conjugate complex coordinate. -/
@[simp]
theorem momentum_two_smul_innerSL (z : ℂ) :
    momentum (2 • innerSL ℝ z) = conj z := by
  rw [momentum_eq]
  apply Complex.ext <;> simp [two_smul, Complex.mul_re, Complex.mul_im]

/-- Every prescribed complex momentum is realized by a real covector. -/
theorem momentum_surjective : Function.Surjective momentum :=
  momentum.surjective

/-- The canonical charge density with the coupling constant removed. -/
def charge (φ π : ℂ) : ℝ := 2 * (φ * π).im

theorem charge_def (φ π : ℂ) : charge φ π = 2 * (φ * π).im :=
  (rfl)

theorem charge_eq (φ π : ℂ) :
    (charge φ π : ℂ) = I * (conj φ * conj π - φ * π) := by
  rw [charge_def, ← map_mul]
  apply Complex.ext <;> simp
  ring

/-- A covariant derivative in one coordinate direction. The supplied derivative is
the ordinary derivative, and the potential component is covariant. -/
def covariantDeriv (e a : ℝ) (φ v : ℂ) : ℂ := v + I * e * a * φ

theorem covariantDeriv_eq (e a : ℝ) (φ v : ℂ) :
    covariantDeriv e a φ v = v + I * e * a * φ :=
  (rfl)

/-- The inverse of the scalar Legendre map recovers this velocity at a fixed potential. -/
def velocity (e a : ℝ) (z : ℂ × StrongDual ℝ ℂ) : ℂ :=
  conj (momentum z.2) - I * e * a * z.1

theorem velocity_apply (e a : ℝ) (φ : ℂ) (p : StrongDual ℝ ℂ) :
    velocity e a (φ, p) = conj (momentum p) - I * e * a * φ :=
  (rfl)

@[simp]
theorem covariantDeriv_velocity (e a : ℝ) (φ : ℂ) (p : StrongDual ℝ ℂ) :
    covariantDeriv e a φ (velocity e a (φ, p)) = conj (momentum p) := by
  rw [covariantDeriv_eq, velocity_apply, sub_add_cancel]

variable {ι : Type*} [Fintype ι] (e m a : ℝ) (A : ι → ℝ) (u : ι → ℂ)

/-- The scalar Lagrangian density at spatial derivatives `u`, with signature
`(+, −, …, −)`. The arguments of the resulting function are field and velocity. -/
def lagrangian (x : ℂ × ℂ) : ℝ :=
  ‖covariantDeriv e a x.1 x.2‖ ^ 2 - (∑ i, ‖covariantDeriv e (A i) x.1 (u i)‖ ^ 2) -
    m ^ 2 * ‖x.1‖ ^ 2

theorem lagrangian_apply (φ v : ℂ) :
    lagrangian e m a A u (φ, v) =
      ‖covariantDeriv e a φ v‖ ^ 2 - (∑ i, ‖covariantDeriv e (A i) φ (u i)‖ ^ 2) -
        m ^ 2 * ‖φ‖ ^ 2 :=
  (rfl)

/-- The derivative with respect to the two **real** velocity coordinates. -/
theorem hasFDerivAt_lagrangian (φ v : ℂ) :
    HasFDerivAt (fun w ↦ lagrangian e m a A u (φ, w))
      (2 • innerSL ℝ (covariantDeriv e a φ v)) v := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) v).add_const (I * e * a * φ)).norm_sq
  simpa [Function.comp_def, lagrangian, covariantDeriv] using
    (hd.sub_const (∑ i, ‖covariantDeriv e (A i) φ (u i)‖ ^ 2)).sub_const (m ^ 2 * ‖φ‖ ^ 2)

/-- The complex momentum is the conjugate of the covariant time derivative. -/
@[simp↓] theorem momentum_linearLegendreMap (φ v : ℂ) :
    momentum (linearLegendreMap (lagrangian e m a A u) (φ, v)).2 =
      conj (covariantDeriv e a φ v) := by
  rw [linearLegendreMap_snd, (hasFDerivAt_lagrangian e m a A u φ v).fderiv,
    momentum_two_smul_innerSL]

/-- Recovering the velocity is a left inverse to the scalar Legendre map at a fixed field. -/
@[simp]
theorem velocity_linearLegendreMap (φ v : ℂ) :
    velocity e a (linearLegendreMap (lagrangian e m a A u) (φ, v)) = v := by
  rw [velocity, momentum_linearLegendreMap, starRingEnd_self_apply, linearLegendreMap_fst,
    covariantDeriv_eq, add_sub_cancel_right]

/-- The recovered velocity returns the prescribed scalar covector under the Legendre map. -/
@[simp]
theorem linearLegendreMap_velocity (φ : ℂ) (p : StrongDual ℝ ℂ) :
    linearLegendreMap (lagrangian e m a A u) (φ, velocity e a (φ, p)) = (φ, p) := by
  refine Prod.ext (linearLegendreMap_fst ..) (momentum_injective ?_)
  rw [momentum_linearLegendreMap, covariantDeriv_velocity, starRingEnd_self_apply]

/-- The Legendre map of the scalar sector is a bijection for every fixed potential. -/
theorem bijective_linearLegendreMap :
    Function.Bijective (linearLegendreMap (lagrangian e m a A u)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z ↦ (z.1, velocity e a z), ?_, ?_⟩
  · rintro ⟨φ, v⟩
    exact Prod.ext (linearLegendreMap_fst ..) (velocity_linearLegendreMap e m a A u φ v)
  · rintro ⟨φ, p⟩
    exact linearLegendreMap_velocity e m a A u φ p

/-- The Hamiltonian density at fixed real momentum. Only the part linear in the
charge depends on the temporal potential. -/
theorem legendreHamiltonian_eq (φ : ℂ) (p : StrongDual ℝ ℂ) :
    legendreHamiltonian (lagrangian e m a A u) (velocity e a) (φ, p) =
      ‖momentum p‖ ^ 2 + e * a * charge φ (momentum p) +
        (∑ i, ‖covariantDeriv e (A i) φ (u i)‖ ^ 2) + m ^ 2 * ‖φ‖ ^ 2 := by
  rw [legendreHamiltonian_apply, lagrangian_apply, covariantDeriv_velocity, Complex.norm_conj]
  dsimp only
  rw [apply_eq_two_mul_re, velocity_apply, mul_sub, Complex.mul_conj', Complex.sub_re,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [charge, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

end TauCeti.ScalarElectrodynamics
