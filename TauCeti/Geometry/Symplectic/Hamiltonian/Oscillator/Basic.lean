/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The harmonic oscillator flow

`TauCeti.oscillatorEvolution` is the evolution of the Hamiltonian `(q² + p²) / 2` on the
standard symplectic plane. It is smooth jointly in time and initial point, satisfies the flow
law, is inverted by reversing time, and preserves the standard symplectic form.
It conserves twice the energy, `q² + p²` (`TauCeti.energy_oscillatorEvolution`). Its velocity
is `(p, -q)`, the Hamiltonian vector field of the oscillator energy. As a family of linear maps
it is `R(t) = cos t · 1 + sin t · A` (`TauCeti.oscillatorEvolution_eq_cos_smul_add_sin_smul`)
and solves the variational equation `R' = A R` for its generator `A = [[0, 1], [-1, 0]]`
(`TauCeti.hasDerivAt_oscillatorEvolution_comp`).

More generally, `TauCeti.oscillatorHamiltonian m ν` is the energy `p² / (2m) + m ν² q² / 2` of a
harmonic oscillator of mass `m` and angular frequency `ν`, and
`TauCeti.stdSymplecticForm_hamiltonianVectorField_oscillatorHamiltonian` states its Hamilton's
equations `q' = p / m`, `p' = -m ν² q`. For nonzero mass and frequency the energy vanishes only
at the equilibrium `0` (`TauCeti.oscillatorHamiltonian_eq_zero_iff`).

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, second edition, §§15 and 40.
-/

public section

noncomputable section

namespace TauCeti

open ContinuousLinearMap

/-- The time-`t` evolution of the unit harmonic oscillator. -/
def oscillatorEvolution (t : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (Real.cos t • fst ℝ ℝ ℝ + Real.sin t • snd ℝ ℝ ℝ).prod
    (-Real.sin t • fst ℝ ℝ ℝ + Real.cos t • snd ℝ ℝ ℝ)

theorem oscillatorEvolution_apply (t : ℝ) (x : ℝ × ℝ) :
    oscillatorEvolution t x =
      (Real.cos t * x.1 + Real.sin t * x.2, -Real.sin t * x.1 + Real.cos t * x.2) :=
  (rfl)

@[simp]
theorem oscillatorEvolution_zero (x : ℝ × ℝ) : oscillatorEvolution 0 x = x := by
  simp [oscillatorEvolution_apply]

/-- The unit harmonic oscillator preserves the sum of squares of position and momentum. -/
theorem energy_oscillatorEvolution (t : ℝ) (p : ℝ × ℝ) :
    (oscillatorEvolution t p).1 ^ 2 + (oscillatorEvolution t p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [oscillatorEvolution_apply]
  dsimp only
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq t

/-- Evolution for a quarter period is the quarter turn `(q, p) ↦ (p, -q)`. -/
@[simp]
theorem oscillatorEvolution_pi_div_two_apply (x : ℝ × ℝ) :
    oscillatorEvolution (Real.pi / 2) x = (x.2, -x.1) := by
  simp [oscillatorEvolution_apply]

/-- Evolution for successive times is evolution for their sum. -/
theorem oscillatorEvolution_add (s t : ℝ) (x : ℝ × ℝ) :
    oscillatorEvolution (s + t) x = oscillatorEvolution s (oscillatorEvolution t x) := by
  ext <;> simp [oscillatorEvolution_apply, Real.cos_add, Real.sin_add] <;> ring

/-- Reversing time inverts oscillator evolution. -/
@[simp]
theorem oscillatorEvolution_neg_apply (t : ℝ) (x : ℝ × ℝ) :
    oscillatorEvolution (-t) (oscillatorEvolution t x) = x := by
  rw [← oscillatorEvolution_add, neg_add_cancel, oscillatorEvolution_zero]

/-- Joint smoothness includes the times where a first-kind generating function breaks down. -/
theorem contDiff_oscillatorEvolution {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ × (ℝ × ℝ) ↦ oscillatorEvolution x.1 x.2) := by
  exact (((Real.contDiff_cos.comp contDiff_fst).mul contDiff_snd.fst).add
    ((Real.contDiff_sin.comp contDiff_fst).mul contDiff_snd.snd)).prodMk
      ((((Real.contDiff_sin.comp contDiff_fst).neg).mul contDiff_snd.fst).add
        ((Real.contDiff_cos.comp contDiff_fst).mul contDiff_snd.snd))

/-- The evolution solves `q' = p`, `p' = -q` at every time. -/
theorem hasDerivAt_oscillatorEvolution (t : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun s ↦ oscillatorEvolution s x)
      ((oscillatorEvolution t x).2, -(oscillatorEvolution t x).1) t := by
  simpa only [oscillatorEvolution_apply, Pi.add_apply, Pi.neg_apply, neg_mul,
    neg_add_rev, add_comm] using
    HasDerivAt.prodMk (((Real.hasDerivAt_cos t).mul_const x.1).add
      ((Real.hasDerivAt_sin t).mul_const x.2))
      ((((Real.hasDerivAt_sin t).neg).mul_const x.1).add
        ((Real.hasDerivAt_cos t).mul_const x.2))

/-- The evolution is `R(t) = cos t · 1 + sin t · A` for the generator `A = [[0, 1], [-1, 0]]`,
`A (q, p) = (p, -q)`. -/
theorem oscillatorEvolution_eq_cos_smul_add_sin_smul (t : ℝ) :
    oscillatorEvolution t = Real.cos t • ContinuousLinearMap.id ℝ (ℝ × ℝ) +
      Real.sin t • (snd ℝ ℝ ℝ).prod (-fst ℝ ℝ ℝ) := by
  ext <;> simp [oscillatorEvolution_apply, add_comm]

/-- **The variational equation of the oscillator.** As a family of linear maps, the evolution
`R(t)` solves `R' = A R` for its generator `A = [[0, 1], [-1, 0]]`. -/
theorem hasDerivAt_oscillatorEvolution_comp (t : ℝ) :
    HasDerivAt oscillatorEvolution (((snd ℝ ℝ ℝ).prod (-fst ℝ ℝ ℝ)).comp (oscillatorEvolution t))
      t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (ContinuousLinearMap.id ℝ (ℝ × ℝ))).add
    ((Real.hasDerivAt_sin t).smul_const ((snd ℝ ℝ ℝ).prod (-fst ℝ ℝ ℝ)))
  refine (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall oscillatorEvolution_eq_cos_smul_add_sin_smul)).congr_deriv
      (ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_) <;> simp [oscillatorEvolution_apply]

/-- Hamilton's vector field of the oscillator energy is `(p, -q)`. -/
theorem stdSymplecticForm_hamiltonianVectorField_oscillator (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun y ↦ (y.1 ^ 2 + y.2 ^ 2) / 2) x = (x.2, -x.1) := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)).mul_const (2 : ℝ)⁻¹
  have hH : HasFDerivAt (fun y : ℝ × ℝ ↦ (y.1 ^ 2 + y.2 ^ 2) / 2)
      ((innerSL ℝ x.1).coprod (innerSL ℝ x.2)) x := by
    have he : (innerSL ℝ x.1).coprod (innerSL ℝ x.2) =
        (2 : ℝ)⁻¹ • ((2 • x.1 ^ (2 - 1)) • fst ℝ ℝ ℝ +
          (2 • x.2 ^ (2 - 1)) • snd ℝ ℝ ℝ) := by
      apply ContinuousLinearMap.ext
      intro u
      simp [innerSL_apply_apply, RCLike.inner_apply]
      ring
    rw [he]
    simpa only [div_eq_mul_inv, Pi.add_apply] using h
  exact stdSymplecticForm_hamiltonianVectorField hH

/-- Oscillator evolution preserves the standard symplectic form for every time. -/
theorem stdSymplecticForm_oscillatorEvolution (t : ℝ) (u v : ℝ × ℝ) :
    stdSymplecticForm (oscillatorEvolution t u) (oscillatorEvolution t v) =
      stdSymplecticForm u v := by
  simp only [stdSymplecticForm_apply, oscillatorEvolution_apply, RCLike.inner_apply,
    RCLike.conj_to_real]
  linear_combination (u.1 * v.2 - u.2 * v.1) * Real.sin_sq_add_cos_sq t

/-! ### Mass and frequency: the Hamiltonian and Hamilton's equations -/

/-- The energy `H(q, p) = p² / (2m) + m ν² q² / 2` of a harmonic oscillator of mass `m` and angular
frequency `ν`, on the phase space `ℝ × ℝ` of positions and momenta. -/
def oscillatorHamiltonian (m ν : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.2 ^ 2 / (2 * m) + m * ν ^ 2 * x.1 ^ 2 / 2

theorem oscillatorHamiltonian_apply (m ν : ℝ) (x : ℝ × ℝ) :
    oscillatorHamiltonian m ν x = x.2 ^ 2 / (2 * m) + m * ν ^ 2 * x.1 ^ 2 / 2 :=
  (rfl)

@[simp]
theorem oscillatorHamiltonian_zero (m ν : ℝ) : oscillatorHamiltonian m ν 0 = 0 := by
  simp [oscillatorHamiltonian_apply]

/-- For nonzero mass and frequency, the equilibrium `0` is the only state of zero energy. -/
theorem oscillatorHamiltonian_eq_zero_iff {m ν : ℝ} (hm : m ≠ 0) (hν : ν ≠ 0) {x : ℝ × ℝ} :
    oscillatorHamiltonian m ν x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ oscillatorHamiltonian_zero m ν⟩
  -- `2 m H = p² + (m ν q)²` is a sum of squares.
  have hsum : x.2 ^ 2 + (m * ν * x.1) ^ 2 = 0 := by
    have h : x.2 ^ 2 + (m * ν * x.1) ^ 2 = 2 * m * oscillatorHamiltonian m ν x := by
      rw [oscillatorHamiltonian_apply]
      field_simp
    rw [h, hx, mul_zero]
  obtain ⟨hp, hq⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).1 hsum
  simp only [pow_eq_zero_iff two_ne_zero, mul_eq_zero, hm, hν, false_or] at hp hq
  exact Prod.ext hq hp

/-- The derivative of the oscillator energy at `(q, p)` is `m ν² q dq + (p / m) dp`. -/
theorem hasFDerivAt_oscillatorHamiltonian (m ν : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (oscillatorHamiltonian m ν)
      ((m * ν ^ 2 * x.1) • fst ℝ ℝ ℝ + (x.2 / m) • snd ℝ ℝ ℝ) x := by
  have hH : oscillatorHamiltonian m ν =
      fun y ↦ y.2 ^ 2 * (2 * m)⁻¹ + m * ν ^ 2 * y.1 ^ 2 * 2⁻¹ := by
    ext y
    simp [oscillatorHamiltonian_apply, div_eq_mul_inv]
  have h := (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2).mul_const (2 * m)⁻¹).add
    ((((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).const_mul (m * ν ^ 2)).mul_const 2⁻¹)
  rw [hH]
  refine h.congr_fderiv ?_
  ext <;> simp <;> ring

/-- The oscillator energy is smooth. -/
theorem contDiff_oscillatorHamiltonian {n : WithTop ℕ∞} (m ν : ℝ) :
    ContDiff ℝ n (oscillatorHamiltonian m ν) := by
  rw [show oscillatorHamiltonian m ν = fun x : ℝ × ℝ ↦ x.2 ^ 2 / (2 * m) + m * ν ^ 2 * x.1 ^ 2 / 2
    from funext (oscillatorHamiltonian_apply m ν)]
  fun_prop

/-- **Hamilton's equations** of the harmonic oscillator: `q' = p / m`, `p' = -m ν² q`. -/
theorem stdSymplecticForm_hamiltonianVectorField_oscillatorHamiltonian (m ν : ℝ) (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField (oscillatorHamiltonian m ν) x =
      (x.2 / m, -(m * ν ^ 2 * x.1)) := by
  refine stdSymplecticForm_hamiltonianVectorField
    ((hasFDerivAt_oscillatorHamiltonian m ν x).congr_fderiv ?_)
  ext <;> simp [RCLike.inner_apply]

end TauCeti
