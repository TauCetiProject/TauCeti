/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Stability

/-!
# Stability of circular orbits under the `d`-dimensional Gauss force law

A point source in `d` flat spatial dimensions attracts with the central force `k / r^(d - 1)`,
because Gauss's law spreads the flux over a sphere of area proportional to `r^(d - 1)`. This
defines a single smooth potential on `r > 0` for every natural dimension `d`:

- for `d = 2`, the logarithmic potential `k * Real.log r`;
- for `d ≠ 2`, the power-law potential `-(k / (d - 2)) * r^(2 - d)` (which for `d = 3` is the
  Kepler potential `-k / r`).

Regardless of whether `d = 2` or `d ≠ 2`, the derivative on `r > 0` is uniformly
`U'(r) = k * r^(1 - d)` (`TauCeti.hasDerivAt_gaussForcePotential`), so the circular orbits of the
reduced system with mass `m` and angular momentum `ℓ` are given by `ℓ² = m * k * r^(4 - d)`
(`TauCeti.deriv_effectivePotential_gaussForcePotential_eq_zero_iff`). At such a circular radius,
the second derivative of the effective potential is

`U_ℓ''(r) = (4 - d) * k * r^(-d)`

(`TauCeti.hasDerivAt_deriv_effectivePotential_gaussForcePotential`). Applying the general
central-force stability theory in `CentralForce/Stability.lean`:

* for `d < 4` (including the logarithmic case `d = 2` and the Kepler case `d = 3`), every circular
  orbit is Lyapunov stable (`TauCeti.eventually_forall_mem_gaussForcePotential`) and elliptic
  (`TauCeti.not_hasEigenvalue_fderiv_hamiltonianVectorField_gaussForcePotential`);
* for `4 < d`, every circular orbit is a hyperbolic equilibrium of the linearized system
  (`TauCeti.hasEigenvector_fderiv_hamiltonianVectorField_gaussForcePotential`);
* for `d = 4`, the second derivative vanishes.

## References

* P. Ehrenfest, *In what way does it become manifest in the fundamental laws of physics that
  space has three dimensions?*, Proc. Amsterdam Acad. 20 (1917), 200–209.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 8 and 25.
-/

public section

namespace TauCeti

open Filter Topology

variable {k r : ℝ} {d : ℕ}

/-- The attractive central potential of the `d`-dimensional Gauss force law `F(r) = -k / r^(d-1)`
on `r > 0`: `k * Real.log r` for `d = 2`, and `-(k / (d - 2)) * r^(2 - d)` for `d ≠ 2`. -/
noncomputable def gaussForcePotential (k : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  if d = 2 then k * Real.log r else -(k / ((d : ℝ) - 2)) * r ^ (2 - (d : ℤ))

/-- Defining equation of `gaussForcePotential` in dimension `d = 2`. -/
@[simp]
theorem gaussForcePotential_two (k r : ℝ) :
    gaussForcePotential k 2 r = k * Real.log r := by
  simp [gaussForcePotential]

/-- Defining equation of `gaussForcePotential` for `d ≠ 2`. -/
theorem gaussForcePotential_of_ne_two (hd : d ≠ 2) (k r : ℝ) :
    gaussForcePotential k d r = -(k / ((d : ℝ) - 2)) * r ^ (2 - (d : ℤ)) := by
  simp [gaussForcePotential, hd]

/-- In three dimensions `gaussForcePotential` is the Kepler potential `-k / r`. -/
theorem gaussForcePotential_three (k r : ℝ) :
    gaussForcePotential k 3 r = -k / r := by
  rw [gaussForcePotential_of_ne_two (by decide)]
  norm_num [div_eq_mul_inv]

/-- In three dimensions, `gaussForcePotential` is the Kepler potential as functions, so the
Kepler circular stability and ellipticity in `Kepler/Circular.lean` are `d = 3` corollaries. -/
theorem gaussForcePotential_three_fun (k : ℝ) :
    gaussForcePotential k 3 = fun r ↦ -k / r :=
  funext (gaussForcePotential_three k)

/-- On `r > 0`, the derivative of `gaussForcePotential k d` is uniformly `k * r^(1 - d)` for every
dimension `d : ℕ`, including the logarithmic case `d = 2`. -/
theorem hasDerivAt_gaussForcePotential (hr : 0 < r) :
    HasDerivAt (gaussForcePotential k d) (k * r ^ (1 - (d : ℤ))) r := by
  by_cases hd : d = 2
  · subst hd
    have hfun : gaussForcePotential k 2 = fun s ↦ k * Real.log s :=
      funext (gaussForcePotential_two k)
    rw [hfun]
    refine ((Real.hasDerivAt_log hr.ne').const_mul k).congr_deriv ?_
    norm_num [zpow_neg_one]
  · have hd' : (d : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
    have hfun : gaussForcePotential k d =
        fun s ↦ -(k / ((d : ℝ) - 2)) * s ^ (2 - (d : ℤ)) :=
      funext (gaussForcePotential_of_ne_two hd k)
    rw [hfun]
    refine ((hasDerivAt_zpow (2 - (d : ℤ)) r (Or.inl hr.ne')).const_mul
      (-(k / ((d : ℝ) - 2)))).congr_deriv ?_
    have he : r ^ (2 - (d : ℤ) - 1) = r ^ (1 - (d : ℤ)) := by congr 1; ring
    rw [he]
    push_cast
    field_simp
    ring

/-- Normal-form `deriv` equation for `gaussForcePotential k d` on `r > 0`. -/
@[simp]
theorem deriv_gaussForcePotential (hr : 0 < r) :
    deriv (gaussForcePotential k d) r = k * r ^ (1 - (d : ℤ)) :=
  (hasDerivAt_gaussForcePotential hr).deriv

/-- `gaussForcePotential k d` is differentiable everywhere on `r > 0`. -/
theorem differentiableAt_gaussForcePotential (hr : 0 < r) :
    DifferentiableAt ℝ (gaussForcePotential k d) r :=
  (hasDerivAt_gaussForcePotential hr).differentiableAt

/-- `gaussForcePotential k d` is differentiable on a neighbourhood of every `r > 0`. -/
theorem eventually_differentiableAt_gaussForcePotential (hr : 0 < r) :
    ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (gaussForcePotential k d) s := by
  filter_upwards [eventually_gt_nhds hr] with s hs
  exact differentiableAt_gaussForcePotential hs

/-- On `r > 0`, the derivative of `deriv (gaussForcePotential k d)` is `(1 - d) * k * r^(-d)` for
every dimension `d : ℕ`. -/
theorem hasDerivAt_deriv_gaussForcePotential (hr : 0 < r) :
    HasDerivAt (deriv (gaussForcePotential k d)) ((1 - (d : ℝ)) * k * r ^ (-(d : ℤ))) r := by
  have h := (hasDerivAt_zpow (1 - (d : ℤ)) r (Or.inl hr.ne')).const_mul k
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds hr] with s hs
    exact deriv_gaussForcePotential hs
  · have he : r ^ (1 - (d : ℤ) - 1) = r ^ (-(d : ℤ)) := by congr 1; ring
    rw [he]
    push_cast
    ring

variable {m ℓ : ℝ}

/-- A positive radius `r` is a circular orbit of the `d`-dimensional Gauss force law if and only
if `ℓ² = m * k * r^(4 - d)`. -/
theorem deriv_effectivePotential_gaussForcePotential_eq_zero_iff (hm : m ≠ 0) (hr : 0 < r) :
    deriv (effectivePotential m ℓ (gaussForcePotential k d)) r = 0 ↔
      ℓ ^ 2 = m * k * r ^ (4 - (d : ℤ)) := by
  rw [deriv_effectivePotential_eq_zero_iff (differentiableAt_gaussForcePotential hr) hr.ne',
    deriv_gaussForcePotential hr, eq_div_iff (mul_ne_zero hm (pow_ne_zero 3 hr.ne'))]
  have hsplit : r ^ (4 - (d : ℤ)) = r ^ (1 - (d : ℤ)) * r ^ 3 := by
    rw [← zpow_natCast, ← zpow_add₀ hr.ne']; congr 1; push_cast; ring
  rw [hsplit]
  constructor
  · intro h; rw [← h]; ring
  · intro h; rw [h]; ring

/-- At a circular orbit `ℓ² = m * k * r^(4 - d)` of the `d`-dimensional Gauss force law, the
second derivative of the effective potential is `(4 - d) * k * r^(-d)`. -/
theorem hasDerivAt_deriv_effectivePotential_gaussForcePotential (hm : m ≠ 0) (hr : 0 < r)
    (hcirc : ℓ ^ 2 = m * k * r ^ (4 - (d : ℤ))) :
    HasDerivAt (deriv (effectivePotential m ℓ (gaussForcePotential k d)))
      (((4 : ℝ) - d) * k * r ^ (-(d : ℤ))) r := by
  have h := hasDerivAt_deriv_effectivePotential (m := m) (ℓ := ℓ)
    (U := gaussForcePotential k d)
    (eventually_differentiableAt_gaussForcePotential hr)
    (hasDerivAt_deriv_gaussForcePotential hr) hr.ne'
  refine h.congr_deriv ?_
  have he : r ^ (4 - (d : ℤ)) = r ^ (-(d : ℤ)) * r ^ 4 := by
    rw [← zpow_natCast, ← zpow_add₀ hr.ne']; congr 1; push_cast; ring
  rw [hcirc, he]
  field_simp
  ring

omit m ℓ in
/-- For `k > 0` and `r > 0`, the curvature `(4 - d) * k * r^(-d)` is positive iff `d < 4`. -/
private lemma four_sub_mul_pos_iff (hk : 0 < k) (hr : 0 < r) :
    0 < ((4 : ℝ) - d) * k * r ^ (-(d : ℤ)) ↔ d < 4 := by
  have hpos : 0 < k * r ^ (-(d : ℤ)) := mul_pos hk (zpow_pos hr _)
  rw [mul_assoc, mul_pos_iff_of_pos_right hpos, sub_pos]
  exact_mod_cast Iff.rfl

/-- **Circular orbits under the `d`-dimensional Gauss force law are Lyapunov stable for `d < 4`**,
including the logarithmic case `d = 2` and the Kepler case `d = 3`. -/
theorem eventually_forall_mem_gaussForcePotential (hm : 0 < m) (hk : 0 < k) (hd4 : d < 4)
    (hr : 0 < r) (hcirc : ℓ ^ 2 = m * k * r ^ (4 - (d : ℤ)))
    {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 ((r, 0) : ℝ × ℝ)) :
    ∀ᶠ y in 𝓝 ((r, 0) : ℝ × ℝ), ∀ (γ : ℝ → ℝ × ℝ) (T : Set ℝ), IsOpen T → IsPreconnected T →
      (∀ t ∈ T, HasDerivAt γ ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (centralForceHamiltonian m (effectivePotential m ℓ (gaussForcePotential k d))) (γ t)) t) →
      (∀ t ∈ T, 0 < (γ t).1) → ∀ t₀ ∈ T, γ t₀ = y → ∀ t ∈ T, γ t ∈ W := by
  have hcurv : 0 < ((4 : ℝ) - d) * k * r ^ (-(d : ℤ)) :=
    (four_sub_mul_pos_iff hk hr).2 hd4
  filter_upwards [eventually_forall_mem_of_deriv_effectivePotential_eq_zero_of_pos hm hr
    (eventually_differentiableAt_gaussForcePotential hr)
    ((deriv_effectivePotential_gaussForcePotential_eq_zero_iff hm.ne' hr).2 hcirc)
    (hasDerivAt_deriv_effectivePotential_gaussForcePotential hm.ne' hr hcirc) hcurv hW]
    with y hy γ T hT hT' hγ hpos
  exact hy γ T hT hT' hγ hpos fun t ht ↦ differentiableAt_gaussForcePotential (hpos t ht)

/-- **Circular orbits under the `d`-dimensional Gauss force law are elliptic for `d < 4`**: the
linearization of the reduced Hamiltonian vector field at `(r, p_r)` has no real eigenvalue. -/
theorem not_hasEigenvalue_fderiv_hamiltonianVectorField_gaussForcePotential
    (hm : 0 < m) (hk : 0 < k) (hd4 : d < 4) (hr : 0 < r)
    (hcirc : ℓ ^ 2 = m * k * r ^ (4 - (d : ℤ))) (p_r μ : ℝ) :
    ¬ Module.End.HasEigenvalue
      (fderiv ℝ ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (centralForceHamiltonian m (effectivePotential m ℓ (gaussForcePotential k d))))
          (r, p_r)).toLinearMap μ := by
  have hcurv : 0 < ((4 : ℝ) - d) * k * r ^ (-(d : ℤ)) :=
    (four_sub_mul_pos_iff hk hr).2 hd4
  exact not_hasEigenvalue_fderiv_hamiltonianVectorField_centralForceHamiltonian_effectivePotential
    hr (eventually_differentiableAt_gaussForcePotential hr)
    (hasDerivAt_deriv_effectivePotential_gaussForcePotential hm.ne' hr hcirc)
    (div_pos hcurv hm) p_r μ

/-- **Circular orbits under the `d`-dimensional Gauss force law are hyperbolic for `4 < d`**:
the linearization of the reduced Hamiltonian vector field has real eigenvalues `±κ` with
`κ² = (d - 4) * k * r^(-d) / m`. -/
theorem hasEigenvector_fderiv_hamiltonianVectorField_gaussForcePotential
    (hm : 0 < m) (hk : 0 < k) (hd4 : 4 < d) (hr : 0 < r)
    (hcirc : ℓ ^ 2 = m * k * r ^ (4 - (d : ℤ))) (p_r : ℝ) :
    let κ := Real.sqrt ((((d : ℝ) - 4) * k * r ^ (-(d : ℤ))) / m)
    Module.End.HasEigenvector
      (fderiv ℝ ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (centralForceHamiltonian m (effectivePotential m ℓ (gaussForcePotential k d))))
          (r, p_r)).toLinearMap κ (1, m * κ) := by
  intro κ
  have hd_pos : 0 < ((d : ℝ) - 4) * k * r ^ (-(d : ℤ)) :=
    mul_pos (mul_pos (sub_pos.mpr (by exact_mod_cast hd4)) hk) (zpow_pos hr _)
  have hκ : κ ^ 2 = -((((4 : ℝ) - d) * k * r ^ (-(d : ℤ))) / m) := by
    dsimp [κ]
    rw [Real.sq_sqrt (div_nonneg hd_pos.le hm.le)]
    ring
  exact hasEigenvector_fderiv_hamiltonianVectorField_centralForceHamiltonian_effectivePotential
    hr (eventually_differentiableAt_gaussForcePotential hr)
    (hasDerivAt_deriv_effectivePotential_gaussForcePotential hm.ne' hr hcirc) hm.ne' p_r hκ

end TauCeti
