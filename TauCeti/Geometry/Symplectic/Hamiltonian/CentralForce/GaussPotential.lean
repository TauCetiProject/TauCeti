/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Stability

/-!

# Circular orbits under the Gauss-law potential in `d` dimensions

A point source in `d` flat spatial dimensions attracts with the force `k / r^{d-1}`, because Gauss's
law spreads the flux over a sphere of area `∝ r^{d-1}`. For `d = 3` this is Newton's inverse-square
law, and the potential is the Kepler potential `-k / r`.

## i. Overview

The potential of that force is `U(r) = -(k / (d - 2)) r^{2-d}` for `d ≠ 2`. A circular orbit of
radius `r₀` in `U` is a critical point of the effective potential `U_ℓ`, which happens exactly when
`ℓ² = m k r₀^{4-d}`. The second derivative of `U_ℓ` there is `(4 - d) k r₀^{-d}`, so by the
stability theorems of `CentralForce/Stability.lean` the orbit is Lyapunov stable when `d < 4` and
hyperbolic when `4 < d`. At `d = 4` the second derivative vanishes.

For `d = 3` this recovers the stability of the circular Kepler orbits of
`CentralForce/Kepler/Circular.lean`; what is new here is the dependence on the dimension.

This is the Newtonian statement with the force law fixed by Gauss's law in `d` flat, noncompact
dimensions. The relativistic and the quantum versions are not treated here.

## ii. Key results

- `TauCeti.gaussPotential` : the potential `-(k / (d - 2)) r^{2-d}`.
- `TauCeti.deriv_effectivePotential_gaussPotential_eq_zero_iff` : the circular orbits are
  `ℓ² = m k r₀^{4-d}`.
- `TauCeti.hasDerivAt_deriv_effectivePotential_gaussPotential` : `U_ℓ''(r₀) = (4 - d) k r₀^{-d}`.
- `TauCeti.eventually_forall_mem_of_gaussPotential` : Lyapunov stability for `d < 4`.
- `TauCeti.hasEigenvector_of_gaussPotential` : a hyperbolic equilibrium for `4 < d`.

## References

* P. Ehrenfest, *In what way does it become manifest in the fundamental laws of physics that
  space has three dimensions?*, Proc. Amsterdam Acad. 20 (1917) 200–209.
-/

@[expose] public section

namespace TauCeti

open Filter Topology

variable {k r : ℝ} {d : ℕ}

/-- The potential of an attractive point source of strength `k` in `d ≠ 2` spatial dimensions:
`-(k / (d - 2)) r^{2-d}`. -/
noncomputable def gaussPotential (k : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  -(k / ((d : ℝ) - 2)) * r ^ (2 - (d : ℤ))

omit d in
/-- In three dimensions the Gauss-law potential is the Kepler potential `-k / r`. -/
theorem gaussPotential_three (k r : ℝ) : gaussPotential k 3 r = -k / r := by
  simp [gaussPotential, div_eq_mul_inv]
  norm_num

theorem hasDerivAt_gaussPotential (hd : d ≠ 2) (hr : r ≠ 0) :
    HasDerivAt (gaussPotential k d) (k * r ^ (1 - (d : ℤ))) r := by
  have hd' : (d : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
  have h := (hasDerivAt_zpow (2 - (d : ℤ)) r (Or.inl hr)).const_mul (-(k / ((d : ℝ) - 2)))
  unfold gaussPotential
  refine h.congr_deriv ?_
  have e : r ^ (2 - (d : ℤ) - 1) = r ^ (1 - (d : ℤ)) := by congr 1; ring
  rw [e]
  push_cast
  field_simp
  ring

theorem eventually_differentiableAt_gaussPotential (hd : d ≠ 2) (hr : r ≠ 0) :
    ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (gaussPotential k d) s := by
  filter_upwards [eventually_ne_nhds hr] with s hs
  exact (hasDerivAt_gaussPotential hd hs).differentiableAt

theorem hasDerivAt_deriv_gaussPotential (hd : d ≠ 2) (hr : r ≠ 0) :
    HasDerivAt (deriv (gaussPotential k d))
      (k * (((1 - (d : ℤ) : ℤ) : ℝ) * r ^ ((1 - (d : ℤ)) - 1))) r := by
  have h := (hasDerivAt_zpow (1 - (d : ℤ)) r (Or.inl hr)).const_mul k
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hr] with s hs
  exact (hasDerivAt_gaussPotential hd hs).deriv

variable {m ℓ : ℝ} in

/-- A circular orbit of radius `r` is an equilibrium of the radial motion exactly when
`ℓ² = m k r^{4-d}`. -/
theorem deriv_effectivePotential_gaussPotential_eq_zero_iff (hd : d ≠ 2) (hm : m ≠ 0)
    (hr : r ≠ 0) :
    deriv (effectivePotential m ℓ (gaussPotential k d)) r = 0 ↔
      ℓ ^ 2 = m * k * r ^ (4 - (d : ℤ)) := by
  rw [deriv_effectivePotential_eq_zero_iff (hasDerivAt_gaussPotential hd hr).differentiableAt hr,
    (hasDerivAt_gaussPotential hd hr).deriv, eq_div_iff (mul_ne_zero hm (pow_ne_zero 3 hr))]
  have hsplit : r ^ (4 - (d : ℤ)) = r ^ (1 - (d : ℤ)) * r ^ 3 := by
    rw [← zpow_natCast, ← zpow_add₀ hr]; congr 1; push_cast; ring
  rw [hsplit]
  constructor
  · intro h; rw [← h]; ring
  · intro h; rw [h]; ring

/-- **The second derivative of the effective potential at a circular orbit** is
`(4 - d) k r^{-d}`. -/
theorem hasDerivAt_deriv_effectivePotential_gaussPotential (hd : d ≠ 2) (hm : m ≠ 0)
    (hr : r ≠ 0) (hcirc : ℓ ^ 2 = m * k * r ^ (4 - (d : ℤ))) :
    HasDerivAt (deriv (effectivePotential m ℓ (gaussPotential k d)))
      (((4 : ℝ) - d) * k * r ^ (-(d : ℤ))) r := by
  have h := hasDerivAt_deriv_effectivePotential (m := m) (ℓ := ℓ) (U := gaussPotential k d)
    (eventually_differentiableAt_gaussPotential hd hr) (hasDerivAt_deriv_gaussPotential hd hr) hr
  convert h using 1
  have e1 : r ^ (4 - (d : ℤ)) = r ^ (-(d : ℤ)) * r ^ 4 := by
    rw [← zpow_natCast, ← zpow_add₀ hr]; congr 1; push_cast; ring
  have e2 : r ^ ((1 - (d : ℤ)) - 1) = r ^ (-(d : ℤ)) := by congr 1; ring
  rw [hcirc, e1, e2]
  push_cast
  field_simp
  ring

omit m ℓ in
theorem four_sub_mul_pos_iff (hk : 0 < k) (hr : 0 < r) :
    0 < ((4 : ℝ) - d) * k * r ^ (-(d : ℤ)) ↔ d < 4 := by
  have hpos : 0 < k * r ^ (-(d : ℤ)) := mul_pos hk (zpow_pos hr _)
  rw [mul_assoc, mul_pos_iff_of_pos_right hpos, sub_pos]
  exact_mod_cast Iff.rfl

/-- **Circular orbits under the Gauss-law potential are Lyapunov stable for `d < 4`**. -/
theorem eventually_forall_mem_of_gaussPotential (hm : 0 < m) (hk : 0 < k) (hd : d ≠ 2)
    (hd4 : d < 4) (hr : 0 < r) (hcirc : ℓ ^ 2 = m * k * r ^ (4 - (d : ℤ)))
    {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 ((r, 0) : ℝ × ℝ)) :
    ∀ᶠ y in 𝓝 ((r, 0) : ℝ × ℝ), ∀ (γ : ℝ → ℝ × ℝ) (T : Set ℝ), IsOpen T → IsPreconnected T →
      (∀ t ∈ T, HasDerivAt γ ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (centralForceHamiltonian m (effectivePotential m ℓ (gaussPotential k d))) (γ t)) t) →
      (∀ t ∈ T, 0 < (γ t).1) → (∀ t ∈ T, DifferentiableAt ℝ (gaussPotential k d) (γ t).1) →
      ∀ t₀ ∈ T, γ t₀ = y → ∀ t ∈ T, γ t ∈ W :=
  eventually_forall_mem_of_deriv_effectivePotential_eq_zero_of_pos hm hr
    (eventually_differentiableAt_gaussPotential hd hr.ne')
    ((deriv_effectivePotential_gaussPotential_eq_zero_iff hd hm.ne' hr.ne').mpr hcirc)
    (hasDerivAt_deriv_effectivePotential_gaussPotential hd hm.ne' hr.ne' hcirc)
    ((four_sub_mul_pos_iff hk hr).mpr hd4) hW

/-- **Circular orbits under the Gauss-law potential are hyperbolic for `4 < d`**: the linearization
of the reduced system at `(r, p_r)` has the eigenvalue `κ > 0` with eigenvector `(1, m κ)`. -/
theorem hasEigenvector_of_gaussPotential (hm : 0 < m) (hk : 0 < k) (hd4 : 4 < d) (hr : 0 < r)
    (hcirc : ℓ ^ 2 = m * k * r ^ (4 - (d : ℤ))) (p_r : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ Module.End.HasEigenvector
      (fderiv ℝ ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (centralForceHamiltonian m (effectivePotential m ℓ (gaussPotential k d)))) (r, p_r) :
          Module.End ℝ (ℝ × ℝ)) κ (1, m * κ) := by
  have hd : d ≠ 2 := by omega
  have hd4' : (4 : ℝ) < d := by exact_mod_cast hd4
  have hpos : 0 < ((d : ℝ) - 4) * k * r ^ (-(d : ℤ)) / m :=
    div_pos (mul_pos (mul_pos (by linarith) hk) (zpow_pos hr _)) hm
  refine ⟨Real.sqrt (((d : ℝ) - 4) * k * r ^ (-(d : ℤ)) / m), Real.sqrt_pos.mpr hpos, ?_⟩
  refine hasEigenvector_fderiv_hamiltonianVectorField_centralForceHamiltonian_effectivePotential
    hr (eventually_differentiableAt_gaussPotential hd hr.ne')
    (hasDerivAt_deriv_effectivePotential_gaussPotential hd hm.ne' hr.ne' hcirc) hm.ne' p_r ?_
  rw [Real.sq_sqrt hpos.le]
  ring

end TauCeti
