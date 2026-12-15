/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Limit

/-!
# The shift identity at lattice points

At a lattice point `x = h j` the interpolant takes the lattice values, so the shift identity
`TauCeti.SymmetricHyperbolic.LatticeGrid.interp_add_natCast_mul_smul_single_sub` reduces to the
discrete telescoping identity `v (j + q eᵢ) − v j = h ∑_{l < q} D₊ᵢ v (j + l eᵢ)`.
-/

open TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

example {h : ℝ} (hh : h ≠ 0) (v : (Fin n → ℤ) → Fin N → ℝ) (i : Fin n) (q : ℕ)
    (j : Fin n → ℤ) :
    v (j + (q : ℤ) • Pi.single i 1) - v j =
      h • ∑ l ∈ Finset.range q, fwdQuotFun h (Pi.single i 1) v (j + (l : ℤ) • Pi.single i 1) := by
  have hpt (m : ℕ) : gridPoint h j + ((m : ℝ) * h) • EuclideanSpace.single i 1 =
      WithLp.toLp 2 fun k ↦ h * ((j + (m : ℤ) • Pi.single i 1 : Fin n → ℤ) k : ℝ) := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp
      ring
    · simp [hk]
  have h0 : gridPoint h j = WithLp.toLp 2 fun k ↦ h * (j k : ℝ) := by
    ext k
    simp
  have := interp_add_natCast_mul_smul_single_sub h v i q (gridPoint h j)
  simp only [hpt, interp_toLp_mul hh] at this
  rw [h0, interp_toLp_mul hh] at this
  exact this
