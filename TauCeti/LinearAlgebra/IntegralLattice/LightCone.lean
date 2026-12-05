/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.QuadraticForm.LightCone

/-!
# The light cone of an integral lattice of positive index one

For an integral lattice `L` with nondegenerate form and positive index of inertia at most one,
such as a hyperbolic lattice of signature `(1, 0, n)`, the vectors of positive square form two
opposite cones. A nonzero vector `x` of nonnegative square pairs with the same sign with every
vector of one of these cones. This is the lattice form of the light-cone lemma
`QuadraticForm.sign_polar_eq_sign_polar`.

## Main results

* `TauCeti.IntegralLattice.form_pos_of_form_pos_of_sigPos_le_one`: if `h` and `z` have positive
  square and `z · h > 0`, then a nonzero `x` of nonnegative square with `x · z > 0` has
  `x · h > 0`.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

/-- **The light-cone lemma for integral lattices.** For a lattice with nondegenerate form and
positive index at most one, if `h` and `z` have positive square and `z · h > 0`, then every nonzero
`x` of nonnegative square with `x · z > 0` also has `x · h > 0`. -/
theorem form_pos_of_form_pos_of_sigPos_le_one (hL : L.form.Nondegenerate) (hsig : L.sigPos ≤ 1)
    {x z h : V} (hx : 0 ≤ L.form x x) (hx0 : x ≠ 0) (hz : 0 < L.form z z) (hh : 0 < L.form h h)
    (hxz : 0 < L.form x z) (hzh : 0 < L.form z h) : 0 < L.form x h := by
  have := L.finiteDimensional
  have hpolar (a b : V) : QuadraticMap.polar L.form.toQuadraticMap a b = 2 * L.form a b := by
    rw [LinearMap.BilinMap.polar_toQuadraticMap, L.isSymm.eq b a]
    ring
  have hsign := QuadraticForm.sign_polar_eq_sign_polar (x := x) (y := z) (z := h)
    ((LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff L.isSymm).2 hL) hsig
    (by rwa [LinearMap.BilinMap.toQuadraticMap_apply]) hx0
    (by rwa [LinearMap.BilinMap.toQuadraticMap_apply])
    (by rwa [LinearMap.BilinMap.toQuadraticMap_apply]) (by rw [hpolar]; linarith)
  rw [hpolar, hpolar, sign_pos (by linarith), eq_comm, sign_eq_one_iff] at hsign
  linarith

end TauCeti.IntegralLattice
