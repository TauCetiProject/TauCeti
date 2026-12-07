/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.LinearAlgebra.Complex.Complexification

/-!
# Coordinates in the complexification of a real basis

A basis `b` of a real vector space `X` is also a complex basis of its complexification `X_ℂ`, the
basis `IsBaseChange.basis b (TauCeti.Complexification.isBaseChange X)` with vectors
`Complexification.ofReal (b i)` (`IsBaseChange.basis_apply`). This file computes its coordinates:
the coordinate of `x + i y` along `b l` is `b_l*(x) + i b_l*(y)`
(`Module.Basis.repr_isBaseChange_basis_complexification`). So the components of a vector of
`X_ℂ` in this basis are those of its real and imaginary parts in `b`, put together, which is how
vectors of a complexified vector bundle are read in a real frame.
-/

public section

namespace Module.Basis

open TauCeti TauCeti.Complexification

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ι : Type*} (b : Module.Basis ι ℝ X)

/-- **Coordinates in the complexification of a real basis.** In the complex basis of `X_ℂ` given by
a real basis `b` of `X`, the coordinate of `z = re z + i im z` along `b l` is
`b_l*(re z) + i b_l*(im z)`. -/
@[simp]
theorem repr_isBaseChange_basis_complexification (z : Complexification X) (l : ι) :
    (IsBaseChange.basis b (Complexification.isBaseChange X)).repr z l =
      (b.repr z.re l : ℂ) + Complex.I * b.repr z.im l := by
  have hz : z = ofReal z.re + Complex.I • ofReal z.im := by
    ext <;> simp [smul_re, smul_im]
  have h (x : X) : (IsBaseChange.basis b (Complexification.isBaseChange X)).repr (ofReal x) l =
      b.repr x l := by
    rw [← ofRealLm_apply, IsBaseChange.basis_repr_comp_apply]
    simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, h, h, smul_eq_mul]

end Module.Basis
