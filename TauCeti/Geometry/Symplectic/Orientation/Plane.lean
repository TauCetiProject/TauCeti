/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Orientation

/-!
# Complex orientations of planes read in `ℂ`

Let `V` be a real plane with an almost complex structure `J`, and `L : V ≃ₗ[ℝ] ℂ` a real-linear
isomorphism. The complex orientation of `J` (`TauCeti.AlmostComplexStructure.orientation`) is the
orientation of every basis `(v, J v)`, `v ≠ 0`. So `L` carries it to the standard orientation of
`ℂ` exactly when `(L v, L (J v))` is a positive basis of `ℂ`, that is, when the area
`Im (conj (L v) * L (J v))` is positive
(`TauCeti.AlmostComplexStructure.map_orientation_eq_complex_orientation_iff`). In particular the
sign of this area does not depend on `v`.

This is how a real-valued criterion of the form `Im (conj (L n) * L (J n)) > 0`, for the
derivative `L` of a complex-valued normal coordinate, is read off from orientations: for a
coordinate of the normal plane of a pseudoholomorphic curve, it says that the coordinate carries
the complex orientation of the normal plane to that of `ℂ`.
-/

public section

open Module ComplexConjugate

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **The complex orientation of a plane, read in `ℂ`.** A real-linear isomorphism `L` from a plane
with an almost complex structure `J` to `ℂ` carries the complex orientation of `J` to the standard
orientation of `ℂ` exactly when `Im (conj (L v) * L (J v)) > 0`, for any nonzero `v`. -/
theorem map_orientation_eq_complex_orientation_iff (J : AlmostComplexStructure V)
    (hk : finrank ℝ V = 2) (L : V ≃ₗ[ℝ] ℂ) {v : V} (hv : v ≠ 0) :
    (J.orientation hk).map (Fin 2) L = Complex.orientation ↔ 0 < (conj (L v) * L (J v)).im := by
  let b : Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank (J.linearIndependent_pair hv) (by simp [hk])
  have hb : J.orientation hk = b.orientation :=
    J.orientation_eq_basis_orientation (n := 1) (b := b) (fun i ↦ by fin_cases i; simp [b]) hk
  rw [hb, ← Basis.orientation_map, Complex.orientation, eq_comm, Basis.orientation_eq_iff_det_pos]
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, b, Complex.mul_im, mul_comm]

end TauCeti.AlmostComplexStructure
