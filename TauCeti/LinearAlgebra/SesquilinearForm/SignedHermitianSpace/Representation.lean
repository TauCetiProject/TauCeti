/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry

/-!
# The conjugation representation of the unitary group

For a signed hermitian space `(V, h)` over a commutative ring `K` with involution, this file
defines the conjugation representation `g • a = g a g⁻¹` of the unitary group `U(V)` on the
endomorphisms `End(V)`, and identifies the stabilizer of an endomorphism `a` with the centralizer
of `a` in `U(V)`.

## Main definitions

* `TauCeti.SignedHermitianSpace.conjRepresentation`: the conjugation representation of `U(V)` on
  `End(V)`.

## Main statements

* `TauCeti.SignedHermitianSpace.mem_stabilizer_conjRepresentation_iff`: `g ∈ U(V)` stabilizes `a`
  under conjugation exactly when `g` commutes with `a`.
-/

public section

namespace TauCeti.SignedHermitianSpace

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {σ : K →+* K} {ε : ℤˣ}
  (H : SignedHermitianSpace K V σ ε)

/-- The **conjugation representation** of the unitary group `U(V)` of a signed hermitian space on
`End(V)`: `g • a = g a g⁻¹`. It is Mathlib's representation `Representation.linHom` on linear maps,
for the tautological action of `U(V)` on both sides. -/
noncomputable def conjRepresentation : Representation K H.form.isometryGroup (Module.End K V) :=
  Representation.linHom
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp H.form.isometryGroup.subtype)
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp H.form.isometryGroup.subtype)

/-- The conjugation representation acts by `g • a = g a g⁻¹`. -/
@[simp]
theorem conjRepresentation_apply (g : H.form.isometryGroup) (a : Module.End K V) :
    H.conjRepresentation g a = (g : V ≃ₗ[K] V).conj a :=
  LinearMap.ext fun _ ↦ by
    simp [conjRepresentation, Representation.linHom_apply, LinearEquiv.conj_apply]

variable {H} in
/-- An element of `U(V)` stabilizes `a` under conjugation exactly when it commutes with `a`: the
stabilizer of `a` is the centralizer of `a` in `U(V)`. -/
theorem mem_stabilizer_conjRepresentation_iff {g : H.form.isometryGroup} {a : Module.End K V} :
    g ∈ H.conjRepresentation.stabilizer a ↔ Commute ((g : V ≃ₗ[K] V) : Module.End K V) a := by
  rw [Representation.mem_stabilizer, conjRepresentation_apply, commute_iff_eq,
    LinearEquiv.conj_apply]
  constructor
  · intro h
    refine LinearMap.ext fun v ↦ ?_
    simpa using LinearMap.congr_fun h ((g : V ≃ₗ[K] V) v)
  · intro h
    refine LinearMap.ext fun v ↦ ?_
    simpa using LinearMap.congr_fun h ((g : V ≃ₗ[K] V).symm v)

end TauCeti.SignedHermitianSpace
