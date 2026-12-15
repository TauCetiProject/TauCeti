/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry

import TauCeti.LinearAlgebra.End.Regular

/-!
# The conjugation representation of the unitary group

For a signed hermitian space `(V, h)` over a commutative ring `K` with involution, this file
defines the conjugation representation `g • a = g a g⁻¹` of the unitary group `U(V)` on the
endomorphisms `End(V)`, and identifies the stabilizer of an endomorphism `a` with the centralizer
of `a` in `U(V)`.

Over a field, when `a` is regular, that is its minimal polynomial is its characteristic polynomial
(for instance when its characteristic polynomial is separable), every endomorphism commuting with
`a` is a polynomial in `a`. So the centralizer of `a` in `U(V)` consists of the unitary elements of
the commutative algebra `K[a]`, and it is commutative. For a self-adjoint `a` with separable
characteristic polynomial, these are the points of the centralizer torus of `a` in `U(V)`.

## Main definitions

* `TauCeti.SignedHermitianSpace.conjRepresentation`: the conjugation representation of `U(V)` on
  `End(V)`.

## Main statements

* `TauCeti.SignedHermitianSpace.mem_stabilizer_conjRepresentation_iff`: `g ∈ U(V)` stabilizes `a`
  under conjugation exactly when `g` commutes with `a`.
* `TauCeti.SignedHermitianSpace.mem_stabilizer_conjRepresentation_iff_mem_adjoin`: for regular `a`,
  `g ∈ U(V)` stabilizes `a` exactly when `g` lies in `K[a]`.
* `TauCeti.SignedHermitianSpace.isMulCommutative_stabilizer_conjRepresentation`: the centralizer
  of a regular `a` in `U(V)` is commutative.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §1.5.4, Lemma 1.8 (the centralizer of a
  regular semisimple Hermitian endomorphism).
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

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {σ : K →+* K} {ε : ℤˣ} {H : SignedHermitianSpace K V σ ε} {a : Module.End K V}

/-- **The centralizer of a regular endomorphism in the unitary group.** If the minimal polynomial
of `a` is its characteristic polynomial, an element of `U(V)` stabilizes `a` under conjugation
exactly when it is a polynomial in `a`: the centralizer of `a` in `U(V)` consists of the unitary
elements of `K[a]`. -/
theorem mem_stabilizer_conjRepresentation_iff_mem_adjoin (h : minpoly K a = a.charpoly)
    {g : H.form.isometryGroup} :
    g ∈ H.conjRepresentation.stabilizer a ↔
      ((g : V ≃ₗ[K] V) : Module.End K V) ∈ Algebra.adjoin K {a} := by
  rw [mem_stabilizer_conjRepresentation_iff]
  exact ⟨fun hg ↦ Module.End.mem_adjoin_singleton_of_commute h hg.symm,
    fun hg ↦ (Algebra.commute_of_mem_adjoin_self hg).symm⟩

/-- **The centralizer of a regular endomorphism in the unitary group is commutative.** If the
minimal polynomial of `a` is its characteristic polynomial, any two elements of `U(V)` commuting
with `a` commute with each other. -/
theorem isMulCommutative_stabilizer_conjRepresentation (h : minpoly K a = a.charpoly) :
    IsMulCommutative (H.conjRepresentation.stabilizer a) := by
  refine .of_setLike_mul_comm fun g hg g' hg' ↦ ?_
  rw [mem_stabilizer_conjRepresentation_iff] at hg hg'
  have hc := Module.End.commute_of_commute_of_commute h hg.symm hg'.symm
  refine Subtype.ext <| LinearEquiv.toLinearMap_injective ?_
  simpa only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap_mul] using hc.eq

end Field

end TauCeti.SignedHermitianSpace
