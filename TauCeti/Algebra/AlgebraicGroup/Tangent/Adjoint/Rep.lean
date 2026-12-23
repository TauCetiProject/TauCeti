/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The adjoint representation along a homomorphism, as a bundled representation

For a homomorphism `φ : Γ →* G(B)` into the points of an affine group `G = Spec A`,
`MonoidHom.adRep φ` is the representation of `Γ` on `Lie(G)(B)` through `φ` and the adjoint
representation `Derivation.adRepresentation`, as an object of `Rep B Γ`.
-/

public section

open TauCeti

universe v w

variable {R Γ : Type*} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [CommRing B] [Algebra R B] [Monoid Γ]

/-- The adjoint representation of `Γ` on `Lie(G)(B)` through `φ : Γ →* G(B)`. -/
noncomputable abbrev MonoidHom.adRep
    (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) : Rep.{max v w} B Γ :=
  Rep.of ((Derivation.adRepresentation B).comp φ)

/-- The adjoint action of a homomorphism acts by the adjoint derivation at its value. -/
-- For directed rewrites. The simp set already reduces this via Derivation.adRepresentation_apply.
theorem MonoidHom.adRep_ρ_apply
    (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) (γ : Γ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    φ.adRep.ρ γ x = x.adDerivation B (φ γ) := by
  simp only [MonoidHom.adRep, MonoidHom.comp_apply, Derivation.adRepresentation_apply]

end
