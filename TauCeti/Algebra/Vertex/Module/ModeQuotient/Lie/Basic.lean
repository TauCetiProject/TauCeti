/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Alternating
public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Jacobi.Basic
public import Mathlib.Algebra.Lie.Basic

/-!
# The mode Lie algebra

The bilinear quotient bracket defines a Lie ring and a scalar Lie algebra on
the derivative quotient. These structures are named definitions rather than
global instances because the carrier is a generic submodule quotient.
Use `letI := lieRing A` and `letI := lieAlgebra A` to install them locally.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
The mode construction follows Frenkel–Ben-Zvi, *Vertex Algebras and Algebraic
Curves*, §4.1, and Borcherds, *Vertex algebras, Kac–Moody algebras, and the Monster*.
-/

public section
noncomputable section

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The local ℚ≥0-action on the coefficient ring, inherited through ℚ. -/
local instance basicModuleNNRat : Module ℚ≥0 𝕜 := Module.compHom 𝕜 (algebraMap ℚ≥0 ℚ)

/-- The mode Lie ring, installed locally with `letI := lieRing A`. -/
@[expose, instance_reducible]
def lieRing (A : FormalVertexAxioms 𝕜 V) : LieRing (ModeQuotient A) where
  bracket := fun q r ↦ bracket A q r
  add_lie q r s := by simp only [map_add, LinearMap.add_apply]
  lie_add q r s := by simp only [map_add]
  lie_self := bracket_self A
  leibniz_lie := bracket_leibniz A

/-- The locally installed Lie bracket is the bilinear quotient bracket. -/
@[simp]
theorem lie_eq_bracket (A : FormalVertexAxioms 𝕜 V) (q r : ModeQuotient A) :
    letI := lieRing A
    ⁅q, r⁆ = bracket A q r := (rfl)

/-- The scalar Lie algebra, installed locally after `letI := lieRing A`. -/
@[expose, instance_reducible]
def lieAlgebra (A : FormalVertexAxioms 𝕜 V) :
    letI := lieRing A
    LieAlgebra 𝕜 (ModeQuotient A) :=
  letI := lieRing A
  { lie_smul := fun c q r ↦ map_smul (bracket A q) c r }

end TauCeti.FormalVertexAxioms.ModeQuotient
