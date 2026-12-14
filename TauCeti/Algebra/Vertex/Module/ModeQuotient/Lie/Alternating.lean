/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Skew.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Rat

/-!
# Alternation of the mode bracket

The quotient bracket is alternating, obtained from skew symmetry by cancelling two
through the rational scalar action of the ambient commutative algebra.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The local ℚ≥0-action on the coefficient ring, inherited through ℚ. -/
local instance alternatingModuleNNRat : Module ℚ≥0 𝕜 :=
  Module.compHom 𝕜 (algebraMap ℚ≥0 ℚ)

/-- The quotient bracket is skew-symmetric on all classes. -/
theorem bracket_skew (A : FormalVertexAxioms 𝕜 V) (q r : ModeQuotient A) :
    bracket A q r = -bracket A r q := by
  have h : bracket A = -(bracket A).flip := by
    apply ext A
    intro a m
    apply ext A
    intro b k
    simpa only [LinearMap.neg_apply, LinearMap.flip_apply] using
      bracket_generator_skew A a b m k
  exact LinearMap.congr_fun₂ h q r

/-- The mode bracket is alternating, without assuming a nonzero quotient. -/
@[simp]
theorem bracket_self (A : FormalVertexAxioms 𝕜 V) (q : ModeQuotient A) :
    bracket A q q = 0 := by
  let : Module ℚ (ModeQuotient A) := Module.compHom _ (algebraMap ℚ 𝕜)
  have h : (2 : ℚ) • bracket A q q = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (bracket_skew A q q)
  calc
    bracket A q q = (1 : ℚ) • bracket A q q := (one_smul ℚ _).symm
    _ = ((2 : ℚ)⁻¹ * 2) • bracket A q q := by norm_num
    _ = (2 : ℚ)⁻¹ • ((2 : ℚ) • bracket A q q) := by rw [mul_smul]
    _ = 0 := by rw [h, smul_zero]

end TauCeti.FormalVertexAxioms.ModeQuotient
