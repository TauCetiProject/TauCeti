/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Jacobi.Generator

/-!
# The Leibniz identity of the quotient bracket

The generator Leibniz law extends by linearity to every triple of classes
in the derivative quotient.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The local ℚ≥0-action on the coefficient ring, inherited through ℚ. -/
local instance jacobiBasicModuleNNRat : Module ℚ≥0 𝕜 :=
  Module.compHom 𝕜 (algebraMap ℚ≥0 ℚ)

/-- The mode bracket satisfies the Jacobi identity in Leibniz form on all classes. -/
theorem bracket_leibniz (A : FormalVertexAxioms 𝕜 V) (q r s : ModeQuotient A) :
    bracket A q (bracket A r s) =
      bracket A (bracket A q r) s + bracket A r (bracket A q s) := by
  let t := ((LinearMap.llcomp 𝕜 (ModeQuotient A) (ModeQuotient A) (ModeQuotient A)).comp
    (bracket A)).compl₂ (bracket A)
  have h : t = (bracket A).compr₂ (bracket A) + t.flip := by
    apply ext A
    intro a m
    apply ext A
    intro b k
    apply ext A
    intro c l
    simpa only [t, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.llcomp_apply',
      LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.flip_apply] using
      bracket_generator_leibniz A a b c m k l
  simpa only [t, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.llcomp_apply',
    LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.flip_apply] using
    LinearMap.congr_fun (LinearMap.congr_fun₂ h q r) s

end TauCeti.FormalVertexAxioms.ModeQuotient
