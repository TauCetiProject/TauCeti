/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.VonNeumannAlgebra
public import TauCeti.Analysis.CStarAlgebra.State.TraceKernel
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.VonNeumannAlgebra

/-!
# Normal vector traces on GNS von Neumann algebras

A tracial state extends to a faithful normal tracial state on the weak closure of its GNS
image. The commuting right action associated to the trace makes the GNS vector separating
for the generated von Neumann algebra. Thus the vector state is faithful there even when the
original trace is not faithful.

See N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*, Chapter 2.
-/

public section

open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The GNS vector functional is normal on the generated von Neumann algebra. -/
theorem PositiveLinearMap.isNormalFunctional_gnsVectorState (f : A →ₚ[ℂ] ℂ) :
    f.gnsVonNeumannAlgebra.IsNormalFunctional f.gnsVectorState.toPositiveLinearMap.toLinearMap := by
  have heq : f.gnsVectorState.toPositiveLinearMap.toLinearMap =
      f.gnsVonNeumannAlgebra.innerLinearMap f.gnsVector f.gnsVector := by
    ext x
    exact (f.gnsVectorState_apply x).trans
      (f.gnsVonNeumannAlgebra.innerLinearMap_apply _ _ x).symm
  rw [heq]
  exact VonNeumannAlgebra.isNormalFunctional_innerLinearMap _ _ _

namespace PositiveContinuousLinearMap

/-- The GNS vector state of a tracial state is tracial and normalized. -/
theorem IsTracialState.gnsVectorState {τ : A →P[ℂ] ℂ} (hτ : τ.IsTracialState) :
    τ.gnsVectorState.IsTracialState :=
  isTracialState_iff_map_one.mpr
    ⟨τ.gnsVectorState_one.trans (isTracialState_iff_map_one.mp hτ).1,
      τ.gnsVectorState_mul_comm hτ.map_mul_comm⟩

/-- A tracial positive functional induces a faithful vector trace on its GNS weak closure. -/
theorem isFaithfulTrace_gnsVectorState (τ : A →P[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) : τ.gnsVectorState.IsFaithfulTrace := by
  have hsep := τ.isSeparating_gnsNonUnitalVector hτ
  rw [gnsNonUnitalVector_eq_gnsVector] at hsep
  refine isFaithfulTrace_iff.mpr fun x hx => Subtype.ext (hsep.eq_zero x.property ?_)
  rwa [PositiveLinearMap.gnsVectorState_star_mul_self, Complex.ofReal_eq_zero,
    sq_eq_zero_iff, norm_eq_zero] at hx

end PositiveContinuousLinearMap
