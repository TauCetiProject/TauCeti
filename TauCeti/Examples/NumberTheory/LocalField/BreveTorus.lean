/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.Torus.AlgClosedResidue
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue

/-!
# Norms and tori over the completed maximal unramified extension

Let `E` be a nonarchimedean local field and `Breve E` the completion of its maximal unramified
extension. Its valuation ring is a complete discrete valuation ring with algebraically closed
residue field. These examples check that the general theorems apply to it: norms from finite
separable extensions of `Breve E` are surjective, and `H¹(Breve E, T) = 1` for every torus `T` over
`Breve E`, in terms of cocycles. The torus need not be defined over `E`, and need not split over
`Breve E`.
-/

open TauCeti TauCeti.MaxUnramifiedCompletion ValuativeRel

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {L : Type u} [Field L] [Algebra (Breve E) L]
  [FiniteDimensional (Breve E) L]

example [Algebra.IsSeparable (Breve E) L] :
    Function.Surjective (Algebra.norm (Breve E) : L → Breve E) :=
  norm_surjective_of_isAlgClosed_residueField 𝒪[Breve E] (Breve E) L

example [IsGalois (Breve E) L] {T : FiniteTypeCommHopfAlgCat.{u, u} (Breve E)}
    (hT : torusCommHopfAlgProperty (Breve E) T)
    (c : Gal(L/Breve E) → WithConv (T →ₐ[Breve E] L))
    (hc : ∀ γ δ, c (γ * δ) = c γ * AlgHom.mapValue (γ : L →ₐ[Breve E] L) (c δ)) :
    ∃ b : WithConv (T →ₐ[Breve E] L), ∀ γ : Gal(L/Breve E),
      c γ = b⁻¹ * AlgHom.mapValue (γ : L →ₐ[Breve E] L) b :=
  hT.exists_eq_inv_mul_mapValue_of_isAlgClosed_residueField 𝒪[Breve E] c hc
