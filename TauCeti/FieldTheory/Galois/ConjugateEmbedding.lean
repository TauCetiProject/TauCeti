/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology

import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.KrullTopology

/-!
# Conjugation along an isomorphism is an open embedding of Galois groups

Let `c : Ω' ≃ₐ[F] Ω` be an isomorphism of field extensions of `F`, let `E' / F` be a finite
extension in `Ω'` and `E / F` an algebraic one in `Ω`, and let `φ : Gal(Ω'/E') →* Gal(Ω/E)` satisfy
`φ g (c x) = c (g x)`, so that `φ g = c ∘ g ∘ c⁻¹`. It is the restriction to `Gal(Ω'/E')`, which is
open in `Gal(Ω'/F)`, of the isomorphism `Gal(Ω'/F) ≃ Gal(Ω/F)` given by conjugation, hence it is an
open embedding.

## Main results

* `AlgEquiv.isOpenEmbedding_of_apply_apply_eq`: `φ` is an open embedding for the Krull topologies.
-/

public section

/-- **Conjugation is an open embedding of Galois groups.** Let `c : Ω' ≃ Ω` be an isomorphism over
`F`, and let `E / F` be algebraic and `E' / F` finite. A homomorphism `φ : Gal(Ω'/E') →* Gal(Ω/E)`
with `φ g (c x) = c (g x)` is an open embedding. -/
theorem AlgEquiv.isOpenEmbedding_of_apply_apply_eq {F E E' Ω Ω' : Type*} [Field F] [Field E]
    [Field E'] [Field Ω] [Field Ω'] [Algebra F E] [Algebra F E'] [Algebra F Ω] [Algebra F Ω']
    [Algebra E Ω] [Algebra E' Ω'] [IsScalarTower F E Ω] [IsScalarTower F E' Ω']
    [Algebra.IsAlgebraic F E] [FiniteDimensional F E'] (c : Ω' ≃ₐ[F] Ω)
    (φ : Gal(Ω'/E') →* Gal(Ω/E)) (hφ : ∀ g x, φ g (c x) = c (g x)) :
    Topology.IsOpenEmbedding φ := by
  have h : ⇑(AlgEquiv.restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)) ∘ φ =
      c.autCongrContinuousMulEquiv ∘ (AlgEquiv.restrictScalarsHom F : Gal(Ω'/E') →* Gal(Ω'/F)) := by
    ext g x
    simpa using hφ g (c.symm x)
  have hE := AlgEquiv.isEmbedding_restrictScalarsHom F E Ω
  have hφ' : Topology.IsOpenEmbedding
      (⇑(AlgEquiv.restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)) ∘ φ) := by
    rw [h]
    exact c.autCongrContinuousMulEquiv.toHomeomorph.isOpenEmbedding.comp
      (AlgEquiv.isOpenEmbedding_restrictScalarsHom F E' Ω')
  refine ⟨hE.of_comp_iff.1 hφ'.isEmbedding, ?_⟩
  rw [← hE.injective.preimage_image (Set.range φ), ← Set.range_comp]
  exact hφ'.isOpen_range.preimage hE.continuous
