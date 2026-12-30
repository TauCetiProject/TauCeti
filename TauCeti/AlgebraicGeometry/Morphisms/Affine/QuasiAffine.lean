/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Affine morphisms from quasi-affine schemes

A universally closed morphism from a quasi-affine scheme is affine. Its graph in the product of
the target and the spectrum of the source's global sections is a closed immersion.

A quasi-affine scheme `X` whose ring of global functions is Artinian is affine: it is an open
subscheme of the spectrum of that ring, which is finite and discrete. So a quasi-affine scheme over
a field is finite as soon as its global functions form a finite-dimensional vector space.

The characterization of quasi-affineness via global sections is
[Stacks Project, Tag 01P9](https://stacks.math.columbia.edu/tag/01P9).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- A quasi-affine scheme whose ring of global functions is Artinian is affine. -/
theorem Scheme.IsQuasiAffine.isAffine_of_isArtinianRing {X : Scheme.{u}} [X.IsQuasiAffine]
    [IsArtinianRing Γ(X, ⊤)] : IsAffine X := by
  -- The points of `Spec R` are by definition the prime ideals of `R`.
  have : DiscreteTopology (Spec Γ(X, ⊤)) := inferInstanceAs (DiscreteTopology (PrimeSpectrum _))
  have : Finite (Spec Γ(X, ⊤)) := inferInstanceAs (Finite (PrimeSpectrum _))
  have : DiscreteTopology X := X.toSpecΓ.isEmbedding.discreteTopology
  have : Finite X := .of_injective _ X.toSpecΓ.isEmbedding.injective
  infer_instance

/-- A morphism from a quasi-affine scheme to an affine scheme with Artinian ring of functions, for
instance the spectrum of a field, is finite if it makes the global functions of the source a finite
module over those of the target. -/
theorem IsFinite.of_isQuasiAffine_of_finite_appTop {X Y : Scheme.{u}} [X.IsQuasiAffine] [IsAffine Y]
    [IsArtinianRing Γ(Y, ⊤)] (f : X ⟶ Y) (hf : f.appTop.hom.Finite) : IsFinite f := by
  algebraize [f.appTop.hom]
  have : IsArtinianRing Γ(X, ⊤) := .of_finite Γ(Y, ⊤) _
  have : IsAffine X := Scheme.IsQuasiAffine.isAffine_of_isArtinianRing
  have : IsFinite (Spec.map f.appTop) := (IsFinite.SpecMap_iff _).mpr hf
  -- Under `X ≅ Spec Γ(X, ⊤)` and `Y ≅ Spec Γ(Y, ⊤)`, the morphism `f` is `Spec.map f.appTop`.
  rw [← Category.comp_id f, ← IsIso.hom_inv_id Y.toSpecΓ, Scheme.toSpecΓ_naturality_assoc]
  infer_instance

end AlgebraicGeometry

namespace AlgebraicGeometry.IsAffineHom

/-- A universally closed morphism from a quasi-affine scheme is affine. -/
theorem of_universallyClosed_of_isQuasiAffine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversallyClosed f] [X.IsQuasiAffine] : IsAffineHom f := by
  let affinization := Spec Γ(X, ⊤)
  let graph : X ⟶ Y ⨯ affinization := prod.lift f X.toSpecΓ
  have : IsAffineHom (prod.fst : Y ⨯ affinization ⟶ Y) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasBinaryProduct' Y affinization).flip (by
        dsimp [affinization]
        infer_instance)
  have : UniversallyClosed (graph ≫ prod.fst) := by
    simpa [graph] using (inferInstance : UniversallyClosed f)
  have : UniversallyClosed graph := UniversallyClosed.of_comp_of_isSeparated graph prod.fst
  have : IsImmersion (graph ≫ prod.snd) := by
    simpa [graph] using (inferInstance : IsImmersion X.toSpecΓ)
  have : IsImmersion graph := IsImmersion.of_comp graph prod.snd
  have : IsClosedImmersion graph := .of_isPreimmersion graph graph.isClosedMap.isClosed_range
  simpa [graph] using (inferInstance : IsAffineHom (graph ≫ prod.fst))

end AlgebraicGeometry.IsAffineHom
