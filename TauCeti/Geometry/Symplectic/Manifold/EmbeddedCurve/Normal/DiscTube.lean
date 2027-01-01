/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Embedding
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Basic

/-!
# Pseudoholomorphic normal discs around an embedded pseudoholomorphic curve

Let `C` be an embedded closed pseudoholomorphic curve
(`TauCeti.EmbeddedPseudoholomorphicCurve`) in a σ-compact Hausdorff almost complex four-manifold
`(X, J)`. Then, for every `m`, `C` has an open neighbourhood `U` with a `C^m` submersion `p : U → C`
whose fibres are embedded pseudoholomorphic discs, the one over each point of `C` being centred
there and transverse to `C`
(`TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_foliation`).

This is the case of a curve in `TauCeti.SmoothEmbedding.exists_isOpen_foliation`: the smooth
embedding of `C` has `J`-invariant tangent planes. The neighbourhood is the tube of normal discs
(`TauCeti.SmoothEmbedding.IsNormalDiscTube`) of `C` for a metric on `X` for which `J` is orthogonal.

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_foliation`: the foliation of a neighbourhood
  of the curve by transverse embedded pseudoholomorphic discs.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Metric Module Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.EmbeddedPseudoholomorphicCurve

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {J : SmoothAlmostComplexStructure I X}

/-- **A neighbourhood of an embedded pseudoholomorphic curve is foliated by transverse
pseudoholomorphic discs.** Let `C` be an embedded closed pseudoholomorphic curve in a σ-compact
Hausdorff almost complex four-manifold `X`, and let `m : ℕ`. There are an open neighbourhood `U` of
`C`, a map `p : X → C` which on `U` is `C^m` with surjective differentials, a radius `R > 0` and
maps `D z : ℂ → X`, one for each point `z` of `C`, such that on the disc of radius `R`

* `D z` is a pseudoholomorphic immersion and a topological embedding, with `D z 0 = C z`,
  transverse to `C` at `C z`;
* the image of `D z` is the fibre of `p` over `z` in `U`.

The parametrizations `D z` are not asserted to depend continuously on `z`. -/
theorem exists_isOpen_foliation [SigmaCompactSpace X] (C : EmbeddedPseudoholomorphicCurve J)
    (hE : finrank ℝ E = 4) (m : ℕ) :
    ∃ U : Set X, IsOpen U ∧ range C.toSmoothEmbedding ⊆ U ∧ ∃ p : X → C.carrier,
      ContMDiffOn I 𝓘(ℝ, ℂ) m p U ∧
      (∀ y ∈ U, Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) p y)) ∧
      ∃ R > 0, ∃ D : C.carrier → ℂ → X,
        (∀ z, D z 0 = C.toSmoothEmbedding z) ∧
        (∀ z, IsEmbedding ((ball (0 : ℂ) R).domRestrict (D z))) ∧
        (∀ z, ∀ a ∈ ball (0 : ℂ) R, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (D z) a)) ∧
        (∀ z, ∀ a ∈ ball (0 : ℂ) R, IsPseudoholomorphicAt
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J (D z) a) ∧
        (∀ z (u : TangentSpace 𝓘(ℝ, ℂ) z) (a : ℂ),
          (mfderiv 𝓘(ℝ, ℂ) I C.toSmoothEmbedding z u : E) = mfderiv 𝓘(ℝ, ℂ) I (D z) 0 a →
            a = 0) ∧
        ∀ z, D z '' ball 0 R = U ∩ p ⁻¹' {z} :=
  have : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier := IsManifold.restrictScalars ℝ C.isManifold
  C.toSmoothEmbedding.exists_isOpen_foliation J (by simp)
    (C.mapsTo_tangentRange_toSmoothEmbedding (by simp)) (by simp [hE]) m

end TauCeti.EmbeddedPseudoholomorphicCurve
