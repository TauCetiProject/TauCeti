/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
import TauCeti.Geometry.Manifold.Morse.Deformation.Homology
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric
import TauCeti.Topology.VectorBundle.MayerVietoris.Basic

/-!
# Vanishing below the Morse index across a Morse–Bott level

Let `i : S → M` be a nondegenerate critical submanifold of a smooth function `f` on the level
`f = c`, with Morse index `r` along it, and let `a < c < b` be such that the band `f⁻¹[a, b]` is
compact and all its critical points lie on `i`. Crossing the level has the relative homology of the
Thom pair `(ν⁻, ν⁻₀)` of the negative normal bundle `ν⁻` of rank `r`
(`nonempty_singularHomology_sublevelPair_iso_thomPair`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`), which vanishes below the rank over
the compact base `S` (`TauCeti.isZero_singularHomology_thomPair_of_compactSpace`). Consequently:

* `isZero_singularHomology_sublevelPair_of_lt` (in the namespace
  `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`): the relative homology
  `Hₖ({f ≤ b}, {f ≤ a})` vanishes for `k < r`, with coefficients in any abelian category with
  coproducts;
* `isZero_singularCohomology_sublevelPair_of_lt`: the relative cohomology
  `Hᵐ({f ≤ b}, {f ≤ a}; R, N)` vanishes for `m < r` whenever the chain coefficients `R` are
  projective.

These results depend only on the Thom pair identification from
`TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair`, without orientation theory or twisted
coefficients.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Module Set
open scoped ContDiff Manifold

universe u

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] {E' H' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S] [ChartedSpace H' S]
  [IsManifold J ∞ S] {f : M → ℝ} {i : SmoothEmbedding J I ∞ S M}
  (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {a b c : ℝ}
  (hc : ∀ s, f (i s) = c) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
  (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ range i)

include h hfs hc hac hcb hcompact hcrit in
/-- **Across a Morse–Bott level the relative homology vanishes below the index.** Let
`i : S → M` be a nondegenerate critical submanifold of a smooth function `f` on a Hausdorff,
second-countable, finite-dimensional, boundaryless manifold, with `f = c` along `i` and Morse
index `r` at every point of `i`. Let `a < c < b` be such that the band `f⁻¹[a, b]` is compact and
all its critical points lie on `i`. Then `Hₖ({f ≤ b}, {f ≤ a}) = 0` for `k < r`, with coefficients
in any abelian category with coproducts. -/
theorem isZero_singularHomology_sublevelPair_of_lt {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r)
    {C : Type*} [Category C] [Abelian C] [HasCoproducts.{u} C] (R : C) {k : ℕ} (hk : k < r) :
    IsZero ((sublevelPair f (hac.trans hcb).le).singularHomology R k) := by
  cases isEmpty_or_nonempty S with
  | inl _ =>
    exact isZero_singularHomology_sublevelPair_of_isEmpty hfs (hac.trans hcb).le hcompact hcrit R k
  | inr _ =>
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    have := h.toIsCriticalSubmanifold.compactSpace_of_isCompact_preimage_Icc (hfs.of_le (by simp))
      hc hac.le hcb.le hcompact hcrit
    have : T2Space S := i.isEmbedding.t2Space
    -- Choose a smooth fibre metric `g` on the normal bundle, modelled on a Euclidean space; the
    -- negative normal spaces relative to `g` form a vector bundle of rank `r`.
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ E'))) =
        finrank ℝ E - finrank ℝ E' := finrank_euclideanSpace_fin
    let := i.normalSpaceFiberBundle hn hdim
    let := i.normalSpaceVectorBundle hn hdim
    obtain ⟨g⟩ := i.nonempty_contMDiffRiemannianMetric_normalSpace hn hdim
    let := subbundleTopology (EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ E')))
      (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    have hV := h.hasLocalSubbundleFrames_negativeNormalSpace hn hfs hdim g hr
    let := hV.fiberBundle
    have := hV.vectorBundle
    obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_thomPair hn hfs hc hac hcb hcompact
      hcrit hdim g hr R k
    exact (isZero_singularHomology_thomPair_of_compactSpace R (by simpa using hk)).of_iso e

include h hfs hc hac hcb hcompact hcrit in
/-- **Across a Morse–Bott level the relative cohomology vanishes below the index.** Let
`i : S → M` be a nondegenerate critical submanifold of a smooth function `f` on a Hausdorff,
second-countable, finite-dimensional, boundaryless manifold, with `f = c` along `i` and Morse
index `r` at every point of `i`. Let `a < c < b` be such that the band `f⁻¹[a, b]` is compact and
all its critical points lie on `i`. Then the relative singular cohomology
`Hᵐ({f ≤ b}, {f ≤ a}; R, N)` vanishes for every `m < r` whenever the chain coefficient object
`R` is projective. -/
theorem isZero_singularCohomology_sublevelPair_of_lt {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r)
    {C : Type*} [Category C] [Abelian C] [HasCoproducts.{u} C] (R : C) [Projective R]
    (k : Type*) [Ring k] [Linear k C] (N : C) {m : ℕ} (hmr : m < r) :
    IsZero ((sublevelPair f (hac.trans hcb).le).singularCohomology R k N m) :=
  TopPair.isZero_singularCohomology_of_isZero_singularHomology _ R N m fun _ hj ↦
    h.isZero_singularHomology_sublevelPair_of_lt hfs hc hac hcb hcompact hcrit hr R
      (hj.trans_lt hmr)

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
