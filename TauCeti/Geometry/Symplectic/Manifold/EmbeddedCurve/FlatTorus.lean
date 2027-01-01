/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Nondegenerate
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Flat.Neighborhood
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TorusLabel
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Flat.Core

/-!
# A square-zero torus counts with weight one for a flat almost complex structure

Let `C` be an embedded pseudoholomorphic torus with trivial normal line in a four-manifold `X`. In
Taubes's count of pseudoholomorphic curves, `C` taken with multiplicity `m` contributes a weight
which depends on `J` near `C` through the label `(σ, i)` of `C`. When a neighbourhood of `C` is a
flat tube of nontrivial holonomy, the label is `(+, 0)`, with local series `1 / (1 - t)`, and the
weight is `1` in every multiplicity.

For a closed form `σ`, every `σ`-compatible `J` can be changed near `C`, among the `σ`-compatible
structures, so that `C` has this label and these weights
(`TauCeti.NormallyFramedTorus.exists_compatible_forall_embeddedTorusWeight_eq_one`).
In the proof, `J` is changed so that `C` becomes the core of a flat tube whose holonomy has infinite
order. Then the normal operators of all finite covers of `C`, with all real twists, are injective,
and `C` is the only compact curve near `C`, so no other curve of the count lies in the tube.

## Main results

* `TauCeti.IsFlatTube.embeddedTorusLabel_range_comp_zeroSection`: the core of a flat tube of
  nontrivial holonomy has label `(+, 0)`.
* `TauCeti.IsFlatTube.embeddedTorusWeight_range_comp_zeroSection`: it has weight `1` in every
  multiplicity.
* `TauCeti.NormallyFramedTorus.exists_compatible_forall_embeddedTorusWeight_eq_one`:
  every square-zero torus has these properties after a change of `J` near it.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the weights of square-zero tori).
-/

public section

open Bundle Set Module Function
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FlatLine

variable {W H' X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [T2Space X] [SecondCountableTopology X]
  {J : SmoothAlmostComplexStructure I' X} {σ : SmoothTwoForm I' X} {hW : finrank ℝ W = 4}

namespace IsFlatTube

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L] {ψ : AddChar L Circle}
  {Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' (FlatLine ψ) X ∞}

/-- **The core of a flat tube of nontrivial holonomy has label `(+, 0)`.** -/
theorem embeddedTorusLabel_range_comp_zeroSection (h : IsFlatTube σ J Φ) (hψ : ψ ≠ 1) :
    embeddedTorusLabel J hW (range (Φ ∘ zeroSection ψ)) = (1, 0) := by
  obtain ⟨T, -, -, hr⟩ := h.exists_normallyFramedTorus hW
  rw [← hr, embeddedTorusLabel_range, h.label_eq_one_zero hψ hr]

/-- **The core of a flat tube of nontrivial holonomy has weight `1` in every multiplicity.** -/
theorem embeddedTorusWeight_range_comp_zeroSection (h : IsFlatTube σ J Φ) (hψ : ψ ≠ 1)
    (m : ℕ) :
    embeddedTorusWeight J hW (range (Φ ∘ zeroSection ψ)) m = 1 := by
  rw [embeddedTorusWeight_def, h.embeddedTorusLabel_range_comp_zeroSection hψ]
  simp

end IsFlatTube

/-- **Every square-zero torus has weight one after a compatible change of `J` near it.** Let
`T` be a normally framed pseudoholomorphic torus in a four-manifold with a closed compatible form
`σ`, and let `V` be an open neighbourhood of `T`. There is a `σ`-compatible almost complex structure
`J'`, equal to `J` outside `V`, such that

* the image of `T` is the image of a framed `J'`-holomorphic torus whose normal operator is
  nondegenerate on all finite covers, with all sign twists;
* its label is `(+, 0)`, and its weight in every multiplicity is `1`;
* in some neighbourhood `U ⊆ V` of `T`, every nonconstant `J'`-holomorphic map from a compact
  connected Riemann surface has the image of `T` as its image. -/
theorem NormallyFramedTorus.exists_compatible_forall_embeddedTorusWeight_eq_one
    (T : NormallyFramedTorus J hW) (hσ : σ.Compatible J) (hσc : σ.IsClosed) {V : Set X}
    (hV : IsOpen V) (hTV : range T.toSmoothEmbedding ⊆ V) :
    ∃ J' : SmoothAlmostComplexStructure I' X, σ.Compatible J' ∧
      (∀ x ∉ V, J'.almostComplexStructureAt x = J.almostComplexStructureAt x) ∧
      (∃ T' : NormallyFramedTorus J' hW, range T'.toSmoothEmbedding = range T.toSmoothEmbedding ∧
        T'.IsNondegenerateOnCovers) ∧
      embeddedTorusLabel J' hW (range T.toSmoothEmbedding) = (1, 0) ∧
      (∀ m, embeddedTorusWeight J' hW (range T.toSmoothEmbedding) m = 1) ∧
      ∃ U : Set X, IsOpen U ∧ range T.toSmoothEmbedding ⊆ U ∧ U ⊆ V ∧
        ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
          [CompactSpace S] [ConnectedSpace S] [T2Space S] (u : S → X),
          IsPseudoholomorphic (ofComplexManifold ℂ S) J' u → (∃ x x', u x ≠ u x') →
            range u ⊆ U → range u = range T.toSmoothEmbedding := by
  obtain ⟨J', hJ', hJJ', L, _, _, ψ, Φ, hψ, hΦ, hΦV, hr⟩ :=
    T.exists_compatible_isFlatTube_not_isOfFinOrder hσ hσc hV hTV
  have hψ₁ : ψ ≠ 1 := fun h ↦ hψ (h ▸ .one)
  obtain ⟨T', -, -, hT'⟩ := hΦ.exists_normallyFramedTorus hW
  refine ⟨J', hJ', hJJ', ⟨T', hT'.trans hr, (hΦ.isNondegenerateOnCovers_iff hT').2 hψ⟩,
    hr ▸ hΦ.embeddedTorusLabel_range_comp_zeroSection hψ₁,
    hr ▸ hΦ.embeddedTorusWeight_range_comp_zeroSection hψ₁, Φ.target, Φ.open_target, ?_, hΦV,
    fun S _ _ _ _ _ _ u hu hne hU ↦ (hΦ.range_eq_of_isPseudoholomorphic hψ hu hne hU).trans hr⟩
  rw [← hr]
  rintro _ ⟨q, rfl⟩
  exact Φ.map_source (hΦ.range_zeroSection_subset (mem_range_self q))

end TauCeti
