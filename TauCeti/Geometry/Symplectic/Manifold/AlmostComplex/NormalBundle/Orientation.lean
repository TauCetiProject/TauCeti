/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Riemannian
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle

/-!
# The complex orientation along an embedded pseudoholomorphic curve

Let `f : M → N` be a pseudoholomorphic embedding of an almost complex manifold `(M, j)`, for
instance a Riemann surface, into an almost complex manifold `(N, J)`. At a point `x` the ambient
tangent space sits in the exact sequence

`0 → T_x M → T_{f x} N → N_x → 0`

of the differential and the projection to the normal space `N_x = T_{f x} N ⧸ range (df_x)`
(`Manifold.IsImmersion.exact_mfderiv_normalClass`). Both maps are complex linear, for `j`, `J`
and the normal complex structure `J_N [v] = [J v]`
(`TauCeti.SmoothEmbedding.normalComplexStructureAt_normalClass`). This file compares the
orientations: for every real-linear lift `l : N_x → T_{f x} N` of the normal projection, the
splitting

`T_x M × N_x ≃ T_{f x} N`,  `(v, ν) ↦ df_x v + l ν`,

carries the complex orientation of `T_x M` followed by the complex orientation of `N_x` to the
complex orientation of `T_{f x} N`
(`TauCeti.SmoothEmbedding.map_prod_orientation_of_isPseudoholomorphicAt`). The lift need not be
complex linear, so neither the metric nor the tube defining it has to be adapted to `J`. In
particular the orthogonal splitting of a Riemannian metric
(`TauCeti.SmoothEmbedding.tangentProdNormalEquiv`) has this property for every metric, without
asking `J` to be orthogonal
(`TauCeti.SmoothEmbedding.map_tangentProdNormalEquiv_prod_orientation_of_isPseudoholomorphicAt`).
When the tangent spaces of `f` are `J`-invariant, the normal bundle is a complex vector bundle
(`TauCeti.SmoothEmbedding.normalComplexStructure`), and the same splitting carries the complex
orientation of `T_x M` followed by the complex orientation of this bundle, the orientation that
the Euler class of a complex bundle uses, to the complex orientation of `T_{f x} N`
(`TauCeti.SmoothEmbedding.map_prod_normalComplexStructure_orientation_of_isPseudoholomorphicAt`).

For an embedded pseudoholomorphic curve in an almost complex four-manifold, the derivative along
the zero section of a tube around the curve, whose fibre derivative lifts the normal projection, is
such a splitting. So such a tube carries the orientation of the curve followed by the complex
orientation of the normal line to the orientation of the four-manifold at every point of the
curve. This is the pointwise orientation condition under which the curve, with its complex
orientation, is the zero cycle of a section of its normal line, and its self-intersection is the
normal Chern number in the adjunction formula `2g - 2 = A · A + κ · A`; those comparisons in
homology are not made here.

The linear algebra is `TauCeti.AlmostComplexStructure.map_prod_orientation_of_ker_le_range`.

## Main results

* `TauCeti.SmoothEmbedding.map_prod_orientation_of_isPseudoholomorphicAt`: a splitting of the
  tangent space of the target along a lift of the normal projection carries the product of the
  complex orientations of the curve and of the normal space to the complex orientation of the
  target.
* `TauCeti.SmoothEmbedding.map_tangentProdNormalEquiv_prod_orientation_of_isPseudoholomorphicAt`:
  the same for the orthogonal splitting of any Riemannian metric.
* `TauCeti.SmoothEmbedding.map_prod_normalComplexStructure_orientation_of_isPseudoholomorphicAt`:
  when the tangent spaces of `f` are `J`-invariant, the same splitting carries the product of the
  complex orientation of the curve and the complex orientation of the normal bundle
  `TauCeti.SmoothEmbedding.normalComplexStructure` to the complex orientation of the target.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula and the orientation of
  the normal bundle).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N] {n : ℕ∞ω}
  {f : SmoothEmbedding I I' n M N} {hn : n ≠ 0}
  {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' N} {x : M}
  {K : AlmostComplexStructure (f.isImmersion.NormalSpace x hn)} {m k : ℕ}

/-- **The complex orientation splits along a pseudoholomorphic embedding.** Let `f` be
pseudoholomorphic at `x`, let `K` be a complex structure on the normal space `N_x` making the
normal projection complex linear, such as the normal complex structure `J_N [v] = [J v]`, and let
`l` be a real-linear lift of the normal projection. Then the splitting
`T : T_x M × N_x ≃ T_{f x} N`, `(v, ν) ↦ df_x v + l ν`, carries the complex orientation of `j` at
`x` followed by the complex orientation of `K` to the complex orientation of `J` at `f x`. -/
theorem map_prod_orientation_of_isPseudoholomorphicAt (hf : IsPseudoholomorphicAt j J f x)
    (hK : IsComplexLinearMap (J.almostComplexStructureAt (f x)) K (f.isImmersion.normalClass x hn))
    {l : f.isImmersion.NormalSpace x hn →ₗ[ℝ] TangentSpace I' (f x)}
    (hl : ∀ ν, f.isImmersion.normalClass x hn (l ν) = ν)
    (T : (TangentSpace I x × f.isImmersion.NormalSpace x hn) ≃ₗ[ℝ] TangentSpace I' (f x))
    (hT : ∀ p, T p = mfderiv I I' f x p.1 + l p.2) (hm : finrank ℝ E = m)
    (hk : finrank ℝ (f.isImmersion.NormalSpace x hn) = k) (hmk : finrank ℝ V = m + k) :
    Orientation.map (Fin (m + k)) T (((j.orientation hm).orientationAt x).prod (K.orientation hk)
        hm hk) =
      (J.orientation hmk).orientationAt (f x) := by
  rw [SmoothAlmostComplexStructure.orientationAt_orientation,
    SmoothAlmostComplexStructure.orientationAt_orientation]
  refine AlmostComplexStructure.map_prod_orientation_of_ker_le_range T hT
    hf.mfderiv_isComplexLinear hK ?_ hl hm hk hmk
  rw [Manifold.IsImmersion.normalClass_ker, Manifold.IsImmersion.tangentRange_def]

/-- **The orthogonal splitting along a pseudoholomorphic embedding preserves complex
orientations.** For any Riemannian metric on `N` and `f` pseudoholomorphic at `x`, the orthogonal
splitting `T_x M × N_x ≃ T_{f x} N`, `(v, ν) ↦ df_x v + r(ν)`
(`TauCeti.SmoothEmbedding.tangentProdNormalEquiv`), carries the complex orientation of `j` at `x`
followed by the complex orientation of a complex structure `K` on `N_x` making the normal
projection complex linear to the complex orientation of `J` at `f x`. The metric need not make `J`
orthogonal. -/
theorem map_tangentProdNormalEquiv_prod_orientation_of_isPseudoholomorphicAt
    [RiemannianBundle (fun y : N ↦ TangentSpace I' y)] (hf : IsPseudoholomorphicAt j J f x)
    (hK : IsComplexLinearMap (J.almostComplexStructureAt (f x)) K (f.isImmersion.normalClass x hn))
    (hm : finrank ℝ E = m) (hk : finrank ℝ (f.isImmersion.NormalSpace x hn) = k)
    (hmk : finrank ℝ V = m + k) :
    Orientation.map (Fin (m + k)) (f.tangentProdNormalEquiv hn x).toLinearEquiv
        (((j.orientation hm).orientationAt x).prod (K.orientation hk) hm hk) =
      (J.orientation hmk).orientationAt (f x) :=
  map_prod_orientation_of_isPseudoholomorphicAt hf hK (l := (f.normalRepresentative x hn))
    (f.normalClass_normalRepresentative x hn) _ (tangentProdNormalEquiv_apply f hn x) hm hk hmk

/-- **The complex orientation of the normal bundle.** Let the tangent spaces of `f` be
`J`-invariant, so that the normal bundle with model fibre `P` is a complex vector bundle
(`TauCeti.SmoothEmbedding.normalComplexStructure`), and let `f` be pseudoholomorphic at `x`. For
every real-linear lift `l` of the normal projection, the splitting `(v, ν) ↦ df_x v + l ν` carries
the complex orientation of `j` at `x` followed by the complex orientation of the normal bundle at
`x` (`TauCeti.Bundle.ContinuousComplexStructure.orientation`) to the complex orientation of `J`
at `f x`. -/
theorem map_prod_normalComplexStructure_orientation_of_isPseudoholomorphicAt {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJ : ∀ y, Set.MapsTo (J (f y)) (f.isImmersion.tangentRange y hn)
      (f.isImmersion.tangentRange y hn))
    (hf : IsPseudoholomorphicAt j J f x)
    {l : f.isImmersion.NormalSpace x hn →ₗ[ℝ] TangentSpace I' (f x)}
    (hl : ∀ ν, f.isImmersion.normalClass x hn (l ν) = ν)
    (T : (TangentSpace I x × f.isImmersion.NormalSpace x hn) ≃ₗ[ℝ] TangentSpace I' (f x))
    (hT : ∀ p, T p = mfderiv I I' f x p.1 + l p.2) (hm : finrank ℝ E = m) (hk : finrank ℝ P = k)
    (hmk : finrank ℝ V = m + k) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    Orientation.map (Fin (m + k)) T (((j.orientation hm).orientationAt x).prod
        ((f.normalComplexStructure hn J hdim hJ).orientation hk x) hm
        ((VectorBundle.finrank_eq ℝ P (fun y ↦ f.isImmersion.NormalSpace y hn) x).trans hk)) =
      (J.orientation hmk).orientationAt (f x) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rw [Bundle.ContinuousComplexStructure.orientation_apply]
  -- The normal projection is complex linear for `J_N`: `J_N [v] = [J v]`.
  refine map_prod_orientation_of_isPseudoholomorphicAt hf
    ((isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ ?_) hl T hT hm _ hmk
  rw [Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply,
    normalComplexStructure_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    normalComplexStructureAt_normalClass]

end TauCeti.SmoothEmbedding
