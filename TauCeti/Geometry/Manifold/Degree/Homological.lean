/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Degree.Boundaryless
public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.RegularValue.Fibre
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Diffeomorphism.OrientationPreserving
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.ModelTransport.RegularValue
import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.LinearEquiv
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Topology.Maps.Proper.Basic

/-!
# The smooth degree is the homological degree

Let `M` and `N` be `C¹` manifolds with boundaryless models `I : ModelWithCorners ℝ E H` and
`J : ModelWithCorners ℝ F H'` over real normed spaces `E` and `F` of the same dimension `n + 1`,
with orientations `o` of `M` and `o'` of `N` (`TauCeti.Manifold.Orientation`). Through their local
homology generators (`TauCeti.Manifold.Orientation.toHomologicalOrientation`) these are homological
orientations, for which a continuous map `f : M → N` has a local index at every point
(`TauCeti.HomologicalOrientation.localIndex`) and, when it is proper and `N` is preconnected, a
degree (`TauCeti.HomologicalOrientation.degree`) characterized by `f_*[M] = deg f • [N]` for
compact `M` and `N`.

At a point `x` where the manifold derivative of `f` is invertible, the local index of `f` is the
orientation sign of `f` at `x` (`TauCeti.Manifold.Orientation.localIndex_toHomologicalOrientation`):
`1` where `f` preserves the orientations and `-1` where it reverses them. So a map preserving the
orientations at the only point `x` of its fibre carries the local orientation of `M` at `x` to
that of `N` at `f x` (`TauCeti.Manifold.Orientation.`
`localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt`). Out of a product, with
the product orientation, it carries the product of the local orientations of the factors to the
local orientation of the target (`TauCeti.Manifold.Orientation.`
`localHomologyMap_prod_toHomologicalOrientation_of_isOrientationPreservingAt`).
Reading the preferred
charts at `x` and `f x` in the Euclidean model `ℝⁿ⁺¹` along linear equivalences matching the
tangent orientations, the derivative of `f` acts on the local homology of the model by the sign of
its Jacobian (`OpenPartialHomeomorph.localHomologyMap_restrict_localOrientationOfOrientedChart`).
Only differentiability at `x` is used; it already makes `x` isolated in its fibre
(`TauCeti.eventually_ne_of_mfderiv_injective`).

The fibre of a proper map over a regular value `y` is compact and, by this isolation, discrete,
hence finite (`TauCeti.IsRegularValue.finite_preimage_of_isProperMap`). Summing over it, the
homological local degree of a proper map at `y` is the signed count of preimages
`TauCeti.degreeAtRegularValue o o' f y`
(`TauCeti.Manifold.Orientation.localDegree_toHomologicalOrientation`). If `N` is preconnected, this
is the homological degree of the map
(`TauCeti.Manifold.Orientation.degree_toHomologicalOrientation`). For a map between compact
manifolds, with `N` preconnected, this reads
`f_*[M] = (degreeAtRegularValue o o' f y) • [N]` in `Hₙ₊₁(N; ℤ)`
(`TauCeti.Manifold.Orientation.mapFundamentalClass_eq_degreeAtRegularValue_smul`), so a degree
computed by counting preimages with signs computes the image of the fundamental class. Because all
results hold for arbitrary boundaryless models `I.Boundaryless` and `J.Boundaryless`, they apply
directly to product manifolds with models such as `𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)` and
`TauCeti.chartedSpaceProd`. When the source `(M, I)` carries an arbitrary boundaryless model on `E`
but no charted structure on `E` itself, transporting `o` to `TauCeti.BoundarylessModel I M` gives
`TauCeti.Manifold.Orientation.degree_toBoundarylessModel_toHomologicalOrientation` and
`TauCeti.Manifold.Orientation.mapFundamentalClass_toBoundarylessModel_eq_degreeAtRegularValue_smul`
for the homological degree and fundamental class.

The same holds for compact connected boundaryless manifolds charted only in their model spaces,
read through copies charted in `ℝᵏ⁺¹` (`TauCeti.BoundarylessModel`) with the orientations pulled
back along the identities. Since `TauCeti.Manifold.Orientation.toHomologicalOrientation` also
needs charts in the normed space of the model, `o` and `o'` do not name fundamental classes here,
and the formula is stated up to sign for any integral fundamental classes
(`TauCeti.IsFundamentalClass`) of `M` and `N`
(`TauCeti.Manifold.Orientation.exists_singularHomologyMap_eq_degreeAtRegularValue_smul`).

When `N` is moreover σ-compact, a proper `C¹` map has a regular value by Sard's theorem, so its
homological degree is the mapping degree `TauCeti.degree o o' f`
(`TauCeti.Manifold.Orientation.degree_toHomologicalOrientation_eq_degree`). For a proper smooth
map onto a connected σ-compact manifold, the degree formula of
`TauCeti.Geometry.Manifold.Degree.Global` then computes the integrals of pulled-back compactly
supported top forms through the homological degree, the integer `deg f` with
`f_*[M]_{f⁻¹(K)} = deg f • [N]_K` for every compact `K ⊆ N`:
$$\int_M f^*\varphi = \deg(f) \int_N \varphi$$
(`TauCeti.Manifold.Orientation.integralTopForm_mpullback_eq_degree_toHomologicalOrientation_mul`).
Neither manifold need be compact; for instance `f` may be a proper smooth self-map of an open
disc.

## Main results

* `TauCeti.Manifold.Orientation.localIndex_toHomologicalOrientation`: at a point of invertible
  derivative the local index is the orientation sign.
* `TauCeti.Manifold.Orientation.localIndex_toHomologicalOrientation_of_isOrientationPreservingAt`:
  at an orientation-preserving point the local index is `1`.
* `TauCeti.Manifold.Orientation.comap_subtypeVal_toHomologicalOrientation`: the homological
  orientation of `o` restricts on an open subset to that of the restriction of `o`.
* `TauCeti.Manifold.Orientation.localDegree_toHomologicalOrientation`: the local degree of a proper
  map at a regular value is the signed count of preimages.
* `TauCeti.Manifold.Orientation.`
  `localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt`: a map preserving the
  orientations at the only point of its fibre carries local orientation to local orientation.
* `TauCeti.Manifold.Orientation.`
  `localHomologyMap_prod_toHomologicalOrientation_of_isOrientationPreservingAt`: the same out of a
  product, for the product of the local orientations.
* `TauCeti.Manifold.Orientation.degree_toHomologicalOrientation`: the degree of a proper map onto
  a preconnected manifold is the signed count of preimages of any regular value.
* `TauCeti.Manifold.Orientation.mapFundamentalClass_eq_degreeAtRegularValue_smul`: for a map
  between compact manifolds, with preconnected target, `f_*[M]` is the signed count of preimages
  of a regular value times `[N]`; for the integral fundamental classes this is
  `Manifold.Orientation.singularHomologyMap_intFundamentalClass_eq_degreeAtRegularValue_smul`.
* `Diffeomorph.mapFundamentalClass_toHomologicalOrientation`: an orientation-preserving
  diffeomorphism of compact manifolds carries `[M]` to `[N]`.
* `Diffeomorph.mapFundamentalClass_symm_toHomologicalOrientation`: its inverse carries `[N]` to
  `[M]`.
* `TauCeti.Manifold.Orientation.exists_singularHomologyMap_eq_degreeAtRegularValue_smul`: for a
  `C¹` map between compact connected boundaryless manifolds with any models, `f_* μ` is `±` the
  signed count of preimages of a regular value times `ν`, for any integral fundamental classes `μ`
  and `ν`; with coefficients in `ℤ` rather than `ULift ℤ` this is
  `TauCeti.Manifold.Orientation.exists_singularHomologyMap_int_eq_degreeAtRegularValue_smul`.
* `TauCeti.Manifold.Orientation.exists_singularHomologyMap_int_eq_degree_smul`: for a `C¹` map
  between such manifolds, `f_* μ` is `±` the mapping degree `TauCeti.degree o o' f` times `ν`, with
  no regular value named.
* `TauCeti.Manifold.Orientation.degree_toHomologicalOrientation_eq_degree`: the homological
  degree of a proper `C¹` map onto a preconnected σ-compact manifold is its mapping degree.
* `TauCeti.Manifold.Orientation.integralTopForm_mpullback_eq_degree_toHomologicalOrientation_mul`:
  `∫_M f^*φ = deg(f) ∫_N φ` for a proper smooth map, with the homological degree.
* `TauCeti.Manifold.Orientation.degree_toBoundarylessModel_toHomologicalOrientation` and
`TauCeti.Manifold.Orientation.mapFundamentalClass_toBoundarylessModel_eq_degreeAtRegularValue_smul`
  give the corresponding formulas for a source `(M, I)` with an arbitrary boundaryless model on
  `E`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Proposition 2.30 (the degree as a sum of local degrees).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the degree as a signed count of preimages).
-/

public section

noncomputable section

open Filter Module Set Topology
open scoped Manifold

namespace TauCeti

namespace Manifold.Orientation

/-- `ω.orientationAt p`, typed in the model space `G` (`TangentSpace I p = G` definitionally) so
`rw` matches `_root_.Orientation.map` at `implicit` transparency. -/
private def modelOrientationAt {X G : Type} {H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {k : ℕ}
    (ω : Manifold.Orientation I X (Fin (k + 1))) (p : X) :
    _root_.Orientation ℝ G (Fin (k + 1)) :=
  ω.orientationAt p

private theorem modelOrientationAt_neg {X G : Type} {H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {k : ℕ}
    (ω : Manifold.Orientation I X (Fin (k + 1))) (p : X) :
    modelOrientationAt (-ω) p = -modelOrientationAt ω p :=
  orientationAt_neg ω p

section General

variable {M N E F : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace H' N] [ChartedSpace F N]
  {n : ℕ} (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = n + 1)

variable [T2Space M] [IsManifold I 1 M] [T2Space N] [IsManifold J 1 N]
  (o : Manifold.Orientation I M (Fin (n + 1)))
  (o' : Manifold.Orientation J N (Fin (n + 1)))

omit [I.Boundaryless] [J.Boundaryless] [ChartedSpace E M] [ChartedSpace F N]
  [T2Space M] [T2Space N] in
/-- When `L_E` and `L_F` transport the tangent orientations at `x` and `f x` to the same
orientation of `ℝⁿ⁺¹`, the Jacobian sign of `L_F ∘ e ∘ L_E.symm` equals `orientationSign o o' f x`.
-/
private theorem coe_sign_det_conj_eq_orientationSign (f : C(M, N)) {x : M}
    (e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x))
    (he : (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = mfderiv I J f x)
    (L_E : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (L_F : F ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ho : (modelOrientationAt o' (f x)).map (Fin (n + 1)) L_F.toLinearEquiv =
      (modelOrientationAt o x).map (Fin (n + 1)) L_E.toLinearEquiv) :
    let e' : E ≃L[ℝ] F := e
    let g : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      L_E.symm.trans (e'.trans L_F)
    (SignType.sign (g : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).det : ℤ) =
      orientationSign o o' f x := by
  intro e' g
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    simp
  set ω₀ := (modelOrientationAt o x).map (Fin (n + 1)) L_E.toLinearEquiv with hω₀
  have hωg : ω₀.map (Fin (n + 1)) g.toLinearEquiv =
      ((modelOrientationAt o x).map (Fin (n + 1)) e'.toLinearEquiv).map (Fin (n + 1))
        L_F.toLinearEquiv := by
    have hL : L_E.toLinearEquiv.trans g.toLinearEquiv =
        e'.toLinearEquiv.trans L_F.toLinearEquiv := by
      ext z
      simp [g]
    rw [hω₀, ← _root_.Orientation.map_trans, ← _root_.Orientation.map_trans, hL]
  have hdet : (g : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))).det ≠ 0 :=
    (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
  rcases hdet.lt_or_gt with h | h
  · have hmap₀ : _root_.Orientation.map (Fin (n + 1)) g.toLinearEquiv ω₀ = -ω₀ :=
      (_root_.Orientation.map_eq_neg_iff_det_neg _ _ hcard).2 h
    have hmap : _root_.Orientation.map (Fin (n + 1)) e'.toLinearEquiv (modelOrientationAt o x) =
        -modelOrientationAt o' (f x) :=
      (_root_.Orientation.map (Fin (n + 1)) L_F.toLinearEquiv).injective
        (by rw [← hωg, hmap₀, ← ho, _root_.Orientation.map_neg])
    rw [sign_neg h, SignType.coe_neg_one, orientationSign_of_isOrientationReversingAt
      ((isOrientationReversingAt_iff o o' f x).2 ⟨e, he, hmap⟩)]
  · have hmap₀ : _root_.Orientation.map (Fin (n + 1)) g.toLinearEquiv ω₀ = ω₀ :=
      (_root_.Orientation.map_eq_iff_det_pos _ _ hcard).2 h
    have hmap : _root_.Orientation.map (Fin (n + 1)) e'.toLinearEquiv (modelOrientationAt o x) =
        modelOrientationAt o' (f x) :=
      (_root_.Orientation.map (Fin (n + 1)) L_F.toLinearEquiv).injective
        (by rw [← hωg, hmap₀, ← ho])
    rw [sign_pos h, SignType.coe_one, orientationSign_of_isOrientationPreservingAt
      ((isOrientationPreservingAt_iff o o' f x).2 ⟨e, he, hmap⟩)]

/-- The local index at a point of invertible derivative, when linear equivalences `L_E` and `L_F`
to `ℝⁿ⁺¹` match the tangent orientations at `x` and `f x`: both sides are the sign of the Jacobian
in the induced Euclidean charts. -/
private theorem localIndex_toHomologicalOrientation_of_map_orientationAt_eq (f : C(M, N)) {x : M}
    (hf : (mfderiv I J f x).IsInvertible)
    (L_E : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (L_F : F ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (ho : (modelOrientationAt o' (f x)).map (Fin (n + 1)) L_F.toLinearEquiv =
      (modelOrientationAt o x).map (Fin (n + 1)) L_E.toLinearEquiv) :
    (o.toHomologicalOrientation hE).localIndex (o'.toHomologicalOrientation hF) f x =
      orientationSign o o' f x := by
  set M₀ := EuclideanSpace ℝ (Fin (n + 1))
  have hM₀ : finrank ℝ M₀ = n + 1 := finrank_euclideanSpace_fin
  set f' : E →L[ℝ] F := mfderiv I J f x
  set ω₀ : _root_.Orientation ℝ M₀ (Fin (n + 1)) :=
    (modelOrientationAt o x).map (Fin (n + 1)) L_E.toLinearEquiv with hω₀
  set φ := (chartAt H x).transHomeomorph I.toHomeomorph
  set χ := (chartAt H' (f x)).transHomeomorph J.toHomeomorph
  set φ' := (chartAt H x).transHomeomorph (I.toHomeomorph.trans L_E.toHomeomorph)
  set χ' := (chartAt H' (f x)).transHomeomorph (J.toHomeomorph.trans L_F.toHomeomorph)
  have hfd : HasFDerivAt (χ ∘ f ∘ φ.symm) f' (φ x) := by
    have h := (mdifferentiableAt_of_isInvertible_mfderiv hf).hasMFDerivAt.2
    have hext : writtenInExtChartAt I J x f = χ ∘ f ∘ φ.symm := by
      ext z
      simp [writtenInExtChartAt, φ, χ]
    have hx : extChartAt I x x = φ x := by simp [φ]
    rwa [hext, I.range_eq_univ, hasFDerivWithinAt_univ, hx] at h
  have hgfd : HasFDerivAt (χ' ∘ f ∘ φ'.symm)
      (L_F.toContinuousLinearMap ∘L f' ∘L L_E.symm.toContinuousLinearMap) (φ' x) := by
    have h := (φ.hasFDerivAt_transHomeomorph_iff χ L_E L_F (f := f) (x := x) (f' := f')).2 hfd
    simpa only [φ, χ, φ', χ', OpenPartialHomeomorph.transHomeomorph_transHomeomorph] using h
  -- An open neighbourhood `U` of `x`, in the domains of the preferred charts at `x` and `f x`,
  -- meets the fibre only in `x`.
  obtain ⟨t, htne, hto, hxt⟩ := eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_ne_of_mfderiv_injective hf.injective))
  set U : Set M := ((chartAt H x).source ∩ t) ∩ f ⁻¹' (chartAt H' (f x)).source
  have hUo : IsOpen U := ((chartAt H x).open_source.inter hto).inter
    ((chartAt H' (f x)).open_source.preimage f.continuous)
  have hxU : x ∈ U := ⟨⟨mem_chart_source H x, hxt⟩, mem_chart_source H' (f x)⟩
  have hU (z : M) (hz : z ∈ U) (hfz : f z = f x) : z = x := by
    by_contra hzx
    exact htne z hz.1.2 hzx hfz
  obtain ⟨e, he⟩ := hf
  let e' : E ≃L[ℝ] F := e
  let g : M₀ ≃L[ℝ] M₀ := L_E.symm.trans (e'.trans L_F)
  have hg : (g : M₀ →L[ℝ] M₀) =
      L_F.toContinuousLinearMap ∘L f' ∘L L_E.symm.toContinuousLinearMap := by
    have he' : (e' : E →L[ℝ] F) = f' := he
    ext z : 1
    simp [g, ← he']
  have hdet : (L_F.toContinuousLinearMap ∘L f' ∘L L_E.symm.toContinuousLinearMap).det ≠ 0 := by
    rw [← hg]
    exact (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
  have hxφ' : x ∈ φ'.source := by simp [φ']
  have hfxχ' : f x ∈ χ'.source := by simp [χ']
  have key := φ'.localHomologyMap_restrict_localOrientationOfOrientedChart ω₀ hM₀ χ' f
    hxφ' hfxχ' hUo hxU hU hgfd hdet
  dsimp only [φ', χ', ω₀] at key
  rw [← localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
      o hE x (ω := modelOrientationAt o x) rfl L_E hM₀ hxφ', ← hω₀, ← ho,
    ← localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
      o' hF (f x) (ω := modelOrientationAt o' (f x)) rfl L_F hM₀ hfxχ',
    ← toHomologicalOrientation_apply, ← toHomologicalOrientation_apply] at key
  rw [(HomologicalOrientation.localIndex_eq_iff _ _ hF f rfl hUo hxU hU).2 key, ← hg]
  exact coe_sign_det_conj_eq_orientationSign o o' f e he L_E L_F ho

/-- **The local index at a point of invertible derivative is the orientation sign.** For a
continuous map `f : M → N` whose manifold derivative at `x` is invertible, the local index of `f`
at `x` with respect to the homological orientations of `o` and `o'` is `1` if `f` preserves the
orientations at `x` and `-1` if it reverses them. -/
theorem localIndex_toHomologicalOrientation (f : C(M, N)) {x : M}
    (hf : (mfderiv I J f x).IsInvertible) :
    (o.toHomologicalOrientation hE).localIndex (o'.toHomologicalOrientation hF) f x =
      orientationSign o o' f x := by
  have hM₀ : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  let L_E : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans hM₀.symm)
  let L_F : F ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (hF.trans hM₀.symm)
  -- Reversing `o'` if necessary, the transported tangent orientations at `x` and `f x` agree.
  rcases _root_.Orientation.eq_or_eq_neg
      ((modelOrientationAt o' (f x)).map (Fin (n + 1)) L_F.toLinearEquiv)
      ((modelOrientationAt o x).map (Fin (n + 1)) L_E.toLinearEquiv) (by simp [hM₀]) with ho | ho
  · exact localIndex_toHomologicalOrientation_of_map_orientationAt_eq hE hF o o' f hf L_E L_F ho
  · have h := localIndex_toHomologicalOrientation_of_map_orientationAt_eq hE hF o (-o') f hf L_E L_F
      (by
        rw [modelOrientationAt_neg, _root_.Orientation.map_neg, ho]
        exact neg_neg (G := _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1))) _)
    rwa [toHomologicalOrientation_neg, HomologicalOrientation.localIndex_neg_right,
      orientationSign_neg_right, neg_inj] at h

/-- **The local index at an orientation-preserving point is one.** If a continuous map `f : M → N`
preserves the orientations `o` and `o'` at `x`, its local index at `x` with respect to the
homological orientations of `o` and `o'` is `1`. -/
theorem localIndex_toHomologicalOrientation_of_isOrientationPreservingAt (f : C(M, N)) {x : M}
    (hf : IsOrientationPreservingAt o o' f x) :
    (o.toHomologicalOrientation hE).localIndex (o'.toHomologicalOrientation hF) f x = 1 := by
  obtain ⟨e, he, -⟩ := (isOrientationPreservingAt_iff o o' f x).1 hf
  rw [localIndex_toHomologicalOrientation hE hF o o' f ⟨e, he⟩,
    orientationSign_of_isOrientationPreservingAt hf]

/-- **The homological orientation restricts to open subsets.** Restricting the homological
orientation of `o` to an open subset `U` gives the homological orientation of the restriction of `o`
to `U`. -/
@[simp]
theorem comap_subtypeVal_toHomologicalOrientation {U : TopologicalSpace.Opens M}
    (hj : IsOpenEmbedding (Subtype.val : U → M)) :
    (o.toHomologicalOrientation hE).comap hj = (o.restrict U).toHomologicalOrientation hE :=
  (HomologicalOrientation.comap_eq_iff_localIndex_eq_one _ _ hE
    (j := ⟨Subtype.val, continuous_subtypeVal⟩) hj).2 fun x ↦
    localIndex_toHomologicalOrientation_of_isOrientationPreservingAt hE hE _ o _
      (o.isOrientationPreservingAt_restrict U x)

/-- **Orientation-preserving maps carry local orientations to local orientations.** If `f`
preserves the orientations at `x`, the only point of `M` sent to `y = f x`, then `f` carries the
local orientation of `M` at `x` to the local orientation of `N` at `y` in
`Hₙ₊₁(N, N ∖ {y}; ℤ)`. -/
theorem localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt (f : C(M, N))
    {x : M} {y : N} (hxy : f x = y) (h : f ⁻¹' {y} ⊆ {x})
    (hf : IsOrientationPreservingAt o o' f x) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f h (n + 1)
        ((o.toHomologicalOrientation hE) x).val =
      ((o'.toHomologicalOrientation hF) y).val := by
  obtain ⟨e, he, -⟩ := (isOrientationPreservingAt_iff o o' f x).1 hf
  have hi := localIndex_toHomologicalOrientation hE hF o o' f ⟨e, he⟩
  rw [orientationSign_of_isOrientationPreservingAt hf,
    HomologicalOrientation.localIndex_eq_iff_of_preimage_subset _ _ hF f hxy h] at hi
  rw [hi, one_smul]

/-- **The local degree is the signed count of preimages.** For a proper map `f : M → N` and a
regular value `y` of `f`, the local degree of `f` at `y` with respect to the homological
orientations of `o` and `o'` is `degreeAtRegularValue o o' f y`. The target need not be
connected. -/
theorem localDegree_toHomologicalOrientation {f : C(M, N)} (hf : IsProperMap f) {y : N}
    (hy : IsRegularValue I J f y) :
    (o.toHomologicalOrientation hE).localDegree (o'.toHomologicalOrientation hF) hE f y =
      degreeAtRegularValue o o' f y := by
  have hdim : finrank ℝ E = finrank ℝ F := hE.trans hF.symm
  have hfin := hy.finite_preimage_of_isProperMap hdim hf
  rw [HomologicalOrientation.localDegree_eq_sum_localIndex _ _ hE hF f hfin,
    degreeAtRegularValue_eq_sum_of_finite hfin]
  exact Finset.sum_congr rfl fun x hx ↦ localIndex_toHomologicalOrientation hE hF o o' f
    ((isRegularPoint_iff_isInvertible_mfderiv hdim).1
      (hy.isRegularPoint (hfin.mem_toFinset.1 hx)))

/-- **The homological degree is the signed count of preimages.** For a proper map `f : M → N`
onto a preconnected manifold and a regular value `y` of `f`, the degree of `f` with respect to the
homological orientations of `o` and `o'` is `degreeAtRegularValue o o' f y`. -/
theorem degree_toHomologicalOrientation [PreconnectedSpace N] {f : C(M, N)} (hf : IsProperMap f)
    {y : N} (hy : IsRegularValue I J f y) :
    (o.toHomologicalOrientation hE).degree (o'.toHomologicalOrientation hF) hE f =
      degreeAtRegularValue o o' f y := by
  rw [← HomologicalOrientation.localDegree_eq_degree _ _ hE hF hf y,
    localDegree_toHomologicalOrientation hE hF o o' hf hy]

/-- The homological degree of a `C¹` self-diffeomorphism of a positive-dimensional preconnected
boundaryless manifold equals its orientation sign at any point. -/
theorem _root_.Diffeomorph.homologicalDegree_eq_orientationSign [PreconnectedSpace M]
    (f : M ≃ₘ^1⟮I, I⟯ M) (x : M) :
    (o.toHomologicalOrientation hE).degree (o.toHomologicalOrientation hE) hE
      f.toHomeomorph.toContinuousMap = orientationSign o o f x := by
  have hp : IsProperMap f.toHomeomorph.toContinuousMap := f.toHomeomorph.isProperMap
  have hr : IsRegularValue I I f.toHomeomorph.toContinuousMap (f x) :=
    f.isLocalDiffeomorph.isRegularValue one_ne_zero (f x)
  rw [degree_toHomologicalOrientation hE hE o o hp hr, Homeomorph.coe_toContinuousMap,
    Diffeomorph.coe_toHomeomorph, Diffeomorph.degreeAtRegularValue_eq_degreeHom one_ne_zero o,
    Diffeomorph.degreeHom_eq_orientationSign]

/-- **The signed count of preimages computes the image of the fundamental class.** For a continuous
map `f : M → N` between compact manifolds, with `N` preconnected, and a regular value `y` of `f`,
`f_*[M] = (degreeAtRegularValue o o' f y) • [N]` in `Hₙ₊₁(N; ℤ)`, for the fundamental classes of
the homological orientations of `o` and `o'`. -/
theorem mapFundamentalClass_eq_degreeAtRegularValue_smul [CompactSpace M] [CompactSpace N]
    [PreconnectedSpace N] {f : C(M, N)} {y : N} (hy : IsRegularValue I J f y) :
    (o.toHomologicalOrientation hE).mapFundamentalClass hE f =
      degreeAtRegularValue o o' f y • (o'.toHomologicalOrientation hF).fundamentalClass hF := by
  rw [HomologicalOrientation.mapFundamentalClass_eq_degree_smul _ _ hE hF,
    degree_toHomologicalOrientation hE hF o o' f.continuous.isProperMap hy]

/-- **The signed count of preimages computes the image of the integral fundamental class.** For a
continuous map `f : M → N` between compact manifolds, with `N` preconnected, and a regular value `y`
of `f`, `f_*[M]_ℤ = (degreeAtRegularValue o o' f y) • [N]_ℤ` in `Hₙ₊₁(N; ℤ)`, for the integral
fundamental classes of the homological orientations of `o` and `o'`: the formula
`TauCeti.Manifold.Orientation.mapFundamentalClass_eq_degreeAtRegularValue_smul` with coefficients
in `ℤ` rather than `ULift ℤ`. -/
theorem singularHomologyMap_intFundamentalClass_eq_degreeAtRegularValue_smul [CompactSpace M]
    [CompactSpace N] [PreconnectedSpace N] {f : C(M, N)} {y : N} (hy : IsRegularValue I J f y) :
    ContinuousMap.singularHomologyMap ℤ (n + 1) f
        ((o.toHomologicalOrientation hE).intFundamentalClass hE) =
      degreeAtRegularValue o o' f y • (o'.toHomologicalOrientation hF).intFundamentalClass hF := by
  have hint := (o.toHomologicalOrientation hE).map_uliftIntIso_mapFundamentalClass hE f
  rw [mapFundamentalClass_eq_degreeAtRegularValue_smul hE hF o o' hy] at hint
  rw [HomologicalOrientation.intFundamentalClass_def (o'.toHomologicalOrientation hF) hF]
  -- `hint` uses the map of `singularHomologyFunctor` on `TopCat.ofHom f`, which is
  -- `ContinuousMap.singularHomologyMap` by definition; it closes the goal once the integer
  -- degree is pulled out of the change of coefficients.
  exact hint.symm.trans (map_zsmul (ModuleCat.Hom.hom _) _ _)

/-- **Orientation-preserving diffeomorphisms preserve fundamental classes.** A
diffeomorphism `Φ : M ≃ N` between compact manifolds preserving the orientations `o` and `o'` at
every point carries the fundamental class of `M` to that of `N`. The manifolds need not be
connected. -/
theorem _root_.Diffeomorph.mapFundamentalClass_toHomologicalOrientation [CompactSpace M]
    [CompactSpace N] {k : WithTop ℕ∞} (Φ : M ≃ₘ^k⟮I, J⟯ N)
    (hΦ : ∀ x, IsOrientationPreservingAt o o' Φ x) :
    (o.toHomologicalOrientation hE).mapFundamentalClass hE Φ.toHomeomorph.toContinuousMap =
      (o'.toHomologicalOrientation hF).fundamentalClass hF :=
  (o.toHomologicalOrientation hE).mapFundamentalClass_eq_fundamentalClass_of_localHomologyMap hE
    (o'.toHomologicalOrientation hF) hF Φ.toHomeomorph fun x hx ↦
      localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt hE hF o o' _ rfl hx
        (hΦ x)

/-- **Inverses of orientation-preserving diffeomorphisms preserve fundamental classes.** If a
`C^k` diffeomorphism `Φ : M ≃ N`, `k ≠ 0`, between compact manifolds preserves the orientations
`o` and `o'` at every point, then its inverse carries the fundamental class of `N` to that of
`M`. -/
theorem _root_.Diffeomorph.mapFundamentalClass_symm_toHomologicalOrientation [CompactSpace M]
    [CompactSpace N] {k : WithTop ℕ∞} (Φ : M ≃ₘ^k⟮I, J⟯ N) (hk : k ≠ 0)
    (hΦ : ∀ x, IsOrientationPreservingAt o o' Φ x) :
    (o'.toHomologicalOrientation hF).mapFundamentalClass hF Φ.toHomeomorph.symm.toContinuousMap =
      (o.toHomologicalOrientation hE).fundamentalClass hE := by
  rw [← Diffeomorph.symm_toHomeomorph]
  exact Φ.symm.mapFundamentalClass_toHomologicalOrientation hF hE o' o
    fun y ↦ (hΦ (Φ.symm y)).diffeomorph_symm hk

end General

section Product


variable {M₁ M₂ N E₁ E₂ F H₁ H₂ H' : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [ChartedSpace E₁ M₁] [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ 1 M₂] [ChartedSpace E₂ M₂] [ChartedSpace (E₁ × E₂) (M₁ × M₂)]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J 1 N] [ChartedSpace F N]
  {m k : ℕ}

/-- **Orientation-preserving maps out of a product carry the product of the local orientations
to the local orientation.** Let `o₁` and `o₂` orient an `(m + 1)`-manifold
`M₁` and a `(k + 1)`-manifold `M₂`. If `f : M₁ × M₂ → N` preserves the orientations at `(x₁, x₂)`
for the product orientation `o₁.prod o₂`, and `(x₁, x₂)` is the only point sent to
`y = f (x₁, x₂)`, then `f` carries the product of the homological orientations of `o₁` and `o₂` at
`(x₁, x₂)`, the restricted local cross product of their local orientations
(`TauCeti.HomologicalOrientation.coe_prod_apply`), to the local orientation of `N` at `y`. -/
theorem localHomologyMap_prod_toHomologicalOrientation_of_isOrientationPreservingAt
    (h₁ : finrank ℝ E₁ = m + 1) (h₂ : finrank ℝ E₂ = k + 1) (hF : finrank ℝ F = m + 1 + k + 1)
    (o₁ : Manifold.Orientation I₁ M₁ (Fin (m + 1)))
    (o₂ : Manifold.Orientation I₂ M₂ (Fin (k + 1)))
    (o' : Manifold.Orientation J N (Fin (m + 1 + (k + 1)))) (f : C(M₁ × M₂, N)) {x₁ : M₁}
    {x₂ : M₂} {y : N} (hxy : f (x₁, x₂) = y) (h : f ⁻¹' {y} ⊆ {(x₁, x₂)})
    (hf : IsOrientationPreservingAt (o₁.prod o₂) o' f (x₁, x₂)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f h (m + 1 + (k + 1))
        ((o₁.toHomologicalOrientation h₁).prod h₁ (o₂.toHomologicalOrientation h₂) (x₁, x₂)).val =
      (o'.toHomologicalOrientation hF y).val := by
  have h₁₂ : finrank ℝ (E₁ × E₂) = m + 1 + k + 1 := by rw [finrank_prod, h₁, h₂]; omega
  rw [← toHomologicalOrientation_prod h₁ h₂ h₁₂ o₁ o₂]
  -- The degree `m + 1 + (k + 1)` is `m + 1 + k + 1` only by unfolding the addition.
  exact localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt h₁₂ hF
    (o₁.prod o₂) o' f hxy h hf

end Product

section SameModel

variable {M N E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {n : ℕ} (hE : finrank ℝ E = n + 1)

variable [T2Space M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space N] [IsManifold 𝓘(ℝ, E) 1 N]
  (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1)))
  (o' : Manifold.Orientation 𝓘(ℝ, E) N (Fin (n + 1)))

/-- **The homological degree is the mapping degree.** For a proper `C¹` map `f : M → N` onto a
preconnected σ-compact manifold, the degree of `f` with respect to the homological orientations of
`o` and `o'` is the mapping degree `TauCeti.degree o o' f`, the signed count of preimages of a
regular value. -/
theorem degree_toHomologicalOrientation_eq_degree [SigmaCompactSpace N] [PreconnectedSpace N]
    {f : C(M, N)} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f) (hfp : IsProperMap f) :
    (o.toHomologicalOrientation hE).degree (o'.toHomologicalOrientation hE) hE f =
      degree o o' f := by
  rcases isEmpty_or_nonempty N with hN | hN
  · rw [HomologicalOrientation.degree_of_isEmpty, degree_of_isEmpty]
  -- The domain of a proper map to a σ-compact space is σ-compact, so Sard's theorem applies.
  have := hfp.sigmaCompactSpace
  have h : ∃ y, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, E) f y :=
    (dense_isRegularValue rfl (hf.mdifferentiable one_ne_zero)).nonempty
  rw [degree_eq_degreeAtRegularValue_choose h]
  exact degree_toHomologicalOrientation hE hE o o' hfp h.choose_spec

open scoped ContDiff in
/-- **The degree formula for the homological degree.** For a proper smooth map `f : M → N` onto a
connected σ-compact manifold and a compactly supported smooth top form `φ` on `N`,
`∫_M f^*φ = deg(f) ∫_N φ`, where `deg(f)` is the degree of `f` with respect to the homological
orientations of `o` and `o'`, so that `f_*[M]_{f⁻¹(K)} = deg(f) • [N]_K` for every compact
`K ⊆ N`. -/
theorem integralTopForm_mpullback_eq_degree_toHomologicalOrientation_mul
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [ConnectedSpace N]
    {f : C(M, N)} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hfp : IsProperMap f)
    {φ : RoughForm 𝓘(ℝ, E) N ℝ (n + 1)} (hφ : IsSmoothForm 𝓘(ℝ, E) ∞ φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ) φ)) :
    integralTopForm o (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) f φ) =
      (o.toHomologicalOrientation hE).degree (o'.toHomologicalOrientation hE) hE f *
        integralTopForm o' φ := by
  rw [degree_toHomologicalOrientation_eq_degree hE o o' (hf.of_le (by simp)) hfp]
  exact integralTopForm_mpullback_eq_degree_mul o o' hf hfp hφ hc

end SameModel

section BoundarylessSource

variable {H M N E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace E N] [T2Space N] [IsManifold 𝓘(ℝ, E) 1 N]
  {n : ℕ} (hE : finrank ℝ E = n + 1)

/-- **The homological degree across a boundaryless source model.** For a proper map `f : M → N`
from a boundaryless `C¹` manifold `(M, I)` modelled on `E` onto a preconnected manifold `N`
modelled on `E` and a regular value `y` of `f`, the homological degree of `f` on
`BoundarylessModel I M` is `degreeAtRegularValue o o' f y`. -/
theorem degree_toBoundarylessModel_toHomologicalOrientation [PreconnectedSpace N]
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (o' : Manifold.Orientation 𝓘(ℝ, E) N (Fin (n + 1)))
    {f : C(M, N)} (hf : IsProperMap f) {y : N} (hy : IsRegularValue I 𝓘(ℝ, E) f y) :
    (o.toBoundarylessModel.toHomologicalOrientation hE).degree
        (o'.toHomologicalOrientation hE) hE (f.comp (BoundarylessModel.homeomorph I
            M).symm.toContinuousMap) =
      degreeAtRegularValue o o' f y := by
  have hcoe : ⇑(f.comp (BoundarylessModel.homeomorph I M).symm.toContinuousMap :
      C(BoundarylessModel I M, N)) =
      f ∘ (BoundarylessModel.homeomorph I M).symm := by
    rw [ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap]
  have hproper : IsProperMap (f.comp (BoundarylessModel.homeomorph I M).symm.toContinuousMap :
      C(BoundarylessModel I M, N)) := by
    rw [hcoe]
    exact hf.comp (BoundarylessModel.homeomorph I M).symm.isProperMap
  have hy' : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, E)
      (f.comp (BoundarylessModel.homeomorph I M).symm.toContinuousMap : C(BoundarylessModel I M,
          N)) y := by
    rw [hcoe]
    exact (BoundarylessModel.isRegularValue_comp_homeomorph_symm_iff f y).2 hy
  rw [degree_toHomologicalOrientation hE hE o.toBoundarylessModel o' hproper hy', hcoe,
    o.degreeAtRegularValue_toBoundarylessModel o' f y]

/-- **Fundamental-class pushforward across a boundaryless source model.** For a continuous map
`f : M → N` from a compact oriented boundaryless `C¹` manifold `(M, I, o)` modelled on `E` to a
compact preconnected oriented `C¹` manifold `(N, 𝓘(ℝ, E), o')` and a regular value `y` of `f`,
pushing forward the fundamental class of `BoundarylessModel I M` gives
`degreeAtRegularValue o o' f y • [N]`. -/
theorem mapFundamentalClass_toBoundarylessModel_eq_degreeAtRegularValue_smul
    [CompactSpace M] [CompactSpace N] [PreconnectedSpace N]
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (o' : Manifold.Orientation 𝓘(ℝ, E) N (Fin (n + 1)))
    {f : C(M, N)} {y : N} (hy : IsRegularValue I 𝓘(ℝ, E) f y) :
    (o.toBoundarylessModel.toHomologicalOrientation hE).mapFundamentalClass hE
        (f.comp (BoundarylessModel.homeomorph I M).symm.toContinuousMap) =
      degreeAtRegularValue o o' f y • (o'.toHomologicalOrientation hE).fundamentalClass hE := by
  rw [HomologicalOrientation.mapFundamentalClass_eq_degree_smul _ _ hE hE,
    o.degree_toBoundarylessModel_toHomologicalOrientation hE o'
      (ContinuousMap.continuous f).isProperMap hy]

end BoundarylessSource

section AnyModel

open AlgebraicTopology

variable {W W' H H' M N : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
  {J : ModelWithCorners ℝ W' H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [ConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J 1 N] [CompactSpace N]
  [ConnectedSpace N]

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] in
/-- The degree formula of
`TauCeti.Manifold.Orientation.exists_singularHomologyMap_eq_degreeAtRegularValue_smul`, given `C¹`
diffeomorphisms `ιM : M' → M` and `ιN : N' → N` from compact connected manifolds charted
in one inner product space `V`: on these, `f` is read as `ιN⁻¹ ∘ f ∘ ιM`, whose degree is that of
`f` for the pulled-back orientations, and the inner-product formula applies. -/
private theorem exists_singularHomologyMap_eq_degreeAtRegularValue_smul_of_diffeomorph
    {V M' N' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (hV : finrank ℝ V = k + 1)
    [TopologicalSpace M'] [T2Space M'] [ChartedSpace V M'] [IsManifold 𝓘(ℝ, V) 1 M']
    [CompactSpace M'] [ConnectedSpace M']
    [TopologicalSpace N'] [T2Space N'] [ChartedSpace V N'] [IsManifold 𝓘(ℝ, V) 1 N']
    [CompactSpace N'] [ConnectedSpace N']
    (ιM : M' ≃ₘ^1⟮𝓘(ℝ, V), I⟯ M) (ιN : N' ≃ₘ^1⟮𝓘(ℝ, V), J⟯ N)
    (o : Manifold.Orientation I M (Fin (k + 1))) (o' : Manifold.Orientation J N (Fin (k + 1)))
    {f : C(M, N)} (hf : ContMDiff I J 1 f) {y : N} (hy : IsRegularValue I J f y)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) :
      ModuleCat.{0} ℤ)} (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) :
      ModuleCat.{0} ℤ)} (hν : IsFundamentalClass ν) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom μ =
        (s * degreeAtRegularValue o o' f y) • ν := by
  have hιM (x) : (mfderiv 𝓘(ℝ, V) I ιM x).IsInvertible := ιM.isInvertible_mfderiv one_ne_zero
  have hιN (x) : (mfderiv 𝓘(ℝ, V) J ιN x).IsInvertible := ιN.isInvertible_mfderiv one_ne_zero
  let oM := o.pullback ιM.contMDiff hιM (by simp [hV])
  let oN := o'.pullback ιN.contMDiff hιN (by simp [hV])
  -- Read on the copies, `f` is `g = ιN⁻¹ ∘ f ∘ ιM`, with the same degree at `ιN⁻¹ y`.
  let g : C(M', N') :=
    (ContinuousMap.ofClass ιN.symm.toHomeomorph).comp
      (f.comp (ContinuousMap.ofClass ιM.toHomeomorph))
  have hιg : ⇑ιN ∘ ⇑g = ⇑f ∘ ⇑ιM := funext fun x ↦ by simp [g]
  have hg : MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) g :=
    (ιN.symm.contMDiff.comp (hf.comp ιM.contMDiff)).mdifferentiable one_ne_zero
  have hgdeg : degreeAtRegularValue oM oN g (ιN.symm y) = degreeAtRegularValue o o' f y := by
    rw [← degreeAtRegularValue_comp_left (e := ιN) (fun _ hz ↦ ιN.injective hz)
      (o'.isOrientationPreservingAt_pullback _ hιN _ _) fun x _ ↦ hg x, hιg, ιN.apply_symm_apply,
      degreeAtRegularValue_comp_of_bijective (e := ιM) ιM.toHomeomorph.bijective
        (fun x _ ↦ o.isOrientationPreservingAt_pullback _ hιM _ x)
        fun x _ ↦ hf.mdifferentiable one_ne_zero _]
  have hreg : IsRegularValue 𝓘(ℝ, V) 𝓘(ℝ, V) g (ιN.symm y) := by
    refine isRegularValue_iff.2 fun x hx ↦ ?_
    have hx' : f (ιM x) = y := by simpa [g] using congrArg ιN hx
    exact (isRegularPoint_iff.2 (ιN.symm.isInvertible_mfderiv one_ne_zero).surjective).comp
      ((hy.isRegularPoint hx').comp (isRegularPoint_iff.2 (hιM x).surjective))
  have key := mapFundamentalClass_eq_degreeAtRegularValue_smul hV hV oM oN hreg
  rw [hgdeg] at key
  -- Compare `μ` and `ν` with the images of the fundamental classes of the copies.
  obtain ⟨s₁, hs₁, rfl⟩ :=
    (oM.toHomologicalOrientation hV).exists_eq_smul_mapFundamentalClass_of_isFundamentalClass hV
      ιM.toHomeomorph hμ
  obtain ⟨s₂, hs₂, rfl⟩ :=
    (oN.toHomologicalOrientation hV).exists_eq_smul_mapFundamentalClass_of_isFundamentalClass hV
      ιN.toHomeomorph hν
  refine ⟨s₁ * s₂, ?_, ?_⟩
  · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
  -- `f ∘ ιM = ιN ∘ g` carries `±[M']` to `±deg • ιN_*[N']`.
  have hcomp : f.comp ιM.toHomeomorph.toContinuousMap =
      ιN.toHomeomorph.toContinuousMap.comp g :=
    ContinuousMap.ext fun x ↦ (congrFun hιg x).symm
  rw [map_zsmul, ← HomologicalOrientation.mapFundamentalClass_comp, hcomp,
    HomologicalOrientation.mapFundamentalClass_comp, key, singularHomologyFunctor_obj_map_hom_apply,
    map_zsmul, ← singularHomologyFunctor_obj_map_hom_apply,
    ← HomologicalOrientation.mapFundamentalClass_def]
  have hs : s₁ * degreeAtRegularValue o o' f y =
      s₁ * s₂ * degreeAtRegularValue o o' f y * s₂ := by
    have h₂ : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> rfl
    linear_combination (-(s₁ * degreeAtRegularValue o o' f y)) * h₂
  -- Both sides are multiples of `ιN_*[N']`, but each nests a scalar multiplication of the homology
  -- functor's object with one of `SSet.homology`, its definitional unfolding; `exact` unifies the
  -- two module structures, which `rw [smul_smul]` cannot.
  exact (smul_smul _ _ _).trans ((congrArg (· • _) hs).trans (smul_smul _ _ _).symm)


/-- **The smooth degree is the homological degree, for any models.** Let `f : M → N` be a `C¹`
map between compact connected boundaryless manifolds of dimension `k + 1`, modelled on any
finite-dimensional real normed spaces, with orientations `o` and `o'`, and let `y` be a regular
value of `f`. Then `f` sends any integral fundamental class `μ` of `M` to `±` the signed count of
preimages `degreeAtRegularValue o o' f y` times any integral fundamental class `ν` of `N`. Here the
fundamental classes are those of `TauCeti.IsFundamentalClass`, which need no orientation datum;
for manifolds charted in one inner product space, with the fundamental classes of `o` and `o'`, the
sign is `1` (`TauCeti.Manifold.Orientation.mapFundamentalClass_eq_degreeAtRegularValue_smul`). -/
theorem exists_singularHomologyMap_eq_degreeAtRegularValue_smul {k : ℕ}
    (hW : finrank ℝ W = k + 1) (hW' : finrank ℝ W' = k + 1)
    (o : Manifold.Orientation I M (Fin (k + 1))) (o' : Manifold.Orientation J N (Fin (k + 1)))
    {f : C(M, N)} (hf : ContMDiff I J 1 f) {y : N} (hy : IsRegularValue I J f y)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) :
      ModuleCat.{0} ℤ)} (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) :
      ModuleCat.{0} ℤ)} (hν : IsFundamentalClass ν) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom μ =
        (s * degreeAtRegularValue o o' f y) • ν := by
  -- Copies `M'` and `N'` of `M` and `N` charted in `V = ℝᵏ⁺¹`, with the identities `ιM`, `ιN`.
  let V := EuclideanSpace ℝ (Fin (k + 1))
  have hV : finrank ℝ V = k + 1 := finrank_euclideanSpace_fin
  let IM := I.transContinuousLinearEquiv (ContinuousLinearEquiv.ofFinrankEq (hW.trans hV.symm))
  let IN := J.transContinuousLinearEquiv (ContinuousLinearEquiv.ofFinrankEq (hW'.trans hV.symm))
  let ιM : BoundarylessModel IM M ≃ₘ^1⟮𝓘(ℝ, V), I⟯ M :=
    ((ContinuousLinearEquiv.toTransContinuousLinearEquiv I M _).trans
      (BoundarylessModel.diffeomorph IM 1)).symm
  let ιN : BoundarylessModel IN N ≃ₘ^1⟮𝓘(ℝ, V), J⟯ N :=
    ((ContinuousLinearEquiv.toTransContinuousLinearEquiv J N _).trans
      (BoundarylessModel.diffeomorph IN 1)).symm
  exact exists_singularHomologyMap_eq_degreeAtRegularValue_smul_of_diffeomorph hV ιM ιN o o' hf
    hy hμ hν

/-- **The smooth degree is the homological degree, with coefficients in `ℤ`.** The formula
`f_* μ = ±(degreeAtRegularValue o o' f y) • ν` of
`TauCeti.Manifold.Orientation.exists_singularHomologyMap_eq_degreeAtRegularValue_smul` for integral
fundamental classes `μ` and `ν` with coefficients in `ℤ`, the coefficients of
`TauCeti.singularChains ℤ`, rather than `ULift ℤ`. The two are identified along
`TauCeti.integralCoeffIso`. -/
theorem exists_singularHomologyMap_int_eq_degreeAtRegularValue_smul {k : ℕ}
    (hW : finrank ℝ W = k + 1) (hW' : finrank ℝ W' = k + 1)
    (o : Manifold.Orientation I M (Fin (k + 1))) (o' : Manifold.Orientation J N (Fin (k + 1)))
    {f : C(M, N)} (hf : ContMDiff I J 1 f) {y : N} (hy : IsRegularValue I J f y)
    {μ : ((singularChains ℤ).obj (TopCat.of M)).homology (k + 1)}
    (hμ : IsFundamentalClass (M := M) (N := ModuleCat.of ℤ ℤ) μ)
    {ν : ((singularChains ℤ).obj (TopCat.of N)).homology (k + 1)}
    (hν : IsFundamentalClass (M := N) (N := ModuleCat.of ℤ ℤ) ν) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ContinuousMap.singularHomologyMap ℤ (k + 1) f μ =
        (s * degreeAtRegularValue o o' f y) • ν := by
  -- Carry the classes to the coefficients `ULift ℤ` along `τ`, apply the degree formula there and
  -- come back by naturality of `τ`, which is injective.
  set τ := (singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).map integralCoeffIso.inv
  obtain ⟨s, hs, h⟩ := exists_singularHomologyMap_eq_degreeAtRegularValue_smul hW hW' o o' hf hy
    ((isFundamentalClass_singularHomologyFunctor_map_app_iff integralCoeffIso.symm μ).2 hμ)
    ((isFundamentalClass_singularHomologyFunctor_map_app_iff integralCoeffIso.symm ν).2 hν)
  refine ⟨s, hs, ?_⟩
  have hnat := CategoryTheory.ConcreteCategory.congr_hom (τ.naturality (TopCat.ofHom f)) μ
  -- `τ` is the image of an isomorphism, so its components are injective.
  have hinj : Function.Injective (τ.app (TopCat.of N)) :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).mapIso integralCoeffIso.symm).app
      (TopCat.of N)).toLinearEquiv.injective
  exact hinj ((hnat.trans h).trans (map_zsmul (ModuleCat.Hom.hom _) _ ν).symm)

/-- **The mapping degree computes the image of an integral fundamental class, for any models.**
Let `f : M → N` be a `C¹` map between compact connected boundaryless manifolds of dimension
`k + 1`, modelled on any finite-dimensional real normed spaces, with orientations `o` and `o'`.
Then `f` sends any integral fundamental class `μ` of `M` to `±` its mapping degree
`TauCeti.degree o o' f` times any integral fundamental class `ν` of `N`. No regular value is
named: by Sard's theorem `f` has one, and the mapping degree is the signed count of preimages
there. -/
theorem exists_singularHomologyMap_int_eq_degree_smul {k : ℕ}
    (hW : finrank ℝ W = k + 1) (hW' : finrank ℝ W' = k + 1)
    (o : Manifold.Orientation I M (Fin (k + 1))) (o' : Manifold.Orientation J N (Fin (k + 1)))
    {f : C(M, N)} (hf : ContMDiff I J 1 f)
    {μ : ((singularChains ℤ).obj (TopCat.of M)).homology (k + 1)}
    (hμ : IsFundamentalClass (M := M) (N := ModuleCat.of ℤ ℤ) μ)
    {ν : ((singularChains ℤ).obj (TopCat.of N)).homology (k + 1)}
    (hν : IsFundamentalClass (M := N) (N := ModuleCat.of ℤ ℤ) ν) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ContinuousMap.singularHomologyMap ℤ (k + 1) f μ = (s * degree o o' f) • ν := by
  have h : ∃ y, IsRegularValue I J f y :=
    (dense_isRegularValue (hW.trans hW'.symm) (hf.mdifferentiable one_ne_zero)).nonempty
  rw [degree_eq_degreeAtRegularValue_choose h]
  exact exists_singularHomologyMap_int_eq_degreeAtRegularValue_smul hW hW' o o' hf
    h.choose_spec hμ hν

end AnyModel

end Manifold.Orientation

end TauCeti
