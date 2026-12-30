/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.NormalLine
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Nondegenerate
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Reparametrization
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.FramedTorus
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Reparametrization

/-!
# Normal multisections at the counted components are zero

Taubes's count of pseudoholomorphic curves in a closed almost complex four-manifold `X` weights a
configuration `∑ m_k C_k` of disjoint embedded curves by the product of the weights of its
components. In the comparison with Seiberg–Witten invariants, solutions which concentrate along the
configuration, rescaled in the directions normal to a component `C` of multiplicity `m`, are
expected to leave in the limit a normal multisection of degree `m` of the normal line `N` of `C`:
near each point of `C`, the roots of a monic polynomial of degree `m` whose unbranched sheets solve
the normal equation `D_N s = 0`. The solutions stay within the expected distance of `C` if the only
such multisection which vanishes at the marked points on `C` is `m` times the zero section. This
file proves that this is so at every component which has nonzero weight and, if it is a square-zero
torus, is nondegenerate on its finite covers.
The passage from Seiberg–Witten solutions to multisections is not treated here.

There are two cases, since only square-zero tori are counted with multiplicity above one.

* **Square-zero tori.** Here `m` is arbitrary, and `X` need not be closed. The normal line has
  degree zero, since the frame of the torus is a section without zeros, and the normal operator has
  no kernel on the finite unbranched coverings of `C`, in whatever way `C` and the coverings are
  parametrized (`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers.eq_zero_of_range_eq`). So
  `TauCeti.SmoothEmbedding.eq_replicate_zero_of_evalFundamentalClass_nonpos` applies. No points are
  used.
* **Other components.** Here `m = 1`, and the weight is the incidence sign of `C` through the marked
  points on it. A normal multisection of degree one is a solution of the normal equation. If it
  vanishes at the marked points, it is zero because the sign is not
  (`TauCeti.SmoothEmbedding.eq_singleton_zero_of_normalIncidenceSign_ne_zero`).

For a configuration `l` whose weight `l.prod (TauCeti.embeddedCurveWeight ..)` is nonzero, every
component has nonzero weight in its multiplicity, so the result applies to all of them, provided
that the square-zero tori among them are nondegenerate on their finite covers; a nonzero weight does
not imply this. Suppose that `J` is compatible with a two-form `σ`, that the marked points are
distinct, that all multiplicities are one, and that every component `C` other than the square-zero
tori contains exactly `([C] · [C] - κ · [C]) / 2` of the points, for the canonical class `κ`. Then a
`C^∞`-small change of `J` among the structures compatible with `σ` makes the weight nonzero and the
tori nondegenerate on their finite covers; see
`TauCeti.exists_compatible_mem_nhds_isUnit_prod_embeddedCurveWeight`.

## Main results

* `TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers.eq_replicate_zero_of_range_eq`: confinement
  at a torus nondegenerate on its finite covers, in a four-manifold which need not be closed.
* `TauCeti.SmoothEmbedding.eq_replicate_zero_of_embeddedCurveWeight_ne_zero`: confinement at the
  components which contribute to the count and which, if they are square-zero tori, are
  nondegenerate on their finite covers.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {E S X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S] [TopologicalSpace X]
  {hE : finrank ℝ E = 4} {hn : (∞ : ℕ∞ω) ≠ 0} {hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ}

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

section Torus

variable {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'} [I'.Boundaryless]
  [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E (fun y : X ↦ TangentSpace I' y)]
  {J : SmoothAlmostComplexStructure I' X} {f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X}
  {hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn)}

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The normal Cauchy–Riemann operator of `f`. -/
local notation "DN" => (f.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ S) J hdim hJ)

/-- **Normal multisections at a nondegenerate square-zero torus are zero.** Let `T` be a framed
pseudoholomorphic torus in a four-manifold `X`, not necessarily closed, which is nondegenerate on
all finite covers, and let `f : S → X` be a pseudoholomorphic embedding of a closed connected
Riemann surface with the same image as `T`. Let `A` be a finite bundle atlas of the complex normal
line `N` of `f`, and `ν i`, `μ i` coefficients of the normal operator `D_N` in the charts of `A`
making the bundle charts a normal model atlas. Then the only normal multisection of `N` of degree
`m` is `m` times the zero section. -/
theorem NormallyFramedTorus.IsNondegenerateOnCovers.eq_replicate_zero_of_range_eq
    {T : NormallyFramedTorus J hE} (hT : T.IsNondegenerateOnCovers)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hr : range f = range T.toSmoothEmbedding)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (h : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    {m : ℕ} {R : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ x, Multiset ((JN).Fiber x)}
    (hR : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      A.IsNormalMultisection ν μ m R) (x : S) :
    R x = Multiset.replicate m 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  -- The normal line has degree zero, since the frame of `T` gives a section without zeros.
  have hdeg : firstChernClass ℂ (JN).Fiber = 0 := by
    obtain ⟨φ, hcomp, -⟩ := SmoothEmbedding.exists_diffeomorph_isPseudoholomorphic_of_range_eq
      hn T.isPseudoholomorphic hf hr.symm
    obtain ⟨e, he, hrel⟩ := SmoothEmbedding.exists_contMDiff_normalMap_fiberEquiv_eq (P := ℂ)
      hn φ hcomp hdim T.mapsTo_tangentRange hJ T.contMDiff_frame
    exact firstChernClass_eq_zero_of_forall_ne_zero (finrank_self ℂ) he.continuous
      fun y h₀ ↦ T.frame_ne_zero (φ y) <| (ContinuousLinearEquiv.map_eq_zero_iff _).1 <|
        (hrel y).symm.trans (by rw [h₀, map_zero, map_zero])
  refine f.eq_replicate_zero_of_evalFundamentalClass_nonpos J hn hdim hJ hf A h hZ
    (by simp [hdeg]) hR (fun C _ _ _ _ _ _ φ hφ hcov _ σ hσ hσ0 ↦ ?_) x
  -- The fibres of a covering of `S` by a compact surface are compact and discrete.
  have hfin : (φ ⁻¹' {x}).Finite :=
    (isClosed_singleton.preimage φ.contMDiff.continuous).isCompact.finite
      (isDiscrete_iff_discreteTopology.2 (hcov x).discreteTopology_fiber)
  exact hT.eq_zero_of_range_eq hf hr hn hdim hJ hφ hcov hfin hσ hσ0

end Torus

section Counted

variable {I : ModelWithCorners ℝ E E} [I.Boundaryless]
  [T2Space X] [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  {J : SmoothAlmostComplexStructure I X} {f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X}
  {hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn)}

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The normal Cauchy–Riemann operator of `f`. -/
local notation "DN" => (f.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ S) J hdim hJ)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- **Normal multisections at a counted component are zero.** Let `f : S → X` be a pseudoholomorphic
embedding of a closed connected Riemann surface in a closed almost complex four-manifold, and `y p`
finitely many points of `X`. Suppose that the image of `f`, taken `m` times, has nonzero weight in
Taubes's count through the points, and that it is nondegenerate on all finite covers if it is the
image of a framed torus. Let `A`, `ν i` and `μ i` be as in
`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers.eq_replicate_zero_of_range_eq`. Then a normal
multisection of degree `m` of the normal line of `f`, which contains `0` at every point of `S` that
`f` sends to one of the points `y p`, is `m` times the zero section. The condition at the points is
only used if the image of `f` is not a square-zero torus. -/
theorem SmoothEmbedding.eq_replicate_zero_of_embeddedCurveWeight_ne_zero
    {P : Type*} [Finite P] {y : P → X} {m : ℕ}
    (hw : embeddedCurveWeight J hE BJ (fun S ↦ J.pointIncidenceSign hE y S) (range f) m ≠ 0)
    (hreg : ∀ T : NormallyFramedTorus J hE, range T.toSmoothEmbedding = range f →
      T.IsNondegenerateOnCovers)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (h : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    {R : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ x, Multiset ((JN).Fiber x)}
    (hR : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      A.IsNormalMultisection ν μ m R)
    (hy : ∀ s p, f s = y p → 0 ∈ R s) (x : S) :
    R x = Multiset.replicate m 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rcases eq_or_ne m 0 with rfl | hm
  · exact Multiset.card_eq_zero.1 (hR.card_eq x)
  rcases mem_squareZeroTorusImages_or_eq_one_and_ne_zero_of_embeddedCurveWeight_ne_zero hm hw with
    hS | ⟨rfl, hsign⟩
  · obtain ⟨T, hT⟩ := (mem_squareZeroTorusImages_iff_exists_normallyFramedTorus _ hE).1 hS
    exact (hreg T hT).eq_replicate_zero_of_range_eq hf hT.symm A h hZ hR x
  · -- The weight is the incidence sign through the parameters `s i` of the points on the image.
    choose s hs using fun i : {i // y i ∈ range f} ↦ i.property
    have hsf : J.pointIncidenceSign hE y (range f) =
        f.normalIncidenceSign ℂ ℂ J hn hdim hJ hf s := by
      rw [pointIncidenceSign_def, ← show f ∘ s = _ from funext hs]
      exact (congrArg (fun u : S → X ↦ embeddedCurveIncidenceSign J hE (range u) (u ∘ s))
        (EmbeddedPseudoholomorphicCurve.toFun_ofSmoothEmbedding f hf)).symm.trans
          ((embeddedCurveIncidenceSign_range hE (.ofSmoothEmbedding f hf) s).trans
            (EmbeddedPseudoholomorphicCurve.incidenceSign_ofSmoothEmbedding f hf hE s))
    have hsign' : f.normalIncidenceSign ℂ ℂ J hn hdim hJ hf s ≠ 0 :=
      hsf ▸ fun h0 ↦ hsign (by simp [h0])
    exact f.eq_singleton_zero_of_normalIncidenceSign_ne_zero J hn hdim hJ hf hsign' A hZ hR
      (fun i ↦ hy _ _ (hs i)) x

end Counted

end TauCeti
