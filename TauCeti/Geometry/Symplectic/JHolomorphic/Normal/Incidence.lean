/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Quotient
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Nijenhuis

/-!
# The incidence sign of an embedded pseudoholomorphic curve

Let `f : S → X` be a smooth pseudoholomorphic embedding of a closed Riemann surface into a
manifold with a smooth almost complex structure `J` and a smooth metric, and let `x : ι → S` be
finitely many points. Asking a pseudoholomorphic curve near `f` to pass through the points
`f (x i)` is linearized by the normal Cauchy–Riemann operator `D_N` of `f`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`), a smooth real Cauchy–Riemann operator on
the complex normal bundle `N` of `f`, together with the evaluation of normal sections at the
points. The **incidence sign** of `f` through the points
(`TauCeti.SmoothEmbedding.normalIncidenceSign`) is the incidence sign of `D_N`
(`TauCeti.IsRealCauchyRiemannOperator.incidenceSign`): it compares the canonical orientation of
the determinant line of `D_N` with the complex orientation of the sum of the fibres `N_(x i)`
through the evaluation at the points, and it is `0` when the incidence operator is not bijective.
It is the sign with which an embedded curve through the points is counted.

The definition realizes `D_N` as `W^{1,4} → L⁴` on a chosen finite bundle atlas of `N`, and `D_N`
lifts normal sections with the metric on `X`. None of these choices matters:

* the sign is the incidence sign of the realization of `D_N` at any exponent `1 < p < ∞` at which
  Sobolev sections have continuous representatives, on any finite bundle atlas of `N`
  (`TauCeti.SmoothEmbedding.normalIncidenceSign_eq`);
* two smooth metrics on `X` give the same sign
  (`TauCeti.SmoothEmbedding.normalIncidenceSign_congr_riemannianBundle`). The normal operators
  they define agree on sections differentiable at a point
  (`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_congr_riemannianBundle`), and the
  incidence sign of an operator only depends on its values on `C¹` sections
  (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_congr`);
* relabelling the points does not change the sign
  (`TauCeti.SmoothEmbedding.normalIncidenceSign_comp_equiv`).

Nor does the parametrization of the curve matter
(`TauCeti.SmoothEmbedding.normalIncidenceSign_of_comp_eq`, proved in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.Reparametrization`).

So the incidence sign is an invariant of the embedding, the almost complex structure and the
points. When the Nijenhuis tensor of `J` vanishes along the curve, for instance on a complex
surface, the normal operator is complex linear, and a nonzero incidence sign is `1`
(`TauCeti.SmoothEmbedding.normalIncidenceSign_eq_one_of_ne_zero`): such curves are never counted
negatively.

## Main definitions

* `TauCeti.SmoothEmbedding.normalIncidenceSign`: the incidence sign of a pseudoholomorphic
  embedding of a closed Riemann surface through finitely many points.

## Main results

* `TauCeti.SmoothEmbedding.normalIncidenceSign_eq`: the sign is the incidence sign of the normal
  operator for every exponent and finite bundle atlas.
* `TauCeti.SmoothEmbedding.normalIncidenceSign_congr_riemannianBundle`: the sign does not depend
  on the metric.
* `TauCeti.SmoothEmbedding.`
  `eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero`: at points of
  nonzero incidence sign, a `C¹` solution of `D_N ν = 0` vanishing at the points is zero.
* `TauCeti.SmoothEmbedding.normalIncidenceSign_eq_one_of_ne_zero`: where `N_J` vanishes along the
  curve, a nonzero sign is `1`.
* `TauCeti.SmoothEmbedding.normalIncidenceSign_comp_equiv`: the sign does not depend on the
  labelling of the points.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (curves through fixed points and their signs).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 (the normal bundle of an embedded curve),
  Section 3.4 (evaluation maps) and Appendix A.2 (determinant lines).
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The smooth structure of the complex normal bundle, as a real vector bundle. -/
local notation "hNs" => (f.contMDiffVectorBundle_normalComplexStructure hn J G
  (m := ∞) (by simp) hdim hJ)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

variable (P G) in
/-- **The incidence sign of an embedded pseudoholomorphic curve** through finitely many points
`x : ι → S`: the incidence sign (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign`) of the normal
Cauchy–Riemann operator of `f` on its complex normal bundle. It is `1` or `-1` according to
whether the evaluation at the points carries the canonical orientation of the determinant line of
the normal operator to the complex orientation of the normal fibres at the points, and `0` when
the normal operator augmented by the evaluation is not bijective. The realization is taken at the
exponent `4` on a chosen finite bundle atlas; any other exponent and atlas give the same sign
(`TauCeti.SmoothEmbedding.normalIncidenceSign_eq`). -/
def normalIncidenceSign (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {ι : Type*}
    [Finite ι] (x : ι → S) : SignType :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  haveI := hNs
  haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
    (by simp) hdim hf :
      IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S)
        (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ)).incidenceSign
    (Classical.choice FiniteBundleAtlas.nonempty)
    (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
    (p := 4) (by norm_num) (by norm_num)
    (SobolevSection.HasContinuousRepresentatives.of_two_lt_mul (by norm_num)) x

/-- **The incidence sign of a curve through any realization.** For every finite bundle atlas of
the complex normal bundle and every exponent `1 < p < ∞` at which its `W^{1,p}` sections have
continuous representatives, the incidence sign of `f` through the points is the incidence sign of
the realization `W^{1,p} → Lᵖ` of the normal operator on that atlas. -/
theorem normalIncidenceSign_eq (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {ι : Type*} [Finite ι] (x : ι → S)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S G (JN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      SobolevSection.HasContinuousRepresentatives A volume p 1) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    haveI := hNs
    f.normalIncidenceSign P G J hn hdim hJ hf x =
      (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
        (by simp) hdim hf :
          IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S)
            (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ)).incidenceSign
        A (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
        hp hp_top hc x := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  -- Change the atlas at the exponent `4`, then the exponent on the atlas `A`.
  rw [normalIncidenceSign, IsRealCauchyRiemannOperator.incidenceSign_eq_of_atlas (A := A)
    (hc := SobolevSection.HasContinuousRepresentatives.of_two_lt_mul (by norm_num)),
    IsRealCauchyRiemannOperator.incidenceSign_eq_of_exponent (hp' := hp) (hp'_top := hp_top)
      (hc' := hc)]

/-- **Normal solutions vanishing at the points of a curve with nonzero incidence sign.** If the
incidence sign of `f` through the points `x i` is nonzero, a `C¹` section `ν` of the complex normal
bundle with `D_N ν = 0` that vanishes at all the points is zero: an infinitesimal deformation of
`f` through pseudoholomorphic curves that keeps passing through the points `f (x i)` is trivial. -/
theorem eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {ι : Type*} [Finite ι] {x : ι → S}
    (h : f.normalIncidenceSign P G J hn hdim hJ hf x ≠ 0)
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π y, (JN).Fiber y}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1 fun y ↦ TotalSpace.mk' G y (ν y))
    (hν0 : f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ ν = 0)
    (hx : ∀ i, ν (x i) = 0) : ν = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  rw [normalIncidenceSign] at h
  exact IsRealCauchyRiemannOperator.eq_zero_of_incidenceSign_ne_zero _ _ _ _ _ _ h hν hν0 hx

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)] in
/-- **The incidence sign of a curve does not depend on the metric.** The incidence signs of `f`
through the points built from any two smooth metrics `g` and `g'` on `X` agree. The two normal
operators agree on sections differentiable at a point
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_congr_riemannianBundle`), so their incidence
signs agree (`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_congr`). -/
theorem normalIncidenceSign_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I' y))
    (hg : letI := g; IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y))
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {ι : Type*} [Finite ι]
    (x : ι → S) :
    (letI := g; f.normalIncidenceSign P G J hn hdim hJ hf x) =
      (letI := g'; f.normalIncidenceSign P G J hn hdim hJ hf x) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hg₁ : letI := g; IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y) :=
    letI := g; inferInstance
  have hg'₁ : letI := g'; IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y) :=
    letI := g'; inferInstance
  refine IsRealCauchyRiemannOperator.incidenceSign_congr _ _ _ _ _ (fun s ↦ funext fun y ↦ ?_)
    _ _ _ x
  exact normalCauchyRiemannOperator_congr_riemannianBundle (by simp) hdim
    (Filter.Eventually.of_forall hf.isPseudoholomorphicAt) hJ g g' hg₁ hg'₁
    ((s.contMDiff y).mdifferentiableAt one_ne_zero)

/-- **The incidence sign of a curve does not depend on the labelling of the points.** -/
@[simp]
theorem normalIncidenceSign_comp_equiv (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {ι ι' : Type*} [Finite ι] [Finite ι'] (x : ι → S) (σ : ι' ≃ ι) :
    f.normalIncidenceSign P G J hn hdim hJ hf (x ∘ σ) =
      f.normalIncidenceSign P G J hn hdim hJ hf x := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact IsRealCauchyRiemannOperator.incidenceSign_comp_equiv _ _ _ _ _ _ x σ

/-- **A curve in an integrable target counts positively.** If the Nijenhuis tensor of `J`
vanishes along `f`, for instance on a complex manifold, then the normal operator of `f` is complex
linear (`TauCeti.SmoothEmbedding.isComplexLinearOperator_normalCauchyRiemannOperator`), and its
incidence sign through the points is `1` as soon as it is nonzero: it is never `-1`. -/
theorem normalIncidenceSign_eq_one_of_ne_zero
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hN : ∀ y, J.nijenhuis (f y) = 0)
    {ι : Type*} [Finite ι] {x : ι → S} (h : f.normalIncidenceSign P G J hn hdim hJ hf x ≠ 0) :
    f.normalIncidenceSign P G J hn hdim hJ hf x = 1 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  rw [normalIncidenceSign] at h ⊢
  exact IsRealCauchyRiemannOperator.incidenceSign_of_isComplexLinearOperator _ _ _
    (isComplexLinearOperator_normalCauchyRiemannOperator (hn := hn) P G (by simp) hdim hJ hf hN)
    _ _ _ (not_not.1 ((IsRealCauchyRiemannOperator.incidenceSign_eq_zero_iff _ _ _ _ _ _).not.1 h))

end TauCeti.SmoothEmbedding
