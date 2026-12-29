/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.Reparametrization

/-!
# The incidence sign of an embedded pseudoholomorphic image

Taubes's count of pseudoholomorphic curves in an almost complex four-manifold `(X, J)` runs over
configurations of embedded images `S ⊆ X` through given points of `X`, and weights an ordinary
component of multiplicity one by its incidence sign: the sign with which the evaluation of normal
sections at the points of `S` compares the canonical orientation of the determinant line of the
normal Cauchy–Riemann operator with the complex orientation of the normal fibres. That operator
lives on the normal bundle of a parametrization `u : Σ → X`, over the Riemann surface `Σ`, while
the configuration only records the image. This file defines the sign of the image.

* **The sign of a parametrized curve.** For an embedded pseudoholomorphic curve `C`, with
  parametrization `u : Σ → X`, and finitely many points `x : ι → Σ`, the sign
  `TauCeti.EmbeddedPseudoholomorphicCurve.incidenceSign` is the incidence sign
  `TauCeti.SmoothEmbedding.normalIncidenceSign` of the smooth embedding `u`.
* **The sign only depends on the image and on the points of `X`.** If `u' : Σ' → X` is another
  curve with the same image, and the points `x' : ι → Σ'` have the same images in `X` as the
  points `x`, then `u' ∘ e = u` and `e ∘ x = x'` for the biholomorphism `e = u'⁻¹ ∘ u`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.reparam`), and the incidence sign is invariant under
  biholomorphic reparametrizations (`TauCeti.SmoothEmbedding.normalIncidenceSign_of_comp_eq`). So
  the two signs agree (`TauCeti.EmbeddedPseudoholomorphicCurve.incidenceSign_eq_of_range_eq`).
* **The sign of an image.** Hence the sign `TauCeti.embeddedCurveIncidenceSign` of a subset `S`
  through a finite family `y : ι → X` is well defined: it is the sign of any parametrization of
  `S` at the parameters of the points (`TauCeti.embeddedCurveIncidenceSign_range`). It is `0`
  when `S` is not an embedded pseudoholomorphic image or does not contain all the points.

The metric on `X`, which defines the lift of normal sections to the pullback of the tangent
bundle, does not affect the sign (`TauCeti.embeddedCurveIncidenceSign_congr_riemannianBundle`), nor
does the labelling of the points (`TauCeti.embeddedCurveIncidenceSign_comp_equiv`). For an
integrable `J` a nonzero sign is `1`
(`TauCeti.embeddedCurveIncidenceSign_eq_one_of_ne_zero`). In a configuration through points
`y : P → X`, each component `S` is given its sign through the points which lie on it.

## Main definitions

* `TauCeti.EmbeddedPseudoholomorphicCurve.incidenceSign`: the incidence sign of an embedded
  pseudoholomorphic curve through finitely many points of its parametrizing surface.
* `TauCeti.embeddedCurveIncidenceSign`: the incidence sign of a subset of `X` through finitely many
  points of `X`.

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.incidenceSign_eq_of_range_eq`: the incidence sign depends
  only on the image and the points of `X`.
* `TauCeti.embeddedCurveIncidenceSign_range`: the sign of an image is that of its
  parametrizations.
* `TauCeti.EmbeddedPseudoholomorphicCurve.incidenceSign_ofSmoothEmbedding`: the incidence sign of a
  smooth pseudoholomorphic embedding, regarded as an embedded curve, is its normal incidence sign.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the count of embedded submanifolds through points and their signs).
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.4 (evaluation maps) and Appendix A.2 (determinant
  lines).
-/

public section

noncomputable section

open Bundle Module Set TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X}
  {ι ι' : Type*} [Finite ι] [Finite ι']

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexIncidenceSign : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

namespace EmbeddedPseudoholomorphicCurve

variable (C C' : EmbeddedPseudoholomorphicCurve J)

section Metric

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]

/-- The **incidence sign** of an embedded pseudoholomorphic curve `u : Σ → X` in an almost complex
four-manifold through finitely many points `x i` of `Σ`: the incidence sign
`TauCeti.SmoothEmbedding.normalIncidenceSign` of its smooth embedding, on its normal bundle with
model fibre the complex line. -/
def incidenceSign (hE : finrank ℝ E = 4) (x : ι → C.carrier) : SignType :=
  C.toSmoothEmbedding.normalIncidenceSign ℂ ℂ J (by simp) (by simp [hE])
    (fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
      (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x))
    C.isPseudoholomorphic_toSmoothEmbedding x

/-- The incidence sign of an embedded pseudoholomorphic curve is that of its smooth embedding. -/
theorem incidenceSign_def (hE : finrank ℝ E = 4) (x : ι → C.carrier) :
    C.incidenceSign hE x =
      C.toSmoothEmbedding.normalIncidenceSign ℂ ℂ J (by simp) (by simp [hE])
        (fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
          (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x))
        C.isPseudoholomorphic_toSmoothEmbedding x :=
  (rfl)

/-- The incidence sign of a curve, read on a smooth embedding equal to its parametrization. -/
private theorem incidenceSign_eq_of_toSmoothEmbedding_eq
    {f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ C.carrier X} (h : C.toSmoothEmbedding = f)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ C.carrier) J f) (hE : finrank ℝ E = 4)
    (x : ι → C.carrier) :
    C.incidenceSign hE x =
      f.normalIncidenceSign ℂ ℂ J (by simp) (by simp [hE])
        (fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
          (hf.isPseudoholomorphicAt x)) hf x := by
  subst h
  exact C.incidenceSign_def hE x

/-- **The incidence sign of a smooth pseudoholomorphic embedding** `f` of a compact connected
Riemann surface, regarded as an embedded curve, is its normal incidence sign. -/
@[simp]
theorem incidenceSign_ofSmoothEmbedding {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [ConnectedSpace S]
    (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hE : finrank ℝ E = 4) (x : ι → S) :
    (ofSmoothEmbedding f hf).incidenceSign hE x =
      f.normalIncidenceSign ℂ ℂ J (by simp) (by simp [hE])
        (fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
          (hf.isPseudoholomorphicAt x)) hf x :=
  incidenceSign_eq_of_toSmoothEmbedding_eq (ofSmoothEmbedding f hf)
    (toSmoothEmbedding_ofSmoothEmbedding f hf) hf hE x

/-- **The incidence sign of an embedded curve depends only on its image and on the points of `X`.**
Let `u : Σ → X` and `u' : Σ' → X` be embedded pseudoholomorphic curves with the same image, and
let `x i ∈ Σ` and `x' i ∈ Σ'` be parameters of the same points of `X`. Then the incidence signs of
`u` through the `x i` and of `u'` through the `x' i` agree. -/
theorem incidenceSign_eq_of_range_eq (hE : finrank ℝ E = 4) (h : range C.toFun = range C'.toFun)
    {x : ι → C.carrier} {x' : ι → C'.carrier} (hx : ∀ i, C.toFun (x i) = C'.toFun (x' i)) :
    C.incidenceSign hE x = C'.incidenceSign hE x' := by
  -- The biholomorphism `u'⁻¹ ∘ u`, as a smooth diffeomorphism of the underlying real surfaces.
  let e : C.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.carrier :=
    ((C.reparam C' h).restrictScalarsSelf ℝ).ofLE le_top
  have he : ⇑e = C.reparam C' h := by
    rw [Diffeomorph.coe_ofLE, Diffeomorph.coe_restrictScalarsSelf]
  have hx' : x' = e ∘ x := funext fun i ↦ C'.injective <| by
    rw [Function.comp_apply, he, toFun_reparam, hx]
  rw [incidenceSign_def, incidenceSign_def, hx']
  refine SmoothEmbedding.normalIncidenceSign_of_comp_eq (φ := e) _ _ _ _ ?_ _ _ ?_ x
  · funext y
    simp [he]
  · rw [he]
    exact isPseudoholomorphic_ofComplexManifold_iff.2
      ((C.reparam C' h).contMDiff.mdifferentiable (by simp))

/-- The incidence sign does not depend on the labelling of the points. -/
@[simp]
theorem incidenceSign_comp_equiv (hE : finrank ℝ E = 4) (x : ι → C.carrier) (σ : ι' ≃ ι) :
    C.incidenceSign hE (x ∘ σ) = C.incidenceSign hE x :=
  C.toSmoothEmbedding.normalIncidenceSign_comp_equiv J _ _ _ _ x σ

/-- If the Nijenhuis tensor of `J` vanishes along the curve, a nonzero incidence sign is `1`. -/
theorem incidenceSign_eq_one_of_ne_zero (hE : finrank ℝ E = 4)
    (hN : ∀ y ∈ range C.toFun, J.nijenhuis y = 0) {x : ι → C.carrier}
    (h : C.incidenceSign hE x ≠ 0) : C.incidenceSign hE x = 1 :=
  C.toSmoothEmbedding.normalIncidenceSign_eq_one_of_ne_zero J _ _ _ _
    (fun y ↦ hN _ (by simp)) h

end Metric

/-- The incidence sign does not depend on the metric of `X`. -/
theorem incidenceSign_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I y))
    (hg : letI := g; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (hE : finrank ℝ E = 4) (x : ι → C.carrier) :
    (letI := g; C.incidenceSign hE x) = (letI := g'; C.incidenceSign hE x) :=
  C.toSmoothEmbedding.normalIncidenceSign_congr_riemannianBundle J _ _ _ g g' hg hg' _ x

end EmbeddedPseudoholomorphicCurve

section Metric

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]

variable (J) in
/-- The **incidence sign** of a subset `S` of an almost complex four-manifold `X` through finitely
many points `y i` of `X`. If `S` is the image of an embedded pseudoholomorphic curve `u : Σ → X`
and contains the points, this is the incidence sign of `u` through the parameters `u⁻¹ (y i)`,
for any choice of `u` (`TauCeti.embeddedCurveIncidenceSign_range`). Otherwise it is `0`. -/
def embeddedCurveIncidenceSign (hE : finrank ℝ E = 4) (S : Set X) (y : ι → X) : SignType :=
  open Classical in
  if h : ∃ (C : EmbeddedPseudoholomorphicCurve J) (x : ι → C.carrier),
      range C.toFun = S ∧ C.toFun ∘ x = y then
    h.choose.incidenceSign hE h.choose_spec.choose
  else 0

/-- **The incidence sign of an image is that of its parametrizations.** -/
@[simp]
theorem embeddedCurveIncidenceSign_range (hE : finrank ℝ E = 4)
    (C : EmbeddedPseudoholomorphicCurve J) (x : ι → C.carrier) :
    embeddedCurveIncidenceSign J hE (range C.toFun) (C.toFun ∘ x) = C.incidenceSign hE x := by
  have h : ∃ (C' : EmbeddedPseudoholomorphicCurve J) (x' : ι → C'.carrier),
      range C'.toFun = range C.toFun ∧ C'.toFun ∘ x' = C.toFun ∘ x := ⟨C, x, rfl, rfl⟩
  rw [embeddedCurveIncidenceSign, dite_eq_left h]
  exact h.choose.incidenceSign_eq_of_range_eq C hE h.choose_spec.choose_spec.1
    (congrFun h.choose_spec.choose_spec.2)

/-- The incidence sign of an embedded pseudoholomorphic image through points on it is the sign of
some parametrization, at the parameters of the points. -/
theorem IsEmbeddedPseudoholomorphicImage.exists_embeddedCurveIncidenceSign_eq {S : Set X}
    (hS : IsEmbeddedPseudoholomorphicImage J S) (hE : finrank ℝ E = 4) {y : ι → X}
    (hy : ∀ i, y i ∈ S) :
    ∃ (C : EmbeddedPseudoholomorphicCurve J) (x : ι → C.carrier), range C.toFun = S ∧
      C.toFun ∘ x = y ∧ embeddedCurveIncidenceSign J hE S y = C.incidenceSign hE x := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  choose x hx using hy
  obtain rfl : C.toFun ∘ x = y := funext hx
  exact ⟨C, x, rfl, rfl, embeddedCurveIncidenceSign_range hE C x⟩

/-- The incidence sign of a subset which is not an embedded pseudoholomorphic image is `0`. -/
theorem embeddedCurveIncidenceSign_of_not (hE : finrank ℝ E = 4) {S : Set X}
    (hS : ¬IsEmbeddedPseudoholomorphicImage J S) (y : ι → X) :
    embeddedCurveIncidenceSign J hE S y = 0 :=
  dite_eq_right fun ⟨C, _, hC, _⟩ ↦ hS (isEmbeddedPseudoholomorphicImage_iff.2 ⟨C, hC⟩)

/-- The incidence sign of a subset through a point off it is `0`. -/
theorem embeddedCurveIncidenceSign_of_notMem (hE : finrank ℝ E = 4) {S : Set X} {y : ι → X} {i : ι}
    (hi : y i ∉ S) : embeddedCurveIncidenceSign J hE S y = 0 :=
  dite_eq_right fun ⟨_, x, hC, hx⟩ ↦ hi (hC ▸ congrFun hx i ▸ mem_range_self (x i))

/-- A subset with nonzero incidence sign is an embedded pseudoholomorphic image. -/
theorem isEmbeddedPseudoholomorphicImage_of_embeddedCurveIncidenceSign_ne_zero
    {hE : finrank ℝ E = 4} {S : Set X} {y : ι → X}
    (h : embeddedCurveIncidenceSign J hE S y ≠ 0) : IsEmbeddedPseudoholomorphicImage J S :=
  not_not.1 fun hS ↦ h (embeddedCurveIncidenceSign_of_not hE hS y)

/-- A subset with nonzero incidence sign through a family of points contains the points. -/
theorem mem_of_embeddedCurveIncidenceSign_ne_zero {hE : finrank ℝ E = 4} {S : Set X} {y : ι → X}
    (h : embeddedCurveIncidenceSign J hE S y ≠ 0) (i : ι) : y i ∈ S :=
  not_not.1 fun hi ↦ h (embeddedCurveIncidenceSign_of_notMem hE hi)

/-- **The incidence sign of an image does not depend on the labelling of the points.** -/
@[simp]
theorem embeddedCurveIncidenceSign_comp_equiv (hE : finrank ℝ E = 4) (S : Set X) (y : ι → X)
    (σ : ι' ≃ ι) :
    embeddedCurveIncidenceSign J hE S (y ∘ σ) = embeddedCurveIncidenceSign J hE S y := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · by_cases hy : ∀ i, y i ∈ S
    · obtain ⟨C, x, rfl, rfl, h⟩ := hS.exists_embeddedCurveIncidenceSign_eq hE hy
      rw [h, Function.comp_assoc, embeddedCurveIncidenceSign_range, C.incidenceSign_comp_equiv]
    · obtain ⟨i, hi⟩ := not_forall.1 hy
      rw [embeddedCurveIncidenceSign_of_notMem hE hi,
        embeddedCurveIncidenceSign_of_notMem hE (i := σ.symm i) (by simpa using hi)]
  · rw [embeddedCurveIncidenceSign_of_not hE hS, embeddedCurveIncidenceSign_of_not hE hS]

/-- **Images in an integrable target count positively.** If the Nijenhuis tensor of `J` vanishes
along `S`, for instance on a complex surface, a nonzero incidence sign of `S` is `1`. -/
theorem embeddedCurveIncidenceSign_eq_one_of_ne_zero {hE : finrank ℝ E = 4} {S : Set X}
    {y : ι → X} (hN : ∀ z ∈ S, J.nijenhuis z = 0)
    (h : embeddedCurveIncidenceSign J hE S y ≠ 0) : embeddedCurveIncidenceSign J hE S y = 1 := by
  obtain ⟨C, x, rfl, rfl, hC⟩ :=
    (isEmbeddedPseudoholomorphicImage_of_embeddedCurveIncidenceSign_ne_zero
      h).exists_embeddedCurveIncidenceSign_eq hE (mem_of_embeddedCurveIncidenceSign_ne_zero h)
  rw [hC] at h ⊢
  exact C.incidenceSign_eq_one_of_ne_zero hE hN h

end Metric

/-- **The incidence sign of an image does not depend on the metric of `X`.** -/
theorem embeddedCurveIncidenceSign_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I y))
    (hg : letI := g; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (hE : finrank ℝ E = 4) (S : Set X) (y : ι → X) :
    (letI := g; embeddedCurveIncidenceSign J hE S y) =
      (letI := g'; embeddedCurveIncidenceSign J hE S y) := by
  simp only [embeddedCurveIncidenceSign,
    EmbeddedPseudoholomorphicCurve.incidenceSign_congr_riemannianBundle _ g g' hg hg']

end TauCeti
