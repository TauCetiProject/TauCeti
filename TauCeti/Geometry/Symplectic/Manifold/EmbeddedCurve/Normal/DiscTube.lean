/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Embedding
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.SelfIntersection
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric

/-!
# Pseudoholomorphic normal discs around an embedded pseudoholomorphic curve

Let `C` be an embedded closed pseudoholomorphic curve
(`TauCeti.EmbeddedPseudoholomorphicCurve`) in an almost complex four-manifold `(X, J)`. This file
places `C` in a tube of pseudoholomorphic normal discs.

For a Riemannian metric on `X` for which `J` is orthogonal, the smooth embedding of `C` has a tube
`Ψ : N_C → X` of normal discs (`TauCeti.SmoothEmbedding.IsNormalDiscTube`) of some radius, where
`N_C` is the normal bundle of `C` with the complex structure induced by `J`
(`TauCeti.EmbeddedPseudoholomorphicCurve.exists_isNormalDiscTube`).

Such a metric exists on every σ-compact Hausdorff `X`
(`TauCeti.SmoothAlmostComplexStructure.exists_contMDiffRiemannianMetric_compatible`). The tube then
gives a statement in which no metric and no normal bundle appear: `C` has an open neighbourhood
foliated by embedded pseudoholomorphic discs, one through each point of `C`, transverse to `C`
(`TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_foliation`).

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.exists_isNormalDiscTube`: the tube of normal discs around
  an embedded pseudoholomorphic curve in an almost complex four-manifold.
* `TauCeti.EmbeddedPseudoholomorphicCurve.exists_isOpen_foliation`: the foliation of a neighbourhood
  of the curve by transverse pseudoholomorphic discs.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Bundle Metric Module Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X] [T2Space X]
  {J : SmoothAlmostComplexStructure I X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  (C : EmbeddedPseudoholomorphicCurve J)

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance (C : EmbeddedPseudoholomorphicCurve J) : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- **An embedded pseudoholomorphic curve in an almost complex four-manifold has a tube of
pseudoholomorphic normal discs.** Here `X` carries a smooth Riemannian metric for which `J` is
orthogonal, and need not be compact. -/
theorem exists_isNormalDiscTube [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
    (hJg : ∀ y (u v : TangentSpace I y), inner ℝ (J y u) (J y v) = inner ℝ u v)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    ∃ (Ψ : TotalSpace ℂ (C.toSmoothEmbedding.normalComplexStructure hn J hdim
        (C.mapsTo_tangentRange_toSmoothEmbedding hn)).Fiber → X) (R : ℝ),
      C.toSmoothEmbedding.IsNormalDiscTube J hn hdim
        (C.mapsTo_tangentRange_toSmoothEmbedding hn) Ψ R :=
  SmoothEmbedding.exists_isNormalDiscTube fun x ↦ hJg (C.toSmoothEmbedding x)

omit [RiemannianBundle (fun y : X ↦ TangentSpace I y)] in
/-- **A neighbourhood of an embedded pseudoholomorphic curve is foliated by transverse
pseudoholomorphic discs.** Let `C` be an embedded closed pseudoholomorphic curve in an almost
complex four-manifold `X`. There are an open neighbourhood `U` of `C`, a radius `R > 0` and maps
`D z : ℂ → X`, one for each point `z` of `C`, such that on the disc of radius `R`

* `D z` is an injective pseudoholomorphic immersion with `D z 0 = C z`, transverse to `C` at `C z`;
* `D z` takes values in `U`, and every point of `U` lies on the disc `D z` for exactly one `z`. -/
theorem exists_isOpen_foliation [SigmaCompactSpace X] (hE : finrank ℝ E = 4) :
    ∃ U : Set X, IsOpen U ∧ range C.toSmoothEmbedding ⊆ U ∧ ∃ R > 0,
      ∃ D : C.carrier → ℂ → X,
        (∀ z, D z 0 = C.toSmoothEmbedding z) ∧
        (∀ z, InjOn (D z) (ball 0 R)) ∧
        (∀ z, ∀ a ∈ ball (0 : ℂ) R, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (D z) a)) ∧
        (∀ z, ∀ a ∈ ball (0 : ℂ) R, IsPseudoholomorphicAt
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J (D z) a) ∧
        (∀ z (u : TangentSpace 𝓘(ℝ, ℂ) z) (a : ℂ),
          (mfderiv 𝓘(ℝ, ℂ) I C.toSmoothEmbedding z u : E) = mfderiv 𝓘(ℝ, ℂ) I (D z) 0 a →
            a = 0) ∧
        (∀ z, MapsTo (D z) (ball 0 R) U) ∧
        ∀ y ∈ U, ∃! z, y ∈ D z '' ball 0 R := by
  obtain ⟨g, hg⟩ := J.exists_contMDiffRiemannianMetric_compatible (n := ⊤)
  let : RiemannianBundle (fun y : X ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hJg (z : C.carrier) (u v : TangentSpace I (C.toSmoothEmbedding z)) :
      inner ℝ (J (C.toSmoothEmbedding z) u) (J (C.toSmoothEmbedding z) v) = inner ℝ u v :=
    hg _ u v
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  let := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
  let := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
  obtain ⟨Ψ, R, h⟩ := SmoothEmbedding.exists_isNormalDiscTube (hn := hn) (hdim := hdim)
    (hJ := C.mapsTo_tangentRange_toSmoothEmbedding hn) hJg
  choose s hs using fun z ↦ SmoothEmbedding.exists_norm_normalRepresentative_eq_one (hn := hn)
    (hdim := hdim) (hJ := C.mapsTo_tangentRange_toSmoothEmbedding hn) (hJg z)
  refine ⟨_, h.isOpen_image, h.range_subset_image, R, h.pos, fun z a ↦ Ψ ⟨z, a • s z⟩,
    fun z ↦ ?_, fun z ↦ h.injOn_smul (hJg z) (hs z),
    fun z a ha ↦ h.injective_mfderiv_smul (hJg z) (hs z) ha,
    fun z ↦ h.isPseudoholomorphicAt_smul z (s z) (hs z), fun z u a hua ↦ ?_, fun z a ha ↦ ?_,
    fun y hy ↦ h.existsUnique_mem_image_disc hJg hy hs⟩
  · simpa using h.apply_zero z
  · have ha := (C.toSmoothEmbedding.normalComplexStructure hn J hdim
      (C.mapsTo_tangentRange_toSmoothEmbedding hn)).fiberEquiv z |>.map_eq_zero_iff.1
      (SmoothEmbedding.eq_zero_of_mfderiv_eq_normalRepresentative
        (hua.trans (h.mfderiv_smul_zero (s z) a)))
    exact (smul_eq_zero.1 ha).resolve_right
      (SmoothEmbedding.ne_zero_of_norm_normalRepresentative_eq_one (hs z))
  · exact ⟨_, (SmoothEmbedding.mk_smul_mem_normalDiscBundle (hJg z) (hs z)).2 ha, rfl⟩

end TauCeti.EmbeddedPseudoholomorphicCurve
