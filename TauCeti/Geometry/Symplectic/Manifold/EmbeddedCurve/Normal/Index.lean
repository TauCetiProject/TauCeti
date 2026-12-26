/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Index
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.CanonicalClass
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.IncidenceSign
import TauCeti.Analysis.Complex.RiemannSurface.Genus

/-!
# The normal index of an embedded pseudoholomorphic curve is `A · A - κ · A`

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, and let
`C` be an embedded `J`-holomorphic curve in the class `A`, parametrized by the closed Riemann
surface `Σ`. By the Riemann–Roch formula, the normal Cauchy–Riemann operator of `C`, realized as
`W^{1,p}(Σ, N_C) → Lᵖ(Σ, Λ^{0,1} ⊗ N_C)`, has index `χ(Σ) + 2 ⟨c₁(N_C), [Σ]⟩`
(`TauCeti.SmoothEmbedding.index_sobolevL_normalCauchyRiemannOperator_eq`). For the canonical class
`κ`, the Poincaré dual of `-c₁(TX, J)`, this file shows that the index is

`ind D_N = A · A - κ · A`

(`TauCeti.EmbeddedPseudoholomorphicCurve.index_sobolevL_normalCauchyRiemannOperator_eq_sub`): the
self-intersection `A · A` is the normal Chern number, and adjunction gives
`χ(Σ) = 2 - 2 g = -(A · A + κ · A)`. So the expected dimension of the curves in the class `A`
depends on `A` only, and not on the genus.

An exceptional sphere has `A · A = κ · A = -1`
(`TauCeti.SmoothAlmostComplexStructure.`
`intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages`),
so its normal index is `0`. For a line in `CP²`, `A · A = 1` and `κ · A = -3`, so its normal index
is `4`: two point constraints. In general, if the incidence sign of `C` through finitely many points
is nonzero, then `A · A - κ · A` is twice the number of the points
(`TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_card_eq_of_incidenceSign_ne_zero`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula) and Theorem C.1.10 (the
  Riemann–Roch formula).
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexNormalIndex : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

variable (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (C.toSmoothEmbedding x)) (C.toSmoothEmbedding.isImmersion.tangentRange x hn)
    (C.toSmoothEmbedding.isImmersion.tangentRange x hn))

/-- The complex structure on the normal bundle of `C`. -/
local notation "JN" => (C.toSmoothEmbedding.normalComplexStructure hn J hdim hJ)

/-- The smooth structure of the complex normal bundle, as a real vector bundle. -/
local notation "hNs" => (C.toSmoothEmbedding.contMDiffVectorBundle_normalComplexStructure hn J ℂ
  (m := ∞) (by simp) hdim hJ)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

omit [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] in
/-- **The adjunction formula with the normal Chern number.** For an embedded pseudoholomorphic
curve `C` in a closed four-manifold oriented by its almost complex structure,
`χ(Σ) + 2 ⟨c₁(N_C), [Σ]⟩ = [C] · [C] - κ · [C]`, for the canonical class `κ`. -/
theorem eulerChar_add_two_mul_normalChernNumber_eq_sub :
    eulerChar C.carrier + 2 * C.normalChernNumber hE =
      BJ C.homologyClass C.homologyClass - BJ (J.canonicalClass G' hE) C.homologyClass := by
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  have hadj := C.two_mul_genus_sub_two_eq_add_canonicalClass G' hE
  have hχ := RiemannSurface.eulerChar_eq_two_sub_two_mul_genus C.carrier
  have hself := C.intersectionForm_homologyClass_self_eq_normalChernNumber hE
  linarith

/-- **The normal index of an embedded curve is `[C] · [C] - κ · [C]`.** For an embedded
pseudoholomorphic curve `C`, with class `[C]` (`C.homologyClass`), in a closed four-manifold
oriented by its almost complex structure, the realization
`W^{1,p}(Σ, N_C) → Lᵖ(Σ, Λ^{0,1} ⊗ N_C)`, `1 < p < ∞`, of its normal Cauchy–Riemann operator has
index `[C] · [C] - κ · [C]`, for the canonical class `κ`. The Sobolev spaces are taken with
respect to the finite bundle atlas `A` of the complex normal bundle `N_C`. -/
theorem index_sobolevL_normalCauchyRiemannOperator_eq_sub
    (A : letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
      letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ C.carrier ℂ (JN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    haveI := hNs
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((SmoothEmbedding.isRealCauchyRiemannOperator_normalCauchyRiemannOperator
        (f := C.toSmoothEmbedding) (hn := hn) ℂ ℂ (by simp) hdim
        C.isPseudoholomorphic_toSmoothEmbedding :
          IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ C.carrier)
            (C.toSmoothEmbedding.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ C.carrier) J
              hdim hJ)).sobolevL A
        (C.toSmoothEmbedding.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ
          C.isPseudoholomorphic_toSmoothEmbedding)
        volume p).index =
      BJ C.homologyClass C.homologyClass - BJ (J.canonicalClass G' hE) C.homologyClass := by
  refine (SmoothEmbedding.index_sobolevL_normalCauchyRiemannOperator_eq C.toSmoothEmbedding J hn
    hdim hJ C.isPseudoholomorphic_toSmoothEmbedding A hp hp_top).trans ?_
  rw [← C.normalChernNumber_def hE]
  exact C.eulerChar_add_two_mul_normalChernNumber_eq_sub G' hE

/-- **A curve with nonzero incidence sign has index twice its number of points.** If the incidence
sign of an embedded pseudoholomorphic curve `C` through finitely many points `x i` is nonzero, then
`[C] · [C] - κ · [C]` is twice the number of points, for the canonical class `κ` of the closed
four-manifold oriented by its almost complex structure. -/
theorem two_mul_card_eq_of_incidenceSign_ne_zero {ι : Type*} [Finite ι] {x : ι → C.carrier}
    (h : C.incidenceSign hE x ≠ 0) :
    2 * (Nat.card ι : ℤ) =
      BJ C.homologyClass C.homologyClass - BJ (J.canonicalClass G' hE) C.homologyClass := by
  rw [C.incidenceSign_def] at h
  refine (SmoothEmbedding.eulerChar_add_two_mul_eq_two_mul_card_of_normalIncidenceSign_ne_zero
    C.toSmoothEmbedding J _ _ _ _ h).symm.trans ?_
  rw [← C.normalChernNumber_def hE]
  exact C.eulerChar_add_two_mul_normalChernNumber_eq_sub G' hE

end TauCeti.EmbeddedPseudoholomorphicCurve
