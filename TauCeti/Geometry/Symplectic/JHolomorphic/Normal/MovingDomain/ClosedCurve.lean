/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.MovingDomain.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Algebra.Module.SnakeLemma
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Exact
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.RiemannRoch
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Index
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Vanishing

/-!
# Closed embedded curves with moving domain: the index and automatic regularity

Let `f : S → X` be a smooth pseudoholomorphic embedding of a closed Riemann surface into a manifold
with a smooth almost complex structure `J`, with complex normal bundle `N`. On smooth sections, the
linearized operator `D_f`, `∂bar` on the holomorphic tangent bundle `TS`, and the normal operator
`D_N` are the vertical maps of a morphism of short exact sequences, so their indices satisfy
`ind D_f = ind ∂bar + ind D_N`
(`TauCeti.SmoothEmbedding.index_linearizedCauchyRiemannSmoothL_eq_add`).

When `S` is connected and `X` has real dimension four, `N` is a line bundle, `ind ∂bar = 3 χ(S)` and
`ind D_N = χ(S) + 2 c₁(N)[S]`
(`TauCeti.SmoothEmbedding.index_linearizedCauchyRiemannSmoothL_eq`). The summand `3 χ(S) = 6 - 6 g`
is the contribution of the reparametrizations and of the moduli of the domain: the index of the
operator `(ξ, η) ↦ D_f ξ + df ∘ η` with moving domain, taken modulo the tangent directions, is
`ind D_N`. In the same setting this operator is onto as soon as `c₁(N)[S] + χ(S) > 0`, for every `J`
(`TauCeti.SmoothEmbedding.`
`movingDomainLinearization_surjective_of_evalFundamentalClass_add_eulerChar_pos`). The operator
`D_f` alone, with the complex structure of the domain fixed, need not be onto then: for `g ≥ 2` and
`c₁(N)[S] = 2 g - 1` the condition holds, but the index `4 χ(S) + 2 c₁(N)[S] = 6 - 4 g` of `D_f` is
negative.

## References

* H. Hofer, V. Lizan, J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 and Theorem C.1.10.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

open SmoothAlmostComplexStructure

/-! ### The index on a closed surface -/

section Closed

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) {J : SmoothAlmostComplexStructure I' X}

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `X` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f.toContMDiffMap)

/-- The holomorphic tangent bundle of the Riemann surface `S`. -/
local notation "TS" => (TangentSpace 𝓘(ℂ, ℂ) : S → Type)

/-- `f^*(TX, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackClosedCurve : VectorBundle ℝ G' (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' (Jf).Fiber

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentClosedCurve : VectorBundle ℝ ℂ TS :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

variable (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- **The index splits along the normal bundle.** On a closed Riemann surface, the index of the
linearized operator `D_f` of a pseudoholomorphic embedding on smooth sections is the sum of the
index of `∂bar` on the holomorphic tangent bundle of the domain and that of the normal operator. -/
theorem index_linearizedCauchyRiemannSmoothL_eq_add :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf).index =
      (dbarSmoothL ℂ TS).index + (f.normalCauchyRiemannSmoothL G hn hdim hJ hf).index := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have : ContMDiffVectorBundle ∞ G (JN).Fiber 𝓘(ℝ, ℂ) :=
    f.contMDiffVectorBundle_normalComplexStructure hn J G (by simp) hdim hJ
  have : ContMDiffVectorBundle ∞ ℂ TS 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ (𝕜' := ℂ) inferInstance
  have : FiniteDimensional ℝ (dbarSmoothL ℂ TS).ker := by
    rw [dbarSmoothL_def]
    exact IsRealCauchyRiemannOperator.finiteDimensional_ker_smoothL _ _
  have : FiniteDimensional ℝ (smoothZeroOneSections ℂ TS ⧸ (dbarSmoothL ℂ TS).range) := by
    rw [dbarSmoothL_def]
    exact IsRealCauchyRiemannOperator.finiteDimensional_quotient_range_smoothL _ _
  have : FiniteDimensional ℝ (f.normalCauchyRiemannSmoothL G hn hdim hJ hf).ker := by
    rw [normalCauchyRiemannSmoothL_def]
    exact IsRealCauchyRiemannOperator.finiteDimensional_ker_smoothL _ _
  have : FiniteDimensional ℝ (smoothZeroOneSections G (JN).Fiber ⧸
      (f.normalCauchyRiemannSmoothL G hn hdim hJ hf).range) := by
    rw [normalCauchyRiemannSmoothL_def]
    exact IsRealCauchyRiemannOperator.finiteDimensional_quotient_range_smoothL _ _
  exact LinearMap.index_eq_add_of_exact
    (f.exact_clmApplyLinearMap_normalClassSection G G' J hn hdim hJ)
    (f.exact_normalClassZeroOneSectionsMap G G' hn hdim hJ hf)
    (ContMDiffSection.clmApplyLinearMap_injective _ fun x ↦
      differentialSection_injective G' _ J (f.isImmersion.mfderiv_injective hn x))
    (f.clmApplyLinearMap_normalClassSection_surjective G G' J hn hdim hJ)
    (differentialZeroOneSectionsMap_injective G' hf (f.isImmersion.mfderiv_injective hn))
    (f.normalClassZeroOneSectionsMap_surjective G G' hn hdim hJ)
    (differentialZeroOneSectionsMap_comp_dbarSmoothL G' hf)
    (f.normalClassZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G G' hn hdim hJ hf)

end Closed

/-! ### Closed curves in four-manifolds -/

section FourManifold

variable {V P H' S X : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [T2Space X] [SigmaCompactSpace X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) {J : SmoothAlmostComplexStructure I' X}
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

/-- `f^*(TX, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackFourManifold :
    VectorBundle ℝ G' (pullbackComplexStructure J f.toContMDiffMap).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' _

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentFourManifold :
    VectorBundle ℝ ℂ (TangentSpace 𝓘(ℂ, ℂ) : S → Type) :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- **Automatic regularity with moving domain.** Let `f` be a pseudoholomorphic embedding of a
closed connected Riemann surface `S` with complex normal line bundle `N`. If
`c₁(N)[S] + χ(S) > 0`, every smooth `(0,1)`-form with values in `f^*(TX, J)` is `D_f ξ + df ∘ η` for
a smooth section `ξ` and a smooth `TS`-valued `(0,1)`-form `η`. -/
theorem movingDomainLinearization_surjective_of_evalFundamentalClass_add_eulerChar_pos
    (hpos : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      0 < ((complexHomologicalOrientation S).evalFundamentalClass
          Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass ℂ (JN).Fiber)).down + eulerChar S) :
    Function.Surjective (movingDomainLinearization G' (f := f.toContMDiffMap) hf) := by
  -- The statement does not involve a metric on `X`; choose a smooth one to split the normal
  -- sequence.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := V)
    (E := fun y : X ↦ TangentSpace I' y)
  let : RiemannianBundle (fun y : X ↦ TangentSpace I' y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have : ContMDiffVectorBundle ∞ ℂ (JN).Fiber 𝓘(ℝ, ℂ) :=
    f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (by simp) hdim hJ
  refine (f.movingDomainLinearization_surjective_iff ℂ G' hn hdim hJ hf).2 ?_
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S) (F := ℂ) (V := (JN).Fiber)
  rw [normalCauchyRiemannSmoothL_def,
    IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective A _ _ (p := 2)
      (by norm_num) (by norm_num)]
  exact sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos
    f J hn hdim hJ hf A (by norm_num) (by norm_num) hpos

/-- **The index of the linearized operator of an embedded curve.** For a pseudoholomorphic embedding
`f` of a closed connected Riemann surface `S` with complex normal line bundle `N`, the operator
`D_f` on smooth sections of `f^*(TX, J)` has index `3 χ(S)`, the index of `∂bar` on the holomorphic
tangent bundle, plus the index `χ(S) + 2 c₁(N)[S]` of the normal operator. -/
theorem index_linearizedCauchyRiemannSmoothL_eq :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf).index =
      3 * eulerChar S + (eulerChar S + 2 * ((complexHomologicalOrientation S).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (JN).Fiber)).down) := by
  -- The statement does not involve a metric on `X`; choose a smooth one to split the normal
  -- sequence.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := V)
    (E := fun y : X ↦ TangentSpace I' y)
  let : RiemannianBundle (fun y : X ↦ TangentSpace I' y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have : ContMDiffVectorBundle ∞ ℂ (JN).Fiber 𝓘(ℝ, ℂ) :=
    f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (by simp) hdim hJ
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S) (F := ℂ) (V := (JN).Fiber)
  have : ContMDiffVectorBundle ∞ ℂ (TangentSpace 𝓘(ℂ, ℂ) : S → Type) 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ (𝕜' := ℂ) inferInstance
  obtain ⟨B⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := S) (F := ℂ)
    (V := (TangentSpace 𝓘(ℂ, ℂ) : S → Type))
  rw [f.index_linearizedCauchyRiemannSmoothL_eq_add ℂ G' hn hdim hJ hf, dbarSmoothL_def,
    normalCauchyRiemannSmoothL_def,
    IsRealCauchyRiemannOperator.index_smoothL_eq_index_sobolevL B _ _ (p := 2)
      (by norm_num) (by norm_num),
    IsRealCauchyRiemannOperator.index_smoothL_eq_index_sobolevL A _ _ (p := 2)
      (by norm_num) (by norm_num),
    IsRealCauchyRiemannOperator.index_sobolevL_tangentSpace_eq_three_mul_eulerChar B _ _
      (by norm_num) (by norm_num)]
  exact congrArg _ (f.index_sobolevL_normalCauchyRiemannOperator_eq J hn hdim hJ hf A
    (by norm_num) (by norm_num))

end FourManifold

end TauCeti.SmoothEmbedding
