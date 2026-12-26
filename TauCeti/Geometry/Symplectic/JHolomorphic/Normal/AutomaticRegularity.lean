/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.MovingDomain.ClosedCurve
import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Module.SnakeLemma
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.RiemannRoch
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Sphere
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Vanishing

/-!
# Automatic regularity of embedded pseudoholomorphic spheres

Let `f : S → X` be a smooth pseudoholomorphic embedding of a Riemann surface into a manifold with a
smooth almost complex structure `J`, with complex normal bundle `N`. The linearized operator `D_f`,
the operator `∂bar` on the holomorphic tangent bundle `TS` and the normal operator `D_N` are the
vertical maps of a morphism of short exact sequences

```text
0 → Γ(TS)       --df-->  Γ(f^*TX)       --[·]-->  Γ(N)       → 0
      | ∂bar               | D_f                    | D_N
0 → Ω^{0,1}(TS) --df-->  Ω^{0,1}(f^*TX) --[·]-->  Ω^{0,1}(N) → 0
```

on smooth sections. This file reads off from this diagram the regularity of `f` with the complex
structure of its domain fixed, the setting of the moduli spaces of parametrized spheres. The kernel
row and the reduction of surjectivity to the normal operator hold for `X` of any dimension; the
results on automatic regularity and on evaluation assume that `S` is closed and connected and that
`X` has real dimension four, so that `N` is a line bundle, of degree `d = c₁(N)[S]`.

* **The kernel row.** A solution `ξ` of `D_f ξ = 0` whose normal class vanishes is `df · a` for a
  holomorphic vector field `a` on `S`
  (`TauCeti.SmoothEmbedding.exists_dbarSmoothL_eq_zero_of_normalClass_eq_zero`). This holds for
  every embedding. When `S` is closed and connected with `χ(S) > 0`, so that `∂bar` is onto on `TS`,
  every solution of `D_N ν = 0` is the normal class of a solution of `D_f ξ = 0`
  (`TauCeti.SmoothEmbedding.exists_linearizedCauchyRiemannSmoothL_eq_zero_normalClass_eq`): the
  connecting map of the snake lemma lands in the cokernel of `∂bar`, which vanishes.
* **Reduction to the normal operator.** When `S` is closed and connected with `χ(S) > 0`, `D_f` is
  onto if and only if `D_N` is, by the four lemma, since `∂bar` is onto on `TS`
  (`TauCeti.SmoothEmbedding.linearizedCauchyRiemannSmoothL_surjective_iff`).
* **Automatic regularity.** If `χ(S) > 0` and `d + χ(S) > 0`, that is `d ≥ -1` on the sphere, then
  `D_f` is onto for every `J`, on smooth sections
  (`TauCeti.SmoothEmbedding.`
  `linearizedCauchyRiemannSmoothL_surjective_of_evalFundamentalClass_add_eulerChar_pos`) and as an
  operator `W^{1,p} → Lᵖ`, `1 < p < ∞`
  (`TauCeti.SmoothEmbedding.`
  `sobolevL_linearizedCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos`),
  since `D_N` is onto. Its kernel then has real dimension `4 χ(S) + 2 d`, which is its index
  (`TauCeti.SmoothEmbedding.`
  `finrank_ker_linearizedCauchyRiemannSmoothL_eq_of_evalFundamentalClass_add_eulerChar_pos`): `6`
  dimensions of holomorphic vector fields on the sphere and `2 (d + 1)` of normal deformations.
* **Evaluation.** On the sphere with `d ≥ 0`, every tangent vector `w` of `X` at a point `f y` is
  `ξ y + df_y v` for a solution `ξ` of `D_f ξ = 0` and a tangent vector `v` of `S` at `y`
  (`TauCeti.SmoothEmbedding.`
  `exists_linearizedCauchyRiemannSmoothL_eq_zero_apply_add_differentialSection_eq`). If
  `d ≤ 0`, every pair `(ξ, v)` with `D_f ξ = 0` and `ξ y + df_y v = 0` is an infinitesimal
  reparametrization `(df · a, -a y)` of the marked curve, for a holomorphic vector field `a`
  (`TauCeti.SmoothEmbedding.exists_dbarSmoothL_eq_zero_of_apply_add_differentialSection_eq_zero`).
  So for a sphere of square zero, such as a fibre of a ruling, the linearization
  `(ξ, v) ↦ ξ y + df_y v` of the one-marked evaluation map `(u, y) ↦ u y` is onto, and its kernel
  is contained in the space of infinitesimal reparametrizations. These are the linear inputs for the
  evaluation map of the one-marked moduli space to be a local diffeomorphism; that moduli space
  itself is not constructed here.

## References

* H. Hofer, V. Lizan, J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Lemma 3.3.3 and Theorem C.1.10.
-/

public section

noncomputable section

open Bundle Function Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

/-! ### The kernel row -/

section Kernel

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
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
local instance instVectorBundleRealPullbackAutomaticRegularity :
    VectorBundle ℝ G' (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' (Jf).Fiber

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentAutomaticRegularity : VectorBundle ℝ ℂ TS :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

variable (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- **Tangential solutions are reparametrizations.** For a pseudoholomorphic embedding `f`, a smooth
solution `ξ` of `D_f ξ = 0` whose normal class vanishes is `df · a` for a smooth vector field `a` on
the domain with `∂bar a = 0`. -/
theorem exists_dbarSmoothL_eq_zero_of_normalClass_eq_zero
    {ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G', (Jf).Fiber⟯}
    (hξ : linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf ξ = 0)
    (hξN : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      (f.normalClassSection G G' J hn hdim hJ).clmApplyLinearMap ξ = 0) :
    ∃ a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, TS⟯,
      dbarSmoothL ℂ TS a = 0 ∧
        (differentialSection G' f.toContMDiffMap J).clmApplyLinearMap a = ξ := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  obtain ⟨a, rfl⟩ :=
    (f.exact_differentialSection_clmApplyLinearMap_normalClassSection_clmApplyLinearMap G G' J hn
      hdim hJ ξ).1 hξN
  refine ⟨a, differentialZeroOneSectionsMap_injective G' hf (f.isImmersion.mfderiv_injective hn) ?_,
    rfl⟩
  rw [map_zero, ← LinearMap.comp_apply, differentialZeroOneSectionsMap_comp_dbarSmoothL]
  exact hξ

end Kernel

/-! ### Lifting normal deformations and regularity of the normal operator -/

section NormalReduction

variable {V P H' X : Type*} {S : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) {J : SmoothAlmostComplexStructure I' X}
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `X` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f.toContMDiffMap)

/-- The holomorphic tangent bundle of the Riemann surface `S`. -/
local notation "TS" => (TangentSpace 𝓘(ℂ, ℂ) : S → Type)

/-- `f^*(TX, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackAutomaticRegularityLift :
    VectorBundle ℝ G' (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' (Jf).Fiber

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentAutomaticRegularityLift : VectorBundle ℝ ℂ TS :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- **Normal deformations lift.** For a pseudoholomorphic embedding `f` of a closed connected
Riemann surface `S` with `χ(S) > 0` into an almost complex manifold of any dimension, every smooth
solution `ν` of `D_N ν = 0` is the normal class of a smooth solution `ξ` of `D_f ξ = 0`. -/
theorem exists_linearizedCauchyRiemannSmoothL_eq_zero_normalClass_eq (hχ : 0 < eulerChar S)
    (ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      Cₛ^∞⟮𝓘(ℝ, ℂ); G, (JN).Fiber⟯)
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      f.normalCauchyRiemannSmoothL G hn hdim hJ hf ν = 0) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ∃ ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G', (Jf).Fiber⟯,
      linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf ξ = 0 ∧
        (f.normalClassSection G G' J hn hdim hJ).clmApplyLinearMap ξ = ν := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have hδ := (f.exact_differentialSection_clmApplyLinearMap_normalClassSection_clmApplyLinearMap
      G G' J hn hdim hJ).restrict_ker_snakeδ
    (f.exact_differentialZeroOneSectionsMap_normalClassZeroOneSectionsMap G G' hn hdim hJ hf)
    (f.normalClassSection_clmApplyLinearMap_surjective G G' J hn hdim hJ)
    (differentialZeroOneSectionsMap_injective G' hf (f.isImmersion.mfderiv_injective hn))
    (differentialZeroOneSectionsMap_comp_dbarSmoothL G' hf)
    (f.normalClassZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G G' hn hdim hJ hf)
  -- The connecting map lands in the cokernel of `∂bar`, which vanishes.
  have : Subsingleton (smoothZeroOneSections ℂ TS ⧸ LinearMap.range (dbarSmoothL ℂ TS)) := by
    rw [LinearMap.range_eq_top.2 (dbarSmoothL_tangentSpace_surjective_of_eulerChar_pos hχ)]
    infer_instance
  obtain ⟨⟨ξ, hξ⟩, h⟩ := (hδ ⟨ν, hν⟩).1 (Subsingleton.elim _ _)
  exact ⟨ξ, hξ, congrArg Subtype.val h⟩

/-- **Regularity is regularity in the normal direction.** For a pseudoholomorphic embedding `f` of a
closed connected Riemann surface `S` with `χ(S) > 0` into an almost complex manifold of any
dimension, the linearized operator `D_f` is onto on smooth sections if and only if the normal
operator `D_N` is. -/
theorem linearizedCauchyRiemannSmoothL_surjective_iff (hχ : 0 < eulerChar S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Surjective (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf) ↔
      Surjective (f.normalCauchyRiemannSmoothL G hn hdim hJ hf) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have hcomm := f.normalClassZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G G' hn hdim hJ
    hf
  have hq := f.normalClassZeroOneSectionsMap_surjective G G' hn hdim hJ
  refine ⟨fun h ↦ ?_, fun hN ↦ ?_⟩
  · -- `D_N ∘ [·] = [·] ∘ D_f` is onto, hence so is `D_N`.
    have hcomp := hq.comp h
    rw [← LinearMap.coe_comp, hcomm, LinearMap.coe_comp] at hcomp
    exact hcomp.of_comp
  · -- The four lemma, with zero modules on the right.
    exact LinearMap.surjective_of_surjective_of_surjective_of_injective _ _ (0 : _ →ₗ[ℝ] Unit) _ _
      (0 : _ →ₗ[ℝ] Unit) _ _ _ (0 : Unit →ₗ[ℝ] Unit)
      (differentialZeroOneSectionsMap_comp_dbarSmoothL G' hf) hcomm (by ext)
      ((LinearMap.exact_zero_iff_surjective _ _).2
        (f.normalClassSection_clmApplyLinearMap_surjective G G' J hn hdim hJ))
      (f.exact_differentialZeroOneSectionsMap_normalClassZeroOneSectionsMap G G' hn hdim hJ hf)
      ((LinearMap.exact_zero_iff_surjective _ _).2 hq)
      (dbarSmoothL_tangentSpace_surjective_of_eulerChar_pos hχ) hN (injective_of_subsingleton _)

end NormalReduction

/-! ### Closed curves in four-manifolds -/

section Closed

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

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `X` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f.toContMDiffMap)

/-- The holomorphic tangent bundle of the Riemann surface `S`. -/
local notation "TS" => (TangentSpace 𝓘(ℂ, ℂ) : S → Type)

/-- `f^*(TX, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackAutomaticRegularityClosed :
    VectorBundle ℝ G' (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' (Jf).Fiber

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentAutomaticRegularityClosed : VectorBundle ℝ ℂ TS :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- **Automatic regularity with fixed domain.** Let `f` be a pseudoholomorphic embedding of a closed
connected Riemann surface `S` with `χ(S) > 0`, a sphere, with complex normal line bundle `N`. If
`c₁(N)[S] + χ(S) > 0`, the linearized operator `D_f` is onto on smooth sections, for every `J`. -/
theorem linearizedCauchyRiemannSmoothL_surjective_of_evalFundamentalClass_add_eulerChar_pos
    (hχ : 0 < eulerChar S)
    (hpos : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      0 < ((complexHomologicalOrientation S).evalFundamentalClass
          Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass ℂ (JN).Fiber)).down + eulerChar S) :
    Surjective (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf) := by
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
  -- `D_N` is onto, since the operator with moving domain is.
  exact (f.linearizedCauchyRiemannSmoothL_surjective_iff ℂ G' hn hdim hJ hf hχ).2 <|
    (f.movingDomainLinearization_surjective_iff ℂ G' hn hdim hJ hf).1 <|
      f.movingDomainLinearization_surjective_of_evalFundamentalClass_add_eulerChar_pos G' hn hdim
        hJ hf hpos

/-- **Automatic regularity in Sobolev spaces.** Let `f` be a pseudoholomorphic embedding of a closed
connected Riemann surface `S` with `χ(S) > 0`, a sphere, with complex normal line bundle `N`. If
`c₁(N)[S] + χ(S) > 0`, the realization `W^{1,p}(S, f^*TX) → Lᵖ(S, Λ^{0,1} ⊗ f^*TX)`,
`1 < p < ∞`, of the linearized operator `D_f` is onto, for every `J`. -/
theorem
    sobolevL_linearizedCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos
    (hχ : 0 < eulerChar S)
    (hpos : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      0 < ((complexHomologicalOrientation S).evalFundamentalClass
          Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass ℂ (JN).Fiber)).down + eulerChar S)
    (A : FiniteBundleAtlas ℂ S G' (Jf).Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Surjective ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f.toContMDiffMap J G'
        hf).sobolevL A
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f.toContMDiffMap J G' hf)
      volume p) := by
  rw [← IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective A _ _ hp hp_top,
    ← linearizedCauchyRiemannSmoothL_def]
  exact f.linearizedCauchyRiemannSmoothL_surjective_of_evalFundamentalClass_add_eulerChar_pos G' hn
    hdim hJ hf hχ hpos

/-- **The kernel of the linearized operator of an embedded sphere.** Let `f` be a pseudoholomorphic
embedding of a closed connected Riemann surface `S` with `χ(S) > 0`, a sphere, with complex normal
line bundle `N`. If `c₁(N)[S] + χ(S) > 0`, the kernel of `D_f` on smooth sections has real dimension
`4 χ(S) + 2 c₁(N)[S]`, its index: on the sphere, `6` dimensions of holomorphic vector fields and
`2 (c₁(N)[S] + 1)` of normal deformations. -/
theorem finrank_ker_linearizedCauchyRiemannSmoothL_eq_of_evalFundamentalClass_add_eulerChar_pos
    (hχ : 0 < eulerChar S)
    (hpos : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      0 < ((complexHomologicalOrientation S).evalFundamentalClass
          Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass ℂ (JN).Fiber)).down + eulerChar S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (finrank ℝ (LinearMap.ker (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf)) :
        ℤ) =
      4 * eulerChar S + 2 * ((complexHomologicalOrientation S).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (JN).Fiber)).down := by
  rw [← LinearMap.index_of_surjective
      (f.linearizedCauchyRiemannSmoothL_surjective_of_evalFundamentalClass_add_eulerChar_pos G' hn
        hdim hJ hf hχ hpos),
    f.index_linearizedCauchyRiemannSmoothL_eq G' hn hdim hJ hf]
  ring

/-- **Evaluation of the deformations of an embedded sphere is onto.** Let `f` be a pseudoholomorphic
embedding of a closed connected Riemann surface `S` with `χ(S) = 2` whose complex normal line bundle
`N` has degree `c₁(N)[S] ≥ 0`. Every vector `w` of `f^*(TX, J)` at a point `y` is `ξ y + df_y v`
for a smooth solution `ξ` of `D_f ξ = 0` and a tangent vector `v` of `S` at `y`: the linearization
of the one-marked evaluation map `(u, y) ↦ u y` is onto. -/
theorem exists_linearizedCauchyRiemannSmoothL_eq_zero_apply_add_differentialSection_eq
    (hχ : eulerChar S = 2)
    (hd : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      0 ≤ ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down)
    (y : S) (w : (Jf).Fiber y) :
    ∃ ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G', (Jf).Fiber⟯,
      linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf ξ = 0 ∧
        ∃ v : TS y, ξ y + differentialSection G' f.toContMDiffMap J y v = w := by
  -- The statement does not involve a metric on `X`; choose a smooth one to define `D_N`.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := V)
    (E := fun y : X ↦ TangentSpace I' y)
  let : RiemannianBundle (fun y : X ↦ TangentSpace I' y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  -- A normal deformation with the normal class of `w` at `y`, lifted to a solution of `D_f ξ = 0`.
  obtain ⟨ν, hνs, hDν, hνy⟩ := exists_contMDiff_normalCauchyRiemannOperator_eq_zero_apply_eq f J hn
    hdim hJ hf hχ hd y (f.normalClassSection ℂ G' J hn hdim hJ y w)
  obtain ⟨ξ, hξ, hξν⟩ := f.exists_linearizedCauchyRiemannSmoothL_eq_zero_normalClass_eq ℂ G' hn hdim
    hJ hf (by omega) ⟨ν, hνs⟩ ((f.normalCauchyRiemannSmoothL_eq_zero_iff ℂ hn hdim hJ hf _).2 hDν)
  -- Then `ξ y - w` has vanishing normal class, so it is tangent to the curve.
  have hN : f.normalClassSection ℂ G' J hn hdim hJ y (ξ y - w) = 0 := by
    have h := congrArg (fun s : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, (JN).Fiber⟯ ↦ s y) hξν
    rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply] at h
    rw [map_sub, sub_eq_zero, ← hνy]
    exact h
  obtain ⟨v, hv⟩ := (f.exact_differentialSection_normalClassSection ℂ G' J hn hdim hJ y _).1 hN
  exact ⟨ξ, hξ, -v, by rw [map_neg, hv]; abel⟩

/-- **Deformations fixing the image of a point are reparametrizations.** Let `f` be a
pseudoholomorphic embedding of a closed connected Riemann surface `S` whose complex normal line
bundle `N` has degree `c₁(N)[S] ≤ 0`. If a smooth solution `ξ` of `D_f ξ = 0` and a tangent vector
`v` of `S` at `y` satisfy `ξ y + df_y v = 0`, then `(ξ, v) = (df · a, -a y)` for a smooth vector
field `a` on `S` with `∂bar a = 0`: the kernel of the linearization of the one-marked evaluation
map `(u, y) ↦ u y` is contained in the space of infinitesimal reparametrizations. -/
theorem exists_dbarSmoothL_eq_zero_of_apply_add_differentialSection_eq_zero
    (hd : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down ≤
        0)
    {ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G', (Jf).Fiber⟯}
    (hξ : linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf ξ = 0) {y : S} {v : TS y}
    (hξv : ξ y + differentialSection G' f.toContMDiffMap J y v = 0) :
    ∃ a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, TS⟯, dbarSmoothL ℂ TS a = 0 ∧
      (differentialSection G' f.toContMDiffMap J).clmApplyLinearMap a = ξ ∧ a y = -v := by
  -- The statement does not involve a metric on `X`; choose a smooth one to define `D_N`.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := V)
    (E := fun y : X ↦ TangentSpace I' y)
  let : RiemannianBundle (fun y : X ↦ TangentSpace I' y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  -- The normal class `ν = [ξ]` solves `D_N ν = 0` and vanishes at `y`, so it vanishes.
  set ν := (f.normalClassSection ℂ G' J hn hdim hJ).clmApplyLinearMap ξ with hν_def
  have hDν : f.normalCauchyRiemannSmoothL ℂ hn hdim hJ hf ν = 0 := by
    have h := LinearMap.congr_fun
      (f.normalClassZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL ℂ G' hn hdim hJ hf) ξ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hξ, map_zero] at h
    exact h.symm
  have hνy : ν y = 0 := by
    rw [hν_def, ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply,
      eq_neg_of_add_eq_zero_left hξv, map_neg,
      (f.exact_differentialSection_normalClassSection ℂ G' J hn hdim hJ y).apply_apply_eq_zero,
      neg_zero]
  have hν0 : ν = 0 := ContMDiffSection.ext <| congrFun <|
    eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_evalFundamentalClass_lt_ncard f J hn hdim hJ
      hf (ν.contMDiff.of_le (by simp))
      ((f.normalCauchyRiemannSmoothL_eq_zero_iff ℂ hn hdim hJ hf ν).1 hDν)
      (T := {y}) (by simpa using hνy) (by simpa using Int.lt_add_one_iff.2 hd)
  obtain ⟨a, ha, rfl⟩ :=
    f.exists_dbarSmoothL_eq_zero_of_normalClass_eq_zero ℂ G' hn hdim hJ hf hξ hν0
  refine ⟨a, ha, rfl,
    differentialSection_injective G' _ J (f.isImmersion.mfderiv_injective hn y) ?_⟩
  rw [map_neg, ← eq_neg_of_add_eq_zero_left hξv, ContMDiffSection.clmApplyLinearMap_apply,
    ContMDiffSection.clmApply_apply]

end Closed

end TauCeti.SmoothEmbedding
