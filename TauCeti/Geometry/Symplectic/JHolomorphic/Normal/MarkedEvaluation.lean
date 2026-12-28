/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.AutomaticRegularity

/-!
# The linearized one-marked evaluation map of a pseudoholomorphic curve

Let `f : S → X` be a pseudoholomorphic curve from a Riemann surface into a manifold with a smooth
almost complex structure `J`, with linearized operator `D_f`, and let `y ∈ S`. The evaluation
`(u, z) ↦ u z` on pairs of a curve and a marked point of its domain has at `(f, y)` the
linearization

`ev_y : ker D_f × T_yS → T_{f y}X`, `(ξ, v) ↦ ξ y + df_y v`

(`TauCeti.markedEvaluationLinearization`). A holomorphic vector field `a` on `S` generates
reparametrizations of the marked curve `(f, y)`, in the direction `(df · a, -a y)`
(`TauCeti.markedReparametrization`), on which `ev_y` vanishes. So there is a complex

`0 → ker ∂bar → ker D_f × T_yS → T_{f y}X → 0`

(`TauCeti.markedEvaluationLinearization_comp_markedReparametrization`), with `∂bar` the operator of
the holomorphic tangent bundle `TS`. Its first map is injective when `f` is an immersion
(`TauCeti.markedReparametrization_injective`).

For an embedding `f` of a closed connected `S` in a four-manifold, the normal Chern number
`d = c₁(N)[S]` decides exactness.

* If `d ≤ 0` the complex is exact in the middle
  (`TauCeti.SmoothEmbedding.exact_markedReparametrization_markedEvaluationLinearization`).
* If `S` is a sphere and `d ≥ 0`, then `ev_y` is onto
  (`TauCeti.SmoothEmbedding.markedEvaluationLinearization_surjective`).

For a sphere with `d = 0` the evaluation `ev_y` thus induces an isomorphism from the quotient of
`ker D_f × T_yS` by the infinitesimal reparametrizations onto `T_{f y}X`
(`TauCeti.SmoothEmbedding.markedEvaluationLinearizationEquiv`). That quotient is the expected
tangent space at `[f, y]` of the space of one-marked unparametrized spheres, so this is the linear
statement behind the one-marked evaluation map of a ruling being a local diffeomorphism. The moduli
space and its smooth structure are not constructed here.

## Main definitions

* `TauCeti.markedEvaluationLinearization`: the map `(ξ, v) ↦ ξ y + df_y v` on `ker D_f × T_yS`.
* `TauCeti.markedReparametrization`: the map `a ↦ (df · a, -a y)` on `ker ∂bar`.
* `TauCeti.SmoothEmbedding.markedEvaluationLinearizationEquiv`: the isomorphism induced by the first
  on the quotient by the range of the second, for a sphere with `d = 0`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.4 (evaluation maps) and Section 9.4 (the rulings of
  `S² × S²`).
* H. Hofer, V. Lizan, J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159.
-/

public section

noncomputable section

open Bundle Function Set Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

/-! ### The complex of a pseudoholomorphic curve -/

section Curve

variable {E H N S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} {J : SmoothAlmostComplexStructure I N}
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `N` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f)

/-- The holomorphic tangent bundle of the Riemann surface `S`. -/
local notation "TS" => (TangentSpace 𝓘(ℂ, ℂ) : S → Type)

/-- `f^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackMarkedEvaluation : VectorBundle ℝ G (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentMarkedEvaluation : VectorBundle ℝ ℂ TS :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- **The linearized one-marked evaluation map** `(ξ, v) ↦ ξ y + df_y v` of a pseudoholomorphic
curve `f` at a point `y` of its domain, on pairs of a smooth solution `ξ` of `D_f ξ = 0` and a
tangent vector `v` at `y`: the linearization at `(f, y)` of the evaluation `(u, z) ↦ u z`. -/
def markedEvaluationLinearization (y : S) :
    (LinearMap.ker (linearizedCauchyRiemannSmoothL G hf) × TS y) →ₗ[ℝ] (Jf).Fiber y :=
  (ContMDiffSection.evalLinearMap 𝓘(ℝ, ℂ) G ∞ (Jf).Fiber y ∘ₗ Submodule.subtype _).coprod
    (differentialSection G f J y : TS y →ₗ[ℝ] (Jf).Fiber y)

@[simp]
theorem markedEvaluationLinearization_apply (y : S)
    (p : LinearMap.ker (linearizedCauchyRiemannSmoothL G hf) × TS y) :
    markedEvaluationLinearization G hf y p =
      (p.1 : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯) y + differentialSection G f J y p.2 := by
  rw [markedEvaluationLinearization, LinearMap.coprod_apply, LinearMap.comp_apply,
    ContMDiffSection.evalLinearMap_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]

/-- The solution `df · a` of `D_f ξ = 0` attached to a holomorphic vector field `a`. -/
private theorem clmApplyLinearMap_mem_ker {a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, TS⟯}
    (ha : a ∈ LinearMap.ker (dbarSmoothL ℂ TS)) :
    (differentialSection G f J).clmApplyLinearMap.restrictScalars ℝ a ∈
      LinearMap.ker (linearizedCauchyRiemannSmoothL G hf) := by
  have h := LinearMap.congr_fun (differentialZeroOneSectionsMap_comp_dbarSmoothL G hf) a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 ha, map_zero] at h
  exact h.symm

/-- **The infinitesimal reparametrizations of a marked curve**: the map `a ↦ (df · a, -a y)` from
the vector fields `a` on `S` with `∂bar a = 0` to `ker D_f × T_yS`. If `φ_t` is the flow of `a`,
this is the direction of the marked curves `(f ∘ φ_t, φ_t⁻¹ y)`. -/
def markedReparametrization (y : S) :
    LinearMap.ker (dbarSmoothL ℂ TS) →ₗ[ℝ]
      LinearMap.ker (linearizedCauchyRiemannSmoothL G hf) × TS y :=
  (((differentialSection G f J).clmApplyLinearMap.restrictScalars ℝ).restrict
    fun _ ↦ clmApplyLinearMap_mem_ker G hf).prod
      (-(ContMDiffSection.evalLinearMap 𝓘(ℝ, ℂ) ℂ ∞ TS y ∘ₗ Submodule.subtype _))

@[simp]
theorem coe_markedReparametrization_apply_fst (y : S) (a : LinearMap.ker (dbarSmoothL ℂ TS)) :
    ((markedReparametrization G hf y a).1 : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯) =
      (differentialSection G f J).clmApplyLinearMap a :=
  (rfl)

@[simp]
theorem markedReparametrization_apply_snd (y : S) (a : LinearMap.ker (dbarSmoothL ℂ TS)) :
    (markedReparametrization G hf y a).2 = -(a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, TS⟯) y := by
  rw [markedReparametrization, LinearMap.coe_prod]
  exact congrArg Neg.neg (ContMDiffSection.evalLinearMap_apply y (a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, TS⟯))

/-- **The evaluation does not see reparametrizations**: the linearized one-marked evaluation map
vanishes on the infinitesimal reparametrizations `(df · a, -a y)`. -/
@[simp]
theorem markedEvaluationLinearization_comp_markedReparametrization (y : S) :
    markedEvaluationLinearization G hf y ∘ₗ markedReparametrization G hf y = 0 := by
  ext a
  rw [LinearMap.comp_apply, markedEvaluationLinearization_apply,
    coe_markedReparametrization_apply_fst, markedReparametrization_apply_snd,
    ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply, map_neg,
    add_neg_cancel, LinearMap.zero_apply]

/-- For an immersion, a holomorphic vector field is determined by its infinitesimal
reparametrization of the marked curve. -/
theorem markedReparametrization_injective (y : S)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I f x)) :
    Injective (markedReparametrization G hf y) := fun a b h ↦ by
  refine Subtype.ext (differentialSection_clmApplyLinearMap_injective G f J hinj ?_)
  rw [← coe_markedReparametrization_apply_fst G hf y, h, coe_markedReparametrization_apply_fst]

end Curve

/-! ### Closed embedded curves in four-manifolds -/

namespace SmoothEmbedding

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
local instance instVectorBundleRealPullbackMarkedEvaluation :
    VectorBundle ℝ G' (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' (Jf).Fiber

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentMarkedEvaluation : VectorBundle ℝ ℂ TS :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- **Deformations fixing the image of the marked point are reparametrizations.** For a
pseudoholomorphic embedding of a closed connected Riemann surface in a four-manifold with normal
Chern number `c₁(N)[S] ≤ 0`, the kernel of the linearized one-marked evaluation map is the space of
infinitesimal reparametrizations. -/
theorem exact_markedReparametrization_markedEvaluationLinearization
    (hd : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down ≤
        0) (y : S) :
    Exact (markedReparametrization G' (f := f.toContMDiffMap) hf y)
      (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y) := by
  refine LinearMap.exact_of_comp_eq_zero_of_ker_le_range
    (markedEvaluationLinearization_comp_markedReparametrization G' (f := f.toContMDiffMap) hf y) ?_
  rintro ⟨⟨ξ, hξ⟩, v⟩ h
  rw [LinearMap.mem_ker, markedEvaluationLinearization_apply] at h
  obtain ⟨a, ha, haξ, hav⟩ :=
    f.exists_dbarSmoothL_eq_zero_of_apply_add_differentialSection_eq_zero G' hn hdim hJ hf hd hξ h
  exact ⟨⟨a, ha⟩, Prod.ext
    (Subtype.ext ((coe_markedReparametrization_apply_fst G' _ y _).trans haξ))
    ((markedReparametrization_apply_snd G' _ y _).trans (neg_eq_iff_eq_neg.2 hav))⟩

/-- **The linearized one-marked evaluation map of an embedded sphere is onto** when the normal Chern
number `c₁(N)[S]` is nonnegative. -/
theorem markedEvaluationLinearization_surjective (hχ : eulerChar S = 2)
    (hd : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      0 ≤ ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down)
    (y : S) :
    Surjective (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y) := fun w ↦ by
  obtain ⟨ξ, hξ, v, h⟩ :=
    f.exists_linearizedCauchyRiemannSmoothL_eq_zero_apply_add_differentialSection_eq G' hn hdim hJ
      hf hχ hd y w
  exact ⟨(⟨ξ, hξ⟩, v), (markedEvaluationLinearization_apply G' _ y _).trans h⟩

/-- **The linearized one-marked evaluation of an embedded sphere with trivial normal bundle is an
isomorphism.** For a pseudoholomorphic embedding `f` of a closed connected Riemann surface with
`χ(S) = 2` in a four-manifold with `c₁(N)[S] = 0`, the map `(ξ, v) ↦ ξ y + df_y v` induces an
isomorphism from the quotient of `ker D_f × T_yS` by the infinitesimal reparametrizations onto the
tangent space of the four-manifold at `f y`. -/
def markedEvaluationLinearizationEquiv (hχ : eulerChar S = 2)
    (hd : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down =
        0) (y : S) :
    ((LinearMap.ker (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf) × TS y) ⧸
      LinearMap.range (markedReparametrization G' (f := f.toContMDiffMap) hf y)) ≃ₗ[ℝ]
        (Jf).Fiber y :=
  (f.exact_markedReparametrization_markedEvaluationLinearization G' hn hdim hJ hf hd.le
    y).linearEquivOfSurjective
      (f.markedEvaluationLinearization_surjective G' hn hdim hJ hf hχ hd.ge y)

@[simp]
theorem markedEvaluationLinearizationEquiv_mk (hχ : eulerChar S = 2)
    (hd : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down =
        0) (y : S)
    (p : LinearMap.ker (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf) × TS y) :
    f.markedEvaluationLinearizationEquiv G' hn hdim hJ hf hχ hd y (Submodule.Quotient.mk p) =
      markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y p :=
  (rfl)

end SmoothEmbedding

end TauCeti
