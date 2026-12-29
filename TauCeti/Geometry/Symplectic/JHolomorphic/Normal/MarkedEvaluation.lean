/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.AutomaticRegularity
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MarkedEvaluation

/-!
# The linearized one-marked evaluation map of an embedded curve in a four-manifold

Let `f : S → X` be a pseudoholomorphic embedding of a closed connected Riemann surface in a
four-manifold with a smooth almost complex structure `J`, with linearized operator `D_f`, and let
`y ∈ S`. The linearized one-marked evaluation map `ev_y (ξ, v) = ξ y + df_y v`
(`TauCeti.markedEvaluationLinearization`) and the infinitesimal reparametrizations `(df · a, -a y)`
(`TauCeti.markedInfinitesimalReparametrization`) form a complex

`0 → ker ∂bar → ker D_f × T_yS → T_{f y}X → 0`,

with `∂bar` the operator of the holomorphic tangent bundle `TS`. Let `d = c₁(N)[S]` be the
normal Chern number.

* If `d ≤ 0` the complex is exact in the middle (`TauCeti.SmoothEmbedding.`
  `exact_markedInfinitesimalReparametrization_markedEvaluationLinearization`).
* If `S` is a sphere and `d ≥ 0`, then `ev_y` is onto
  (`TauCeti.SmoothEmbedding.markedEvaluationLinearization_surjective`).

For a sphere with `d = 0` the evaluation `ev_y` thus induces an isomorphism from the quotient of
`ker D_f × T_yS` by the infinitesimal reparametrizations onto `T_{f y}X`
(`TauCeti.SmoothEmbedding.markedEvaluationLinearizationEquiv`). That quotient is the expected
tangent space at `[f, y]` of the space of one-marked unparametrized spheres, so this is the linear
statement behind the one-marked evaluation map of a ruling being a local diffeomorphism. The moduli
space and its smooth structure are not constructed here.

## Main definitions

* `TauCeti.SmoothEmbedding.markedEvaluationLinearizationEquiv`: the isomorphism induced by the
  linearized one-marked evaluation map on the quotient by the infinitesimal reparametrizations, for
  a sphere with `d = 0`.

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
  (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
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

/-- The complex structure `J_N` on the normal bundle of `f`, whose tangent spaces are `J`-invariant
since `f` is pseudoholomorphic. -/
local notation "JN" => (f.normalComplexStructure (by simp) J hdim
  fun x ↦ mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp) (hf.isPseudoholomorphicAt x))

/-- **Deformations fixing the image of the marked point are reparametrizations.** For a
pseudoholomorphic embedding of a closed connected Riemann surface in a four-manifold with normal
Chern number `c₁(N)[S] ≤ 0`, the kernel of the linearized one-marked evaluation map is the space of
infinitesimal reparametrizations. -/
theorem exact_markedInfinitesimalReparametrization_markedEvaluationLinearization
    (hd : letI := f.normalSpaceFiberBundle (by simp) hdim
      letI := f.normalSpaceVectorBundle (by simp) hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down ≤
        0) (y : S) :
    Exact (markedInfinitesimalReparametrization G' (f := f.toContMDiffMap) hf y)
      (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y) := by
  refine LinearMap.exact_of_comp_eq_zero_of_ker_le_range
    (markedEvaluationLinearization_comp_markedInfinitesimalReparametrization G'
      (f := f.toContMDiffMap) hf y) ?_
  rintro ⟨⟨ξ, hξ⟩, v⟩ h
  rw [LinearMap.mem_ker, markedEvaluationLinearization_apply] at h
  obtain ⟨a, ha, haξ, hav⟩ :=
    f.exists_dbarSmoothL_eq_zero_of_apply_add_differentialSection_eq_zero G' (by simp)
      hdim _ hf hd hξ h
  exact ⟨⟨a, ha⟩, Prod.ext
    (Subtype.ext ((coe_markedInfinitesimalReparametrization_apply_fst G' _ y _).trans haξ))
    ((markedInfinitesimalReparametrization_apply_snd G' _ y _).trans (neg_eq_iff_eq_neg.2 hav))⟩

/-- **The linearized one-marked evaluation map of an embedded sphere is onto** when the normal Chern
number `c₁(N)[S]` is nonnegative. -/
theorem markedEvaluationLinearization_surjective (hχ : eulerChar S = 2)
    (hd : letI := f.normalSpaceFiberBundle (by simp) hdim
      letI := f.normalSpaceVectorBundle (by simp) hdim
      0 ≤ ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down)
    (y : S) :
    Surjective (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y) := fun w ↦ by
  obtain ⟨ξ, hξ, v, h⟩ :=
    f.exists_linearizedCauchyRiemannSmoothL_eq_zero_apply_add_differentialSection_eq G' (by simp)
      hdim _ hf hχ hd y w
  exact ⟨(⟨ξ, hξ⟩, v), (markedEvaluationLinearization_apply G' _ y _).trans h⟩

/-- **The linearized one-marked evaluation of an embedded sphere with trivial normal bundle is an
isomorphism modulo infinitesimal reparametrizations.** For a pseudoholomorphic embedding `f` of a
closed connected Riemann surface with `χ(S) = 2` in a four-manifold with `c₁(N)[S] = 0`, the map
`(ξ, v) ↦ ξ y + df_y v` induces an isomorphism from the quotient of `ker D_f × T_yS` by the
infinitesimal reparametrizations onto the tangent space of the four-manifold at `f y`. -/
def markedEvaluationLinearizationEquiv (hχ : eulerChar S = 2)
    (hd : letI := f.normalSpaceFiberBundle (by simp) hdim
      letI := f.normalSpaceVectorBundle (by simp) hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down =
        0) (y : S) :
    ((LinearMap.ker (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf) × TS y) ⧸
      LinearMap.range (markedInfinitesimalReparametrization G' (f := f.toContMDiffMap) hf y)) ≃ₗ[ℝ]
        (Jf).Fiber y :=
  (f.exact_markedInfinitesimalReparametrization_markedEvaluationLinearization G' hdim hf hd.le
    y).linearEquivOfSurjective
      (f.markedEvaluationLinearization_surjective G' hdim hf hχ hd.ge y)

@[simp]
theorem markedEvaluationLinearizationEquiv_mk (hχ : eulerChar S = 2)
    (hd : letI := f.normalSpaceFiberBundle (by simp) hdim
      letI := f.normalSpaceVectorBundle (by simp) hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down =
        0) (y : S)
    (p : LinearMap.ker (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf) × TS y) :
    f.markedEvaluationLinearizationEquiv G' hdim hf hχ hd y (Submodule.Quotient.mk p) =
      markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y p :=
  (rfl)

end SmoothEmbedding

end TauCeti
