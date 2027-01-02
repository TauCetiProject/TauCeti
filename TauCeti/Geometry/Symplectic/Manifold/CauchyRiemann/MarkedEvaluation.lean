/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MovingDomain
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.RiemannRoch

/-!
# The linearized one-marked evaluation map of a pseudoholomorphic curve

Let `f : S → X` be a pseudoholomorphic curve from a Riemann surface into a manifold with a smooth
almost complex structure `J`, with linearized operator `D_f`, and let `y ∈ S`. The evaluation
`(u, z) ↦ u z` on pairs of a curve and a marked point of its domain has at `(f, y)` the
linearization

`ev_y : ker D_f × T_yS → T_{f y}X`, `(ξ, v) ↦ ξ y + df_y v`

(`TauCeti.markedEvaluationLinearization`). A holomorphic vector field `a` on `S` generates
reparametrizations of the marked curve `(f, y)`, in the direction `(df · a, -a y)`
(`TauCeti.markedInfinitesimalReparametrization`), on which `ev_y` vanishes. So there is a complex

`0 → ker ∂bar → ker D_f × T_yS → T_{f y}X → 0`

(`TauCeti.markedEvaluationLinearization_comp_markedInfinitesimalReparametrization`), with `∂bar` the
operator of the holomorphic tangent bundle `TS`. Its first map is injective when `f` is an immersion
(`TauCeti.markedInfinitesimalReparametrization_injective`). For a closed embedded
curve in a four-manifold with normal Chern number `d`, the complex is exact in the middle if
`d ≤ 0`, and `ev_y` is onto if `S` is a sphere and `d ≥ 0`; see
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.MarkedEvaluation`.

## Main definitions

* `TauCeti.markedEvaluationLinearization`: the map `(ξ, v) ↦ ξ y + df_y v` on `ker D_f × T_yS`.
* `TauCeti.markedInfinitesimalReparametrization`: the map `a ↦ (df · a, -a y)` on `ker ∂bar`.

## Main results

* `TauCeti.markedEvaluationLinearization_comp_markedInfinitesimalReparametrization`: the evaluation
  vanishes on infinitesimal reparametrizations.
* `TauCeti.exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_eulerChar_eq_two`: on a sphere,
  if `ev_y` is onto, then already the solutions of `D_f ξ = 0` take every value at `y`.
* `TauCeti.exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_apply_add_of_eulerChar_eq_two`:
  on a sphere, a solution of `D_f ξ = 0` can be changed at a point by any vector tangent to the
  curve, keeping its value at another point.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.4 (evaluation maps).
-/

public section

noncomputable section

open Bundle Function Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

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

/-- The linearized one-marked evaluation map as a coproduct: evaluation at `y` on `ker D_f` and the
differential `df_y` on `T_yS`. -/
theorem markedEvaluationLinearization_def (y : S) :
    markedEvaluationLinearization G hf y =
      (ContMDiffSection.evalLinearMap 𝓘(ℝ, ℂ) G ∞ (Jf).Fiber y ∘ₗ Submodule.subtype _).coprod
        (differentialSection G f J y : TS y →ₗ[ℝ] (Jf).Fiber y) :=
  (rfl)

@[simp]
theorem markedEvaluationLinearization_apply (y : S)
    (p : LinearMap.ker (linearizedCauchyRiemannSmoothL G hf) × TS y) :
    markedEvaluationLinearization G hf y p =
      (p.1 : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯) y + differentialSection G f J y p.2 := by
  rw [markedEvaluationLinearization, LinearMap.coprod_apply, LinearMap.comp_apply,
    ContMDiffSection.evalLinearMap_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]

/-- **The infinitesimal reparametrizations of a marked curve**: the map `a ↦ (df · a, -a y)` from
the vector fields `a` on `S` with `∂bar a = 0` to `ker D_f × T_yS`. If `φ_t` is the flow of `a`,
this is the direction of the marked curves `(f ∘ φ_t, φ_t⁻¹ y)`. -/
def markedInfinitesimalReparametrization (y : S) :
    LinearMap.ker (dbarSmoothL ℂ TS) →ₗ[ℝ]
      LinearMap.ker (linearizedCauchyRiemannSmoothL G hf) × TS y :=
  (((differentialSection G f J).clmApplyLinearMap.restrictScalars ℝ).restrict fun _ ↦
      differentialSection_clmApplyLinearMap_mem_ker_linearizedCauchyRiemannSmoothL G hf).prod
      (-(ContMDiffSection.evalLinearMap 𝓘(ℝ, ℂ) ℂ ∞ TS y ∘ₗ Submodule.subtype _))

/-- The infinitesimal reparametrizations as a product: `a ↦ df · a` into `ker D_f` and `a ↦ -a y`
into `T_yS`. -/
theorem markedInfinitesimalReparametrization_def (y : S) :
    markedInfinitesimalReparametrization G hf y =
      (((differentialSection G f J).clmApplyLinearMap.restrictScalars ℝ).restrict fun _ ↦
        differentialSection_clmApplyLinearMap_mem_ker_linearizedCauchyRiemannSmoothL G hf).prod
        (-(ContMDiffSection.evalLinearMap 𝓘(ℝ, ℂ) ℂ ∞ TS y ∘ₗ Submodule.subtype _)) :=
  (rfl)

@[simp]
theorem coe_markedInfinitesimalReparametrization_apply_fst (y : S)
    (a : LinearMap.ker (dbarSmoothL ℂ TS)) :
    ((markedInfinitesimalReparametrization G hf y a).1 : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯) =
      (differentialSection G f J).clmApplyLinearMap a :=
  (rfl)

@[simp]
theorem markedInfinitesimalReparametrization_apply_snd (y : S)
    (a : LinearMap.ker (dbarSmoothL ℂ TS)) :
    (markedInfinitesimalReparametrization G hf y a).2 = -(a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, TS⟯) y := by
  rw [markedInfinitesimalReparametrization, LinearMap.coe_prod]
  exact congrArg Neg.neg (ContMDiffSection.evalLinearMap_apply y (a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, TS⟯))

/-- **The evaluation does not see reparametrizations**: the linearized one-marked evaluation map
vanishes on the infinitesimal reparametrizations `(df · a, -a y)`. -/
@[simp]
theorem markedEvaluationLinearization_comp_markedInfinitesimalReparametrization (y : S) :
    markedEvaluationLinearization G hf y ∘ₗ markedInfinitesimalReparametrization G hf y = 0 := by
  ext a
  rw [LinearMap.comp_apply, markedEvaluationLinearization_apply,
    coe_markedInfinitesimalReparametrization_apply_fst,
    markedInfinitesimalReparametrization_apply_snd,
    ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply, map_neg,
    add_neg_cancel, LinearMap.zero_apply]

/-- For an immersion, a holomorphic vector field is determined by its infinitesimal
reparametrization of the marked curve. -/
theorem markedInfinitesimalReparametrization_injective (y : S)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I f x)) :
    Injective (markedInfinitesimalReparametrization G hf y) := fun a b h ↦ by
  refine Subtype.ext (differentialSection_clmApplyLinearMap_injective G f J hinj ?_)
  rw [← coe_markedInfinitesimalReparametrization_apply_fst G hf y, h,
    coe_markedInfinitesimalReparametrization_apply_fst]

/-- **On a sphere the marked point can be kept fixed.** Let `f` be a pseudoholomorphic curve whose
domain `S` is a compact connected Riemann surface with `χ(S) = 2`. If the linearized one-marked
evaluation map `(ξ, v) ↦ ξ y + df_y v` at `y` is onto, then so is the evaluation `ξ ↦ ξ y` of the
smooth solutions of `D_f ξ = 0`: moving the marked point in the direction `v` has the same effect as
the infinitesimal reparametrization by a holomorphic vector field with value `v` at `y`. -/
theorem exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_eulerChar_eq_two {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hχ : eulerChar S = 2) {y : S}
    (hy : Surjective (markedEvaluationLinearization G hf y))
    (w : (J.pullbackComplexStructure f).Fiber y) :
    ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hf), ξ y = w := by
  obtain ⟨p, rfl⟩ := hy w
  obtain ⟨a, ha, hay⟩ :=
    exists_dbarSmoothL_tangentSpace_eq_zero_apply_eq_of_eulerChar_eq_two hχ y p.2
  let q := p + markedInfinitesimalReparametrization G hf y ⟨a, ha⟩
  have hq2 : q.2 = 0 := by
    rw [Prod.snd_add, markedInfinitesimalReparametrization_apply_snd, hay, add_neg_cancel]
  have hq : markedEvaluationLinearization G hf y q = markedEvaluationLinearization G hf y p := by
    rw [map_add, ← LinearMap.comp_apply,
      markedEvaluationLinearization_comp_markedInfinitesimalReparametrization, LinearMap.zero_apply,
      add_zero]
  exact ⟨q.1, q.1.property, by
    rw [← hq, markedEvaluationLinearization_apply, hq2, map_zero, add_zero]⟩

/-- **On a sphere, solutions can be moved along the curve at one point and kept fixed at another.**
Let `f` be a pseudoholomorphic curve whose domain `S` is a compact connected Riemann surface with
`χ(S) = 2`, let `ξ` be a smooth solution of `D_f ξ = 0`, let `y ≠ z` be points of `S` and let `v` be
a tangent vector at `z`. Then there is a smooth solution with the same value as `ξ` at `y` and the
value `ξ z + df_z v` at `z`: add the infinitesimal reparametrization by a holomorphic vector field
that vanishes at `y` and has the value `v` at `z`. -/
theorem exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_apply_add_of_eulerChar_eq_two
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hχ : eulerChar S = 2)
    {ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J.pullbackComplexStructure f).Fiber⟯}
    (hξ : ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hf)) {y z : S} (hyz : y ≠ z)
    (v : TangentSpace 𝓘(ℂ, ℂ) z) :
    ∃ ζ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hf),
      ζ y = ξ y ∧ ζ z = ξ z + differentialSection G f J z v := by
  obtain ⟨a, ha, hav⟩ :=
    exists_dbarSmoothL_tangentSpace_eq_zero_forall_apply_eq_of_eulerChar_eq_two hχ
      (x := fun i : Bool ↦ cond i z y) (by simpa using hyz)
      (by simp) fun i ↦ i.rec 0 v
  refine ⟨ξ + (differentialSection G f J).clmApplyLinearMap a, add_mem hξ
    (differentialSection_clmApplyLinearMap_mem_ker_linearizedCauchyRiemannSmoothL G hf ha), ?_, ?_⟩
  · have h : a y = 0 := hav false
    rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.clmApplyLinearMap_apply,
      ContMDiffSection.clmApply_apply, h, map_zero, add_zero]
  · have h : a z = v := hav true
    rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.clmApplyLinearMap_apply,
      ContMDiffSection.clmApply_apply, h]

end TauCeti
