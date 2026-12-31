/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.DifferentialOperator
import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Stabilizer
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle.Gauge
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint.Parallel

/-!
# Gauge covariance of the formal adjoints on forms with values in the adjoint bundle

Let `P → B` be a principal `G`-bundle with a connection form `A` over a Riemannian manifold, and let
`u` be a gauge transformation, with automorphism `Φ_u (p) = p · u(p)` of `P`. On the total space `u`
acts on the tensorial forms of type `Ad` by the pullback `η ↦ Φ_u^* η`, and on the fibres of `ad(P)`
by `ρ(u) [p, X] = [p, Ad(u(p)) X]`. The `ad(P)`-valued form on the base of `Φ_u^* η` is
`ρ(u)⁻¹ ∘ α`, for `α` the form of `η`
(`TauCeti.PrincipalBundle.adjointBundleForm_mpullback_gaugeMap`), and `ρ(u)⁻¹` is parallel as a
homomorphism from the associated bundle with the connection induced by `A` to the same bundle with
that induced by `Φ_u^* A` (`TauCeti.AssociatedBundle.hom_gaugeAction_inv_eq_zero`). Hence the
formal adjoint `d_A^*` on one-forms and on two-forms is gauge covariant,
`d_{Φ_u^* A}^* (Φ_u^* η) = Φ_u^* (d_A^* η)`. No invariant metric on the fibres is needed.

## Main results

* `TauCeti.AssociatedBundle.adTensorialZeroFormsEquivSection_gaugePullback_apply`,
  `TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_gaugePullback_apply`: the sections of
  `ad(P)` and of `Hom(TB, ad(P))` of `Φ_u^* η`.
* `TauCeti.AssociatedBundle.smoothFormalAdjoint_gaugePullback_apply`,
  `TauCeti.AssociatedBundle.smoothExteriorCodifferential_gaugePullback_apply`: gauge covariance of
  `d_A^*` on one-forms and on two-forms.
* `TauCeti.AssociatedBundle.smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer`:
  hence the stabilizer of `A` preserves the Coulomb condition `d_A^* η = 0`.
* `TauCeti.AssociatedBundle.gaugePullback_mem_range_smoothRoughLaplacian`: the stabilizer of `A`
  preserves the range of the rough Laplacian `d_A^* d_A` on sections of `ad(P)`.

## References

* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equations (1.8)
  and (1.18)–(1.19) (gauge transformations and their action on connections).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.1 and §4.2 (the operators `d_A^*` and the action of the gauge group).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold
open TauCeti.Lie (AdjointModule)

namespace TauCeti

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace AssociatedBundle

open PrincipalBundle SmoothBundleForm

/-! ### Gauge covariance of the formal adjoints -/

section FormalAdjoint

variable [FiniteDimensional ℝ EG]

/-- The section of `Hom(TB, ad(P))` of `Φ_u^* η` is `ρ(u)⁻¹ ∘ α`, for `α` that of `η`. -/
theorem adTensorialOneFormsEquivSection_gaugePullback_apply (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG 1) (x : B) (v : TangentSpace IB x) :
    adTensorialOneFormsEquivSection (gaugePullback u η) x v =
      gaugeAction ℝ (AdjointModule IG G) x u⁻¹ (adTensorialOneFormsEquivSection η x v) := by
  rw [adTensorialOneFormsEquivSection_apply_apply, adTensorialOneFormsEquivSection_apply_apply,
    coe_adTensorialFormsEquivAdjointBundleForms, coe_adTensorialFormsEquivAdjointBundleForms,
    coe_gaugePullback]
  exact adjointBundleForm_mpullback_gaugeMap (mem_adTensorialForms.1 η.property) u x _

/-- The section of `ad(P)` of `Φ_u^* ξ` is `ρ(u)⁻¹ σ`, for `σ` that of `ξ`. -/
theorem adTensorialZeroFormsEquivSection_gaugePullback_apply (u : gaugeGroup G P IB IG)
    (ξ : adTensorialForms G P IB IG 0) (x : B) :
    adTensorialZeroFormsEquivSection (gaugePullback u ξ) x =
      gaugeAction ℝ (AdjointModule IG G) x u⁻¹ (adTensorialZeroFormsEquivSection ξ x) := by
  rw [adTensorialZeroFormsEquivSection_apply, adTensorialZeroFormsEquivSection_apply,
    coe_adTensorialFormsEquivAdjointBundleForms, coe_adTensorialFormsEquivAdjointBundleForms,
    coe_gaugePullback]
  exact adjointBundleForm_mpullback_gaugeMap (mem_adTensorialForms.1 ξ.property) u x _

variable [FiniteDimensional ℝ EB] [T2Space B]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  (covT : _root_.CovariantDerivative IB EB (TangentSpace IB : B → Type _))
  [covT.ContMDiffCovariantDerivative ∞]

/-- **Gauge covariance of `d_A^*` on one-forms**: `d_{Φ_u^* A}^* (Φ_u^* η) = ρ(u)⁻¹ (d_A^* η)`, as
sections of `ad(P)`. -/
theorem smoothFormalAdjoint_gaugePullback_apply (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG 1) (x : B) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hA.mpullback_gaugeMap u.property) ⊤
    (covariantDerivative (F := AdjointModule IG G) (SmoothForm.mpullback (gaugeMap u)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A)).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection (gaugePullback u η)) x =
      gaugeAction ℝ (AdjointModule IG G) x u⁻¹
        ((covariantDerivative (F := AdjointModule IG G) A).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection η) x) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
    (hA.mpullback_gaugeMap u.property) ⊤
  have h := CovariantDerivative.formalAdjoint_comp_of_hom_eq_zero _ _ covT
    ((contMDiff_gaugeAction (n := ⊤) u⁻¹).mdifferentiableAt (by simp))
    (hom_gaugeAction_inv_eq_zero hA u x)
    (adTensorialOneFormsEquivSection η).mdifferentiableAt
  rw [CovariantDerivative.smoothFormalAdjoint_apply, CovariantDerivative.smoothFormalAdjoint_apply]
  refine Eq.trans (congrArg (fun α ↦ CovariantDerivative.formalAdjoint _ covT α x) ?_) h
  ext y v
  exact adTensorialOneFormsEquivSection_gaugePullback_apply u η y v

/-- The stabilizer of `A` commutes with `d_A^*` on one-forms: if `Φ_u^* A = A`, then
`d_A^* (Φ_u^* η) = ρ(u)⁻¹ (d_A^* η)`, as sections of `ad(P)`. -/
theorem smoothFormalAdjoint_gaugePullback_apply_of_mem_gaugeStabilizer
    (hA : IsConnectionForm A) {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A)
    (η : adTensorialForms G P IB IG 1) (x : B) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    (covariantDerivative (F := AdjointModule IG G) A).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection (gaugePullback u η)) x =
      gaugeAction ℝ (AdjointModule IG G) x u⁻¹
        ((covariantDerivative (F := AdjointModule IG G) A).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection η) x) := by
  have h := smoothFormalAdjoint_gaugePullback_apply covT hA u η x
  simpa only [mem_gaugeStabilizer_iff.1 hu] using h

/-- **The stabilizer preserves the Coulomb condition**: if `Φ_u^* A = A`, then `d_A^* (Φ_u^* η) = 0`
if and only if `d_A^* η = 0`. -/
theorem smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer
    (hA : IsConnectionForm A) {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A)
    (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    (covariantDerivative (F := AdjointModule IG G) A).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection (gaugePullback u η)) = 0 ↔
      (covariantDerivative (F := AdjointModule IG G) A).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection η) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  simp only [ContMDiffSection.ext_iff,
    smoothFormalAdjoint_gaugePullback_apply_of_mem_gaugeStabilizer covT hA hu η,
    ContMDiffSection.coe_zero, Pi.zero_apply, EmbeddingLike.map_eq_zero_iff]

/-- **The stabilizer preserves the range of the rough Laplacian**: if `Φ_u^* A = A`, then `Φ_u^*`
preserves the range of the rough Laplacian `d_A^* d_A` on sections of `ad(P)`. -/
theorem gaugePullback_mem_range_smoothRoughLaplacian [IG.Boundaryless]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A)
    {ξ : adTensorialForms G P IB IG 0} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    adTensorialZeroFormsEquivSection ξ ∈ LinearMap.range
      ((covariantDerivative (F := AdjointModule IG G) A).smoothRoughLaplacian covT) →
    adTensorialZeroFormsEquivSection (gaugePullback u ξ) ∈ LinearMap.range
      ((covariantDerivative (F := AdjointModule IG G) A).smoothRoughLaplacian covT) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  -- `d_A^* d_A (Φ_u^* ζ) = ρ(u)⁻¹ (d_A^* d_A ζ)`, since `Φ_u^*` commutes with `d_A` and `d_A^*`.
  have hΔ (ζ : adTensorialForms G P IB IG 0) (x : B) :
      (covariantDerivative (F := AdjointModule IG G) A).smoothRoughLaplacian covT
          (adTensorialZeroFormsEquivSection (gaugePullback u ζ)) x =
        gaugeAction ℝ (AdjointModule IG G) x u⁻¹
          ((covariantDerivative (F := AdjointModule IG G) A).smoothRoughLaplacian covT
            (adTensorialZeroFormsEquivSection ζ) x) := by
    simp only [CovariantDerivative.smoothRoughLaplacian_eq_smoothFormalAdjoint_comp,
      LinearMap.comp_apply, smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hA,
      ← gaugePullback_adCovariantDeriv_of_mem_gaugeStabilizer hβ hA hu]
    exact smoothFormalAdjoint_gaugePullback_apply_of_mem_gaugeStabilizer covT hA hu _ x
  rintro ⟨τ, hτ⟩
  obtain ⟨ζ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective τ
  refine ⟨adTensorialZeroFormsEquivSection (gaugePullback u ζ), ContMDiffSection.ext fun x ↦ ?_⟩
  rw [hΔ, hτ, adTensorialZeroFormsEquivSection_gaugePullback_apply]

/-- **Gauge covariance of `d_A^*` on two-forms**: `d_{Φ_u^* A}^* (Φ_u^* ζ) = ρ(u)⁻¹ ∘ d_A^* ζ`, as
`ad(P)`-valued one-forms. -/
theorem smoothExteriorCodifferential_gaugePullback_apply (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) (ζ : adTensorialForms G P IB IG 2) (x : B) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hA.mpullback_gaugeMap u.property) ⊤
    (covariantDerivative (F := AdjointModule IG G) (SmoothForm.mpullback (gaugeMap u)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property))
          A)).smoothExteriorCodifferential covT
          (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
            (gaugePullback u ζ)).toContMDiffSection x =
      (gaugeAction ℝ (AdjointModule IG G) x u⁻¹ :
          AdjointBundle IG G P x →L[ℝ] AdjointBundle IG G P x).comp
        ((covariantDerivative (F := AdjointModule IG G) A).smoothExteriorCodifferential covT
          (adTensorialFormsEquivAdjointBundleForms G P IB IG 2 ζ).toContMDiffSection x) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
    (hA.mpullback_gaugeMap u.property) ⊤
  refine CovariantDerivative.smoothExteriorCodifferential_apply_of_hom_eq_zero _ _ covT
    (fun y v ↦ ?_) ((contMDiff_gaugeAction (n := ⊤) u⁻¹).mdifferentiableAt (by simp))
    (hom_gaugeAction_inv_eq_zero hA u x)
  rw [toContMDiffSection_apply, toContMDiffSection_apply,
    coe_adTensorialFormsEquivAdjointBundleForms, coe_adTensorialFormsEquivAdjointBundleForms,
    coe_gaugePullback]
  exact adjointBundleForm_mpullback_gaugeMap (mem_adTensorialForms.1 ζ.property) u y v

end FormalAdjoint

end AssociatedBundle

end TauCeti
