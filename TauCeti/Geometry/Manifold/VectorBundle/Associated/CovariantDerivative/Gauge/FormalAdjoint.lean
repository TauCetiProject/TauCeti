/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.DifferentialOperator
import TauCeti.Geometry.Manifold.FiberBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint.Parallel

/-!
# Gauge covariance of the formal adjoints on forms with values in the adjoint bundle

Let `P → B` be a principal `G`-bundle with a connection form `A` over a Riemannian manifold, and let
`u` be a gauge transformation, with automorphism `Φ_u (p) = p · u(p)` of `P`. On the total space `u`
acts on the tensorial forms of type `Ad` by the pullback `η ↦ Φ_u^* η`, and on the fibres of `ad(P)`
by `ρ(u) [p, X] = [p, Ad(u(p)) X]`. We show that the `ad(P)`-valued form on the base of `Φ_u^* η`
is `ρ(u)⁻¹ ∘ α`, for `α` the form of `η`, and that `ρ(u)⁻¹` is parallel as a homomorphism from the
associated bundle with the connection induced by `A` to the same bundle with that induced by
`Φ_u^* A`. Hence the formal adjoint `d_A^*` on one-forms and on two-forms is gauge covariant,
`d_{Φ_u^* A}^* (Φ_u^* η) = Φ_u^* (d_A^* η)`. No invariant metric on the fibres is needed.

## Main results

* `TauCeti.AssociatedBundle.contMDiff_gaugeAction`: `ρ(u)` is a smooth bundle endomorphism.
* `TauCeti.AssociatedBundle.hom_gaugeAction_inv_eq_zero`: `ρ(u)⁻¹` is parallel.
* `TauCeti.PrincipalBundle.adjointBundleForm_mpullback_gaugeMap`: the `ad(P)`-valued form of
  `Φ_u^* η`.
* `TauCeti.AssociatedBundle.smoothFormalAdjoint_gaugePullback_apply`,
  `TauCeti.AssociatedBundle.smoothExteriorCodifferential_gaugePullback_apply`: gauge covariance of
  `d_A^*` on one-forms and on two-forms.

## References

* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equations (1.8)
  and (1.18)–(1.19) (gauge transformations and their action on connections).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.1 and §4.2 (the operators `d_A^*` and the action of the gauge group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.Lie (AdjointModule)
open TauCeti.ManifoldTotalSpace (proj homeomorph)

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

/-! ### The form on the base of a gauge transform -/

namespace PrincipalBundle

/-- **The `ad(P)`-valued form of a gauge transform.** For a tensorial form `η` and a gauge
transformation `u`, the `ad(P)`-valued form of `Φ_u^* η` is `ρ(u)⁻¹ ∘ α`, where `α` is that of `η`
and `ρ(u)` the action of `u` on the fibres of `ad(P)`. -/
theorem adjointBundleForm_mpullback_gaugeMap {k : ℕ}
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} (hη : IsAdTensorialForm η)
    (u : gaugeGroup G P IB IG) (b : B) (w : Fin k → TangentSpace IB b) :
    adjointBundleForm IB (SmoothForm.mpullback (gaugeMap u)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) η) b w =
      AssociatedBundle.gaugeAction ℝ (AdjointModule IG G) b u⁻¹ (adjointBundleForm IB η b w) := by
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P b
  -- Lift the tangent vectors to the point `p` of the fibre.
  choose v hv using fun i ↦ isRegularPoint_iff.1
    (ManifoldTotalSpace.isRegularPoint_proj IB IG (homeomorph G P ⟨b, p⟩)) (w i)
  obtain rfl : (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) (homeomorph G P ⟨b, p⟩) (v i)) = w :=
    funext hv
  -- It suffices to compare after applying `ρ(u)`, which moves the frame `p` to `p · u(p)`.
  refine (AssociatedBundle.gaugeAction ℝ (AdjointModule IG G) b u).injective ?_
  rw [adjointBundleForm_apply_mfderiv (hη.mpullback_gaugeMap u.property) p v,
    AssociatedBundle.gaugeAction_mk_eq_mk_op_smul, SmoothForm.mpullback_apply]
  -- `gaugeAction` takes values in the group of automorphisms, whose inverse is `symm`.
  rw [map_inv, show ∀ (e : AdjointBundle IG G P b ≃L[ℝ] AdjointBundle IG G P b) y,
    e (e⁻¹ y) = y from fun e ↦ e.apply_symm_apply]
  -- Compare both sides at the point `p · u(p)` of the fibre.
  suffices key : ∀ (y : ManifoldTotalSpace G P)
      (_ : homeomorph G P
        ⟨b, op ((u : ManifoldTotalSpace G P → G) (homeomorph G P ⟨b, p⟩)) • p⟩ = y)
      (v' : Fin k → TangentSpace (IB.prod IG) y),
      (∀ i, mfderiv (IB.prod IG) IB (proj G P) y (v' i) =
        mfderiv (IB.prod IG) IB (proj G P) (homeomorph G P ⟨b, p⟩) (v i)) →
      AssociatedBundle.mk G
          (op ((u : ManifoldTotalSpace G P → G) (homeomorph G P ⟨b, p⟩)) • p)
          (AdjointModule.of (I := IG) (G := G) (η.val y v')) =
        adjointBundleForm IB η b
          (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) (homeomorph G P ⟨b, p⟩) (v i)) by
    refine key _ ((ManifoldTotalSpace.smul_homeomorph _ (⟨b, p⟩ : TotalSpace G P)).symm.trans
      (gaugeMap_apply _ _).symm) _ fun i ↦ ?_
    -- `π ∘ Φ_u = π`.
    have hd := mfderiv_comp_apply (homeomorph G P ⟨b, p⟩)
      ((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).mdifferentiableAt (by simp))
      ((contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)).mdifferentiableAt (by simp))
      (v i)
    rw [show proj G P ∘ gaugeMap (u : ManifoldTotalSpace G P → G) = proj G P from
      funext (proj_gaugeMap _)] at hd
    exact hd.symm
  rintro _ rfl v' hv'
  rw [← adjointBundleForm_apply_mfderiv hη]
  exact congrArg (adjointBundleForm IB η b) (funext hv')

end PrincipalBundle

namespace AssociatedBundle

open PrincipalBundle SmoothBundleForm

/-! ### The gauge action as a parallel homomorphism -/

section Parallel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]

omit [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The gauge action `ρ(u)` of a gauge transformation `u` on an associated bundle is a smooth bundle
endomorphism. -/
theorem contMDiff_gaugeAction [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F] [FiniteDimensional ℝ EB] [T2Space B]
    [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
    (u : gaugeGroup G P IB IG) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun x ↦ AssociatedBundle G P F x →L[ℝ] AssociatedBundle G P F x) x
        (gaugeAction ℝ F x u : AssociatedBundle G P F x →L[ℝ] AssociatedBundle G P F x)) :=
  (Manifold.contMDiff_hom_iff _).2 fun _ hs ↦ hs.associatedBundleGaugeAction u

/-- **The gauge action is parallel.** The bundle automorphism `ρ(u)⁻¹` of an associated bundle is
parallel, for the connection induced by `A` on its source and that induced by `Φ_u^* A` on its
target. -/
theorem hom_gaugeAction_inv_eq_zero [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F] [FiniteDimensional ℝ EB]
    [T2Space B] [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
    (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) (x : B) :
    (covariantDerivative (F := F) A).hom (covariantDerivative (F := F)
        (SmoothForm.mpullback (gaugeMap u)
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A))
      (fun y ↦ (gaugeAction ℝ F y u⁻¹ : AssociatedBundle G P F y →L[ℝ] AssociatedBundle G P F y))
      x = 0 := by
  have : ContMDiffVectorBundle 1 F (AssociatedBundle G P F) IB := .of_le (n := ∞) (by simp)
  obtain ⟨u, rfl⟩ := inv_surjective u
  simp only [inv_inv]
  ext v w
  rw [CovariantDerivative.hom_apply_eq_extend _ _
    ((contMDiff_gaugeAction u).mdifferentiableAt (by norm_num))]
  simpa [sub_eq_zero] using covariantDerivative_mpullback_gaugeMap_inv_gaugeAction hA u
    (FiberBundle.mdifferentiableAt_extend IB F w) v

end Parallel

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
    ((contMDiff_gaugeAction u⁻¹).mdifferentiableAt (by simp)) (hom_gaugeAction_inv_eq_zero hA u x)
    (adTensorialOneFormsEquivSection η).mdifferentiableAt
  rw [CovariantDerivative.smoothFormalAdjoint_apply, CovariantDerivative.smoothFormalAdjoint_apply]
  refine Eq.trans (congrArg (fun α ↦ CovariantDerivative.formalAdjoint _ covT α x) ?_) h
  ext y v
  exact adTensorialOneFormsEquivSection_gaugePullback_apply u η y v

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
    (fun y v ↦ ?_) ((contMDiff_gaugeAction u⁻¹).mdifferentiableAt (by simp))
    (hom_gaugeAction_inv_eq_zero hA u x)
  rw [toContMDiffSection_apply, toContMDiffSection_apply,
    coe_adTensorialFormsEquivAdjointBundleForms, coe_adTensorialFormsEquivAdjointBundleForms,
    coe_gaugePullback]
  exact adjointBundleForm_mpullback_gaugeMap (mem_adTensorialForms.1 ζ.property) u y v

end FormalAdjoint

end AssociatedBundle

end TauCeti
