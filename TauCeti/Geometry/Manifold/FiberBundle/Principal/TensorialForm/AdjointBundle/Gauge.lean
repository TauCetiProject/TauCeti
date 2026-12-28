/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge
import TauCeti.Geometry.Manifold.FiberBundle.Submersion

/-!
# Gauge transformations of forms with values in the adjoint bundle

Let `P → B` be a smooth principal `G`-bundle and `u` a gauge transformation, with automorphism
`Φ_u (p) = p · u(p)` of `P`. On the total space `u` acts on the tensorial forms of type `Ad` by the
pullback `η ↦ Φ_u^* η`, and on the fibres of `ad(P)` by `ρ(u) [p, X] = [p, Ad(u(p)) X]`
(`TauCeti.AssociatedBundle.gaugeAction`). If `α` is the `ad(P)`-valued form on the base of `η`, then
that of `Φ_u^* η` is `ρ(u)⁻¹ ∘ α`.

## Main results

* `TauCeti.PrincipalBundle.adjointBundleForm_mpullback_gaugeMap`: the `ad(P)`-valued form of
  `Φ_u^* η`.

## References

* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equations (1.8)
  and (1.18)–(1.19) (gauge transformations and their action on connections).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.Lie (AdjointModule)
open TauCeti.ManifoldTotalSpace (proj homeomorph)

namespace TauCeti.PrincipalBundle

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
    exact key _ ((ManifoldTotalSpace.smul_homeomorph _ (⟨b, p⟩ : TotalSpace G P)).symm.trans
      (gaugeMap_apply _ _).symm) _ fun i ↦ mfderiv_proj_mfderiv_gaugeMap
        ((contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)).mdifferentiableAt
          (by simp)) (v i)
  rintro _ rfl v' hv'
  rw [← adjointBundleForm_apply_mfderiv hη]
  exact congrArg (adjointBundleForm IB η b) (funext hv')

end TauCeti.PrincipalBundle
