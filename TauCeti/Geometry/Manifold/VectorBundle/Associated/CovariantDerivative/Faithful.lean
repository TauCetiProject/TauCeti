/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
import TauCeti.Geometry.Lie.FundamentalVectorField.Faithful
import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential

/-!
# A connection form is determined by a faithful associated bundle

Let `P → B` be a principal `G`-bundle and let `G` act linearly and faithfully on a
finite-dimensional space `F`. A connection form `A` on `P` induces a covariant derivative `∇^A` on
`P ×_G F`, given along a local section `s` of `P` by

`∇^A [s, w] = [s, dw + (s^* A)_F w]`.

On the sections `[s, w]` with `w ∈ F` constant this is the infinitesimal action of the local
potential `s^* A` on `w`. A faithful action is infinitesimally faithful
(`TauCeti.fundamentalLinearMap_injective`), so `∇^A` determines `s^* A`, and with it `A`
(`TauCeti.AssociatedBundle.eq_of_covariantDerivative_eq`). Identities between connection forms can
therefore be verified on the covariant derivatives which they induce on one such bundle.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5, and Chapter III, §1.
-/

public section

noncomputable section

open Bundle Filter Manifold TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F] [FaithfulSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]

/-- **A connection form is determined by the covariant derivative induced on a faithful associated
bundle.** If `G` acts faithfully on `F` and two connection forms induce the same covariant
derivative of every differentiable section of `P ×_G F`, they are equal. -/
theorem eq_of_covariantDerivative_eq
    {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (h : ∀ (σ : ∀ y, AssociatedBundle G P F y) (x : B),
      MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x →
        covariantDerivative A σ x = covariantDerivative A' σ x) : A = A' := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  refine SmoothBundleForm.ext_eval₁ fun x w ↦ ?_
  set b := ManifoldTotalSpace.proj G P x
  let s (y : B) : P y := (trivializationAt G P b).symm y 1
  have hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) b := by
    simpa only [preferredSection_def] using mdifferentiableAt_preferredSection (IG := IG) (P := P) b
  refine congrArg (fun φ ↦ φ ![w]) (hA.apply_eq_of_mpullback_apply_eq hA' hs
    (.of_forall fun y ↦ ManifoldTotalSpace.proj_homeomorph G y (s y)) (fun v ↦ ?_) rfl)
  -- The covariant derivative of `[s, w]` at `b` is the action of the local potential on `w`.
  refine fundamentalLinearMap_injective (I := IG) (G := G) (V := F) (LinearMap.ext fun w ↦ ?_)
  have hw : MDifferentiableAt IB 𝓘(ℝ, F) (fun _ : B ↦ w) b := mdifferentiableAt_const
  have hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (mk G (s y) w)) b := by
    refine (mdifferentiableAt_section_iff IB _).2 (hw.congr_of_eventuallyEq ?_)
    filter_upwards [(trivializationAt G P b).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt G P b)] with y hy
    rw [trivializationAt_mk_snd hy, (trivializationAt G P b).apply_mk_symm hy, one_smul]
  have hv := DFunLike.congr_fun (h _ b hσ) v
  rw [covariantDerivative_apply_of_eventuallyEq_mk hA hs hw (.of_forall fun _ ↦ rfl),
    covariantDerivative_apply_of_eventuallyEq_mk hA' hs hw (.of_forall fun _ ↦ rfl)] at hv
  exact add_left_cancel ((mk_bijective (G := G) (s b)).1 hv)

end TauCeti.AssociatedBundle
