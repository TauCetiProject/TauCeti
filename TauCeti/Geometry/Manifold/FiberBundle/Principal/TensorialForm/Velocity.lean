/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Velocity

/-!
# Tensorial one-forms along the velocity of a curve

Let `α` be a one-form on the total space of a smooth principal bundle which is tensorial of type
`Ad`, and let `L` be a curve in the total space. The values `α (L' u)` involve the derivative of
`L`, so for a `C^n` curve they are in general only `C^(n - 1)` in `u`. If the projection of `L` to
the base is `C^(n + 1)`, they are `C^n`
(`TauCeti.PrincipalBundle.IsAdTensorialForm.contDiff_apply_mfderiv_one`). This applies to the
horizontal lift of a `C^(n + 1)` path, which the group equation only shows to be `C^n`.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.contDiff_apply_mfderiv_one`: a tensorial one-form is
  `C^n` along the velocity of a `C^n` curve lying over a `C^(n + 1)` path.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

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

/-- **A tensorial one-form along the velocity of a curve.** Let `α` be a one-form on the total space
which is tensorial of type `Ad`, and let `L` be a `C^n` curve in the total space, `1 ≤ n`, whose
projection to the base is `C^(n + 1)`. Then the values `α (L' u)` form a `C^n` function of `u`,
although the velocity of `L` is only `C^(n - 1)`. -/
theorem IsAdTensorialForm.contDiff_apply_mfderiv_one
    {α : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hα : IsAdTensorialForm α)
    {n : ℕ∞} (hn : 1 ≤ n) {L : ℝ → ManifoldTotalSpace G P}
    (hL : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) n L)
    (hπ : ContMDiff 𝓘(ℝ, ℝ) IB (n + 1) fun u ↦ proj G P (L u)) :
    ContDiff ℝ n fun u ↦ α.val (L u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) L u 1] := by
  -- Near each time `L = σ · g`, for the lift `σ` of the path through a local section and the fibre
  -- coordinate `g` of `L`. Then `α (L') = Ad g⁻¹ (α (σ'))`, where `σ` is `C^(n + 1)`, `g` is `C^n`.
  refine contDiff_iff_contDiffAt.2 fun t₀ ↦ ?_
  have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (one_pos.trans_le hn).ne'
  have : LieGroup IG 1 G := LieGroup.of_le (n := ∞) (by simp)
  have : LieGroup IG n G := LieGroup.of_le (n := ∞) (by exact_mod_cast le_top)
  have : ContMDiffFiberBundle 1 G P IB IG := ContMDiffFiberBundle.of_le (n := ∞) (by simp)
  have : ContMDiffFiberBundle n G P IB IG :=
    ContMDiffFiberBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  set b₀ : B := proj G P (L t₀)
  let σ : ℝ → ManifoldTotalSpace G P := fun u ↦ preferredSection G P b₀ (proj G P (L u))
  let g : ℝ → G := fun u ↦ ManifoldTotalSpace.fiberCoord G P b₀ (L u)
  have hb : proj G P (L t₀) ∈ (trivializationAt G P b₀).baseSet :=
    mem_baseSet_trivializationAt G P b₀
  have hmem : ∀ᶠ u in 𝓝 t₀, proj G P (L u) ∈ (trivializationAt G P b₀).baseSet :=
    hπ.continuous.continuousAt.eventually_mem
      ((trivializationAt G P b₀).open_baseSet.mem_nhds hb)
  have hσ : ContMDiffAt 𝓘(ℝ, ℝ) (IB.prod IG) (n + 1) σ t₀ :=
    ContMDiffAt.comp t₀ ((contMDiffAt_preferredSection (IB := IB) (IG := IG) (n := ∞) b₀).of_le
      (by exact_mod_cast le_top)) (hπ t₀)
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) IG n g t₀ :=
    ContMDiffAt.comp t₀ (ManifoldTotalSpace.contMDiffAt_fiberCoord (IB := IB) (IF := IG) hb) (hL t₀)
  refine (hg.inv.contDiffAt_adjointContinuousLinearMap.clm_apply
    (α.contDiffAt_apply_mfderiv_one hσ)).congr_of_eventuallyEq ?_
  filter_upwards [hmem.eventually_nhds] with u hu
  refine hα.apply_eq_adjointContinuousLinearMap_apply (g u)
    (op_fiberCoord_smul_preferredSection hu.self_of_nhds) _ _ (Fin.forall_fin_one.2 ?_)
  -- Both velocities project to the velocity of the path, as `σ` lies over it near `u`.
  have hσu : MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG) σ u :=
    MDifferentiableAt.comp u (((contMDiffOn_preferredSection (n := 1) b₀).contMDiffAt
      ((trivializationAt G P b₀).open_baseSet.mem_nhds hu.self_of_nhds)).mdifferentiableAt
        one_ne_zero) (hπ.mdifferentiable (by simp) u)
  have hev : (proj G P ∘ σ) =ᶠ[𝓝 u] (proj G P ∘ L) :=
    hu.mono fun v hv ↦ proj_preferredSection hv
  have h₁ := mfderiv_comp_apply u (ManifoldTotalSpace.mdifferentiableAt_proj (IB := IB) (IF := IG)
    (L u)) (hL.mdifferentiable hn0 u) (1 : ℝ)
  have h₂ := mfderiv_comp_apply u (ManifoldTotalSpace.mdifferentiableAt_proj (IB := IB) (IF := IG)
    (σ u)) hσu (1 : ℝ)
  -- The derivatives of `proj ∘ σ` and `proj ∘ L` take values in tangent spaces at points which are
  -- only propositionally equal, so they are compared in the model space `EB`.
  exact h₁.symm.trans ((congrArg (fun D : ℝ →L[ℝ] EB ↦ D 1) hev.mfderiv_eq).symm.trans h₂)

end TauCeti.PrincipalBundle
