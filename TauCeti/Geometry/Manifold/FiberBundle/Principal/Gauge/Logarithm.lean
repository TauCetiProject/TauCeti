/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Module
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
import TauCeti.Geometry.Lie.Exponential.LocalInverse.Adjoint

/-!
# Gauge transformations near the identity are exponentials

Let `P → B` be a smooth principal bundle whose structure group `G` has an `Ad`-invariant norm on its
Lie algebra. A gauge function `u : P → G` with values in a small enough conjugation-invariant
neighbourhood of `1` is `exp ξ` for a section `ξ` of the adjoint bundle, given by its equivariant
function `ξ : P → 𝔤`, and `ξ` is as small as we like in the supremum norm
(`TauCeti.PrincipalBundle.exists_isOpen_forall_exists_eq_mulInvariantExp`). Indeed `ξ = log ∘ u`
for the local logarithm of `G`, which is equivariant for conjugation.

## References

* S. K. Donaldson, P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3.1 and §4.2.1 (the exponential map from sections of the adjoint bundle to gauge
  transformations).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

variable (G P IB IG) in
/-- **Gauge transformations near the identity are exponentials.** Let the norm of the Lie algebra of
`G` be `Ad`-invariant. For every `r > 0` there is a conjugation-invariant open neighbourhood `W` of
`1` in `G` such that every gauge function with values in `W` is `exp ξ`, for an equivariant function
`ξ : P → 𝔤`, a section of the adjoint bundle, all of whose values have norm less than `r`. -/
theorem exists_isOpen_forall_exists_eq_mulInvariantExp [FiniteDimensional ℝ EG] [IG.Boundaryless]
    [T2Space G] [IsIsometricSMul G (AdjointModule IG G)] {r : ℝ} (hr : 0 < r) :
    ∃ W : Set G, IsOpen W ∧ 1 ∈ W ∧ (∀ g ∈ W, ∀ h, h * g * h⁻¹ ∈ W) ∧
      ∀ u ∈ gaugeGroup G P IB IG, (∀ y, u y ∈ W) →
      ∃ ξ : adTensorialForms G P IB IG 0,
        (∀ y, ‖AdjointModule.of (I := IG) (G := G) (ξ.val.val y 0)‖ < r) ∧
        u = fun y ↦ mulInvariantExp (I := IG) (G := G) (ξ.val.val y 0 : GroupLieAlgebra IG G) := by
  obtain ⟨W, hWo, hW1, hW⟩ := Lie.exists_isOpen_forall_mulInvariantLog_conj (I := IG) (G := G) hr
  refine ⟨W, hWo, hW1, fun g hg h ↦ ((hW g hg).2.2.2 h).1, fun u hu huW ↦ ?_⟩
  obtain ⟨hud, hue⟩ := mem_gaugeGroup_iff.1 hu
  -- `GroupLieAlgebra IG G` is `EG` by definition; the ascription reads the logarithm as a smooth
  -- function with values in the normed space `EG`.
  let ζ : C^∞⟮IB.prod IG, ManifoldTotalSpace G P; 𝓘(ℝ, EG), EG⟯ :=
    ⟨fun y ↦ (show EG from mulInvariantLog (I := IG) (G := G) (u y)),
      fun y ↦ (hW _ (huW y)).1.comp y (hud y)⟩
  have hζ (y : ManifoldTotalSpace G P) : (SmoothForm.ofFunction ζ).val y 0 =
      mulInvariantLog (I := IG) (G := G) (u y) := congrFun (SmoothForm.ofFunction_apply_zero ζ) y
  refine ⟨⟨SmoothForm.ofFunction ζ, mem_adTensorialForms.2 ⟨fun _ _ i ↦ i.elim0, fun g x v ↦ ?_⟩⟩,
    fun y ↦ ?_, funext fun y ↦ ?_⟩
  · obtain rfl := Subsingleton.elim v 0
    refine (congrArg _ (Subsingleton.elim _ 0)).trans ?_
    rw [hζ, hζ, hue]
    have h := ((hW _ (huW x)).2.2.2 g⁻¹).2
    rw [inv_inv] at h
    exact h
  · rw [hζ]
    exact (hW _ (huW y)).2.1
  · exact ((congrArg _ (hζ y)).trans (hW _ (huW y)).2.2.1).symm

end TauCeti.PrincipalBundle
