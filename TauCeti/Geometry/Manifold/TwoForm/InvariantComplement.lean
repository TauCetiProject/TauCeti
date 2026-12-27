/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TwoForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import Mathlib.RepresentationTheory.Continuous.Basic
import TauCeti.Geometry.Manifold.GroupAction.CompactLinearization
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.TwoForm.Pullback
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Continuous.Subrepresentation

/-!
# Invariant complements of the null space of a two-form

Let a compact Lie group `A` act smoothly on a manifold `P`, fixing a point `x` and preserving a
smooth two-form `σ`. The differentials at `x` of the action form a continuous representation of
`A` on `T_x P`, and the null space of `σ` at `x` is a subrepresentation, so by complete
reducibility it has an invariant complement
(`TauCeti.SmoothTwoForm.exists_isCompl_ker_bilinFormAt`). This is the linear step in building
equivariant slices transverse to the null directions of a two-form.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  {σ : SmoothTwoForm IP P} {x : P}

variable (IA) in
/-- **Invariant complements of the null space of a two-form.** Let a compact Lie group `A` act on
`P`, fixing `x` and preserving the two-form `σ`. Then the null space of `σ` at `x` has a complement
`Z` in `T_x P` that is invariant under the differentials `da_x`, and these form a continuous
representation of `A` on `Z`. -/
theorem exists_isCompl_ker_bilinFormAt [Group A] [LieGroup IA ∞ A] [CompactSpace A]
    [MulAction A P] [ContMDiffSMul IA IP ∞ A P]
    (hA : ∀ a : A, SmoothForm.mpullback (fun y : P ↦ a • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IA) a) σ = σ) (hx : ∀ a : A, a • x = x) :
    ∃ (Z : Submodule ℝ EP) (ρ : ContRepresentation ℝ A Z), Continuous ρ ∧
      IsCompl (LinearMap.ker (σ.bilinFormAt x)) Z ∧
      ∀ (a : A) (z : Z), (ρ a z : EP) = mfderiv IP IP (fun y : P ↦ a • y) x (z : EP) := by
  have : T2Space A := IA.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup A := topologicalGroup_of_lieGroup IA ∞
  obtain ⟨ρ, -, hρ, -, -, -, -, -, hρx, -⟩ :=
    exists_equivariant_contMDiff_chart_of_compactSpace (I := IP) (n := ⊤) IA le_top hx
  have hss := ρ.isSemisimpleRepresentation_of_continuous hρ
  -- The null space of `σ` at `x` is a subrepresentation, as `a` preserves `σ` and fixes `x`.
  let W : Subrepresentation ρ.toRepresentation :=
    { toSubmodule := LinearMap.ker (σ.bilinFormAt x)
      apply_mem_toSubmodule a v hv := by
        have h := ker_bilinFormAt_of_eval₂_mfderiv_eq
          ((Diffeomorph.smul IA IP ∞ a (M := P)).isInvertible_mfderiv (by simp) (x := x)).surjective
          (SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := IA) hA a x)
        have hv' : v ∈ (LinearMap.ker (σ.bilinFormAt (a • x))).comap
            (mfderiv IP IP (a • ·) x).toLinearMap := h ▸ hv
        rw [hx a, ← hρx] at hv'
        exact hv' }
  obtain ⟨V, hV⟩ := exists_isCompl W
  have hVρ : ∀ a, ∀ v ∈ V.toSubmodule, ρ a v ∈ V.toSubmodule := fun a _ hv ↦
    V.apply_mem_toSubmodule a hv
  refine ⟨V.toSubmodule, ρ.subrepresentation V.toSubmodule hVρ,
    ContRepresentation.continuous_subrepresentation hρ,
    Subrepresentation.isCompl_toSubmodule.mpr hV, fun a z ↦ ?_⟩
  rw [ContRepresentation.coe_subrepresentation_apply, hρx]
  -- `TangentSpace IP x` is the model space `EP`, so the two sides agree by definition.
  rfl

end TauCeti.SmoothTwoForm
