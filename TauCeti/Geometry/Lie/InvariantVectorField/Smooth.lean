/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
public import TauCeti.Geometry.Lie.Tangent.ComplexDerivation
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation

/-!
# Invariant derivatives as operators on complex smooth functions

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`. For `X` in `𝔤`, the left
differentiation `L_X f (g) = d/dt|₀ f (exp(tX) g)` and the right differentiation
`R_X f (g) = d/dt|₀ f (g exp(tX))` of `TauCeti.Geometry.Lie.InvariantVectorField.Deriv` are
`ℂ`-linear operators on the complex-valued smooth functions on `G`. They are the complexifications
(`Derivation.complexify`) of the derivations given by the right- and the left-invariant vector field
of `X`.

## Main definitions

* `TauCeti.smoothLeftDeriv X`, `TauCeti.smoothRightDeriv X`: left and right differentiation as
  `ℂ`-linear operators on complex smooth functions.

## Main results

* `TauCeti.exists_mem_coe_eq_invariantDeriv`: a set of smooth functions stable under left and right
  differentiation contains all iterated derivatives `L_w R_v f` of its elements.
* `TauCeti.coe_complexLeftInvariantDerivation_one_tmul`: right differentiation along `X` is the
  operator underlying the derivation `TauCeti.Lie.complexLeftInvariantDerivation I G (1 ⊗ X)`.
* `TauCeti.smoothLeftDeriv_smoothRightDeriv`: left and right differentiation commute.
* `TauCeti.smoothLeftDeriv_conj`, `TauCeti.smoothRightDeriv_conj`: they commute with complex
  conjugation.
* `TauCeti.smoothLeftDeriv_eq_smoothRightDeriv`: on a commutative group they are equal.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

/-- Left differentiation `L_X f (g) = d/dt|₀ f (exp(tX) g)` as a `ℂ`-linear operator on complex
smooth functions. -/
def smoothLeftDeriv (X : GroupLieAlgebra I G) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (Derivation.complexify (vectorFieldDerivation
    ⟨mulRightInvariantVectorField X, contMDiff_mulRightInvariantVectorField_infty X⟩)).toLinearMap

@[simp]
theorem coe_smoothLeftDeriv (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(smoothLeftDeriv X f) = frameDeriv I mulRightInvariantVectorField X f :=
  funext fun g ↦ (ContMDiffSection.complexify_vectorFieldDerivation_apply_apply _ f g).trans
    (frameDeriv_apply mulRightInvariantVectorField X f g).symm

/-- Right differentiation `R_X f (g) = d/dt|₀ f (g exp(tX))` as a `ℂ`-linear operator on complex
smooth functions. -/
def smoothRightDeriv (X : GroupLieAlgebra I G) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (Derivation.complexify (vectorFieldDerivation
    ⟨mulInvariantVectorField X, contMDiff_mulInvariantVectorField_infty X⟩)).toLinearMap

@[simp]
theorem coe_smoothRightDeriv (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(smoothRightDeriv X f) = frameDeriv I mulInvariantVectorField X f :=
  funext fun g ↦ (ContMDiffSection.complexify_vectorFieldDerivation_apply_apply _ f g).trans
    (frameDeriv_apply mulInvariantVectorField X f g).symm

/-- At the identity, right differentiation along `X` is the derivative in the direction `X`. -/
theorem smoothRightDeriv_apply_one (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothRightDeriv X f 1 = mvfderiv I f 1 X := by
  rw [coe_smoothRightDeriv, frameDeriv_apply, mulInvariantVectorField_one]

/-- Right differentiation along `X` is the operator underlying the left-invariant derivation of
`1 ⊗ X`. -/
theorem coe_complexLeftInvariantDerivation_one_tmul [CompleteSpace E] (X : GroupLieAlgebra I G) :
    (Lie.complexLeftInvariantDerivation I G (1 ⊗ₜ X) :
      C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) = smoothRightDeriv X := by
  ext f x
  rw [Derivation.coeFn_coe, Lie.complexLeftInvariantDerivation_one_tmul_apply,
    coe_smoothRightDeriv, frameDeriv_apply]

/-- A set of smooth functions stable under left and right differentiation contains the iterated
derivatives `L_w R_v f` of its elements. -/
theorem exists_mem_coe_eq_invariantDeriv {S : Set C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (hL : ∀ X, ∀ f ∈ S, smoothLeftDeriv X f ∈ S) (hR : ∀ X, ∀ f ∈ S, smoothRightDeriv X f ∈ S)
    {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} (hf : f ∈ S) (w v : List (GroupLieAlgebra I G)) :
    ∃ f' ∈ S, ⇑f' = invariantDeriv w v f := by
  induction w with
  | nil =>
    induction v with
    | nil => exact ⟨f, hf, by simp⟩
    | cons X v ih =>
      obtain ⟨f', hf', h⟩ := ih
      exact ⟨_, hR X f' hf', by simp [h, invariantDeriv_def]⟩
  | cons X w ih =>
    obtain ⟨f', hf', h⟩ := ih
    exact ⟨_, hL X f' hf', by rw [coe_smoothLeftDeriv, h, invariantDeriv_cons_left]⟩

/-! ### Complex conjugation -/

/-- Left differentiation commutes with complex conjugation. -/
theorem smoothLeftDeriv_conj (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothLeftDeriv X (ContMDiffMap.conj f) = ContMDiffMap.conj (smoothLeftDeriv X f) :=
  ContMDiffMap.coe_injective <| by
    rw [coe_smoothLeftDeriv, ContMDiffMap.coe_conj_eq_conjCLE_comp,
      ContMDiffMap.coe_conj_eq_conjCLE_comp, coe_smoothLeftDeriv,
      frameDeriv_clm_comp _ X _ (f.contMDiff.mdifferentiable (by simp))]

/-- Right differentiation commutes with complex conjugation. -/
theorem smoothRightDeriv_conj (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothRightDeriv X (ContMDiffMap.conj f) = ContMDiffMap.conj (smoothRightDeriv X f) :=
  ContMDiffMap.coe_injective <| by
    rw [coe_smoothRightDeriv, ContMDiffMap.coe_conj_eq_conjCLE_comp,
      ContMDiffMap.coe_conj_eq_conjCLE_comp, coe_smoothRightDeriv,
      frameDeriv_clm_comp _ X _ (f.contMDiff.mdifferentiable (by simp))]

/-! ### Dependence on the Lie algebra element -/

/-- Left differentiation is additive in the Lie algebra element. -/
theorem smoothLeftDeriv_add (X Y : GroupLieAlgebra I G) :
    smoothLeftDeriv (X + Y) = smoothLeftDeriv (I := I) (G := G) X + smoothLeftDeriv Y :=
  LinearMap.ext fun f ↦ ContMDiffMap.coe_injective <| by
    simp [frameDeriv_mulRightInvariantVectorField_add]

/-- Left differentiation is real homogeneous in the Lie algebra element. -/
theorem smoothLeftDeriv_smul (c : ℝ) (X : GroupLieAlgebra I G) :
    smoothLeftDeriv (c • X) = c • smoothLeftDeriv (I := I) (G := G) X :=
  LinearMap.ext fun f ↦ ContMDiffMap.coe_injective <| by
    simp [frameDeriv_mulRightInvariantVectorField_smul]

/-- Right differentiation is additive in the Lie algebra element. -/
theorem smoothRightDeriv_add (X Y : GroupLieAlgebra I G) :
    smoothRightDeriv (X + Y) = smoothRightDeriv (I := I) (G := G) X + smoothRightDeriv Y :=
  LinearMap.ext fun f ↦ ContMDiffMap.coe_injective <| by
    simp [frameDeriv_mulInvariantVectorField_add]

/-- Right differentiation is real homogeneous in the Lie algebra element. -/
theorem smoothRightDeriv_smul (c : ℝ) (X : GroupLieAlgebra I G) :
    smoothRightDeriv (c • X) = c • smoothRightDeriv (I := I) (G := G) X :=
  LinearMap.ext fun f ↦ ContMDiffMap.coe_injective <| by
    simp [frameDeriv_mulInvariantVectorField_smul]

section Bracket

variable [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Left differentiation reverses brackets: `L_⁅X, Y⁆ f = L_Y (L_X f) - L_X (L_Y f)`. -/
theorem smoothLeftDeriv_lie (X Y : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothLeftDeriv ⁅X, Y⁆ f =
      smoothLeftDeriv Y (smoothLeftDeriv X f) - smoothLeftDeriv X (smoothLeftDeriv Y f) :=
  ContMDiffMap.coe_injective <| by
    simpa using frameDeriv_mulRightInvariantVectorField_lie X Y (f.contMDiff.of_le (by simp))

/-- Right differentiation respects brackets: `R_⁅X, Y⁆ f = R_X (R_Y f) - R_Y (R_X f)`. -/
theorem smoothRightDeriv_lie (X Y : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothRightDeriv ⁅X, Y⁆ f =
      smoothRightDeriv X (smoothRightDeriv Y f) - smoothRightDeriv Y (smoothRightDeriv X f) :=
  ContMDiffMap.coe_injective <| by
    simpa using frameDeriv_mulInvariantVectorField_lie X Y (f.contMDiff.of_le (by simp))

/-- Left and right differentiation commute. -/
theorem smoothLeftDeriv_smoothRightDeriv (X Y : GroupLieAlgebra I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothLeftDeriv X (smoothRightDeriv Y f) = smoothRightDeriv Y (smoothLeftDeriv X f) :=
  ContMDiffMap.coe_injective <| by
    simpa only [coe_smoothLeftDeriv, coe_smoothRightDeriv] using
      frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm X Y
        (f.contMDiff.of_le (by simp))

end Bracket

/-- On a commutative Lie group, left and right differentiation are the same operator. -/
theorem smoothLeftDeriv_eq_smoothRightDeriv [IsMulCommutative G] (X : GroupLieAlgebra I G) :
    smoothLeftDeriv (I := I) (G := G) X = smoothRightDeriv X :=
  LinearMap.ext fun f ↦ ContMDiffMap.coe_injective <| by
    simp [funext mulRightInvariantVectorField_eq_mulInvariantVectorField]

end TauCeti
