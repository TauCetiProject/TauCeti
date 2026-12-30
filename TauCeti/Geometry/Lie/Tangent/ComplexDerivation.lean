/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation

/-!
# Left-invariant derivations on complex-valued smooth functions

The complexification of the tangent Lie algebra acts on complex-valued smooth
functions by derivations. For a real tangent vector at the identity, this
action differentiates the function along the corresponding left-invariant
vector field. We extend scalars in `TauCeti.Lie.tangentToDerivationLieHom` and apply
`Derivation.complexifyEquiv` to complexify the real derivations. The theorem
`Derivation.complexifyEquiv_lie` gives compatibility with brackets. This works
also for infinite-dimensional Lie groups.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold VectorField

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (I G) in
/-- The complexified tangent Lie algebra acts by left-invariant derivations
on complex-valued smooth functions. -/
def complexLeftInvariantDerivation : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆
    Derivation ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  __ := Derivation.complexifyEquiv.toLinearMap.comp
    ((tangentToDerivationLieHom I G).baseChange ℂ).toLinearMap
  map_lie' {X Y} :=
    (congrArg Derivation.complexifyEquiv
      (((tangentToDerivationLieHom I G).baseChange ℂ).map_lie X Y)).trans
        (Derivation.complexifyEquiv_lie _ _)

theorem complexLeftInvariantDerivation_apply (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    complexLeftInvariantDerivation I G X =
      Derivation.complexifyEquiv ((tangentToDerivationLieHom I G).baseChange ℂ X) := by
  rfl

/-- A real tangent vector acts by the complexification of its left-invariant derivation. -/
theorem complexLeftInvariantDerivation_one_tmul (X : GroupLieAlgebra I G) :
    complexLeftInvariantDerivation I G (1 ⊗ₜ[ℝ] X) =
      Derivation.complexify (tangentToLeftInvariantDerivation X).toDerivation := by
  rw [complexLeftInvariantDerivation_apply, LieHom.baseChange_tmul,
    Derivation.complexifyEquiv_tmul, one_smul, tangentToDerivationLieHom_apply]

/-- A real tangent vector acts by directional differentiation along its
left-invariant vector field. -/
@[simp]
theorem complexLeftInvariantDerivation_one_tmul_apply (X : GroupLieAlgebra I G)
    (a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    complexLeftInvariantDerivation I G (1 ⊗ₜ[ℝ] X) a x =
      mvfderiv I a x (mulInvariantVectorField X x) := by
  rw [complexLeftInvariantDerivation_one_tmul]
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯ :=
    ⟨mulInvariantVectorField X, contMDiff_mulInvariantVectorField_infty X⟩
  have h : (tangentToLeftInvariantDerivation X).toDerivation =
      vectorFieldDerivation Y := by
    ext b y
    simp only [LeftInvariantDerivation.coe_derivation, tangentToLeftInvariantDerivation_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply, Y, ContMDiffSection.coeFn_mk]
  rw [h]
  exact ContMDiffSection.complexify_vectorFieldDerivation_apply_apply Y a x

end TauCeti.Lie
