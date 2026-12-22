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
vector field. The construction uses the canonical complexification of real
derivations and does not require the Lie group to be finite dimensional.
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

/-- A real tangent vector acts by directional differentiation along its
left-invariant vector field. -/
@[simp]
theorem complexLeftInvariantDerivation_one_tmul_apply (X : GroupLieAlgebra I G)
    (a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    complexLeftInvariantDerivation I G (1 ⊗ₜ[ℝ] X) a x =
      mvfderiv I a x (mulInvariantVectorField X x) := by
  rw [complexLeftInvariantDerivation_apply, LieHom.baseChange_tmul,
    Derivation.complexifyEquiv_tmul, one_smul, tangentToDerivationLieHom_apply]
  apply Complex.ext <;>
    simp [LeftInvariantDerivation.coe_derivation, ContMDiffMap.mvfderiv_re a (by simp) x,
      ContMDiffMap.mvfderiv_im a (by simp) x]

end TauCeti.Lie
