/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Occurrence
public import TauCeti.RepresentationTheory.GKModule.Compatible.Constructions

/-!
# Differentiating the compact action on automorphic representations

On any stable family of forms, differentiating the compact action gives the
restriction of the Lie algebra action. Evaluation at adelic points separates
the functions, so it suffices to differentiate the smooth archimedean slices.
The compatibility descends to every automorphic subquotient.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

local notation "V" => (adelicSmoothFunctions I G D)

variable {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ}

open GKModule

open _root_.Manifold

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' K]

variable (I K J) in
/-- The differential of the subgroup inclusion followed by complexification. -/
def compactDifferential : GroupLieAlgebra J K →ₗ[ℝ] (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
  (TensorProduct.mk ℝ ℂ _ 1).comp (K.subtype.groupLieAlgebraMap J I).toLinearMap

@[simp]
theorem compactDifferential_apply (X : GroupLieAlgebra J K) :
    compactDifferential I K J X = (1 : ℂ) ⊗ₜ[ℝ] K.subtype.groupLieAlgebraMap J I X :=
  (rfl)

variable [CompleteSpace E] [LieGroup I ∞ G]

namespace StableForms

variable (A : StableForms I Γ K height)

private def evaluation (p : G × D) : Module.Dual ℂ A.W :=
  ((LinearMap.proj p).comp (adelicSmoothFunctions I G D).val.toLinearMap).comp
    A.W.toSubmodule.subtype

private theorem evaluation_orbit (p : G × D) (v : A.W) :
    (fun k ↦ A.evaluation p (A.atInfinity.ρ k v)) =
      slice I G p.2 v.val ∘ (p.1 * ·) ∘ (K.subtype : K → G) := by
  funext k
  -- Evaluate the restricted action and the composite at k.
  change (A.atInfinity.ρ k v).val.val p = slice I G p.2 v.val (p.1 * k.val)
  rw [atInfinity_apply_coe, rightTranslate_apply, slice_apply, mul_one]

/-- On a stable family of forms the compact action differentiates to the Lie action. -/
theorem isCompatible (hK : ContMDiff J I ∞ (K.subtype : K → G)) :
    A.atInfinity.IsCompatible (compactDifferential I K J) := by
  apply IsCompatible.of_separating (S := Set.range A.evaluation)
  · intro v hv
    by_contra! h
    apply hv
    exact Subtype.ext (Subtype.ext (funext fun p ↦ h _ ⟨p, rfl⟩))
  · rintro _ ⟨p, rfl⟩ v
    rw [evaluation_orbit]
    exact (slice I G p.2 v.val).contMDiff.comp (contMDiff_const.mul hK)
  · rintro _ ⟨p, rfl⟩ v X
    rw [evaluation_orbit]
    -- Evaluation on W restricts point evaluation. The bracket on W restricts the derived action.
    change mvfderiv J (slice I G p.2 v.val ∘ (p.1 * ·) ∘ (K.subtype : K → G)) 1 X =
      (⁅(1 : ℂ) ⊗ₜ[ℝ] (K.subtype.groupLieAlgebraMap J I X), v.val⁆ : V).val (p.1, p.2)
    rw [lie_eq_derivedAction, derivedAction_one_tmul_apply,
      mvfderiv_comp_apply_of_eq (1 : K)
        ((slice I G p.2 v.val).contMDiff.mdifferentiableAt (by simp))
        ((mdifferentiableAt_mul_left (a := p.1)).comp (1 : K) (hK.mdifferentiableAt (by simp)))
        (show p.1 * ↑(1 : K) = p.1 by simp),
      mfderiv_comp_apply (1 : K) (mdifferentiableAt_mul_left (a := p.1))
        (hK.mdifferentiableAt (by simp)), MonoidHom.groupLieAlgebraMap_apply]
    rfl

end StableForms

variable {N : Type*} [AddCommGroup N] [Module ℂ N]
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  {M : GKModule (k := ℂ) (𝔤 := (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (K := K)
    ((Lie.complexAd I G).comp K.subtype) N}
  {B : M.CommutingAction D}

/-- In an automorphic representation the two actions at infinity are compatible. -/
theorem IsAutomorphicRepresentation.isCompatible (h : IsAutomorphicRepresentation I Γ K height B)
    (hK : ContMDiff J I ∞ (K.subtype : K → G)) :
    M.IsCompatible (compactDifferential I K J) := by
  obtain ⟨_, _, A, q, _, hq⟩ := (isAutomorphicRepresentation_iff_quotient B).mp h
  exact (A.isCompatible hK).of_surjective q hq

end TauCeti.adelicSmoothFunctions
