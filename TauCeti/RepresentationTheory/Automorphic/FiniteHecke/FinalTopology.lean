/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.FiniteHecke.Stage
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.FinalTopology.Operations

/-!
# Finite Hecke operators on the space of functions of uniform moderate growth

Let `G` be a real Lie group, `D` a Hausdorff topological group, for instance the archimedean and the
finite adelic points of a reductive group, `H` a height on `G × D`, `Γ` a subgroup of `G × D` and
`ν` a complex-valued Haar measure on `D`. The space `UniformModerateGrowth I H Γ` of left
`Γ`-invariant functions of uniform moderate growth carries the locally convex final topology of its
stages, the spaces of functions with a fixed open level and a fixed exponent. This file proves that
the finite Hecke operators `R(a) f (x, t) = ∫ a(s) f (x, t s) dν(s)`, for `a` locally constant with
compact support on `D`, are continuous on it. So the Hecke algebra of `D` acts on it by continuous
operators, which commute with the enveloping algebra and with right translation by `G`.

On a stage, `R(a)` takes values in the stage of a level which fixes `a`, in general a different one.
On the whole space source and target of `R(a)` agree, so the operators can be composed without
keeping track of levels.

## Main definitions

* `TauCeti.UniformModerateGrowth.finiteHecke ν`: the continuous operators `R(a)`, linear in `a`.
* `TauCeti.UniformModerateGrowth.finiteHeckeAction ν`: the action of the Hecke algebra of `D`, a
  homomorphism of non-unital algebras to the continuous operators.

## Main results

* `TauCeti.UniformModerateGrowth.finiteHecke_representation`,
  `TauCeti.UniformModerateGrowth.finiteHecke_contRepresentation`,
  `TauCeti.UniformModerateGrowth.finiteHecke_inclusion`: the operators commute with the enveloping
  algebra, with right translation by `G`, and with the inclusions for a smaller group and a larger
  height.
* `TauCeti.UniformModerateGrowth.finiteHecke_normalizedIndicator_eq_self_iff`: `R(e_J)` fixes
  exactly the functions of level `J`, for a compact open subgroup `J` of invertible measure.

## References

* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §3.4, p. 18.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, p. 18.
-/

public section

noncomputable section

open Asymptotics LocallyConstant Representation
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.UniformModerateGrowth

open adelicSmoothFunctions HaarMeasureWithValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [T2Space D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable [IsTopologicalGroup D] (ν : HaarMeasureWithValues ℂ D)

/-- The operator `R(a)`, from which `finiteHecke` is defined. -/
private def heckeCLM (a : compactlySupported ℂ D ℂ) :
    UniformModerateGrowth I H Γ →L[ℂ] UniformModerateGrowth I H Γ :=
  codRestrictL (integratedAction ν (finiteRightTranslate I G D) a ∘ₗ toSmooth I H Γ) fun _ N ↦
    ⟨⟨_, IsSmooth.isOpen_stabilizer (ρ := compactlySupportedRep ℂ D D ℂ) a⟩, N,
      UniformGrowthStage.finiteHecke ν le_rfl, by simp⟩

private theorem toSmooth_heckeCLM (a : compactlySupported ℂ D ℂ)
    (f : UniformModerateGrowth I H Γ) :
    toSmooth I H Γ (heckeCLM ν a f) =
      integratedAction ν (finiteRightTranslate I G D) a (toSmooth I H Γ f) := by
  simp [heckeCLM]

/-- **The finite Hecke operators** `R(a)`, for `a` locally constant with compact support, as
continuous operators on the space of functions of uniform moderate growth. -/
def finiteHecke : compactlySupported ℂ D ℂ →ₗ[ℂ]
    UniformModerateGrowth I H Γ →L[ℂ] UniformModerateGrowth I H Γ where
  toFun := heckeCLM ν
  map_add' a b := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_heckeCLM]
  map_smul' c a := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_heckeCLM]

@[simp]
theorem toSmooth_finiteHecke (a : compactlySupported ℂ D ℂ) (f : UniformModerateGrowth I H Γ) :
    toSmooth I H Γ (finiteHecke ν a f) =
      integratedAction ν (finiteRightTranslate I G D) a (toSmooth I H Γ f) :=
  toSmooth_heckeCLM ν a f

/-- On the stages the finite Hecke operators are those of the stages. -/
theorem finiteHecke_ofStage {J J' : OpenSubgroup D} {N : ℝ} {a : compactlySupported ℂ D ℂ}
    (ha : J'.toSubgroup ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a)
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    finiteHecke ν a (ofStage I H Γ J N f) =
      ofStage I H Γ J' N (UniformGrowthStage.finiteHecke ν ha f) :=
  ext <| by simp

/-- The finite Hecke operators commute with the enveloping algebra. -/
theorem finiteHecke_representation (a : compactlySupported ℂ D ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformModerateGrowth I H Γ) :
    finiteHecke ν a (UniformModerateGrowth.representation I H Γ u f) =
      UniformModerateGrowth.representation I H Γ u (finiteHecke ν a f) :=
  ext <| by simp [integratedAction_representation]

/-- The finite Hecke operators commute with right translation by the archimedean group. -/
theorem finiteHecke_contRepresentation (a : compactlySupported ℂ D ℂ) (g : G)
    (f : UniformModerateGrowth I H Γ) :
    finiteHecke ν a (contRepresentation I H Γ (g, 1) f) =
      contRepresentation I H Γ (g, 1) (finiteHecke ν a f) :=
  ext <| by
    rw [toSmooth_finiteHecke, toSmooth_contRepresentation, toSmooth_contRepresentation,
      toSmooth_finiteHecke, integratedAction_rightTranslate]

/-- The finite Hecke operators commute with the inclusions for a smaller group and a larger
height. -/
theorem finiteHecke_inclusion (a : compactlySupported ℂ D ℂ) (hΓ : Γ' ≤ Γ)
    (h : HasModerateGrowth H' H) (f : UniformModerateGrowth I H Γ) :
    finiteHecke ν a (inclusion hΓ h f) = inclusion hΓ h (finiteHecke ν a f) :=
  ext <| by simp

/-- **Finite Hecke operators compose by convolution**: `R(a) R(b) = R(a ⋆ b)`. -/
theorem finiteHecke_finiteHecke (a b : compactlySupported ℂ D ℂ)
    (f : UniformModerateGrowth I H Γ) :
    finiteHecke ν a (finiteHecke ν b f) = finiteHecke ν (ν.convolution a b) f :=
  ext <| by simp [integratedAction_convolution]

variable (I H Γ) in
/-- **The Hecke algebra of `D` acts by continuous operators** on the space of functions of uniform
moderate growth, by `R(a) f (x, t) = ∫ a(s) f (x, t s) dν(s)`. On the underlying smooth functions
this is `TauCeti.adelicSmoothFunctions.finiteHeckeAction`. -/
def finiteHeckeAction : HeckeAlgebra ν →ₙₐ[ℂ]
    (UniformModerateGrowth I H Γ →L[ℂ] UniformModerateGrowth I H Γ) where
  toFun b := finiteHecke ν b.toCompactlySupported
  map_smul' c b := by simp
  map_zero' := by simp
  map_add' b c := by simp
  map_mul' b c := ContinuousLinearMap.ext fun f ↦ by
    simp [finiteHecke_finiteHecke, HeckeAlgebra.toCompactlySupported_mul]

@[simp]
theorem finiteHeckeAction_apply (b : HeckeAlgebra ν) :
    finiteHeckeAction I H Γ ν b = finiteHecke ν b.toCompactlySupported :=
  (rfl)

/-- For a compact open subgroup `J` of invertible measure, the operator of the normalized indicator
`e_J` fixes exactly the functions of level `J`. -/
theorem finiteHecke_normalizedIndicator_eq_self_iff {J : OpenSubgroup D}
    (hJ : IsCompact (J : Set D)) (h : IsUnit (ν (J.toCompactOpens hJ)))
    {f : UniformModerateGrowth I H Γ} :
    finiteHecke ν (HeckeAlgebra.normalizedIndicator ν J hJ h).toCompactlySupported f = f ↔
      (toSmooth I H Γ f).val ∈ level I G J.toSubgroup := by
  rw [← integratedAction_normalizedIndicator_eq_self_iff_mem_level ν hJ h, ← toSmooth_finiteHecke]
  exact toSmooth_injective.eq_iff.symm

end TauCeti.UniformModerateGrowth
