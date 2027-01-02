/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.FiniteHecke.Stage
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.GroupAction

/-!
# Finite Hecke operators on smooth automorphic forms

Let `G` be a real Lie group, `D` a topological group, for instance the archimedean and the finite
adelic points of a reductive group, and `ν` a complex-valued Haar measure on `D`. A locally constant
function `a` with compact support on `D` acts on smooth functions on `G × D` by
`R(a) f (x, t) = ∫ a(s) f (x, t s) dν(s)`. This operator commutes with the enveloping algebra, so it
preserves finiteness under the centre and the annihilator in the centre. This file restricts the
operators from the functions of uniform moderate growth to the smooth automorphic forms:

* the Hecke algebra of `D` acts on the space `smoothAutomorphicForms I H Γ`;
* on the subspaces `smoothAutomorphicStage I H Γ J N 𝔞` of fixed level, exponent and central ideal
  the operators are continuous, and they commute with the enveloping algebra and with the action of
  `G`. An operator may change the level, but not the exponent and the ideal.

For any subgroup `J` of `D` the Hecke algebra of the pair `(D, J)` acts on the stage of level `J` by
finite sums over cosets, without a measure.

## Main definitions

* `TauCeti.adelicSmoothFunctions.smoothAutomorphicFormsHeckeAction`: the action of the Hecke algebra
  of `D` on the smooth automorphic forms.
* `TauCeti.UniformGrowthStage.smoothAutomorphicStageFiniteHecke`: the operator `R(a)` as a
  continuous linear map between two stages.
* `TauCeti.UniformGrowthStage.smoothAutomorphicStageHeckeAction`: the action of the Hecke algebra of
  the pair `(D, J)` on the stage of level `J` by continuous operators.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.8 and 2.7.1.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §3.4, p. 18.
-/

public section

noncomputable section

open Asymptotics LocallyConstant Representation
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions HaarMeasureWithValues _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace adelicSmoothFunctions

variable {Γ : Subgroup (G × D)}

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul D] (ν : HaarMeasureWithValues ℂ D)
  (a : compactlySupported ℂ D ℂ) {f : adelicSmoothFunctions I G D}

/-- **The finite Hecke operators preserve smooth automorphic forms**, if `1 ≤ H` and the translates
of `H` by `D` are polynomially bounded by `H`. -/
theorem integratedAction_mem_smoothAutomorphicForms {H : G × D → ℝ} (hH : ∀ x, 1 ≤ H x)
    (hH' : ∀ t : D, HasModerateGrowth H fun x ↦ H (x * (1, t)))
    (hf : f ∈ smoothAutomorphicForms I H Γ) :
    integratedAction ν (finiteRightTranslate I G D) a f ∈ smoothAutomorphicForms I H Γ :=
  integratedAction_mem ν _ (fun t f hf ↦ by
    simpa using rightTranslate_mem_smoothAutomorphicForms hH (1, t) (hH' t) hf) a hf

end SeparatelyContinuousMul

section TopologicalGroup

variable [IsTopologicalGroup D] [T2Space D] (ν : HaarMeasureWithValues ℂ D)

variable (I Γ) in
/-- **The finite Hecke action on the smooth automorphic forms**: the Hecke algebra of `D` acts by
`R(a) f (x, t) = ∫ a(s) f (x, t s) dν(s)`, and convolution acts by composition. -/
def smoothAutomorphicFormsHeckeAction (H : GroupHeight (G × D)) :
    HeckeAlgebra ν →ₙₐ[ℂ]
      Module.End ℂ (smoothAutomorphicFormsSubrepresentation I H Γ).toSubmodule :=
  integratedActionHom ν
    ((smoothAutomorphicFormsSubrepresentation I H Γ).toRepresentation.comp (MonoidHom.inr G D))

@[simp]
theorem coe_smoothAutomorphicFormsHeckeAction_apply (H : GroupHeight (G × D)) (b : HeckeAlgebra ν)
    (f : (smoothAutomorphicFormsSubrepresentation I H Γ).toSubmodule) :
    (smoothAutomorphicFormsHeckeAction I Γ ν H b f : adelicSmoothFunctions I G D) =
      integratedAction ν (finiteRightTranslate I G D) b.toCompactlySupported f := by
  rw [smoothAutomorphicFormsHeckeAction, integratedActionHom_apply]
  simpa only [LinearMap.toIntertwiningMap, Submodule.subtype_apply] using
    map_integratedAction ν _ (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (smoothAutomorphicFormsSubrepresentation I H Γ).toSubmodule.subtype fun t f ↦ by simp) _ f

end TopologicalGroup

end adelicSmoothFunctions

namespace UniformGrowthStage

variable {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)} {J K : OpenSubgroup D}
  {J' K' : Subgroup D} {N N' : ℝ} {a b : compactlySupported ℂ D ℂ} {𝔞 𝔟 : Ideal (Subalgebra.center ℂ
    (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}

/-! ### The Hecke algebra of a pair -/

section HeckeAlgebra

variable [ContinuousConstSMul (ConjAct D) D]

/-- The action of the Hecke algebra of `(D, J')` preserves the annihilator in the centre. -/
theorem heckeAction_mem_smoothAutomorphicStage (b : J'.HeckeFunctionAlgebra ℂ)
    {f : UniformGrowthStage I H Γ J' N} (hf : f ∈ smoothAutomorphicStage I H Γ J' N 𝔞) :
    heckeAction I H Γ J' N b f ∈ smoothAutomorphicStage I H Γ J' N 𝔞 :=
  mem_smoothAutomorphicStage.2 fun z hz ↦ by
    rw [← heckeAction_representation, mem_smoothAutomorphicStage.1 hf z hz, map_zero]

variable (I H Γ J' N 𝔞) in
/-- **The Hecke algebra of `(D, J')` acts continuously on the smooth automorphic forms** of level
`J'` and exponent `N` annihilated by `𝔞`. -/
def smoothAutomorphicStageHeckeAction : J'.HeckeFunctionAlgebra ℂ →ₐ[ℂ]
    (smoothAutomorphicStage I H Γ J' N 𝔞 →L[ℂ] smoothAutomorphicStage I H Γ J' N 𝔞) where
  toFun b := (heckeAction I H Γ J' N b).restrict
    fun _ ↦ heckeAction_mem_smoothAutomorphicStage b
  map_one' := by ext; simp
  map_mul' b c := by ext; simp
  map_zero' := by ext; simp
  map_add' b c := by ext; simp
  commutes' c := by ext; simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem coe_smoothAutomorphicStageHeckeAction (b : J'.HeckeFunctionAlgebra ℂ)
    (f : smoothAutomorphicStage I H Γ J' N 𝔞) :
    (smoothAutomorphicStageHeckeAction I H Γ J' N 𝔞 b f : UniformGrowthStage I H Γ J' N) =
      heckeAction I H Γ J' N b f :=
  (rfl)

/-- The action of the Hecke algebra of `(D, J')` commutes with the enveloping algebra. -/
theorem smoothAutomorphicStageHeckeAction_representation (b : J'.HeckeFunctionAlgebra ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : smoothAutomorphicStage I H Γ J' N 𝔞) :
    smoothAutomorphicStageHeckeAction I H Γ J' N 𝔞 b
        (smoothAutomorphicStageRepresentation I H Γ J' N 𝔞 u f) =
      smoothAutomorphicStageRepresentation I H Γ J' N 𝔞 u
        (smoothAutomorphicStageHeckeAction I H Γ J' N 𝔞 b f) :=
  Subtype.ext <| by simp only [coe_smoothAutomorphicStageHeckeAction,
    coe_smoothAutomorphicStageRepresentation, heckeAction_representation]

/-- The action of the Hecke algebra of `(D, J')` commutes with the archimedean group. -/
theorem smoothAutomorphicStageHeckeAction_contRepresentation
    (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞) (b : J'.HeckeFunctionAlgebra ℂ) (g : G)
    (f : smoothAutomorphicStage I H Γ J' N 𝔞) :
    smoothAutomorphicStageHeckeAction I H Γ J' N 𝔞 b
        (smoothAutomorphicStageContRepresentation H Γ J' N h𝔞 g f) =
      smoothAutomorphicStageContRepresentation H Γ J' N h𝔞 g
        (smoothAutomorphicStageHeckeAction I H Γ J' N 𝔞 b f) :=
  Subtype.ext <| by
    simp only [coe_smoothAutomorphicStageHeckeAction,
      coe_smoothAutomorphicStageContRepresentation, contRepresentation_apply]
    exact heckeAction_rightTranslate b g f.val

/-- The action of the Hecke algebra commutes with the inclusions which shrink the group `Γ` and the
ideal and enlarge the growth condition. -/
theorem smoothAutomorphicStageHeckeAction_inclusion (b : J'.HeckeFunctionAlgebra ℂ) (hΓ : Γ' ≤ Γ)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (h𝔞𝔟 : 𝔟 ≤ 𝔞)
    (f : smoothAutomorphicStage I H Γ J' N 𝔞) :
    smoothAutomorphicStageHeckeAction I H' Γ' J' N' 𝔟 b
        (smoothAutomorphicStageInclusion hΓ le_rfl h h𝔞𝔟 f) =
      smoothAutomorphicStageInclusion hΓ le_rfl h h𝔞𝔟
        (smoothAutomorphicStageHeckeAction I H Γ J' N 𝔞 b f) :=
  Subtype.ext <| by simp only [coe_smoothAutomorphicStageHeckeAction,
    coe_smoothAutomorphicStageInclusion, heckeAction_inclusion]

end HeckeAlgebra

/-! ### The operators of test functions -/

section TestFunction

variable [T2Space D] [SeparatelyContinuousMul D] (ν : HaarMeasureWithValues ℂ D)
  (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a)

/-- The finite Hecke operators preserve the annihilator in the centre. -/
theorem finiteHecke_mem_smoothAutomorphicStage {f : UniformGrowthStage I H Γ J.toSubgroup N}
    (hf : f ∈ smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞) :
    finiteHecke ν ha f ∈ smoothAutomorphicStage I H Γ J' N 𝔞 :=
  mem_smoothAutomorphicStage.2 fun z hz ↦ by
    rw [← finiteHecke_representation, mem_smoothAutomorphicStage.1 hf z hz, map_zero]

/-- **The finite Hecke operator `R(a)` on smooth automorphic forms**, a continuous linear map from
the stage of the open level `J` to that of a level `J'` which fixes `a` under left translation. The
exponent and the central ideal do not change. -/
def smoothAutomorphicStageFiniteHecke :
    smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞 →L[ℂ] smoothAutomorphicStage I H Γ J' N 𝔞 :=
  (finiteHecke ν ha).restrict fun _ ↦ finiteHecke_mem_smoothAutomorphicStage ν ha

@[simp]
theorem coe_smoothAutomorphicStageFiniteHecke
    (f : smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞) :
    (smoothAutomorphicStageFiniteHecke ν ha f : UniformGrowthStage I H Γ J' N) =
      finiteHecke ν ha f.val :=
  (rfl)

/-- The finite Hecke operators commute with the enveloping algebra. -/
theorem smoothAutomorphicStageFiniteHecke_representation
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞) :
    smoothAutomorphicStageFiniteHecke ν ha
        (smoothAutomorphicStageRepresentation I H Γ J.toSubgroup N 𝔞 u f) =
      smoothAutomorphicStageRepresentation I H Γ J' N 𝔞 u
        (smoothAutomorphicStageFiniteHecke ν ha f) :=
  Subtype.ext <| by simp only [coe_smoothAutomorphicStageFiniteHecke,
    coe_smoothAutomorphicStageRepresentation, finiteHecke_representation]

/-- The finite Hecke operators commute with the archimedean group. -/
theorem smoothAutomorphicStageFiniteHecke_contRepresentation
    (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞) (g : G)
    (f : smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞) :
    smoothAutomorphicStageFiniteHecke ν ha
        (smoothAutomorphicStageContRepresentation H Γ J.toSubgroup N h𝔞 g f) =
      smoothAutomorphicStageContRepresentation H Γ J' N h𝔞 g
        (smoothAutomorphicStageFiniteHecke ν ha f) :=
  Subtype.ext <| by
    simp only [coe_smoothAutomorphicStageFiniteHecke,
      coe_smoothAutomorphicStageContRepresentation, contRepresentation_apply]
    exact finiteHecke_rightTranslate ν ha g f.val

/-- The finite Hecke operators commute with the inclusions which shrink the level, the group `Γ` and
the ideal and enlarge the growth condition. -/
theorem smoothAutomorphicStageFiniteHecke_inclusion (hΓ : Γ' ≤ Γ) (hJ : K ≤ J) (hK : K' ≤ J')
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (h𝔞𝔟 : 𝔟 ≤ 𝔞)
    (f : smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞) :
    smoothAutomorphicStageFiniteHecke ν (hK.trans ha)
        (smoothAutomorphicStageInclusion hΓ (OpenSubgroup.toSubgroup_le.2 hJ) h h𝔞𝔟 f) =
      smoothAutomorphicStageInclusion hΓ hK h h𝔞𝔟 (smoothAutomorphicStageFiniteHecke ν ha f) :=
  Subtype.ext <| by
    simp only [coe_smoothAutomorphicStageFiniteHecke, coe_smoothAutomorphicStageInclusion]
    exact finiteHecke_inclusion ν ha hΓ hJ hK h f.val

end TestFunction

/-- **Finite Hecke operators on smooth automorphic forms compose by convolution**:
`R(a) R(b) = R(a ⋆ b)`. -/
theorem smoothAutomorphicStageFiniteHecke_finiteHecke [T2Space D] [IsTopologicalGroup D]
    (ν : HaarMeasureWithValues ℂ D) (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a)
    (hb : K.toSubgroup ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer b)
    (f : smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞) :
    smoothAutomorphicStageFiniteHecke ν ha (smoothAutomorphicStageFiniteHecke ν hb f) =
      smoothAutomorphicStageFiniteHecke ν (ν.le_stabilizer_convolution ha b) f :=
  Subtype.ext <| by simp only [coe_smoothAutomorphicStageFiniteHecke, finiteHecke_finiteHecke]

/-- **The finite Hecke operator of a Hecke function.** For a compact open subgroup `J`, the test
function of a Hecke function `b` acts on the stage by `ν(J)` times the action of `b`. -/
theorem smoothAutomorphicStageFiniteHecke_toCompactlySupported [T2Space D] [IsTopologicalGroup D]
    (ν : HaarMeasureWithValues ℂ D) (hJ : IsCompact (J : Set D))
    (b : J.toSubgroup.HeckeFunctionAlgebra ℂ) :
    smoothAutomorphicStageFiniteHecke ν (b.le_stabilizer_toCompactlySupported J hJ) =
      ν (J.toCompactOpens hJ) • smoothAutomorphicStageHeckeAction I H Γ J.toSubgroup N 𝔞 b :=
  ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
    rw [coe_smoothAutomorphicStageFiniteHecke, finiteHecke_toCompactlySupported, smul_apply,
      smul_apply, Submodule.coe_smul, coe_smoothAutomorphicStageHeckeAction]

end UniformGrowthStage

end TauCeti
