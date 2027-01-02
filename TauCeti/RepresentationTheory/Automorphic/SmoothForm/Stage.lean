/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Basic
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Operations
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet

/-!
# Smooth automorphic forms with fixed level, exponent and central ideal

Let `G` be the archimedean group, `D` the group of finite adelic points, `H` a height on `G × D` and
`Γ` a subgroup of `G × D`. For a level `J`, an exponent `N` and an ideal `𝔞` of the centre `Z` of
the enveloping algebra, the functions in the space `UniformGrowthStage I H Γ J N` which are
annihilated by `𝔞` form a closed subspace `smoothAutomorphicStage I H Γ J N 𝔞`. For open `J` it is a
Fréchet space, and it is stable under the enveloping algebra. Right translation by `y` maps it to
the stage for the level `y_f J y_f⁻¹` and the ideal `Ad(y∞) 𝔞`.

The space of smooth automorphic forms is the union of these stages, for open `J`, real `N` and
ideals `𝔞` of finite codimension
(`TauCeti.adelicSmoothFunctions.mem_smoothAutomorphicForms_iff_exists_stage`). The topology is only
considered on the stages, not on the union over all ideals.

## Main definitions

* `TauCeti.UniformGrowthStage.smoothAutomorphicStage I H Γ J N 𝔞`: the subspace annihilated by `𝔞`.
* `TauCeti.UniformGrowthStage.smoothAutomorphicStageInclusion`: the continuous inclusion for a
  smaller level, a smaller group `Γ`, a larger weight and a smaller ideal.
* `TauCeti.UniformGrowthStage.smoothAutomorphicStageRepresentation`: the action of the enveloping
  algebra on the stage by continuous operators.
* `TauCeti.UniformGrowthStage.smoothAutomorphicStageRightTranslate`: right translation, a continuous
  linear map to the stage of the conjugate level and the transported ideal.

## Main results

* `TauCeti.UniformGrowthStage.isClosed_smoothAutomorphicStage`,
  `TauCeti.UniformGrowthStage.completeSpace_smoothAutomorphicStage`: the stages are closed and,
  for open level, complete.
* `TauCeti.UniformGrowthStage.representation_mem_smoothAutomorphicStage`,
  `TauCeti.UniformGrowthStage.rightTranslate_mem_smoothAutomorphicStage`: stability under the
  enveloping algebra, and the effect of right translation.
* `TauCeti.UniformGrowthStage.toSmooth_mem_smoothAutomorphicForms`: if `𝔞` has finite codimension,
  the elements of the stage are smooth automorphic forms.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1, p. 23.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  arXiv:0812.1684v3, Theorem 10.6, p. 45.
-/

public section

noncomputable section

open Asymptotics Function
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)} {J J' : Subgroup D} {N N' : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔞 𝔟 : Ideal (Subalgebra.center ℂ
  (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}

namespace UniformGrowthStage

variable (I H Γ J N 𝔞) in
/-- The smooth automorphic forms of level `J` and exponent `N` annihilated by the ideal `𝔞` of the
centre of the enveloping algebra, as a subspace of the space `UniformGrowthStage I H Γ J N`. Its
elements are smooth automorphic forms if `𝔞` has finite codimension. -/
def smoothAutomorphicStage : Submodule ℂ (UniformGrowthStage I H Γ J N) :=
  ⨅ z ∈ 𝔞, (UniformGrowthStage.representation I H Γ J N z.val).ker

@[simp]
theorem mem_smoothAutomorphicStage {f : UniformGrowthStage I H Γ J N} :
    f ∈ smoothAutomorphicStage I H Γ J N 𝔞 ↔
      ∀ z ∈ 𝔞, UniformGrowthStage.representation I H Γ J N z.val f = 0 := by
  simp [smoothAutomorphicStage]

/-- Membership in the stage in terms of the underlying smooth function. -/
theorem mem_smoothAutomorphicStage_iff_centralAction {f : UniformGrowthStage I H Γ J N} :
    f ∈ smoothAutomorphicStage I H Γ J N 𝔞 ↔
      ∀ z ∈ 𝔞, centralAction ℂ _ (adelicSmoothFunctions I G D) z (toSmooth I H Γ J N f) = 0 := by
  simp only [mem_smoothAutomorphicStage, centralAction_apply, ← toSmooth_representation,
    map_eq_zero_iff _ toSmooth_injective]

variable (I H Γ J N) in
/-- A smaller ideal of the centre defines a larger stage. -/
theorem smoothAutomorphicStage_antitone : Antitone (smoothAutomorphicStage I H Γ J N) :=
  fun _ _ h _ hf ↦ mem_smoothAutomorphicStage.2 fun z hz ↦ mem_smoothAutomorphicStage.1 hf z (h hz)

/-! ### Topology -/

/-- **The stage is closed** in the space of functions of uniform moderate growth with fixed level
and exponent. -/
theorem isClosed_smoothAutomorphicStage :
    IsClosed (smoothAutomorphicStage I H Γ J N 𝔞 : Set (UniformGrowthStage I H Γ J N)) := by
  simp only [smoothAutomorphicStage, Submodule.coe_iInf]
  exact isClosed_biInter fun z _ ↦ ContinuousLinearMap.isClosed_ker _

/-- **The stage is complete** if the level is open. Its topology is locally convex and metrizable,
as a subspace of `UniformGrowthStage I H Γ J N`, so it is a Fréchet space. -/
theorem completeSpace_smoothAutomorphicStage [FiniteDimensional ℝ E] [I.Boundaryless]
    (hJ : IsOpen (J : Set D)) : CompleteSpace (smoothAutomorphicStage I H Γ J N 𝔞) := by
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) hJ
  exact isClosed_smoothAutomorphicStage.completeSpace_coe

/-- The stage is locally convex, also as a real vector space. -/
instance instLocallyConvexSpaceSmoothAutomorphicStage :
    LocallyConvexSpace ℝ (smoothAutomorphicStage I H Γ J N 𝔞) :=
  .induced ((smoothAutomorphicStage I H Γ J N 𝔞).subtype.restrictScalars ℝ)

/-! ### Inclusions -/

theorem inclusion_mem_smoothAutomorphicStage (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (h𝔞 : 𝔟 ≤ 𝔞)
    {f : UniformGrowthStage I H Γ J N} (hf : f ∈ smoothAutomorphicStage I H Γ J N 𝔞) :
    inclusion hΓ hJ h f ∈ smoothAutomorphicStage I H' Γ' J' N' 𝔟 := by
  rw [mem_smoothAutomorphicStage_iff_centralAction] at hf ⊢
  simpa only [toSmooth_inclusion] using fun z hz ↦ hf z (h𝔞 hz)

/-- **The continuous inclusion of the stages** for a smaller level, a smaller group `Γ`, a weight
which is larger up to a constant factor, and a smaller ideal of the centre. -/
def smoothAutomorphicStageInclusion (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (h𝔞 : 𝔟 ≤ 𝔞) :
    smoothAutomorphicStage I H Γ J N 𝔞 →L[ℂ] smoothAutomorphicStage I H' Γ' J' N' 𝔟 :=
  (inclusion hΓ hJ h).restrict fun _ ↦ inclusion_mem_smoothAutomorphicStage hΓ hJ h h𝔞

@[simp]
theorem coe_smoothAutomorphicStageInclusion (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (h𝔞 : 𝔟 ≤ 𝔞)
    (f : smoothAutomorphicStage I H Γ J N 𝔞) :
    (smoothAutomorphicStageInclusion hΓ hJ h h𝔞 f : UniformGrowthStage I H' Γ' J' N') =
      inclusion hΓ hJ h f :=
  (rfl)

theorem smoothAutomorphicStageInclusion_injective (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (h𝔞 : 𝔟 ≤ 𝔞) :
    Injective (smoothAutomorphicStageInclusion (I := I) hΓ hJ h h𝔞) := fun f g hfg ↦
  Subtype.ext <| inclusion_injective hΓ hJ h <| by simpa using congrArg Subtype.val hfg

/-! ### The derived action and right translation -/

/-- The enveloping algebra preserves the stage. -/
theorem representation_mem_smoothAutomorphicStage {f : UniformGrowthStage I H Γ J N}
    (hf : f ∈ smoothAutomorphicStage I H Γ J N 𝔞)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    UniformGrowthStage.representation I H Γ J N u f ∈ smoothAutomorphicStage I H Γ J N 𝔞 :=
  mem_smoothAutomorphicStage_iff_centralAction.2 fun z hz ↦ by
    rw [toSmooth_representation, centralAction_representation,
      mem_smoothAutomorphicStage_iff_centralAction.1 hf z hz, map_zero]

variable (I H Γ J N 𝔞) in
/-- **The derived action on the stage**: the enveloping algebra acts by continuous operators, the
restrictions of `TauCeti.UniformGrowthStage.representation`. -/
def smoothAutomorphicStageRepresentation :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
      (smoothAutomorphicStage I H Γ J N 𝔞 →L[ℂ] smoothAutomorphicStage I H Γ J N 𝔞) where
  toFun u := (UniformGrowthStage.representation I H Γ J N u).restrict
    fun _ hf ↦ representation_mem_smoothAutomorphicStage hf u
  map_one' := by ext; simp
  map_mul' u v := by ext; simp
  map_zero' := by ext; simp
  map_add' u v := by ext; simp
  commutes' c := by ext; simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem coe_smoothAutomorphicStageRepresentation
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : smoothAutomorphicStage I H Γ J N 𝔞) :
    (smoothAutomorphicStageRepresentation I H Γ J N 𝔞 u f : UniformGrowthStage I H Γ J N) =
      UniformGrowthStage.representation I H Γ J N u f :=
  (rfl)

/-- **Right translation by `y`** maps the stage for the ideal `𝔞` to the stage of the conjugate
level for the ideal `Ad(y∞) 𝔞`. -/
theorem rightTranslate_mem_smoothAutomorphicStage [ContinuousConstSMul (ConjAct D) D] (y : G × D)
    {f : UniformGrowthStage I H Γ J N} (hf : f ∈ smoothAutomorphicStage I H Γ J N 𝔞) :
    UniformGrowthStage.rightTranslate y f ∈ smoothAutomorphicStage I H Γ (MulAut.conj y.2 • J) N
      (𝔞.map (Lie.centerAd I G y.1)) := by
  rw [mem_smoothAutomorphicStage_iff_centralAction] at hf ⊢
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (AlgEquiv.surjective _)).1 hz
  rw [toSmooth_rightTranslate, RingHom.coe_coe, ← rightTranslate_centralAction, hf w hw, map_zero]

variable (I H Γ J N 𝔞) in
/-- **Right translation by `y` on the stages**, a continuous linear map to the stage of the
conjugate level `y_f J y_f⁻¹` and the ideal `Ad(y∞) 𝔞`. It is the restriction of
`TauCeti.UniformGrowthStage.rightTranslate`. -/
def smoothAutomorphicStageRightTranslate [ContinuousConstSMul (ConjAct D) D] (y : G × D) :
    smoothAutomorphicStage I H Γ J N 𝔞 →L[ℂ]
      smoothAutomorphicStage I H Γ (MulAut.conj y.2 • J) N (𝔞.map (Lie.centerAd I G y.1)) :=
  (UniformGrowthStage.rightTranslate y).restrict
    fun _ ↦ rightTranslate_mem_smoothAutomorphicStage y

@[simp]
theorem coe_smoothAutomorphicStageRightTranslate [ContinuousConstSMul (ConjAct D) D] (y : G × D)
    (f : smoothAutomorphicStage I H Γ J N 𝔞) :
    (smoothAutomorphicStageRightTranslate I H Γ J N 𝔞 y f :
        UniformGrowthStage I H Γ (MulAut.conj y.2 • J) N) =
      UniformGrowthStage.rightTranslate y f :=
  (rfl)

/-- The elements of the stage of an ideal of finite codimension are smooth automorphic forms. The
level need not be open. -/
theorem toSmooth_mem_smoothAutomorphicForms [Module.Finite ℂ (_ ⧸ 𝔞)]
    {f : UniformGrowthStage I H Γ J N} (hf : f ∈ smoothAutomorphicStage I H Γ J N 𝔞) :
    toSmooth I H Γ J N f ∈ smoothAutomorphicForms I H Γ :=
  mem_smoothAutomorphicForms.2 ⟨uniformGrowthStage_le_uniformModerateGrowth (toSmooth_mem f),
    isCenterFinite_iff.2 ⟨𝔞, ‹_›, mem_smoothAutomorphicStage_iff_centralAction.1 hf⟩⟩

end UniformGrowthStage

namespace adelicSmoothFunctions

open UniformGrowthStage

/-- **The space of smooth automorphic forms is the union of its stages** with open level, real
exponent and an ideal of finite codimension in the centre of the enveloping algebra. -/
theorem mem_smoothAutomorphicForms_iff_exists_stage {f : adelicSmoothFunctions I G D} :
    f ∈ smoothAutomorphicForms I H Γ ↔ ∃ (J : OpenSubgroup D) (N : ℝ) (𝔞 : Ideal
      (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))),
      Module.Finite ℂ (_ ⧸ 𝔞) ∧
        ∃ g ∈ smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞,
          toSmooth I H Γ J.toSubgroup N g = f := by
  constructor
  · rw [mem_smoothAutomorphicForms, mem_uniformModerateGrowth_iff_exists_stage H.one_le,
      isCenterFinite_iff]
    rintro ⟨⟨J, N, hf⟩, 𝔞, h𝔞, hfa⟩
    exact ⟨J, N, 𝔞, h𝔞, .mk f hf,
      mem_smoothAutomorphicStage_iff_centralAction.2 (by simpa using hfa), toSmooth_mk f hf⟩
  · rintro ⟨J, N, 𝔞, h𝔞, g, hg, rfl⟩
    exact toSmooth_mem_smoothAutomorphicForms hg

end adelicSmoothFunctions

end TauCeti
