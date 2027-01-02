/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Stage
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.GroupAction
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import TauCeti.Geometry.Lie.Functor
import TauCeti.RepresentationTheory.Continuous.EnvelopingAction
import TauCeti.RepresentationTheory.Continuous.SmoothOrbit
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.RingTheory.Finiteness.Cofinite

/-!
# The archimedean group acts smoothly on smooth automorphic forms of fixed level and central ideal

Let `G` be a finite-dimensional real Lie group, `D` a topological group, `H` a height on `G × D` and
`Γ` a subgroup of `G × D`. The space `smoothAutomorphicStage I H Γ J N 𝔞` consists of the functions
of level `J`, left invariant under `Γ`, whose derivatives are bounded by multiples of `H ^ N` and
which are annihilated by the ideal `𝔞` of the centre of the enveloping algebra. Right translation by
`g ∈ G` replaces `𝔞` by `Ad(g) 𝔞`. So `G` acts on the stage if `𝔞` is stable under the adjoint
action `TauCeti.Lie.centerAd`. This file proves that the action is then jointly continuous, that its
orbit maps are smooth with the enveloping algebra as derived action, and that it has moderate growth
if the adjoint representation has moderate growth for the height. For an open level the stage is a
Fréchet space (`TauCeti.UniformGrowthStage.completeSpace_smoothAutomorphicStage`). So in that case
it is a smooth representation of `G` on a Fréchet space, and it is of moderate growth under the same
condition on the adjoint representation.

The stability of `𝔞` is no restriction for a group with finitely many components, such as a real
reductive group (`TauCeti.Lie.CartanInvolution.finite_quotient_connectedComponentOfOne`). The
identity component acts trivially on the centre, so every ideal of finite codimension contains a
stable one. Hence the smooth automorphic forms are the union of the stages for stable ideals. For a
connected group every ideal is stable, by `TauCeti.Lie.centerAd_eq_one`.

## Main definitions

* `TauCeti.UniformGrowthStage.smoothAutomorphicStageContRepresentation`: the action of `G` on the
  stage by right translation.
* `TauCeti.UniformGrowthStage.smoothAutomorphicStageContRepresentationOfHom`: the action of a group
  `S` through a homomorphism `S → G`, if the ideal is only stable under the image of `S`.

## Main results

* `TauCeti.UniformGrowthStage.continuous_smoothAutomorphicStageContRepresentation`: the action is
  jointly continuous. The version for the action through a continuous homomorphism `S → G` is
  `TauCeti.UniformGrowthStage.continuous_smoothAutomorphicStageContRepresentationOfHom`.
* `TauCeti.UniformGrowthStage.exists_seminorm_smoothAutomorphicStageContRepresentation_le_pow`: the
  action has moderate growth.
* `TauCeti.UniformGrowthStage.tendsto_slope_smoothAutomorphicStageContRepresentation`,
  `TauCeti.UniformGrowthStage.contMDiff_comp_smoothAutomorphicStageContRepresentation`: orbit maps
  are smooth, and their derivative is the derived action.
* `TauCeti.UniformGrowthStage.tendsto_slope_smoothAutomorphicStageContRepresentationOfHom`: the
  derivative of the orbit maps for the action through a smooth homomorphism `S → G`.
* `TauCeti.adelicSmoothFunctions.mem_smoothAutomorphicForms_iff_exists_stable_stage`: the smooth
  automorphic forms are the union of the stages for stable ideals.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1, p. 23.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §§2.1–2.5 and Theorem 10.6.
-/

public section

noncomputable section

open Asymptotics Filter Function Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)} {J J' : Subgroup D} {N N' : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniformGrowthStage

variable [ContinuousConstSMul (ConjAct D) D]

section CompleteSpace

variable [CompleteSpace E] {𝔞 𝔟 : Ideal (Subalgebra.center ℂ
  (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}

/-- Right translation by `g ∈ G` preserves the stage of an ideal `𝔞` with `Ad(g⁻¹) 𝔞 ⊆ 𝔞`. -/
theorem contRepresentation_mem_smoothAutomorphicStage {g : G}
    (h𝔞 : 𝔞.map (Lie.centerAd I G g⁻¹) ≤ 𝔞) {f : UniformGrowthStage I H Γ J N}
    (hf : f ∈ smoothAutomorphicStage I H Γ J N 𝔞) :
    contRepresentation I H Γ J N g f ∈ smoothAutomorphicStage I H Γ J N 𝔞 := by
  have h : 𝔞 ≤ 𝔞.map (Lie.centerAd I G g) := fun z hz ↦
    (Ideal.mem_map_iff_of_surjective _ (AlgEquiv.surjective _)).2
      ⟨Lie.centerAd I G g⁻¹ z, h𝔞 (Ideal.mem_map_of_mem _ hz), by
        rw [RingHom.coe_coe, map_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]⟩
  rw [contRepresentation_apply]
  exact inclusion_mem_smoothAutomorphicStage le_rfl (by simp) (isBigO_refl _ _) h
    (rightTranslate_mem_smoothAutomorphicStage (g, 1) hf)

variable (H Γ J N) in
/-- The action of a group `S` on the smooth automorphic forms of level `J` and exponent `N`
annihilated by `𝔞`, for a homomorphism `θ : S → G` such that the ideal `𝔞` of the centre is stable
under `Ad(θ s)` for all `s`: an element `s` acts by right translation by `(θ s, 1)`. -/
def smoothAutomorphicStageContRepresentationOfHom {S : Type*} [Group S] (θ : S →* G)
    (h𝔞 : ∀ s, 𝔞.map (Lie.centerAd I G (θ s)) ≤ 𝔞) :
    ContRepresentation ℂ S (smoothAutomorphicStage I H Γ J N 𝔞) :=
  ((contRepresentation I H Γ J N).restrict θ).subrepresentation _ fun s f hf ↦ by
    rw [ContRepresentation.restrict_apply_apply]
    exact contRepresentation_mem_smoothAutomorphicStage (map_inv θ s ▸ h𝔞 s⁻¹) hf

@[simp]
theorem coe_smoothAutomorphicStageContRepresentationOfHom {S : Type*} [Group S] (θ : S →* G)
    (h𝔞 : ∀ s, 𝔞.map (Lie.centerAd I G (θ s)) ≤ 𝔞) (s : S)
    (f : smoothAutomorphicStage I H Γ J N 𝔞) :
    (smoothAutomorphicStageContRepresentationOfHom H Γ J N θ h𝔞 s f :
        UniformGrowthStage I H Γ J N) =
      contRepresentation I H Γ J N (θ s) f := by
  rw [smoothAutomorphicStageContRepresentationOfHom,
    ContRepresentation.coe_subrepresentation_apply, ContRepresentation.restrict_apply_apply]

variable (H Γ J N) in
/-- **The action of the archimedean group on the smooth automorphic forms** of level `J` and
exponent `N` annihilated by `𝔞`, for an ideal `𝔞` of the centre which is stable under the adjoint
action: `g` acts by right translation by `(g, 1)`. -/
def smoothAutomorphicStageContRepresentation (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞) :
    ContRepresentation ℂ G (smoothAutomorphicStage I H Γ J N 𝔞) :=
  smoothAutomorphicStageContRepresentationOfHom H Γ J N (.id G) h𝔞

variable (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞)

@[simp]
theorem coe_smoothAutomorphicStageContRepresentation (g : G)
    (f : smoothAutomorphicStage I H Γ J N 𝔞) :
    (smoothAutomorphicStageContRepresentation H Γ J N h𝔞 g f : UniformGrowthStage I H Γ J N) =
      contRepresentation I H Γ J N g f :=
  coe_smoothAutomorphicStageContRepresentationOfHom (.id G) h𝔞 g f

/-- The inclusions of the stages commute with the action. -/
theorem smoothAutomorphicStageInclusion_contRepresentation
    (h𝔟 : ∀ g, 𝔟.map (Lie.centerAd I G g) ≤ 𝔟) (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (h𝔞𝔟 : 𝔟 ≤ 𝔞) (g : G)
    (f : smoothAutomorphicStage I H Γ J N 𝔞) :
    smoothAutomorphicStageInclusion hΓ hJ h h𝔞𝔟
        (smoothAutomorphicStageContRepresentation H Γ J N h𝔞 g f) =
      smoothAutomorphicStageContRepresentation H' Γ' J' N' h𝔟 g
        (smoothAutomorphicStageInclusion hΓ hJ h h𝔞𝔟 f) :=
  Subtype.ext <| by simp

/-- `R(u) R(g) = R(g) R(Ad(g⁻¹) u)` on the stage, for `u` in the enveloping algebra. -/
theorem smoothAutomorphicStageRepresentation_contRepresentation (g : G)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : smoothAutomorphicStage I H Γ J N 𝔞) :
    smoothAutomorphicStageRepresentation I H Γ J N 𝔞 u
        (smoothAutomorphicStageContRepresentation H Γ J N h𝔞 g f) =
      smoothAutomorphicStageContRepresentation H Γ J N h𝔞 g
        (smoothAutomorphicStageRepresentation I H Γ J N 𝔞 (UniversalEnvelopingAlgebra.map ℂ
          ((Lie.tangentAd (I := I) g⁻¹).baseChange ℂ).toLieHom u) f) :=
  Subtype.ext <| by simp only [coe_smoothAutomorphicStageRepresentation,
    coe_smoothAutomorphicStageContRepresentation, representation_contRepresentation]

end CompleteSpace

/-! ### Continuity, growth and smoothness -/

variable [FiniteDimensional ℝ E] {𝔞 : Ideal (Subalgebra.center ℂ
  (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}
  (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞)

/-- **The action on the stage through a continuous homomorphism `θ : S → G` is jointly
continuous.** -/
theorem continuous_smoothAutomorphicStageContRepresentationOfHom {S : Type*} [Group S]
    [TopologicalSpace S] {θ : S →* G} (hθ : Continuous θ)
    (h𝔞 : ∀ s, 𝔞.map (Lie.centerAd I G (θ s)) ≤ 𝔞) :
    Continuous fun p : S × smoothAutomorphicStage I H Γ J N 𝔞 ↦
      smoothAutomorphicStageContRepresentationOfHom H Γ J N θ h𝔞 p.1 p.2 := by
  rw [IsInducing.subtypeVal.continuous_iff]
  simpa only [comp_def, coe_smoothAutomorphicStageContRepresentationOfHom] using
    continuous_contRepresentation.comp
      ((hθ.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))

/-- **The action of the archimedean group on the stage is jointly continuous.** -/
theorem continuous_smoothAutomorphicStageContRepresentation :
    Continuous fun p : G × smoothAutomorphicStage I H Γ J N 𝔞 ↦
      smoothAutomorphicStageContRepresentation H Γ J N h𝔞 p.1 p.2 := by
  simpa only [smoothAutomorphicStageContRepresentation] using
    continuous_smoothAutomorphicStageContRepresentationOfHom (θ := .id G) continuous_id h𝔞

/-- **The action on the stage has moderate growth**, if the matrix coefficients of the adjoint
representation have moderate growth for the height: for every continuous seminorm `p` of the stage
there are a continuous seminorm `q` and an exponent `n` with `p (R(g) f) ≤ H (g, 1) ^ n * q f`. -/
theorem exists_seminorm_smoothAutomorphicStageContRepresentation_le_pow
    (hAd : ∀ (X : GroupLieAlgebra I G) (l : GroupLieAlgebra I G →ₗ[ℝ] ℝ),
      HasModerateGrowth H.restrictFst fun g ↦ l (Lie.tangentAd (I := I) g X))
    {p : Seminorm ℂ (smoothAutomorphicStage I H Γ J N 𝔞)} (hp : Continuous p) :
    ∃ q : Seminorm ℂ (smoothAutomorphicStage I H Γ J N 𝔞), Continuous q ∧ ∃ n : ℕ, ∀ g f,
      p (smoothAutomorphicStageContRepresentation H Γ J N h𝔞 g f) ≤ H (g, 1) ^ n * q f := by
  have := (withSeminorms I H Γ J N).toPolynormableSpace
  obtain ⟨p', hp', hle⟩ := Seminorm.exists_le_comp_of_isInducing hp
    (f := (smoothAutomorphicStage I H Γ J N 𝔞).subtype) .subtypeVal
  obtain ⟨q, hq, n, h⟩ := exists_seminorm_contRepresentation_le_pow hAd hp'
  exact ⟨q.comp (Submodule.subtype _), hq.comp continuous_subtypeVal, n,
    fun g f ↦ (hle _).trans (by simpa using h g f)⟩

attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Orbit maps of the action through a smooth homomorphism `θ : S → G` are differentiable along
one-parameter subgroups**: the difference quotients `t⁻¹ (R(θ (exp (t X))) f - f)` converge in the
topology of the stage to the derived action of the image of `X` under the differential of `θ`. -/
theorem tendsto_slope_smoothAutomorphicStageContRepresentationOfHom
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] {I' : ModelWithCorners ℝ E' M'}
    {S : Type*} [TopologicalSpace S] [ChartedSpace M' S] [Group S] [LieGroup I' ∞ S]
    {θ : S →* G} (hθ : ContMDiff I' I ∞ θ) (h𝔞 : ∀ s, 𝔞.map (Lie.centerAd I G (θ s)) ≤ 𝔞)
    (f : smoothAutomorphicStage I H Γ J N 𝔞) (X : GroupLieAlgebra I' S) :
    let _ : T2Space S := I'.t2Space_of_lieGroup ∞
    Tendsto (fun t : ℝ ↦ t⁻¹ • (smoothAutomorphicStageContRepresentationOfHom H Γ J N θ h𝔞
        (mulInvariantExp (I := I') (t • X)) f - f)) (𝓝[≠] 0)
      (𝓝 (smoothAutomorphicStageRepresentation I H Γ J N 𝔞
        (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] θ.groupLieAlgebraMap I' I X)) f)) := by
  intro _
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hexp (t : ℝ) : θ (mulInvariantExp (I := I') (t • X)) =
      mulInvariantExp (I := I) (t • θ.groupLieAlgebraMap I' I X) := by
    rw [← map_smul]
    exact θ.map_mulInvariantExp hθ (t • X)
  rw [tendsto_subtype_rng]
  simpa [hexp] using tendsto_slope_contRepresentation f.val (θ.groupLieAlgebraMap I' I X)

/-- **Orbit maps are differentiable along one-parameter subgroups**: the difference quotients
`t⁻¹ (R(exp (t X)) f - f)` converge in the topology of the stage to the derived action of `X`. The
group `G` is automatically Hausdorff (`I.t2Space_of_lieGroup ∞`); the instance is needed to state
the exponential map. -/
theorem tendsto_slope_smoothAutomorphicStageContRepresentation [T2Space G]
    (f : smoothAutomorphicStage I H Γ J N 𝔞) (X : GroupLieAlgebra I G) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (smoothAutomorphicStageContRepresentation H Γ J N h𝔞
        (mulInvariantExp (I := I) (t • X)) f - f)) (𝓝[≠] 0)
      (𝓝 (smoothAutomorphicStageRepresentation I H Γ J N 𝔞
        (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] X)) f)) := by
  simpa only [smoothAutomorphicStageContRepresentation, MonoidHom.groupLieAlgebraMap_id,
    ContinuousLinearMap.id_apply] using
    tendsto_slope_smoothAutomorphicStageContRepresentationOfHom (θ := .id G) contMDiff_id h𝔞 f X

/-- **Orbit maps are smooth**: for every `f` in the stage and every continuous real linear map `T`
from the stage to a normed space, `g ↦ T (R(g) f)` is smooth on `G`. -/
theorem contMDiff_comp_smoothAutomorphicStageContRepresentation {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : smoothAutomorphicStage I H Γ J N 𝔞 →L[ℝ] F)
    (f : smoothAutomorphicStage I H Γ J N 𝔞) :
    ContMDiff I 𝓘(ℝ, F) ∞ fun g ↦ T (smoothAutomorphicStageContRepresentation H Γ J N h𝔞 g f) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine ContRepresentation.contMDiff_comp_orbit
    (D := derivedActionₗ (smoothAutomorphicStageRepresentation I H Γ J N 𝔞))
    (ContRepresentation.continuous_apply_of_continuous_apply_prod
      (continuous_smoothAutomorphicStageContRepresentation h𝔞)) (fun f X ↦ ?_) T f
  rw [derivedActionₗ_apply]
  exact tendsto_slope_smoothAutomorphicStageContRepresentation h𝔞 f X

end UniformGrowthStage

namespace adelicSmoothFunctions

open UniformGrowthStage

/-- **The space of smooth automorphic forms is the union of the stages for stable ideals**, if `G`
has finitely many components. The stages have open level, real exponent and an ideal of finite
codimension which is stable under the adjoint action, so `G` acts on each of them. They are Fréchet
spaces (`completeSpace_smoothAutomorphicStage`). The action has moderate growth if the adjoint
representation has moderate growth for the height
(`exists_seminorm_smoothAutomorphicStageContRepresentation_le_pow`). -/
theorem mem_smoothAutomorphicForms_iff_exists_stable_stage [FiniteDimensional ℝ E]
    [IsTopologicalGroup G] [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    {f : adelicSmoothFunctions I G D} :
    f ∈ smoothAutomorphicForms I H Γ ↔ ∃ (J : OpenSubgroup D) (N : ℝ) (𝔞 : Ideal
      (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))),
      Module.Finite ℂ (_ ⧸ 𝔞) ∧ (∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞) ∧
        ∃ g ∈ smoothAutomorphicStage I H Γ J.toSubgroup N 𝔞,
          toSmooth I H Γ J.toSubgroup N g = f := by
  rw [mem_smoothAutomorphicForms_iff_exists_stage]
  refine ⟨fun ⟨J, N, 𝔞, h𝔞, g, hg, hgf⟩ ↦ ?_, fun ⟨J, N, 𝔞, h𝔞, _, h⟩ ↦ ⟨J, N, 𝔞, h𝔞, h⟩⟩
  have := Lie.finiteIndex_ker_centerAd I G
  obtain ⟨𝔟, h𝔟𝔞, h𝔟, hstab⟩ :=
    Ideal.exists_le_finite_quotient_forall_map_eq (Lie.centerAd I G) 𝔞
  exact ⟨J, N, 𝔟, h𝔟, fun g ↦ (hstab g).le, g,
    smoothAutomorphicStage_antitone I H Γ _ N h𝔟𝔞 hg, hgf⟩

end adelicSmoothFunctions

end TauCeti
