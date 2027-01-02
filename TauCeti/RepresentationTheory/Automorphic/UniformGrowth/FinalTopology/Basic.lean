/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Operations
import TauCeti.Analysis.LocallyConvex.Separation

/-!
# The topology of the space of functions of uniform moderate growth

Let `G` be the archimedean group, `D` the group of finite adelic points and `H` a height on
`G × D`. For a subgroup `Γ` of `G × D`, the space `uniformModerateGrowth I H Γ` of left
`Γ`-invariant functions of uniform moderate growth is the union of the stages
`UniformGrowthStage I H Γ J N` of functions with an open level `J` and an exponent `N`. This file
gives it the finest locally convex topology for which the inclusions of all stages are continuous.
If `Γ` is the group of rational points of a reductive group and `H` its height, this is the
topological vector space `𝒯([G])` of Beuzart-Plessis, Chaudouard and Zydor.

A linear map to a locally convex space is continuous exactly when its restriction to every stage
is, and the same holds for a seminorm. It suffices to use a cofinal family of levels and exponents,
for instance the natural exponents.

The inclusions of the stages are continuous and injective, but they are not claimed to be
embeddings: whether a stage carries the subspace topology is a separate question.

## Main definitions

* `TauCeti.UniformModerateGrowth I H Γ`: the space with its topology.
* `TauCeti.UniformModerateGrowth.ofStage J N`: the inclusion of a stage, a continuous linear map.
* `TauCeti.UniformModerateGrowth.codRestrictL`: the continuous linear map between two such spaces
  given by a linear map to the smooth functions which maps every stage continuously into some stage.

## Main results

* `TauCeti.UniformModerateGrowth.continuous_iff_continuous_comp`: the continuity criterion for
  linear maps.
* `TauCeti.UniformModerateGrowth.continuous_seminorm_iff`: the continuity criterion for seminorms.
* `TauCeti.UniformModerateGrowth.topology_eq_of_cofinal`: a cofinal family of levels and weights
  gives the same topology.
* `TauCeti.UniformModerateGrowth.instT2Space`: the space is Hausdorff.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7–2.5.8, p. 18.
-/

public section

noncomputable section

open Asymptotics Function
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)} {J J' : OpenSubgroup D} {N N' : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable (I H Γ) in
/-- The space of functions of **uniform moderate growth** on `G × D` which are left invariant under
`Γ`. It is a type synonym for `adelicSmoothFunctions.uniformModerateGrowth I H Γ`, carrying the
locally convex final topology of the inclusions of the stages `UniformGrowthStage I H Γ J N`, for
all open levels `J` and all real exponents `N`. -/
def UniformModerateGrowth : Type _ :=
  uniformModerateGrowth I H Γ

namespace UniformModerateGrowth

instance instAddCommGroup : AddCommGroup (UniformModerateGrowth I H Γ) :=
  inferInstanceAs (AddCommGroup (uniformModerateGrowth I H Γ))

instance instModuleComplex : Module ℂ (UniformModerateGrowth I H Γ) :=
  inferInstanceAs (Module ℂ (uniformModerateGrowth I H Γ))

variable (I H Γ) in
/-- The smooth function of finite level underlying a function of uniform moderate growth. -/
def toSmooth : UniformModerateGrowth I H Γ →ₗ[ℂ] adelicSmoothFunctions I G D :=
  (uniformModerateGrowth I H Γ).subtype

theorem toSmooth_injective : Injective (toSmooth I H Γ) :=
  (uniformModerateGrowth I H Γ).injective_subtype

theorem toSmooth_mem (f : UniformModerateGrowth I H Γ) :
    toSmooth I H Γ f ∈ uniformModerateGrowth I H Γ :=
  -- `UniformModerateGrowth I H Γ` is by definition the submodule `uniformModerateGrowth I H Γ`.
  (show uniformModerateGrowth I H Γ from f).property

@[ext]
theorem ext {f g : UniformModerateGrowth I H Γ} (h : toSmooth I H Γ f = toSmooth I H Γ g) :
    f = g :=
  toSmooth_injective h

/-- The element of `UniformModerateGrowth I H Γ` given by a smooth function in
`uniformModerateGrowth I H Γ`. -/
def mk (f : adelicSmoothFunctions I G D) (hf : f ∈ uniformModerateGrowth I H Γ) :
    UniformModerateGrowth I H Γ :=
  (⟨f, hf⟩ : uniformModerateGrowth I H Γ)

@[simp]
theorem toSmooth_mk (f : adelicSmoothFunctions I G D) (hf : f ∈ uniformModerateGrowth I H Γ) :
    toSmooth I H Γ (mk f hf) = f :=
  (rfl)

@[simp]
theorem mk_toSmooth (f : UniformModerateGrowth I H Γ) :
    mk (toSmooth I H Γ f) (toSmooth_mem f) = f :=
  (rfl)

variable (I H Γ) in
/-- The left `Γ`-invariant smooth function of finite level underlying a function of uniform moderate
growth. -/
def toLeftInvariant : UniformModerateGrowth I H Γ →ₗ[ℂ] leftInvariant I Γ :=
  (toSmooth I H Γ).codRestrict _ fun f ↦ uniformModerateGrowth_le_leftInvariant (toSmooth_mem f)

@[simp]
theorem coe_toLeftInvariant (f : UniformModerateGrowth I H Γ) :
    (toLeftInvariant I H Γ f : adelicSmoothFunctions I G D) = toSmooth I H Γ f :=
  (rfl)

/-! ### The inclusions of the stages -/

variable (I H Γ J N) in
/-- The linear map underlying `ofStage`. -/
private def ofStageₗ : UniformGrowthStage I H Γ J.toSubgroup N →ₗ[ℂ] UniformModerateGrowth I H Γ :=
  LinearMap.codRestrict (uniformModerateGrowth I H Γ)
    (UniformGrowthStage.toSmooth I H Γ J.toSubgroup N) fun f ↦
      uniformGrowthStage_le_uniformModerateGrowth (UniformGrowthStage.toSmooth_mem f)

private theorem toSmooth_ofStageₗ (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    toSmooth I H Γ (ofStageₗ I H Γ J N f) = UniformGrowthStage.toSmooth I H Γ J.toSubgroup N f :=
  (rfl)

/-! ### The topology -/

variable (I H Γ) in
/-- The inclusions of the stages as real linear maps, the generating family of the topology. -/
def stageFamily (i : OpenSubgroup D × ℝ) :
    UniformGrowthStage I H Γ i.1.toSubgroup i.2 →ₗ[ℝ] UniformModerateGrowth I H Γ :=
  (ofStageₗ I H Γ i.1 i.2).restrictScalars ℝ

/-- The topology of the space of functions of uniform moderate growth: the finest locally convex
topology for which the inclusions of the stages are continuous. -/
instance instTopologicalSpace : TopologicalSpace (UniformModerateGrowth I H Γ) :=
  finalLocallyConvexTopology (stageFamily I H Γ)

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (UniformModerateGrowth I H Γ) :=
  inferInstanceAs (@IsTopologicalAddGroup _ (finalLocallyConvexTopology (stageFamily I H Γ)) _)

instance instContinuousSMulReal : ContinuousSMul ℝ (UniformModerateGrowth I H Γ) :=
  inferInstanceAs (@ContinuousSMul ℝ _ _ _ (finalLocallyConvexTopology (stageFamily I H Γ)))

/-- **The topology is locally convex.** -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (UniformModerateGrowth I H Γ) :=
  inferInstanceAs
    (@LocallyConvexSpace ℝ _ _ _ _ _ (finalLocallyConvexTopology (stageFamily I H Γ)))

open scoped ComplexOrder in
/-- The topology is locally convex over `ℂ`, the form used with complex barrelledness. -/
instance instLocallyConvexSpaceComplex : LocallyConvexSpace ℂ (UniformModerateGrowth I H Γ) :=
  locallyConvexSpace_RCLike_iff.2 inferInstance

/-- The functions of uniform moderate growth form a complex topological vector space. -/
instance instContinuousSMul : ContinuousSMul ℂ (UniformModerateGrowth I H Γ) :=
  FinalLocallyConvexTopology.continuousSMul (stageFamily I H Γ) fun i c f ↦
    (ofStageₗ I H Γ i.1 i.2).map_smul c f

variable (I H Γ J N) in
/-- **The inclusion of a stage**, of an open level `J` and an exponent `N`, as a continuous linear
map. -/
def ofStage : UniformGrowthStage I H Γ J.toSubgroup N →L[ℂ] UniformModerateGrowth I H Γ where
  toLinearMap := ofStageₗ I H Γ J N
  cont := FinalLocallyConvexTopology.continuous (stageFamily I H Γ) (J, N)

@[simp]
theorem coe_stageFamily (i : OpenSubgroup D × ℝ) :
    ⇑(stageFamily I H Γ i) = ofStage I H Γ i.1 i.2 :=
  (rfl)

@[simp]
theorem toSmooth_ofStage (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    toSmooth I H Γ (ofStage I H Γ J N f) = UniformGrowthStage.toSmooth I H Γ J.toSubgroup N f :=
  toSmooth_ofStageₗ f

theorem ofStage_injective : Injective (ofStage I H Γ J N) := fun f g h ↦
  UniformGrowthStage.ext <| by simpa using congrArg (toSmooth I H Γ) h

/-- The inclusions of the stages are compatible with the inclusions between the stages. -/
@[simp]
theorem ofStage_inclusion (hJ : J'.toSubgroup ≤ J.toSubgroup)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H x ^ N')
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    ofStage I H Γ J' N' (UniformGrowthStage.inclusion le_rfl hJ h f) = ofStage I H Γ J N f :=
  ext <| by simp

/-- **Every function of uniform moderate growth comes from a stage.** -/
theorem exists_ofStage_eq (f : UniformModerateGrowth I H Γ) :
    ∃ (J : OpenSubgroup D) (N : ℝ) (g : UniformGrowthStage I H Γ J.toSubgroup N),
      ofStage I H Γ J N g = f := by
  obtain ⟨J, N, hf⟩ := (mem_uniformModerateGrowth_iff_exists_stage H.one_le).1 (toSmooth_mem f)
  exact ⟨J, N, .mk _ hf, ext <| by simp⟩

/-- **The continuity criterion.** A linear map from the space of functions of uniform moderate
growth to a locally convex space is continuous exactly when its restriction to every stage is. The
map may be linear over any `ℝ`-algebra `𝕜`, for instance `ℂ`, or `ℝ` for conjugate-linear maps. -/
theorem continuous_iff_continuous_comp {𝕜 F : Type*} [Semiring 𝕜] [Algebra ℝ 𝕜]
    [Module 𝕜 (UniformModerateGrowth I H Γ)] [IsScalarTower ℝ 𝕜 (UniformModerateGrowth I H Γ)]
    [AddCommGroup F] [Module ℝ F] [Module 𝕜 F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (T : UniformModerateGrowth I H Γ →ₗ[𝕜] F) :
    Continuous T ↔ ∀ (J : OpenSubgroup D) (N : ℝ), Continuous (T ∘ ofStage I H Γ J N) :=
  (FinalLocallyConvexTopology.continuous_iff_continuous_comp (stageFamily I H Γ) T).trans
    Prod.forall

/-- **The continuity criterion for seminorms.** A seminorm on the space of functions of uniform
moderate growth is continuous exactly when its restriction to every stage is, that is
(`UniformGrowthStage.withSeminorms`, `Seminorm.bound_of_continuous`) when on every stage it is
bounded by a multiple of the maximum of finitely many of the seminorms
`p_u(f) = sup_x ‖R(u) f x‖ / H x ^ N`. The seminorm may be taken over `ℂ` or over `ℝ`. -/
theorem continuous_seminorm_iff {𝕜 : Type*} [SeminormedRing 𝕜] [SMul ℝ 𝕜] [NormSMulClass ℝ 𝕜]
    [NormOneClass 𝕜] [Module 𝕜 (UniformModerateGrowth I H Γ)]
    [IsScalarTower ℝ 𝕜 (UniformModerateGrowth I H Γ)]
    (p : Seminorm 𝕜 (UniformModerateGrowth I H Γ)) :
    Continuous p ↔ ∀ (J : OpenSubgroup D) (N : ℝ), Continuous (p ∘ ofStage I H Γ J N) :=
  (FinalLocallyConvexTopology.continuous_seminorm_iff (stageFamily I H Γ) p).trans Prod.forall

/-- **Independence of the choice of levels and exponents.** Suppose that for every open subgroup
`J₀` and every exponent `N₀` there is an index `i` with `J i ≤ J₀` and `H ^ N₀ = O(H ^ N i)`. Then
the stages of the levels `J i` and the exponents `N i` define the same topology. -/
theorem topology_eq_of_cofinal {κ : Type*} (J : κ → OpenSubgroup D) (N : κ → ℝ)
    (h : ∀ (J₀ : OpenSubgroup D) (N₀ : ℝ), ∃ i, J i ≤ J₀ ∧
      (fun x ↦ H x ^ N₀) =O[⊤] fun x ↦ H x ^ N i) :
    finalLocallyConvexTopology (fun i ↦ stageFamily I H Γ (J i, N i)) =
      (instTopologicalSpace : TopologicalSpace (UniformModerateGrowth I H Γ)) := by
  refine FinalLocallyConvexTopology.comp_eq_of_factor (stageFamily I H Γ) (fun i ↦ (J i, N i))
    fun k ↦ ?_
  obtain ⟨i, hJ, hN⟩ := h k.1 k.2
  exact ⟨i, _, (UniformGrowthStage.inclusion le_rfl hJ hN).continuous,
    funext fun f ↦ ofStage_inclusion hJ hN f⟩

/-- The stages of the natural exponents define the topology. -/
theorem topology_eq_of_natCast :
    finalLocallyConvexTopology
        (fun i : OpenSubgroup D × ℕ ↦ stageFamily I H Γ (i.1, (i.2 : ℝ))) =
      (instTopologicalSpace : TopologicalSpace (UniformModerateGrowth I H Γ)) :=
  topology_eq_of_cofinal (fun i : OpenSubgroup D × ℕ ↦ i.1) (fun i ↦ i.2) fun J₀ N₀ ↦
    have ⟨n, hn⟩ := exists_nat_ge N₀
    ⟨(J₀, n), le_rfl, (isBigO_refl _ _).rpow_right_of_le (.of_forall H.one_le) hn⟩

/-- For a bounded height, for instance if `G × D` is compact, the exponent plays no role: the stages
of exponent `0` define the topology. -/
theorem topology_eq_of_bddAbove (hH : BddAbove (Set.range H)) :
    finalLocallyConvexTopology (fun J : OpenSubgroup D ↦ stageFamily I H Γ (J, 0)) =
      (instTopologicalSpace : TopologicalSpace (UniformModerateGrowth I H Γ)) := by
  refine topology_eq_of_cofinal (fun J ↦ J) (fun _ ↦ 0) fun J₀ N₀ ↦ ⟨J₀, le_rfl, ?_⟩
  obtain ⟨C, hC⟩ := hH
  have h : HasModerateGrowth (fun _ : G × D ↦ (1 : ℝ)) H := .of_bounded (C := C) fun x ↦ by
    simpa [Real.norm_of_nonneg (H.nonneg x)] using hC (Set.mem_range_self x)
  simpa using h.exists_rpow_isBigO_pow H.one_le N₀

/-! ### Evaluation -/

/-- Evaluation at a point is continuous. -/
theorem continuous_toSmooth_apply (x : G × D) :
    Continuous fun f : UniformModerateGrowth I H Γ ↦ (toSmooth I H Γ f).val x :=
  (continuous_iff_continuous_comp
    (LinearMap.proj x ∘ₗ (adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ toSmooth I H Γ)).2
      fun J N ↦ by
        simpa [comp_def] using
          UniformGrowthStage.continuous_toSmooth_apply (H := H) (Γ := Γ) (J := J) (N := N) x

/-- **The space of functions of uniform moderate growth is Hausdorff**, since the values at the
points of `G × D` separate its elements. -/
instance instT2Space : T2Space (UniformModerateGrowth I H Γ) :=
  .of_injective_continuous (f := fun f x ↦ (toSmooth I H Γ f).val x)
    (fun _ _ h ↦ ext (Subtype.ext h)) (continuous_pi continuous_toSmooth_apply)

/-! ### Construction of continuous maps -/

section CodRestrictL

variable (T : UniformModerateGrowth I H Γ →ₗ[ℂ] adelicSmoothFunctions I G D)
  (hT : ∀ (J : OpenSubgroup D) (N : ℝ), ∃ (J' : OpenSubgroup D) (N' : ℝ)
    (S : UniformGrowthStage I H Γ J.toSubgroup N →L[ℂ]
      UniformGrowthStage I H' Γ' J'.toSubgroup N'), ∀ f,
    UniformGrowthStage.toSmooth I H' Γ' J'.toSubgroup N' (S f) =
      T (ofStage I H Γ J N f))

include hT in
private theorem apply_mem (f : UniformModerateGrowth I H Γ) :
    T f ∈ uniformModerateGrowth I H' Γ' := by
  obtain ⟨J, N, g, rfl⟩ := exists_ofStage_eq f
  obtain ⟨J', N', S, hS⟩ := hT J N
  rw [← hS]
  exact uniformGrowthStage_le_uniformModerateGrowth (UniformGrowthStage.toSmooth_mem _)

/-- The linear map underlying `codRestrictL`. -/
private def codRestrictₗ : UniformModerateGrowth I H Γ →ₗ[ℂ] UniformModerateGrowth I H' Γ' :=
  LinearMap.codRestrict (uniformModerateGrowth I H' Γ') T (apply_mem T hT)

private theorem toSmooth_codRestrictₗ (f : UniformModerateGrowth I H Γ) :
    toSmooth I H' Γ' (codRestrictₗ T hT f) = T f :=
  (rfl)

/-- **Construction of continuous maps.** A linear map from the functions of uniform moderate growth
to the smooth functions of finite level which maps every stage continuously into some stage, as a
continuous linear map between the spaces of functions of uniform moderate growth. The heights and
the groups `Γ` may be different. An operator `T` on all smooth functions of finite level is used
through `T ∘ₗ toSmooth I H Γ`. -/
def codRestrictL : UniformModerateGrowth I H Γ →L[ℂ] UniformModerateGrowth I H' Γ' where
  toLinearMap := codRestrictₗ T hT
  cont := (continuous_iff_continuous_comp _).2 fun J N ↦ by
    obtain ⟨J', N', S, hS⟩ := hT J N
    exact ((ofStage I H' Γ' J' N').comp S).continuous.congr fun f ↦ ext <| by
      simp [toSmooth_codRestrictₗ, hS]

@[simp]
theorem toSmooth_codRestrictL (f : UniformModerateGrowth I H Γ) :
    toSmooth I H' Γ' (codRestrictL T hT f) = T f :=
  toSmooth_codRestrictₗ T hT f

end CodRestrictL

end UniformModerateGrowth

end TauCeti
