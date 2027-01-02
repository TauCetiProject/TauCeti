/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Basic
import TauCeti.Analysis.Normed.Module.Seminorm.WeightedSup

/-!
# The topology of functions of uniform moderate growth with fixed level and exponent

Let `G` be the archimedean group, `D` the group of finite adelic points and `H` a height on
`G × D`. For a subgroup `Γ` of `G × D`, a level `J` and a real exponent `N`, the space
`UniformGrowthStage I H Γ J N` consists of the smooth functions `f` of level `J` which are left
invariant under `Γ` and all of whose derivatives `R(u) f` are bounded by multiples of `H ^ N`. It
carries the topology of the seminorms

`p_u(f) = sup_x ‖R(u) f x‖ / H x ^ N`,

where `u` runs through the enveloping algebra `U(𝔤)` of the complexified Lie algebra. The
seminorms of a family spanning `U(𝔤)` define the same topology, which is locally convex and
Hausdorff.

## Main definitions

* `TauCeti.UniformGrowthStage I H Γ J N`: the space with its topology.
* `TauCeti.UniformGrowthStage.toLeftInvariant`: the left `Γ`-invariant function underlying an
  element.
* `TauCeti.UniformGrowthStage.toInvariants`: an element as a vector fixed by the level `J`.
* `TauCeti.UniformGrowthStage.codRestrict`: the linear map to a stage given by a linear map to the
  smooth functions with values in the stage.
* `TauCeti.UniformGrowthStage.restrict`: the linear map between two stages given by an operator on
  smooth functions which maps the first to the second.
* `TauCeti.UniformGrowthStage.seminorm u`: the seminorm `p_u`.

## Main results

* `TauCeti.UniformGrowthStage.withSeminorms_of_span_eq_top`: the seminorms of a spanning family of
  the enveloping algebra define the topology.
* `TauCeti.UniformGrowthStage.instLocallyConvexSpace`: the topology is locally convex.
* `TauCeti.UniformGrowthStage.continuous_toSmooth_apply`, `TauCeti.UniformGrowthStage.evalCLM`:
  evaluation at a point is continuous.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7–2.5.8, p. 18.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)} {J J' : Subgroup D} {N N' : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable (I H Γ J N) in
/-- The smooth functions of level `J` on `G × D` which are left invariant under `Γ` and all of whose
derivatives are bounded by multiples of `H ^ N`. It is a type synonym for
`adelicSmoothFunctions.uniformGrowthStage I H Γ J N`, carrying the topology of the seminorms
`sup_x ‖R(u) f x‖ / H x ^ N` (`TauCeti.UniformGrowthStage.withSeminorms`) instead of a subspace
topology. -/
def UniformGrowthStage : Type _ :=
  uniformGrowthStage I H Γ J N

namespace UniformGrowthStage

instance instAddCommGroup : AddCommGroup (UniformGrowthStage I H Γ J N) :=
  inferInstanceAs (AddCommGroup (uniformGrowthStage I H Γ J N))

instance instModuleComplex : Module ℂ (UniformGrowthStage I H Γ J N) :=
  inferInstanceAs (Module ℂ (uniformGrowthStage I H Γ J N))

variable (I H Γ J N) in
/-- The smooth function of finite level underlying an element of the stage. -/
def toSmooth : UniformGrowthStage I H Γ J N →ₗ[ℂ] adelicSmoothFunctions I G D :=
  (uniformGrowthStage I H Γ J N).subtype

theorem toSmooth_injective : Injective (toSmooth I H Γ J N) :=
  (uniformGrowthStage I H Γ J N).injective_subtype

theorem toSmooth_mem (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ J N f ∈ uniformGrowthStage I H Γ J N :=
  -- `UniformGrowthStage I H Γ J N` is by definition the submodule `uniformGrowthStage I H Γ J N`.
  (show uniformGrowthStage I H Γ J N from f).property

/-- The functions of level `J` are fixed by the right translations by `J`. -/
theorem finiteRightTranslate_toSmooth_eq_self [ContinuousConstSMul (ConjAct D) D]
    (f : UniformGrowthStage I H Γ J N) {t : D} (ht : t ∈ J) :
    finiteRightTranslate I G D t (toSmooth I H Γ J N f) = toSmooth I H Γ J N f :=
  finiteRightTranslate_eq_self_of_mem_level (mem_uniformGrowthStage.1 (toSmooth_mem f)).1 ht

@[ext]
theorem ext {f g : UniformGrowthStage I H Γ J N}
    (h : toSmooth I H Γ J N f = toSmooth I H Γ J N g) : f = g :=
  toSmooth_injective h

/-- The element of the stage given by a smooth function in `uniformGrowthStage I H Γ J N`. -/
def mk (f : adelicSmoothFunctions I G D) (hf : f ∈ uniformGrowthStage I H Γ J N) :
    UniformGrowthStage I H Γ J N :=
  (⟨f, hf⟩ : uniformGrowthStage I H Γ J N)

@[simp]
theorem toSmooth_mk (f : adelicSmoothFunctions I G D) (hf : f ∈ uniformGrowthStage I H Γ J N) :
    toSmooth I H Γ J N (mk f hf) = f :=
  (rfl)

@[simp]
theorem mk_toSmooth (f : UniformGrowthStage I H Γ J N) :
    mk (toSmooth I H Γ J N f) (toSmooth_mem f) = f :=
  (rfl)

variable (I H Γ J N) in
/-- The left `Γ`-invariant smooth function of finite level underlying an element of the stage. -/
def toLeftInvariant : UniformGrowthStage I H Γ J N →ₗ[ℂ] leftInvariant I Γ :=
  (toSmooth I H Γ J N).codRestrict _ fun f ↦ (mem_uniformGrowthStage.1 (toSmooth_mem f)).2.1

@[simp]
theorem coe_toLeftInvariant (f : UniformGrowthStage I H Γ J N) :
    (toLeftInvariant I H Γ J N f : adelicSmoothFunctions I G D) = toSmooth I H Γ J N f :=
  (rfl)

variable (I H Γ J N) in
/-- A function of uniform growth of level `J`, as a vector fixed by the right translations by
`J`. -/
def toInvariants [ContinuousConstSMul (ConjAct D) D] : UniformGrowthStage I H Γ J N →ₗ[ℂ]
    Representation.invariants ((finiteRightTranslate I G D).comp J.subtype) :=
  (toSmooth I H Γ J N).codRestrict _ fun f ↦
    mem_invariants_finiteRightTranslate_iff.2 (mem_uniformGrowthStage.1 (toSmooth_mem f)).1

@[simp]
theorem coe_toInvariants [ContinuousConstSMul (ConjAct D) D] (f : UniformGrowthStage I H Γ J N) :
    (toInvariants I H Γ J N f : adelicSmoothFunctions I G D) = toSmooth I H Γ J N f :=
  (rfl)

/-- A linear map to the smooth functions of finite level with values in a stage, as a linear map to
the stage. -/
def codRestrict {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (T : V →ₗ[ℂ] adelicSmoothFunctions I G D) (hT : ∀ v, T v ∈ uniformGrowthStage I H Γ J N) :
    V →ₗ[ℂ] UniformGrowthStage I H Γ J N :=
  -- The stage is by definition the submodule `uniformGrowthStage I H Γ J N`.
  LinearMap.codRestrict _ T hT

@[simp]
theorem toSmooth_codRestrict {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (T : V →ₗ[ℂ] adelicSmoothFunctions I G D) (hT : ∀ v, T v ∈ uniformGrowthStage I H Γ J N)
    (v : V) : toSmooth I H Γ J N (codRestrict T hT v) = T v :=
  (rfl)

/-- An operator on smooth functions of finite level which maps one stage to another, as a linear map
between the stages. -/
def restrict (T : adelicSmoothFunctions I G D →ₗ[ℂ] adelicSmoothFunctions I G D)
    (hT : ∀ f ∈ uniformGrowthStage I H Γ J N, T f ∈ uniformGrowthStage I H' Γ' J' N') :
    UniformGrowthStage I H Γ J N →ₗ[ℂ] UniformGrowthStage I H' Γ' J' N' :=
  codRestrict (T ∘ₗ toSmooth I H Γ J N) fun f ↦ hT _ (toSmooth_mem f)

@[simp]
theorem toSmooth_restrict (T : adelicSmoothFunctions I G D →ₗ[ℂ] adelicSmoothFunctions I G D)
    (hT : ∀ f ∈ uniformGrowthStage I H Γ J N, T f ∈ uniformGrowthStage I H' Γ' J' N')
    (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H' Γ' J' N' (restrict T hT f) = T (toSmooth I H Γ J N f) :=
  (rfl)

/-! ### The seminorms -/

/-- The value `R(u) f x` of a derivative at a point, a linear functional of `f`. -/
private def derivAt (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (x : G × D) :
    UniformGrowthStage I H Γ J N →ₗ[ℂ] ℂ :=
  LinearMap.proj x ∘ₗ (adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ
    representation ℂ _ (adelicSmoothFunctions I G D) u ∘ₗ toSmooth I H Γ J N

private theorem derivAt_apply (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (x : G × D) (f : UniformGrowthStage I H Γ J N) :
    derivAt u x f =
      (representation ℂ _ (adelicSmoothFunctions I G D) u (toSmooth I H Γ J N f)).val x := by
  simp [derivAt]

private theorem exists_norm_derivAt_le
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) : ∃ C, ∀ x, ‖derivAt u x f‖ ≤ C * H x ^ N := by
  simpa only [derivAt_apply] using (mem_uniformGrowth_iff_exists_norm_le H.nonneg).1
    (mem_uniformGrowthStage.1 (toSmooth_mem f)).2.2 u

/-- The seminorm `p_u(f) = sup_x ‖R(u) f x‖ / H x ^ N` of an element `u` of the enveloping
algebra. -/
def seminorm (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    Seminorm ℂ (UniformGrowthStage I H Γ J N) :=
  .weightedSup (derivAt u) (fun x ↦ H x ^ N) fun x ↦ Real.rpow_pos_of_pos (H.pos x) N

theorem seminorm_apply (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u f = ⨆ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) u
      (toSmooth I H Γ J N f)).val x‖ / H x ^ N := by
  simpa only [seminorm, derivAt_apply] using
    Seminorm.weightedSup_apply _ _ _ (exists_norm_derivAt_le u) f

/-- The seminorm `p_u(f)` is a constant in the growth estimate for `R(u) f`. -/
theorem norm_representation_le (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) (x : G × D) :
    ‖(representation ℂ _ (adelicSmoothFunctions I G D) u (toSmooth I H Γ J N f)).val x‖ ≤
      seminorm u f * H x ^ N := by
  simpa only [seminorm, derivAt_apply] using
    Seminorm.norm_le_weightedSup _ _ _ (exists_norm_derivAt_le u) f x

/-- The growth estimate for `R(u) f` holds with the height of any translate of the point by `Γ`,
since `R(u) f` is left invariant under `Γ`. So `R(u) f` is bounded by multiples of the infimum of
`H ^ N` over the orbit `Γ x`. -/
theorem norm_representation_le_of_mem {γ : G × D} (hγ : γ ∈ Γ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) (x : G × D) :
    ‖(representation ℂ _ (adelicSmoothFunctions I G D) u (toSmooth I H Γ J N f)).val x‖ ≤
      seminorm u f * H (γ * x) ^ N := by
  have h := representation_mem_leftInvariant (mem_uniformGrowthStage.1 (toSmooth_mem f)).2.1 u
  rw [← mem_leftInvariant_iff.1 h γ hγ x]
  exact norm_representation_le u f (γ * x)

/-- The seminorm `p_u(f)` is the best constant in the growth estimate for `R(u) f`. -/
theorem seminorm_le_iff (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) {c : ℝ} :
    seminorm u f ≤ c ↔ ∀ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) u
      (toSmooth I H Γ J N f)).val x‖ ≤ c * H x ^ N := by
  refine ⟨fun h x ↦ (norm_representation_le u f x).trans
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (H.nonneg x) N)), fun h ↦ ?_⟩
  exact Seminorm.weightedSup_le _ _ _ (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 1))
    (Real.rpow_pos_of_pos (H.pos 1) N)) (by simpa only [derivAt_apply] using h)

/-- The seminorm of a linear combination of elements of the enveloping algebra satisfies
`p_{∑ c_k v_k}(f) ≤ ∑ ‖c_k‖ * p_{v_k}(f)`. -/
theorem seminorm_sum_smul_le {κ : Type*} (s : Finset κ) (c : κ → ℂ)
    (v : κ → UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm (∑ k ∈ s, c k • v k) f ≤ ∑ k ∈ s, ‖c k‖ * seminorm (v k) f := by
  refine (seminorm_le_iff _ f).2 fun x ↦ ?_
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, Finset.sum_apply, Pi.smul_apply,
    Finset.sum_mul]
  refine norm_sum_le_of_le s fun k _ ↦ ?_
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_representation_le (v k) f x) (norm_nonneg _)

/-! ### The topology -/

variable (I H Γ J N) in
/-- The seminorms of the stage, indexed by the enveloping algebra. -/
def seminormFamily : SeminormFamily ℂ (UniformGrowthStage I H Γ J N)
    (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :=
  seminorm

@[simp]
theorem seminormFamily_apply (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    seminormFamily I H Γ J N u = seminorm u :=
  (rfl)

/-- The topology of the seminorms `sup_x ‖R(u) f x‖ / H x ^ N`. -/
instance instTopologicalSpace : TopologicalSpace (UniformGrowthStage I H Γ J N) :=
  (seminormFamily I H Γ J N).moduleFilterBasis.topology

variable (I H Γ J N) in
/-- The topology of the stage is that of the seminorms `sup_x ‖R(u) f x‖ / H x ^ N`. -/
theorem withSeminorms : WithSeminorms (seminormFamily I H Γ J N) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (UniformGrowthStage I H Γ J N) :=
  (withSeminorms I H Γ J N).isTopologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℂ (UniformGrowthStage I H Γ J N) :=
  (withSeminorms I H Γ J N).continuousSMul

/-- The uniform structure of the stage as a topological additive group. -/
instance instUniformSpace : UniformSpace (UniformGrowthStage I H Γ J N) :=
  fast_instance% (seminormFamily I H Γ J N).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (UniformGrowthStage I H Γ J N) :=
  (seminormFamily I H Γ J N).addGroupFilterBasis.isUniformAddGroup

/-- **The topology of the stage is locally convex.** -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (UniformGrowthStage I H Γ J N) :=
  (withSeminorms I H Γ J N).toLocallyConvexSpace

/-- The topology of the stage is given by its continuous complex seminorms. -/
instance instPolynormableSpace : PolynormableSpace ℂ (UniformGrowthStage I H Γ J N) :=
  (withSeminorms I H Γ J N).toPolynormableSpace

theorem continuous_seminorm (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    Continuous (seminorm u : Seminorm ℂ (UniformGrowthStage I H Γ J N)) :=
  (withSeminorms I H Γ J N).continuous_seminorm u

/-- **The topology of the stage is T1**, hence Hausdorff, since the stage is a topological additive
group. -/
instance instT1Space : T1Space (UniformGrowthStage I H Γ J N) :=
  -- The seminorm of `1` is a weighted supremum norm, so the seminorms separate points.
  (withSeminorms I H Γ J N).T1_of_separating fun f hf ↦ ⟨1, fun h ↦ hf <| ext <| Subtype.ext <|
    funext fun x ↦ by
      rw [seminormFamily_apply] at h
      simpa [h] using norm_representation_le 1 f x⟩

/-- Evaluation at a point is continuous. -/
theorem continuous_toSmooth_apply (x : G × D) :
    Continuous fun f : UniformGrowthStage I H Γ J N ↦ (toSmooth I H Γ J N f).val x := by
  refine WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms I H Γ J N)
    (derivAt 1 x) (Seminorm.IsBounded.of_real (q := fun _ : Unit ↦ normSeminorm ℂ ℂ)
      (fun _ ↦ ⟨{1}, H x ^ N, fun f ↦ ?_⟩) ()) |>.congr fun f ↦ by simp [derivAt_apply]
  simpa [derivAt_apply, mul_comm] using norm_representation_le 1 f x

/-- Evaluation at a point, as a continuous linear functional on the stage. -/
def evalCLM (x : G × D) : StrongDual ℂ (UniformGrowthStage I H Γ J N) :=
  ⟨LinearMap.proj x ∘ₗ (adelicSmoothFunctions I G D).toSubmodule.subtype ∘ₗ toSmooth I H Γ J N,
    continuous_toSmooth_apply x⟩

@[simp]
theorem evalCLM_apply (x : G × D) (f : UniformGrowthStage I H Γ J N) :
    evalCLM x f = (toSmooth I H Γ J N f).val x :=
  (rfl)

/-- **The seminorms of a family spanning the enveloping algebra define the topology.** -/
theorem withSeminorms_of_span_eq_top {κ : Type*}
    {v : κ → UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)}
    (hv : Submodule.span ℂ (Set.range v) = ⊤) :
    WithSeminorms fun k ↦ seminormFamily I H Γ J N (v k) := by
  refine (withSeminorms I H Γ J N).congr
    (Seminorm.IsBounded.of_real fun k ↦ ⟨{v k}, 1, fun f ↦ by simp⟩)
    (Seminorm.IsBounded.of_real fun u ↦ ?_)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hv.ge (Submodule.mem_top (x := u)))
  refine ⟨c.support, ∑ k ∈ c.support, ‖c k‖, fun f ↦ (seminorm_sum_smul_le _ c v f).trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
    (Seminorm.le_finset_sup_apply (p := fun k ↦ seminormFamily I H Γ J N (v k)) hk) (norm_nonneg _)

end UniformGrowthStage

end TauCeti
