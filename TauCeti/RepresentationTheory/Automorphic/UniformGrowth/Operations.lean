/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Stage

/-!
# Operations on functions of uniform moderate growth with fixed level and exponent

Let `G` be the archimedean group, `D` the group of finite adelic points and `H` a height on
`G × D`. The space `UniformGrowthStage I H Γ J N` of functions of level `J`, left invariant under
`Γ`, whose derivatives are bounded by multiples of `H ^ N` carries the topology of the seminorms
`p_u(f) = sup_x ‖R(u) f x‖ / H x ^ N`, for `u` in the enveloping algebra. This file proves that the
following maps between these spaces are continuous:

* the inclusions for a smaller level, a smaller group `Γ` and a larger weight `H ^ N`, in
  particular for a larger exponent;
* the derived action of the enveloping algebra, with `p_u(R(v) f) = p_{uv}(f)`;
* right translation by `y`, which conjugates the level by the finite component of `y`. If
  `H (x * y) ^ N ≤ C * H x ^ N` for all `x`, then `p_u(R(y) f) ≤ C * p_{Ad(y∞⁻¹) u}(f)`. For a
  submultiplicative height and `0 ≤ N` one can take `C = H y ^ N`.

## Main definitions

* `TauCeti.UniformGrowthStage.restrictL`: the continuous linear map between two stages given by an
  operator on smooth functions which is bounded for the seminorms.
* `TauCeti.UniformGrowthStage.inclusion`: the inclusion for a smaller level, a smaller group `Γ` and
  a larger weight. The weights may belong to different heights.
* `TauCeti.UniformGrowthStage.representation`: the action of the enveloping algebra by continuous
  operators.
* `TauCeti.UniformGrowthStage.rightTranslate`: right translation, a continuous linear map to the
  stage of the conjugate level.

## Main results

* `TauCeti.UniformGrowthStage.isClosedEmbedding_inclusion`: shrinking the level and the group `Γ`,
  with a fixed weight, is a closed embedding.
* `TauCeti.UniformGrowthStage.seminorm_representation`: the seminorms of a derivative.
* `TauCeti.UniformGrowthStage.seminorm_rightTranslate_le`,
  `TauCeti.UniformGrowthStage.seminorm_rightTranslate_le_rpow`: the seminorms of a right translate.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, p. 18.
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

namespace UniformGrowthStage

/-- An operator on smooth functions of finite level which maps one stage to another and is bounded
for the seminorms, as a continuous linear map between the stages. -/
def restrictL
    (T : adelicSmoothFunctions I G D →ₗ[ℂ] adelicSmoothFunctions I G D)
    (hT : ∀ f ∈ uniformGrowthStage I H Γ J N, T f ∈ uniformGrowthStage I H' Γ' J' N')
    (hb : ∀ u, ∃ v, ∃ C : ℝ, ∀ f : UniformGrowthStage I H Γ J N,
      seminorm u (restrict T hT f) ≤ C * seminorm v f) :
    UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H' Γ' J' N' where
  toLinearMap := restrict T hT
  cont := (withSeminorms I H Γ J N).continuous_of_isBounded (withSeminorms I H' Γ' J' N') _
    (Seminorm.IsBounded.of_real fun u ↦ by
      obtain ⟨v, C, h⟩ := hb u
      exact ⟨{v}, C, fun f ↦ by simpa using h f⟩)

@[simp]
theorem restrictL_apply
    (T : adelicSmoothFunctions I G D →ₗ[ℂ] adelicSmoothFunctions I G D)
    (hT : ∀ f ∈ uniformGrowthStage I H Γ J N, T f ∈ uniformGrowthStage I H' Γ' J' N')
    (hb : ∀ u, ∃ v, ∃ C : ℝ, ∀ f : UniformGrowthStage I H Γ J N,
      seminorm u (restrict T hT f) ≤ C * seminorm v f)
    (f : UniformGrowthStage I H Γ J N) : restrictL T hT hb f = restrict T hT f :=
  (rfl)

/-- The constant in a big-O bound by a real power of a height. -/
private theorem exists_le_mul_rpow {a : G × D → ℝ} (h : a =O[⊤] fun x ↦ H x ^ N) :
    ∃ C : ℝ, ∀ x, a x ≤ C * H x ^ N := by
  obtain ⟨C, hC⟩ := isBigO_top.1 h
  refine ⟨C, fun x ↦ (Real.le_norm_self _).trans ?_⟩
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (H.nonneg x) N)] using hC x

private theorem seminorm_restrict_id_le {C : ℝ} (h : ∀ x, H x ^ N ≤ C * H' x ^ N')
    (hT : ∀ f ∈ uniformGrowthStage I H Γ J N, LinearMap.id f ∈ uniformGrowthStage I H' Γ' J' N')
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (restrict LinearMap.id hT f) ≤ C * seminorm u f := by
  refine (seminorm_le_iff _ _).2 fun x ↦ ?_
  rw [toSmooth_restrict, LinearMap.id_apply, mul_comm C, mul_assoc]
  exact (norm_representation_le u f x).trans
    (mul_le_mul_of_nonneg_left (h x) (apply_nonneg _ _))

/-- **The inclusion of the stages is continuous**, for a smaller level, a smaller group `Γ` and a
weight `H' ^ N'` which is larger up to a constant factor. For `H' = H` and `hN : N ≤ N'` this is the
increase of the exponent, and the hypothesis on the weights is
`(isBigO_refl _ _).rpow_right_of_le (.of_forall H.one_le) hN`. -/
def inclusion (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J) (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') :
    UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H' Γ' J' N' :=
  restrictL LinearMap.id (fun _ hf ↦ by simpa using uniformGrowthStage_le hΓ hJ h hf) fun u ↦ by
    obtain ⟨C, hC⟩ := exists_le_mul_rpow h
    exact ⟨u, C, seminorm_restrict_id_le hC _ u⟩

@[simp]
theorem toSmooth_inclusion (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H' Γ' J' N' (inclusion hΓ hJ h f) = toSmooth I H Γ J N f := by
  rw [inclusion, restrictL_apply, toSmooth_restrict, LinearMap.id_apply]

theorem inclusion_injective (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') :
    Injective (inclusion (I := I) hΓ hJ h) := fun f g hfg ↦
  ext <| by simpa using congrArg (toSmooth I H' Γ' J' N') hfg

/-- If `H ^ N ≤ C * H' ^ N'`, the inclusion `ι` of the stages satisfies `p_u(ι f) ≤ C * p_u(f)`. -/
theorem seminorm_inclusion_le (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') {C : ℝ} (hC : ∀ x, H x ^ N ≤ C * H' x ^ N')
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (inclusion hΓ hJ h f) ≤ C * seminorm u f := by
  rw [inclusion, restrictL_apply]
  exact seminorm_restrict_id_le hC _ u f

/-- The inclusion for a smaller level and a smaller group `Γ`, with the same weight, preserves the
seminorms. -/
@[simp]
theorem seminorm_inclusion (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (inclusion hΓ hJ (isBigO_refl _ _) f : UniformGrowthStage I H Γ' J' N) =
      seminorm u f := by
  simp only [seminorm_apply, toSmooth_inclusion]

/-- **Shrinking the level and the group `Γ` is a closed embedding.** For a fixed weight `H ^ N` the
stage of `Γ` and `J` is a closed subspace of the stage of `Γ' ≤ Γ` and `J' ≤ J`, with the induced
topology. -/
theorem isClosedEmbedding_inclusion (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J) :
    Topology.IsClosedEmbedding (inclusion hΓ hJ (isBigO_refl _ _) :
      UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ' J' N) := by
  let ι : UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ' J' N :=
    inclusion hΓ hJ (isBigO_refl _ _)
  refine ⟨⟨⟨?_⟩, inclusion_injective _ _ _⟩, ?_⟩
  · -- The seminorms of the source are those induced by the inclusion.
    obtain ⟨h⟩ := ι.toLinearMap.withSeminorms_induced (withSeminorms I H Γ' J' N)
    have hq : (seminormFamily I H Γ' J' N).comp ι.toLinearMap = seminormFamily I H Γ J N :=
      funext fun u ↦ Seminorm.ext fun f ↦ by
        simp [ι, SeminormFamily.comp_apply]
    rw [hq] at h
    exact (withSeminorms I H Γ J N).topology_eq_withSeminorms.trans h.symm
  · -- Level `J` and left invariance under `Γ` are equalities between values.
    have hr : Set.range ι =
        {f | ∀ x, ∀ t, ∀ u ∈ J, (toSmooth I H Γ' J' N f).val (x, t * u) =
          (toSmooth I H Γ' J' N f).val (x, t)} ∩
        {f | ∀ γ ∈ Γ, ∀ x, (toSmooth I H Γ' J' N f).val (γ * x) =
          (toSmooth I H Γ' J' N f).val x} := by
      refine Set.Subset.antisymm ?_ fun f hf ↦ ?_
      · rintro _ ⟨f, rfl⟩
        obtain ⟨hfJ, hfΓ, -⟩ := mem_uniformGrowthStage.1 (toSmooth_mem f)
        simp only [ι, Set.mem_inter_iff, Set.mem_ofPred_eq, toSmooth_inclusion]
        exact ⟨fun x t u hu ↦ mem_rightTranslationStabilizer.1 ((mem_level_iff.1 hfJ).2 x hu) t,
          mem_leftInvariant_iff.1 hfΓ⟩
      · have hf' := mem_uniformGrowthStage.1 (toSmooth_mem f)
        exact ⟨mk _ (mem_uniformGrowthStage.2 ⟨mem_level_iff.2 ⟨(mem_level_iff.1 hf'.1).1,
          fun x u hu ↦ mem_rightTranslationStabilizer.2 fun t ↦ hf.1 x t u hu⟩,
          mem_leftInvariant_iff.2 hf.2, hf'.2.2⟩), ext <| by simp [ι]⟩
    have hc : IsClosed (Set.range ι) := by
      rw [hr]
      simp only [Set.ofPred_forall]
      exact .inter
        (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter
          fun _ ↦ isClosed_eq (continuous_toSmooth_apply _) (continuous_toSmooth_apply _))
        (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (continuous_toSmooth_apply _) (continuous_toSmooth_apply _))
    exact hc

private theorem seminorm_restrict_representation
    (u v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (restrict (representation ℂ _ (adelicSmoothFunctions I G D) v)
      (fun _ hf ↦ representation_mem_uniformGrowthStage hf v) f) = seminorm (u * v) f := by
  simp only [seminorm_apply, toSmooth_restrict, map_mul, mul_apply_eq_comp]

private def reprCLM (v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ J N :=
  restrictL (representation ℂ _ (adelicSmoothFunctions I G D) v)
    (fun _ hf ↦ representation_mem_uniformGrowthStage hf v) fun u ↦
    ⟨u * v, 1, fun f ↦ by rw [one_mul, seminorm_restrict_representation]⟩

private theorem toSmooth_reprCLM (v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ J N (reprCLM v f) =
      representation ℂ _ (adelicSmoothFunctions I G D) v (toSmooth I H Γ J N f) := by
  rw [reprCLM, restrictL_apply, toSmooth_restrict]

variable (I H Γ J N) in
/-- **The derived action**: the enveloping algebra acts on the stage by continuous operators. On the
underlying smooth functions it is `TauCeti.UniversalEnvelopingAlgebra.representation`. -/
protected def representation : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
    (UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ J N) where
  toFun := reprCLM
  map_one' := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_reprCLM]
  map_mul' u v := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_reprCLM]
  map_zero' := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_reprCLM]
  map_add' u v := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_reprCLM]
  commutes' c := ContinuousLinearMap.ext fun f ↦ ext <| by
    simp [toSmooth_reprCLM, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem toSmooth_representation
    (v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ J N (UniformGrowthStage.representation I H Γ J N v f) =
      representation ℂ _ (adelicSmoothFunctions I G D) v (toSmooth I H Γ J N f) := by
  simp [UniformGrowthStage.representation, toSmooth_reprCLM]

/-- **The seminorms of a derivative**: `p_u(R(v) f) = p_{uv}(f)`. -/
@[simp]
theorem seminorm_representation
    (u v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (UniformGrowthStage.representation I H Γ J N v f) = seminorm (u * v) f := by
  simp only [seminorm_apply, toSmooth_representation, map_mul, mul_apply_eq_comp]

section Translation

variable [ContinuousConstSMul (ConjAct D) D]

private theorem seminorm_restrict_rightTranslate_le (y : G × D) {C : ℝ}
    (hC : ∀ x, H (x * y) ^ N ≤ C * H x ^ N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (restrict (adelicSmoothFunctions.rightTranslate I G D y)
        (fun _ ↦ rightTranslate_mem_uniformGrowthStage y (H.isBigO_rpow_comp_mul_right N y)) f) ≤
      C * seminorm (UniversalEnvelopingAlgebra.map ℂ
        ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u) f := by
  refine (seminorm_le_iff _ _).2 fun x ↦ ?_
  rw [toSmooth_restrict, representation_rightTranslate, rightTranslate_apply, ← Prod.mul_def,
    mul_comm C, mul_assoc]
  exact (norm_representation_le _ f (x * y)).trans
    (mul_le_mul_of_nonneg_left (hC x) (apply_nonneg _ _))

/-- **Right translation** by `y`, a continuous linear map to the stage of the conjugate level
`y_f J y_f⁻¹` with the same exponent. -/
protected def rightTranslate (y : G × D) :
    UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ (MulAut.conj y.2 • J) N :=
  restrictL (adelicSmoothFunctions.rightTranslate I G D y)
    (fun _ ↦ rightTranslate_mem_uniformGrowthStage y (H.isBigO_rpow_comp_mul_right N y))
    fun u ↦ by
    obtain ⟨C, hC⟩ := exists_le_mul_rpow (H.isBigO_rpow_comp_mul_right N y)
    exact ⟨_, C, seminorm_restrict_rightTranslate_le y hC u⟩

@[simp]
theorem toSmooth_rightTranslate (y : G × D) (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ (MulAut.conj y.2 • J) N (UniformGrowthStage.rightTranslate y f) =
      adelicSmoothFunctions.rightTranslate I G D y (toSmooth I H Γ J N f) := by
  rw [UniformGrowthStage.rightTranslate, restrictL_apply, toSmooth_restrict]

/-- **The seminorms of a right translate.** If `H (x * y) ^ N ≤ C * H x ^ N` for all `x`, then
`p_u(R(y) f) ≤ C * p_{Ad(y∞⁻¹) u}(f)`. -/
theorem seminorm_rightTranslate_le (y : G × D) {C : ℝ}
    (hC : ∀ x, H (x * y) ^ N ≤ C * H x ^ N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (UniformGrowthStage.rightTranslate y f) ≤
      C * seminorm (UniversalEnvelopingAlgebra.map ℂ
        ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u) f := by
  rw [UniformGrowthStage.rightTranslate, restrictL_apply]
  exact seminorm_restrict_rightTranslate_le y hC u f

/-- For a submultiplicative height and a nonnegative exponent,
`p_u(R(y) f) ≤ H y ^ N * p_{Ad(y∞⁻¹) u}(f)`. -/
theorem seminorm_rightTranslate_le_rpow (hN : 0 ≤ N) (y : G × D)
    (hy : ∀ x, H (x * y) ≤ H x * H y)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (UniformGrowthStage.rightTranslate y f) ≤
      H y ^ N * seminorm (UniversalEnvelopingAlgebra.map ℂ
        ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u) f :=
  seminorm_rightTranslate_le y (fun x ↦ by
    rw [mul_comm, ← Real.mul_rpow (H.nonneg x) (H.nonneg y)]
    exact Real.rpow_le_rpow (H.nonneg _) (hy x) hN) u f

end Translation

end UniformGrowthStage

end TauCeti
