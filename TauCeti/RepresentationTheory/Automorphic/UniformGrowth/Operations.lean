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

* `TauCeti.UniformGrowthStage.inclusion`: the inclusion for a smaller level, a smaller group `Γ` and
  a larger weight. The weights may belong to different heights.
* `TauCeti.UniformGrowthStage.derivedAction`: the action of the enveloping algebra by continuous
  operators.
* `TauCeti.UniformGrowthStage.rightTranslate`: right translation, a continuous linear map to the
  stage of the conjugate level.

## Main results

* `TauCeti.UniformGrowthStage.seminorm_derivedAction`: the seminorms of a derivative.
* `TauCeti.UniformGrowthStage.seminorm_rightTranslate_le`,
  `TauCeti.UniformGrowthStage.seminorm_rightTranslate_le_rpow`: the seminorms of a right translate.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, p. 18.
-/

public section

noncomputable section

open Function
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

/-- An operator on smooth functions of finite level which maps one stage to another, as a linear map
between the stages. -/
private def restrictLM
    (T : adelicSmoothFunctions I G D →ₗ[ℂ] adelicSmoothFunctions I G D)
    (hT : ∀ f ∈ uniformGrowthStage I H Γ J N, T f ∈ uniformGrowthStage I H' Γ' J' N') :
    UniformGrowthStage I H Γ J N →ₗ[ℂ] UniformGrowthStage I H' Γ' J' N' where
  toFun f := mk (T (toSmooth I H Γ J N f)) (hT _ (toSmooth_mem f))
  map_add' f g := ext <| by simp
  map_smul' c f := ext <| by simp

/-- A linear map between the stages which is bounded for the seminorms is continuous. -/
private def restrictCLM
    (T : adelicSmoothFunctions I G D →ₗ[ℂ] adelicSmoothFunctions I G D)
    (hT : ∀ f ∈ uniformGrowthStage I H Γ J N, T f ∈ uniformGrowthStage I H' Γ' J' N')
    (hb : ∀ u, ∃ v, ∃ C : ℝ, ∀ f : UniformGrowthStage I H Γ J N,
      seminorm u (mk (T (toSmooth I H Γ J N f)) (hT _ (toSmooth_mem f))) ≤ C * seminorm v f) :
    UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H' Γ' J' N' where
  toLinearMap := restrictLM T hT
  cont := (withSeminorms I H Γ J N).continuous_of_isBounded (withSeminorms I H' Γ' J' N') _
    (Seminorm.IsBounded.of_real fun u ↦ by
      obtain ⟨v, C, h⟩ := hb u
      refine ⟨{v}, C, fun f ↦ ?_⟩
      simp only [Finset.sup_singleton, seminormFamily_apply]
      exact h f)

private theorem toSmooth_restrictCLM
    (T : adelicSmoothFunctions I G D →ₗ[ℂ] adelicSmoothFunctions I G D)
    (hT : ∀ f ∈ uniformGrowthStage I H Γ J N, T f ∈ uniformGrowthStage I H' Γ' J' N')
    (hb : ∀ u, ∃ v, ∃ C : ℝ, ∀ f : UniformGrowthStage I H Γ J N,
      seminorm u (mk (T (toSmooth I H Γ J N f)) (hT _ (toSmooth_mem f))) ≤ C * seminorm v f)
    (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H' Γ' J' N' (restrictCLM T hT hb f) = T (toSmooth I H Γ J N f) :=
  toSmooth_mk _ (hT _ (toSmooth_mem f))

/-- **The inclusion of the stages is continuous**, for a smaller level, a smaller group `Γ` and a
weight `H' ^ N'` which is larger up to a constant factor. For `H' = H` and `N ≤ N'` this is the
increase of the exponent. -/
def inclusion (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J) (h : ∃ C : ℝ, ∀ x, H x ^ N ≤ C * H' x ^ N') :
    UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H' Γ' J' N' :=
  restrictCLM LinearMap.id (uniformGrowthStage_le hΓ hJ H.nonneg h.choose_spec) fun u ↦
    ⟨u, h.choose, fun f ↦ (seminorm_le_iff _ _).2 fun x ↦ by
      rw [toSmooth_mk, LinearMap.id_apply, mul_comm h.choose, mul_assoc]
      refine (norm_representation_le u f x).trans ?_
      exact mul_le_mul_of_nonneg_left (h.choose_spec x) (apply_nonneg _ _)⟩

@[simp]
theorem toSmooth_inclusion (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : ∃ C : ℝ, ∀ x, H x ^ N ≤ C * H' x ^ N') (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H' Γ' J' N' (inclusion hΓ hJ h f) = toSmooth I H Γ J N f := by
  rw [inclusion, toSmooth_restrictCLM, LinearMap.id_apply]

theorem inclusion_injective (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : ∃ C : ℝ, ∀ x, H x ^ N ≤ C * H' x ^ N') :
    Injective (inclusion (I := I) hΓ hJ h) := fun f g hfg ↦
  ext <| by simpa using congrArg (toSmooth I H' Γ' J' N') hfg

theorem seminorm_inclusion_le (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J) {C : ℝ}
    (h : ∀ x, H x ^ N ≤ C * H' x ^ N')
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (inclusion hΓ hJ ⟨C, h⟩ f) ≤ C * seminorm u f := by
  refine (seminorm_le_iff _ _).2 fun x ↦ ?_
  rw [toSmooth_inclusion, mul_comm C, mul_assoc]
  exact (norm_representation_le u f x).trans
    (mul_le_mul_of_nonneg_left (h x) (apply_nonneg _ _))

private theorem seminorm_mk_representation
    (u v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (mk _ (representation_mem_uniformGrowthStage (toSmooth_mem f) v)) =
      seminorm (u * v) f := by
  simp only [seminorm_apply, toSmooth_mk, map_mul, mul_apply_eq_comp]

private def derivCLM (v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ J N :=
  restrictCLM (representation ℂ _ (adelicSmoothFunctions I G D) v)
    (fun _ hf ↦ representation_mem_uniformGrowthStage hf v) fun u ↦ ⟨u * v, 1, fun f ↦ by
      rw [one_mul, seminorm_mk_representation]⟩

private theorem toSmooth_derivCLM (v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ J N (derivCLM v f) =
      representation ℂ _ (adelicSmoothFunctions I G D) v (toSmooth I H Γ J N f) := by
  rw [derivCLM, toSmooth_restrictCLM]

variable (I H Γ J N) in
/-- **The derived action**: the enveloping algebra acts on the stage by continuous operators. -/
def derivedAction : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
    (UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ J N) where
  toFun := derivCLM
  map_one' := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_derivCLM]
  map_mul' u v := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_derivCLM]
  map_zero' := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_derivCLM]
  map_add' u v := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_derivCLM]
  commutes' c := ContinuousLinearMap.ext fun f ↦ ext <| by
    simp [toSmooth_derivCLM, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem toSmooth_derivedAction
    (v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ J N (derivedAction I H Γ J N v f) =
      representation ℂ _ (adelicSmoothFunctions I G D) v (toSmooth I H Γ J N f) := by
  rw [derivedAction, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    toSmooth_derivCLM]

/-- **The seminorms of a derivative**: `p_u(R(v) f) = p_{uv}(f)`. -/
theorem seminorm_derivedAction
    (u v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (derivedAction I H Γ J N v f) = seminorm (u * v) f := by
  simp only [seminorm_apply, toSmooth_derivedAction, map_mul, mul_apply_eq_comp]

section Translation

variable [ContinuousConstSMul (ConjAct D) D]

private theorem seminorm_mk_rightTranslate_le (y : G × D) {C : ℝ}
    (hC : ∀ x, H (x * y) ^ N ≤ C * H x ^ N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (mk _ (rightTranslate_mem_uniformGrowthStage H.nonneg y hC (toSmooth_mem f))) ≤
      C * seminorm (UniversalEnvelopingAlgebra.map ℂ
        ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u) f := by
  refine (seminorm_le_iff _ _).2 fun x ↦ ?_
  rw [toSmooth_mk, representation_rightTranslate, rightTranslate_apply, mul_comm C, mul_assoc]
  exact (norm_representation_le _ f (x * y)).trans
    (mul_le_mul_of_nonneg_left (hC x) (apply_nonneg _ _))

/-- **Right translation** by `y`, a continuous linear map to the stage of the conjugate level
`y_f J y_f⁻¹` with the same exponent. -/
def rightTranslate (y : G × D) :
    UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ (MulAut.conj y.2 • J) N :=
  restrictCLM (adelicSmoothFunctions.rightTranslate I G D y)
    (fun _ ↦ rightTranslate_mem_uniformGrowthStage H.nonneg y
      (H.exists_rpow_mul_le N y).choose_spec.2) fun u ↦
    ⟨_, _, seminorm_mk_rightTranslate_le y (H.exists_rpow_mul_le N y).choose_spec.2 u⟩

@[simp]
theorem toSmooth_rightTranslate (y : G × D) (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ (MulAut.conj y.2 • J) N (rightTranslate y f) =
      adelicSmoothFunctions.rightTranslate I G D y (toSmooth I H Γ J N f) :=
  toSmooth_restrictCLM _ _ _ f

/-- **The seminorms of a right translate.** -/
theorem seminorm_rightTranslate_le (y : G × D) {C : ℝ}
    (hC : ∀ x, H (x * y) ^ N ≤ C * H x ^ N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (rightTranslate y f) ≤ C * seminorm (UniversalEnvelopingAlgebra.map ℂ
      ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u) f := by
  rw [show rightTranslate y f = mk _ (rightTranslate_mem_uniformGrowthStage H.nonneg y hC
    (toSmooth_mem f)) from ext <| by rw [toSmooth_rightTranslate, toSmooth_mk]]
  exact seminorm_mk_rightTranslate_le y hC u f

/-- For a submultiplicative height and a nonnegative exponent,
`p_u(R(y) f) ≤ H y ^ N * p_{Ad(y∞⁻¹) u}(f)`. -/
theorem seminorm_rightTranslate_le_rpow (hN : 0 ≤ N) (y : G × D)
    (hy : ∀ x, H (x * y) ≤ H x * H y)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    seminorm u (rightTranslate y f) ≤ H y ^ N * seminorm (UniversalEnvelopingAlgebra.map ℂ
      ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u) f :=
  seminorm_rightTranslate_le y (fun x ↦ by
    rw [mul_comm, ← Real.mul_rpow (H.nonneg x) (H.nonneg y)]
    exact Real.rpow_le_rpow (H.nonneg _) (hy x) hN) u f

end Translation

end UniformGrowthStage

end TauCeti
