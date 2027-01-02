/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.FiniteHecke.Basic
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Operations

/-!
# Finite Hecke operators on the spaces of uniform growth

Let `G` be a real Lie group, `D` a topological group and `ν` a complex-valued Haar measure on `D`.
For a height `H` on `G × D`, a subgroup `Γ` and a subgroup `J` of `D`, the space
`UniformGrowthStage I H Γ J N` consists of the smooth functions `f` on `G × D` of level `J`, left
invariant under `Γ`, such that every derivative of `f` in the archimedean variable is `O(H ^ N)`.
Its topology is defined by the seminorms `p_u(f) = sup |u f| / H ^ N`, for `u` in the enveloping
algebra. This file proves that the finite Hecke operators

`R(a) f (x, t) = ∫ a(s) f (x, t s) dν(s)`,

for `a` locally constant with compact support on `D`, are continuous between these spaces, with
the same exponent `N`.

On functions of level `J` the operator `R(a)` is one finite linear combination of right
translations by elements of `D`, and `H (x s) ^ N` is at most a constant multiple of `H x ^ N` for
each `s`. This gives a bound `p_u(R(a) f) ≤ C p_u(f)` in which `C` does not depend on `u`. If `ν` is
defined by a left-invariant Borel measure `m` which is finite on compact sets, `C` can be a constant
multiple of `∫ |a(s)| H(1, s) ^ k dm(s)` for some `k`, which does not depend on `J` either. If
moreover `H` is submultiplicative under `D` and `0 ≤ N`, it can be `∫ |a(s)| H(1, s) ^ N dm(s)`.

The source has an arbitrary open level `J`, and the level `J'` of the target is any subgroup which
fixes `a` under left translation.

For any subgroups `J₁` and `J₂` of `D`, a function `b` on `D` which is left invariant under `J₁`,
right invariant under `J₂` and supported on finitely many cosets of `J₂` defines an operator from
the space of level `J₂` to that of level `J₁`, by a finite sum over cosets and without a measure.
These operators are continuous for the same reason. In particular the Hecke algebra of the pair
`(D, J)` acts on the space of level `J`. If `J` is compact and open and `a` is a Hecke function,
`R(a)` is `ν(J)` times the operator of `a`.

## Main definitions

* `TauCeti.UniformGrowthStage.finiteHecke`: the continuous linear map `R(a)` from the space of level
  `J` to the space of level `J'`.
* `TauCeti.UniformGrowthStage.heckeOperatorL`: the continuous linear map from the space of level
  `J₂` to the space of level `J₁` defined by a finite sum over cosets of `J₂`.
* `TauCeti.UniformGrowthStage.heckeAction`: the action of the Hecke algebra of the pair
  `(D, J)` on the space of level `J` by continuous operators.

## Main results

* `TauCeti.UniformGrowthStage.exists_forall_seminorm_finiteHecke_le`: the bound by one constant for
  all seminorms. `TauCeti.UniformGrowthStage.exists_forall_seminorm_heckeAction_le` is the
  same for the Hecke algebra of `(D, J)`.
* `TauCeti.UniformGrowthStage.seminorm_finiteHecke_le_integral`,
  `TauCeti.UniformGrowthStage.seminorm_finiteHecke_le_integral_rpow`: for the Haar measure defined
  by a left-invariant Borel measure which is finite on compact sets, the bound by a weighted `L¹`
  norm of `a`, with the weight `H ^ N` if `0 ≤ N` and `H` is submultiplicative up to a constant.
* `TauCeti.UniformGrowthStage.finiteHecke_representation`,
  `TauCeti.UniformGrowthStage.finiteHecke_inclusion`,
  `TauCeti.UniformGrowthStage.finiteHecke_finiteHecke`: the operators commute with the enveloping
  algebra and with the inclusions between the spaces, and compose by convolution.
* `TauCeti.UniformGrowthStage.finiteHecke_rightTranslate`,
  `TauCeti.UniformGrowthStage.heckeAction_rightTranslate`: the operators of both kinds commute
  with right translation by `G`.
* `TauCeti.UniformGrowthStage.heckeAction_representation`,
  `TauCeti.UniformGrowthStage.heckeAction_inclusion`: the action of the Hecke algebra of
  `(D, J)` commutes with the enveloping algebra and with the inclusions at the level `J`.
* `TauCeti.UniformGrowthStage.finiteHecke_normalizedIndicator_inclusion`: for `K ≤ J` with `J`
  compact open, `R(e_J)` is a continuous projection of the space of level `K` onto the space of
  level `J`.
* `TauCeti.UniformGrowthStage.finiteHecke_eq_smul_heckeOperatorL`: if `J` is compact and open and
  `a` is right invariant under `J`, then `R(a)` is `ν(J)` times the sum over cosets of `J`.
* `TauCeti.UniformGrowthStage.finiteHecke_toCompactlySupported`: for a compact open subgroup `J`,
  the test function of a Hecke function `b` acts by `ν(J)` times the action of `b`.

## References

* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §3.4, p. 18.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, p. 18.
-/

public section

noncomputable section

open Asymptotics Function LocallyConstant MeasureTheory Representation
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti

open adelicSmoothFunctions HaarMeasureWithValues _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)}
  {J K : OpenSubgroup D} {J' K' : Subgroup D} {N N' : ℝ}
  {a b : compactlySupported ℂ D ℂ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniformGrowthStage

/-- The bound of a derivative at a point translated by `t` in `D`, from a bound of the height. -/
private theorem norm_mul_representation_translate_le {x : G × D} {t : D} {C b : ℝ}
    (h : H (x * (1, t)) ^ N ≤ C * (H x ^ N * b)) (z : ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J' N) :
    ‖z * (representation ℂ _ (adelicSmoothFunctions I G D) u (toSmooth I H Γ J' N f)).val
      (x.1, x.2 * t)‖ ≤ ‖z‖ * (seminorm u f * (C * (H x ^ N * b))) := by
  have hx : H (x.1, x.2 * t) ^ N ≤ C * (H x ^ N * b) := by simpa [Prod.mul_def] using h
  rw [norm_mul]
  gcongr
  exact (norm_representation_le u f _).trans (by gcongr)

section HeckeAlgebra

variable [ContinuousConstSMul (ConjAct D) D]

/-- **The bound by the heights of the translations.** If `f' = ∑ c_i R(t_i) f` for elements `t_i` of
`D`, and `H (x t_i) ^ N ≤ A * (H x ^ N * H (1, t_i) ^ k)`, then
`p_u(f') ≤ A * (∑ ‖c_i‖ * H (1, t_i) ^ k) * p_u(f)`. By `GroupHeight.exists_mul_rpow_le` every
height has such `A` and `k`, which depend only on `H` and `N`. -/
theorem seminorm_le_of_toSmooth_eq_sum {f : UniformGrowthStage I H Γ J' N}
    {f' : UniformGrowthStage I H Γ' K' N} {ι : Type*} {s : Finset ι} {c : ι → ℂ} {t : ι → D}
    (h : toSmooth I H Γ' K' N f' =
      ∑ i ∈ s, c i • finiteRightTranslate I G D (t i) (toSmooth I H Γ J' N f))
    {A k : ℝ} (hH : ∀ x, ∀ i ∈ s, H (x * (1, t i)) ^ N ≤ A * (H x ^ N * H (1, t i) ^ k))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    seminorm u f' ≤ A * (∑ i ∈ s, ‖c i‖ * H (1, t i) ^ k) * seminorm u f := by
  refine (seminorm_le_iff _ _).2 fun x ↦ ?_
  rw [h, map_sum]
  simp only [map_smul, ← finiteRightTranslate_representation, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply, Subalgebra.coe_smul, Pi.smul_apply, finiteRightTranslate_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i hi ↦
    (norm_mul_representation_translate_le (hH x i hi) (c i) u f).trans_eq (by ring)

/-- An operator which acts on the functions of level `J'` by one finite linear combination of right
translations by elements of `D` is bounded, by one constant for all seminorms. -/
private theorem exists_forall_seminorm_restrict_le
    {T : Module.End ℂ (adelicSmoothFunctions I G D)}
    (hT : ∀ f ∈ uniformGrowthStage I H Γ J' N, T f ∈ uniformGrowthStage I H Γ K' N)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (t : ι → D)
    (h : ∀ f : adelicSmoothFunctions I G D, f.val ∈ level I G J' →
      T f = ∑ i ∈ s, c i • finiteRightTranslate I G D (t i) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (f : UniformGrowthStage I H Γ J' N), seminorm u (restrict T hT f) ≤ C * seminorm u f := by
  obtain ⟨C, k, hC, hmul⟩ := H.exists_mul_rpow_le N
  have hH (t : D) : 0 ≤ H (1, t) := H.nonneg _
  exact ⟨C * ∑ i ∈ s, ‖c i‖ * H (1, t i) ^ (k : ℝ),
    mul_nonneg hC.le (Finset.sum_nonneg fun i _ ↦ by have := hH (t i); positivity), fun u f ↦
      seminorm_le_of_toSmooth_eq_sum (A := C) (k := k)
        ((toSmooth_restrict T hT f).trans (h _ (mem_uniformGrowthStage.1 (toSmooth_mem f)).1))
        (fun x i _ ↦ by simpa using hmul x (1, t i)) u⟩

section HeckeOperator

variable {J₁ J₂ : Subgroup D} {b : D → ℂ}

private theorem heckeOperator_mem_stage (hl : ∀ k ∈ J₁, ∀ t, b (k * t) = b t)
    (hr : ∀ t, ∀ k ∈ J₂, b (t * k) = b t) :
    ∀ f ∈ uniformGrowthStage I H Γ J₂ N,
      (finiteRightTranslate I G D).heckeOperator J₂ b f ∈ uniformGrowthStage I H Γ J₁ N := by
  intro f hf
  obtain ⟨hJ, hΓ, hN⟩ := mem_uniformGrowthStage.1 hf
  refine mem_uniformGrowthStage.2 ⟨mem_invariants_finiteRightTranslate_iff.1 ?_,
    heckeOperator_mem_leftInvariant b hΓ,
    heckeOperator_apply_mem (fun t _ f hf ↦ by
      simpa using rightTranslate_mem_uniformGrowth (1, t)
        (H.isBigO_rpow_comp_mul_right N (1, t)) hf) hN⟩
  rw [← weightSpace_one]
  exact heckeOperator_apply_mem_weightSpace hr (fun k t ↦ by simpa using hl k k.property t)
    (by rwa [weightSpace_one, mem_invariants_finiteRightTranslate_iff])

/-- The bound of `exists_forall_seminorm_heckeOperatorL_le`, from which the operator is defined. -/
private theorem exists_forall_seminorm_restrict_heckeOperator_le
    (hl : ∀ k ∈ J₁, ∀ t, b (k * t) = b t) (hr : ∀ t, ∀ k ∈ J₂, b (t * k) = b t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (f : UniformGrowthStage I H Γ J₂ N),
      seminorm u (restrict ((finiteRightTranslate I G D).heckeOperator J₂ b)
        (heckeOperator_mem_stage hl hr) f) ≤ C * seminorm u f := by
  by_cases hb : (support fun q : D ⧸ J₂ ↦ b q.out).Finite
  · exact exists_forall_seminorm_restrict_le _ hb.toFinset (fun q ↦ b q.out) (fun q ↦ q.out)
      fun f _ ↦ by simp [heckeOperator_eq_sum hb]
  · exact exists_forall_seminorm_restrict_le _ ∅ (fun q : D ⧸ J₂ ↦ b q.out) (fun q ↦ q.out)
      fun f _ ↦ by simp [heckeOperator_eq_zero_of_infinite_support hb]

/-- **Hecke operators between two levels.** Let `b` be a function on `D` which is left invariant
under `J₁` and right invariant under `J₂`. Then `f ↦ ∑ b(t) f(x, s t)`, the sum over representatives
`t` of the cosets `t J₂`, is a continuous linear map from the functions of level `J₂` to those of
level `J₁`, with the same growth exponent. The levels are arbitrary subgroups of `D`. If `b` is not
supported on finitely many cosets of `J₂`, the operator is `0`. -/
def heckeOperatorL (hl : ∀ k ∈ J₁, ∀ t, b (k * t) = b t) (hr : ∀ t, ∀ k ∈ J₂, b (t * k) = b t) :
    UniformGrowthStage I H Γ J₂ N →L[ℂ] UniformGrowthStage I H Γ J₁ N :=
  restrictL ((finiteRightTranslate I G D).heckeOperator J₂ b) (heckeOperator_mem_stage hl hr)
    fun u ↦ by
      obtain ⟨C, -, hC⟩ := exists_forall_seminorm_restrict_heckeOperator_le (I := I) (H := H)
        (Γ := Γ) (N := N) hl hr
      exact ⟨u, C, hC u⟩

variable (hl : ∀ k ∈ J₁, ∀ t, b (k * t) = b t) (hr : ∀ t, ∀ k ∈ J₂, b (t * k) = b t)

@[simp]
theorem toSmooth_heckeOperatorL (f : UniformGrowthStage I H Γ J₂ N) :
    toSmooth I H Γ J₁ N (heckeOperatorL hl hr f) =
      (finiteRightTranslate I G D).heckeOperator J₂ b (toSmooth I H Γ J₂ N f) := by
  rw [heckeOperatorL, restrictL_apply, toSmooth_restrict]

variable (I H Γ N) in
/-- The operator `heckeOperatorL` is bounded, by one constant for the seminorms of all elements of
the enveloping algebra. -/
theorem exists_forall_seminorm_heckeOperatorL_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (f : UniformGrowthStage I H Γ J₂ N),
      seminorm u (heckeOperatorL hl hr f) ≤ C * seminorm u f := by
  simpa only [heckeOperatorL, restrictL_apply] using
    exists_forall_seminorm_restrict_heckeOperator_le hl hr

/-- The operators `heckeOperatorL` commute with the enveloping algebra. -/
theorem heckeOperatorL_representation
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J₂ N) :
    heckeOperatorL hl hr (UniformGrowthStage.representation I H Γ J₂ N u f) =
      UniformGrowthStage.representation I H Γ J₁ N u (heckeOperatorL hl hr f) :=
  ext <| by
    simp only [toSmooth_heckeOperatorL, toSmooth_representation]
    exact (heckeOperator_apply_map_of_isTorsionFree (K := J₂) (f := b) _
      (fun t _ f ↦ (finiteRightTranslate_representation t u f).symm) _).symm

/-- The operators `heckeOperatorL` commute with the inclusions which shrink the group `Γ` and
enlarge the growth condition. -/
theorem heckeOperatorL_inclusion (hΓ : Γ' ≤ Γ)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (f : UniformGrowthStage I H Γ J₂ N) :
    heckeOperatorL hl hr (inclusion hΓ le_rfl h f) =
      inclusion hΓ le_rfl h (heckeOperatorL hl hr f) :=
  ext <| by simp

/-- The operators `heckeOperatorL` commute with right translation by the archimedean group. The
inclusions identify the levels `1 J₁ 1⁻¹` and `1 J₂ 1⁻¹` of the translates with `J₁` and `J₂`. -/
theorem heckeOperatorL_rightTranslate (g : G) (f : UniformGrowthStage I H Γ J₂ N) :
    heckeOperatorL hl hr (inclusion le_rfl (by simp) (isBigO_refl _ _)
        (UniformGrowthStage.rightTranslate (g, 1) f)) =
      inclusion le_rfl (by simp) (isBigO_refl _ _)
        (UniformGrowthStage.rightTranslate (g, 1) (heckeOperatorL hl hr f)) :=
  ext <| by
    rw [toSmooth_heckeOperatorL, toSmooth_inclusion, toSmooth_rightTranslate,
      toSmooth_inclusion, toSmooth_rightTranslate, toSmooth_heckeOperatorL]
    exact (heckeOperator_apply_map_of_isTorsionFree (K := J₂) (f := b) _
      (fun t _ f ↦ (finiteRightTranslate_rightTranslate t g f).symm) _).symm

end HeckeOperator

/-- The operator of a Hecke function, from which `heckeAction` is defined. -/
private def heckeCLM (b : J'.HeckeFunctionAlgebra ℂ) :
    UniformGrowthStage I H Γ J' N →L[ℂ] UniformGrowthStage I H Γ J' N :=
  heckeOperatorL (fun _ hk t ↦ b.isHeckeFunction.mul_left t hk)
    fun t _ hk ↦ b.isHeckeFunction.mul_right t hk

private theorem toSmooth_heckeCLM (b : J'.HeckeFunctionAlgebra ℂ)
    (f : UniformGrowthStage I H Γ J' N) :
    toSmooth I H Γ J' N (heckeCLM b f) =
      (finiteRightTranslate I G D).heckeOp J' b (toSmooth I H Γ J' N f) := by
  rw [heckeCLM, toSmooth_heckeOperatorL,
    heckeOperator_apply_eq_heckeOp _ b.isHeckeFunction.finite_support]

variable (I H Γ J' N) in
/-- **The Hecke algebra of `(D, J')` acts continuously on the functions of level `J'`**, for any
subgroup `J'` of `D`: a Hecke function `b` acts by the finite sum `∑ b(t) f(x, s t)` over
representatives `t` of the cosets of `J'`. -/
def heckeAction : J'.HeckeFunctionAlgebra ℂ →ₐ[ℂ]
    (UniformGrowthStage I H Γ J' N →L[ℂ] UniformGrowthStage I H Γ J' N) :=
  AlgHom.ofLinearMap
    { toFun := heckeCLM
      map_add' b c := ContinuousLinearMap.ext fun f ↦ ext <| by
        simp [toSmooth_heckeCLM, heckeOp_add_left _ b.isHeckeFunction.finite_support
          c.isHeckeFunction.finite_support]
      map_smul' c b := ContinuousLinearMap.ext fun f ↦ ext <| by
        simp [toSmooth_heckeCLM, heckeOp_smul_left _ b.isHeckeFunction.finite_support] }
    (ContinuousLinearMap.ext fun f ↦ ext <| by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, toSmooth_heckeCLM, one_apply_eq_self,
        Subgroup.HeckeFunctionAlgebra.coe_one] using
        heckeOp_indicator_one _ fun _ hu ↦ finiteRightTranslate_toSmooth_eq_self f hu)
    fun b c ↦ ContinuousLinearMap.ext fun f ↦ ext <| by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, toSmooth_heckeCLM]
      exact b.heckeOp_mul c _ fun _ hu ↦ finiteRightTranslate_toSmooth_eq_self f hu

/-- On the underlying smooth functions the action of the Hecke algebra is given by the algebraic
Hecke operators, finite sums over cosets. -/
@[simp]
theorem toSmooth_heckeAction (b : J'.HeckeFunctionAlgebra ℂ)
    (f : UniformGrowthStage I H Γ J' N) :
    toSmooth I H Γ J' N (heckeAction I H Γ J' N b f) =
      (finiteRightTranslate I G D).heckeOp J' b (toSmooth I H Γ J' N f) := by
  simpa only [heckeAction, AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk] using
    toSmooth_heckeCLM b f

/-- The action of a Hecke function `b` is the operator `heckeOperatorL` of `b`. -/
theorem heckeAction_eq_heckeOperatorL (b : J'.HeckeFunctionAlgebra ℂ) :
    heckeAction I H Γ J' N b = heckeOperatorL (fun _ hk t ↦ b.isHeckeFunction.mul_left t hk)
      fun t _ hk ↦ b.isHeckeFunction.mul_right t hk :=
  ContinuousLinearMap.ext fun f ↦ ext <| by
    rw [toSmooth_heckeAction, toSmooth_heckeOperatorL,
      heckeOperator_apply_eq_heckeOp _ b.isHeckeFunction.finite_support]

variable (I H Γ J' N) in
/-- The operator of a Hecke function is bounded, by one constant for the seminorms of all elements
of the enveloping algebra. -/
theorem exists_forall_seminorm_heckeAction_le (b : J'.HeckeFunctionAlgebra ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (f : UniformGrowthStage I H Γ J' N),
      seminorm u (heckeAction I H Γ J' N b f) ≤ C * seminorm u f := by
  simpa only [heckeAction_eq_heckeOperatorL] using
    exists_forall_seminorm_heckeOperatorL_le I H Γ N _ _

/-- The action of the Hecke algebra commutes with the enveloping algebra. -/
theorem heckeAction_representation (b : J'.HeckeFunctionAlgebra ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J' N) :
    heckeAction I H Γ J' N b (UniformGrowthStage.representation I H Γ J' N u f) =
      UniformGrowthStage.representation I H Γ J' N u (heckeAction I H Γ J' N b f) := by
  simp only [heckeAction_eq_heckeOperatorL, heckeOperatorL_representation]

/-- The action of the Hecke algebra commutes with the inclusions which shrink the group `Γ` and
enlarge the growth condition. -/
theorem heckeAction_inclusion (b : J'.HeckeFunctionAlgebra ℂ) (hΓ : Γ' ≤ Γ)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (f : UniformGrowthStage I H Γ J' N) :
    heckeAction I H' Γ' J' N' b (inclusion hΓ le_rfl h f) =
      inclusion hΓ le_rfl h (heckeAction I H Γ J' N b f) := by
  simp only [heckeAction_eq_heckeOperatorL, heckeOperatorL_inclusion]

/-- The action of the Hecke algebra commutes with right translation by the archimedean group. The
inclusion identifies the level `1 J' 1⁻¹` of the translate with `J'`. -/
theorem heckeAction_rightTranslate (b : J'.HeckeFunctionAlgebra ℂ) (g : G)
    (f : UniformGrowthStage I H Γ J' N) :
    heckeAction I H Γ J' N b (inclusion le_rfl (by simp) (isBigO_refl _ _)
        (UniformGrowthStage.rightTranslate (g, 1) f)) =
      inclusion le_rfl (by simp) (isBigO_refl _ _)
        (UniformGrowthStage.rightTranslate (g, 1) (heckeAction I H Γ J' N b f)) := by
  rw [heckeAction_eq_heckeOperatorL]
  exact heckeOperatorL_rightTranslate _ _ g f

end HeckeAlgebra

variable [T2Space D]

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul D] (ν : HaarMeasureWithValues ℂ D)

/-- `R(a)` maps the space of level `J` to that of level `J'`, for every height. -/
private theorem integratedAction_mem_stage
    (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a) :
    ∀ f ∈ uniformGrowthStage I H Γ J.toSubgroup N,
      integratedAction ν (finiteRightTranslate I G D) a f ∈ uniformGrowthStage I H Γ J' N :=
  fun _ hf ↦ integratedAction_mem_uniformGrowthStage ν a ha
    (fun t ↦ H.isBigO_rpow_comp_mul_right N (1, t)) (mem_uniformGrowthStage.1 hf).2.1
    (mem_uniformGrowthStage.1 hf).2.2

/-- The bound of `exists_forall_seminorm_finiteHecke_le`, from which the operator is defined. -/
private theorem exists_forall_seminorm_restrict_integratedAction_le
    (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (f : UniformGrowthStage I H Γ J.toSubgroup N),
      seminorm u (restrict (integratedAction ν (finiteRightTranslate I G D) a)
        (integratedAction_mem_stage ν ha) f) ≤ C * seminorm u f :=
  exists_forall_seminorm_restrict_le _ _ _ _ fun _ hf ↦
    integratedAction_eq_sum ν _ J a fun _ ht ↦ finiteRightTranslate_eq_self_of_mem_level hf ht

/-- **The finite Hecke operator `R(a)`** as a continuous linear map from the functions of open level
`J` to those of level `J'`, where `J'` fixes the test function `a` under left translation. The
growth exponent `N` does not change. -/
def finiteHecke (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a) :
    UniformGrowthStage I H Γ J.toSubgroup N →L[ℂ] UniformGrowthStage I H Γ J' N :=
  restrictL (integratedAction ν (finiteRightTranslate I G D) a) (integratedAction_mem_stage ν ha)
    fun u ↦ by
      obtain ⟨C, -, hC⟩ := exists_forall_seminorm_restrict_integratedAction_le (I := I) (H := H)
        (Γ := Γ) (J := J) (N := N) ν ha
      exact ⟨u, C, hC u⟩

variable (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a)

@[simp]
theorem toSmooth_finiteHecke (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    toSmooth I H Γ J' N (finiteHecke ν ha f) =
      integratedAction ν (finiteRightTranslate I G D) a (toSmooth I H Γ J.toSubgroup N f) := by
  rw [finiteHecke, restrictL_apply, toSmooth_restrict]

variable (I H Γ J N) in
/-- **The finite Hecke operators are bounded**, by one constant for the seminorms of all elements of
the enveloping algebra. -/
theorem exists_forall_seminorm_finiteHecke_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (f : UniformGrowthStage I H Γ J.toSubgroup N),
      seminorm u (finiteHecke ν ha f) ≤ C * seminorm u f := by
  simpa only [finiteHecke, restrictL_apply] using
    exists_forall_seminorm_restrict_integratedAction_le ν ha

/-- The finite Hecke operators commute with the enveloping algebra. -/
theorem finiteHecke_representation
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    finiteHecke ν ha (UniformGrowthStage.representation I H Γ J.toSubgroup N u f) =
      UniformGrowthStage.representation I H Γ J' N u (finiteHecke ν ha f) :=
  ext <| by simp [integratedAction_representation]

/-- The finite Hecke operators commute with the inclusions which shrink the level and the group `Γ`
and enlarge the growth condition. -/
theorem finiteHecke_inclusion (hΓ : Γ' ≤ Γ) (hJ : K ≤ J) (hK : K' ≤ J')
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    finiteHecke ν (hK.trans ha) (inclusion hΓ (OpenSubgroup.toSubgroup_le.2 hJ) h f) =
      inclusion hΓ hK h (finiteHecke ν ha f) :=
  ext <| by simp

/-- The finite Hecke operators commute with right translation by the archimedean group. The
inclusions identify the levels `1 J 1⁻¹` and `1 J' 1⁻¹` of the translates with `J` and `J'`. -/
theorem finiteHecke_rightTranslate (g : G) (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    finiteHecke (J := J) ν ha (inclusion le_rfl (by simp) (isBigO_refl _ _)
        (UniformGrowthStage.rightTranslate (g, 1) f)) =
      inclusion le_rfl (by simp) (isBigO_refl _ _)
        (UniformGrowthStage.rightTranslate (g, 1) (finiteHecke ν ha f)) :=
  ext <| by
    rw [toSmooth_finiteHecke, toSmooth_inclusion, toSmooth_rightTranslate, toSmooth_inclusion,
      toSmooth_rightTranslate, toSmooth_finiteHecke, integratedAction_rightTranslate]

end SeparatelyContinuousMul

section TopologicalGroup

variable [IsTopologicalGroup D] (ν : HaarMeasureWithValues ℂ D)
  (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a)

/-- **Finite Hecke operators compose by convolution**: `R(a) R(b) = R(a ⋆ b)`. -/
theorem finiteHecke_finiteHecke (hb : K.toSubgroup ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer b)
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    finiteHecke ν ha (finiteHecke ν hb f) =
      finiteHecke ν (ν.le_stabilizer_convolution ha b) f :=
  ext <| by simp [integratedAction_convolution]

section Measure

variable [MeasurableSpace D] [BorelSpace D] (m : Measure D) [m.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts m]

/-- **The bound by a weighted `L¹` norm.** If `H (x s) ^ N ≤ C * (H x ^ N * H (1, s) ^ k)` for `s`
in `D`, then `p_u(R(a) f) ≤ C * (∫ |a(s)| H(1, s) ^ k dm(s)) * p_u(f)`. Every height satisfies this
for some `C` and `k`, by `GroupHeight.exists_mul_rpow_le`. The constant does not depend on the level
of `f`. -/
theorem seminorm_finiteHecke_le_integral {C k : ℝ}
    (hH : ∀ x (t : D), H (x * (1, t)) ^ N ≤ C * (H x ^ N * H (1, t) ^ k))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    seminorm u (finiteHecke (ofMeasureRCLike ℂ m) ha f) ≤
      C * (∫ t, ‖a.val t‖ * H (1, t) ^ k ∂m) * seminorm u f := by
  refine (seminorm_le_iff _ _).2 fun x ↦ ?_
  rw [toSmooth_finiteHecke, ← integratedAction_representation,
    val_integratedAction_ofMeasureRCLike_apply, mul_assoc, mul_right_comm,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (.of_forall fun t ↦ ?_)
  · have hc : Continuous fun t : D ↦ ‖a.val t‖ * H (1, t) ^ k :=
      a.val.continuous.norm.mul <| (H.continuous.comp (by fun_prop)).rpow_const fun _ ↦
        .inl (H.pos _).ne'
    exact (hc.integrable_of_hasCompactSupport
      (mem_compactlySupported.1 a.property).norm.mul_right).const_mul _
  · exact (norm_mul_representation_translate_le (hH x t) (a.val t) u f).trans_eq (by ring)

/-- For a nonnegative exponent `N` and a height with `H (x s) ≤ C * (H x * H (1, s))` for `s` in
`D`, `p_u(R(a) f) ≤ C ^ N * (∫ |a(s)| H(1, s) ^ N dm(s)) * p_u(f)`. If `H` is submultiplicative,
`C = 1` is allowed. -/
theorem seminorm_finiteHecke_le_integral_rpow (hN : 0 ≤ N) {C : ℝ}
    (hH : ∀ x (t : D), H (x * (1, t)) ≤ C * (H x * H (1, t)))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    seminorm u (finiteHecke (ofMeasureRCLike ℂ m) ha f) ≤
      C ^ N * (∫ t, ‖a.val t‖ * H (1, t) ^ N ∂m) * seminorm u f :=
  seminorm_finiteHecke_le_integral ha m (fun x t ↦ by
    have hpos : 0 < H x * H (1, t) := mul_pos (H.pos _) (H.pos _)
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((H.nonneg _).trans (hH x t)) hpos
    rw [← Real.mul_rpow (H.nonneg _) (H.nonneg _), ← Real.mul_rpow hC hpos.le]
    exact Real.rpow_le_rpow (H.nonneg _) (hH x t) hN) u f

end Measure

section CompactOpen

variable (hJ : IsCompact (J : Set D))

/-- For `K ≤ J`, the operator of the normalized indicator `e_J`, from level `K` to level `J`, is a
left inverse of the inclusion of the functions of level `J` in those of level `K`. -/
@[simp]
theorem finiteHecke_normalizedIndicator_inclusion (h : IsUnit (ν (J.toCompactOpens hJ)))
    (hK : K ≤ J) (f : UniformGrowthStage I H Γ J.toSubgroup N) :
    finiteHecke ν (HeckeAlgebra.le_stabilizer_normalizedIndicator h)
      (inclusion le_rfl (OpenSubgroup.toSubgroup_le.2 hK) (isBigO_refl _ _) f) = f :=
  ext <| by
    rw [toSmooth_finiteHecke, toSmooth_inclusion,
      integratedAction_normalizedIndicator_eq_self_iff_mem_level]
    exact (mem_uniformGrowthStage.1 (toSmooth_mem f)).1

/-- **Integrals and coset sums.** Let `J` be compact and open and let `a` be a test function which
is right invariant under `J` and left invariant under `J'`. On the functions of level `J` the
operator `R(a)` is `ν(J)` times the sum over the cosets of `J`. -/
theorem finiteHecke_eq_smul_heckeOperatorL (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a)
    (hr : ∀ t, ∀ k ∈ J.toSubgroup, a.val (t * k) = a.val t) :
    finiteHecke ν ha = ν (J.toCompactOpens hJ) • heckeOperatorL (I := I) (H := H) (Γ := Γ)
      (N := N) (le_stabilizer_compactlySupportedRep_iff.1 ha) hr :=
  ContinuousLinearMap.ext fun f ↦ ext <| by
    rw [toSmooth_finiteHecke, ν.integratedAction_eq_smul_heckeOp J hJ _ a
      (fun u hu t ↦ hr t u hu) fun _ hu ↦ finiteRightTranslate_toSmooth_eq_self f hu]
    have hb : (support fun q : D ⧸ J.toSubgroup ↦ a.val q.out).Finite :=
      ((mem_compactlySupported.1 a.property).finite_image_mk J).subset fun q hq ↦
        ⟨q.out, subset_closure hq, q.out_eq'⟩
    simp [heckeOperator_apply_eq_heckeOp _ hb]

/-- **The finite Hecke operator of a Hecke function.** For a compact open subgroup `J`, the test
function of a Hecke function `b` acts by `ν(J)` times the action of `b`. -/
theorem finiteHecke_toCompactlySupported (b : J.toSubgroup.HeckeFunctionAlgebra ℂ) :
    finiteHecke ν (b.le_stabilizer_toCompactlySupported J hJ) =
      ν (J.toCompactOpens hJ) • heckeAction I H Γ J.toSubgroup N b :=
  ContinuousLinearMap.ext fun f ↦ ext <| by
    rw [toSmooth_finiteHecke, b.integratedAction_toCompactlySupported J hJ ν _ fun _ hu ↦
      finiteRightTranslate_toSmooth_eq_self f hu]
    simp

/-- At volume `1` the test function of a Hecke function `b` acts by `b`. -/
theorem finiteHecke_toCompactlySupported_of_volume_one (hν : ν (J.toCompactOpens hJ) = 1)
    (b : J.toSubgroup.HeckeFunctionAlgebra ℂ) :
    finiteHecke ν (b.le_stabilizer_toCompactlySupported J hJ) =
      heckeAction I H Γ J.toSubgroup N b := by
  rw [finiteHecke_toCompactlySupported, hν, one_smul]

end CompactOpen

end TopologicalGroup

end UniformGrowthStage

end TauCeti
