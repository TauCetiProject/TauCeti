/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Operators
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Restrict
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Periodic
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete

/-!
# Multiplication by bounded periodic functions on `L²_Λ`

Let `Λ` be a discrete group of periods of `EuclideanSpace ℝ (Fin n)` and `L²_Λ = H⁰_Λ` the space of
`Λ`-periodic functions that are square integrable over a fundamental domain. A measurable, almost
everywhere bounded and almost everywhere `Λ`-periodic function `a` acts on `L²_Λ` by a bounded
symmetric operator. This file proves the facts about these operators on which energy estimates with
variable coefficients rest: the norm bound, continuity and differentiability in a parameter on which
`a` depends only pointwise, and integration by parts with a `C¹` coefficient.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.IsMultiplier Λ a`: the function `a` is almost everywhere
  strongly measurable, bounded and `Λ`-periodic.
* `TauCeti.PartiallyPeriodicSobolev.mulL a`: multiplication by `a` on `L²_Λ`, for a multiplier `a`.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.norm_mulL_apply_le`: `‖a x‖ ≤ C ‖x‖` if `|a| ≤ C`.
* `TauCeti.PartiallyPeriodicSobolev.tendsto_mulL`: if the multipliers `a s` are uniformly bounded
  and converge pointwise, then the operators `mulL (a s)` converge strongly. They need not converge
  in norm.
* `TauCeti.PartiallyPeriodicSobolev.hasDerivAt_mulL`: the product rule for `s ↦ mulL (a s) (x s)`,
  when `a` has a bounded pointwise derivative in `s`.
* `TauCeti.PartiallyPeriodicSobolev.inner_mulL_weakDeriv_add`: integration by parts,
  `⟪a ∂ᵢx, y⟫ + ⟪a x, ∂ᵢy⟫ = -⟪(∂ᵢa) x, y⟫` for `x y : H¹_Λ` and a `C¹` multiplier `a`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {F : Set (EuclideanSpace ℝ (Fin n))} {a b : EuclideanSpace ℝ (Fin n) → ℝ}

/-- A multiplier of `L²_Λ`: an almost everywhere strongly measurable function that is almost
everywhere `Λ`-periodic and almost everywhere bounded. -/
structure IsMultiplier (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- A multiplier is almost everywhere strongly measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable a volume
  /-- A multiplier is almost everywhere periodic. -/
  ae_periodic : ∀ ℓ ∈ Λ, (fun x ↦ a (x + ℓ)) =ᵐ[volume] a
  /-- A multiplier is almost everywhere bounded. -/
  exists_bound : ∃ C, ∀ᵐ x, |a x| ≤ C

namespace IsMultiplier

/-- A continuous bounded periodic function is a multiplier. -/
theorem of_continuous (ha : Continuous a) (hper : ∀ ℓ ∈ Λ, Periodic a ℓ) {C : ℝ}
    (hC : ∀ x, |a x| ≤ C) : IsMultiplier Λ a :=
  ⟨ha.aestronglyMeasurable, fun ℓ hℓ ↦ .of_forall (hper ℓ hℓ), C, .of_forall hC⟩

/-- A constant function is a multiplier. -/
theorem const (c : ℝ) : IsMultiplier Λ fun _ ↦ c :=
  .of_continuous continuous_const (fun _ _ _ ↦ rfl) fun _ ↦ le_rfl

/-- The sum of two multipliers is a multiplier. -/
theorem add (ha : IsMultiplier Λ a) (hb : IsMultiplier Λ b) : IsMultiplier Λ fun x ↦ a x + b x := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  obtain ⟨D, hD⟩ := hb.exists_bound
  refine ⟨ha.aestronglyMeasurable.add hb.aestronglyMeasurable,
    fun ℓ hℓ ↦ (ha.ae_periodic ℓ hℓ).add (hb.ae_periodic ℓ hℓ), C + D, ?_⟩
  filter_upwards [hC, hD] with x h₁ h₂ using (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- A constant multiple of a multiplier is a multiplier. -/
theorem const_mul (ha : IsMultiplier Λ a) (c : ℝ) : IsMultiplier Λ fun x ↦ c * a x := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  refine ⟨ha.aestronglyMeasurable.const_mul c,
    fun ℓ hℓ ↦ (ha.ae_periodic ℓ hℓ).fun_comp (c * ·), |c| * C, ?_⟩
  filter_upwards [hC] with x h
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

/-- The negative of a multiplier is a multiplier. -/
theorem neg (ha : IsMultiplier Λ a) : IsMultiplier Λ fun x ↦ -a x := by
  simpa only [neg_one_mul] using ha.const_mul (-1)

/-- The difference of two multipliers is a multiplier. -/
theorem sub (ha : IsMultiplier Λ a) (hb : IsMultiplier Λ b) : IsMultiplier Λ fun x ↦ a x - b x := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- A finite sum of multipliers is a multiplier. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, IsMultiplier Λ (f i)) : IsMultiplier Λ fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (Λ := Λ) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end IsMultiplier

variable [DiscreteTopology Λ]

/-! ### The multiplication operators -/

private theorem eLpNorm_mul_le {x : sobolevSpace Λ 0} (ha : AEStronglyMeasurable a) {C : ℝ}
    (hC : ∀ᵐ z, |a z| ≤ C) :
    eLpNorm (fun z ↦ a z * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z) 2 (volume.restrict F) ≤
      ENNReal.ofReal C *
        eLpNorm (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) 2 (volume.restrict F) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (ha.mul (AEEqFun.aestronglyMeasurable _)).restrict (ae_restrict_of_ae ?_) 2
  filter_upwards [hC] with z hz
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

private theorem mk_mul_mem (ha : IsMultiplier Λ a) (x : sobolevSpace Λ 0) :
    AEEqFun.mk (fun z ↦ a z * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z)
      (ha.aestronglyMeasurable.mul (AEEqFun.aestronglyMeasurable _)) ∈ sobolevSpace Λ 0 := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  obtain ⟨C, hC⟩ := ha.exists_bound
  refine mk_mem_sobolevSpace hF _ (fun ℓ hℓ ↦ (ha.ae_periodic ℓ hℓ).mul (ae_periodic x hℓ)) ?_
  have hm : AEStronglyMeasurable (fun z ↦ a z * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z)
      (volume.restrict F) :=
    (ha.aestronglyMeasurable.mul (AEEqFun.aestronglyMeasurable _)).restrict
  rw [sobolevNormSq_zero, ← eLpNorm_two_sq_eq_lintegral hm]
  exact ENNReal.pow_lt_top ((eLpNorm_mul_le ha.aestronglyMeasurable hC).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_two_restrict hF x).eLpNorm_lt_top))

open Classical in
/-- Multiplication by `a`, as a linear map; zero if `a` is not a multiplier. -/
private noncomputable def mulₗ (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    sobolevSpace Λ 0 →ₗ[ℝ] sobolevSpace Λ 0 :=
  if ha : IsMultiplier Λ a then
    { toFun x := ⟨_, mk_mul_mem ha x⟩
      map_add' x y := sobolevSpace.ext <| by
        filter_upwards [AEEqFun.coeFn_mk _ (ha.aestronglyMeasurable.mul
            (AEEqFun.aestronglyMeasurable (x + y : sobolevSpace Λ 0).val)),
          AEEqFun.coeFn_mk _ (ha.aestronglyMeasurable.mul (AEEqFun.aestronglyMeasurable x.val)),
          AEEqFun.coeFn_mk _ (ha.aestronglyMeasurable.mul (AEEqFun.aestronglyMeasurable y.val)),
          AEEqFun.coeFn_add x.val y.val,
          AEEqFun.coeFn_add (AEEqFun.mk _ (ha.aestronglyMeasurable.mul
              (AEEqFun.aestronglyMeasurable x.val)))
            (AEEqFun.mk _ (ha.aestronglyMeasurable.mul (AEEqFun.aestronglyMeasurable y.val)))]
          with z h₁ h₂ h₃ h₄ h₅
        refine h₁.trans (Eq.trans ?_ h₅.symm)
        rw [Pi.add_apply, h₂, h₃, Pi.mul_apply, Submodule.coe_add, h₄, Pi.add_apply, mul_add]
        rfl -- the values of a product of functions
      map_smul' c x := sobolevSpace.ext <| by
        filter_upwards [AEEqFun.coeFn_mk _ (ha.aestronglyMeasurable.mul
            (AEEqFun.aestronglyMeasurable (c • x : sobolevSpace Λ 0).val)),
          AEEqFun.coeFn_mk _ (ha.aestronglyMeasurable.mul (AEEqFun.aestronglyMeasurable x.val)),
          AEEqFun.coeFn_smul c x.val,
          AEEqFun.coeFn_smul c (AEEqFun.mk _ (ha.aestronglyMeasurable.mul
              (AEEqFun.aestronglyMeasurable x.val)))] with z h₁ h₂ h₃ h₄
        refine h₁.trans (Eq.trans ?_ h₄.symm)
        rw [Pi.smul_apply, h₂, Pi.mul_apply, Submodule.coe_smul, h₃, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm, Pi.mul_apply] }
  else 0

private theorem mulₗ_ae_eq (ha : IsMultiplier Λ a) (x : sobolevSpace Λ 0) :
    (mulₗ a x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      fun z ↦ a z * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  rw [mulₗ, dite_eq_left ha]
  exact AEEqFun.coeFn_mk _ _

private theorem norm_mulₗ_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ z, |a z| ≤ C) (x : sobolevSpace Λ 0) :
    ‖mulₗ a x‖ ≤ C * ‖x‖ := by
  by_cases ha : IsMultiplier Λ a
  swap
  · rw [mulₗ, dite_eq_right ha, LinearMap.zero_apply, norm_zero]
    positivity
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  have h : ‖mulₗ a x‖ₑ ≤ ENNReal.ofReal C * ‖x‖ₑ := by
    rw [eNorm_eq_eLpNorm hF, eNorm_eq_eLpNorm hF,
      eLpNorm_congr_ae (ae_restrict_of_ae (mulₗ_ae_eq ha x))]
    exact eLpNorm_mul_le ha.aestronglyMeasurable hC
  rwa [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

private theorem exists_norm_mulₗ_le (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃ C, ∀ x : sobolevSpace Λ 0, ‖mulₗ a x‖ ≤ C * ‖x‖ := by
  by_cases ha : IsMultiplier Λ a
  · obtain ⟨C, hC⟩ := ha.exists_bound
    exact ⟨max C 0, norm_mulₗ_le (le_max_right _ _) (hC.mono fun _ h ↦ h.trans (le_max_left _ _))⟩
  · exact ⟨0, fun x ↦ by rw [mulₗ, dite_eq_right ha, LinearMap.zero_apply, norm_zero, zero_mul]⟩

/-- **Multiplication** by a multiplier `a` on `L²_Λ`. If `a` is not a multiplier, this is the zero
operator by convention. -/
noncomputable def mulL (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0 :=
  (mulₗ a).mkContinuousOfExistsBound (exists_norm_mulₗ_le a)

private theorem mulL_apply (a : EuclideanSpace ℝ (Fin n) → ℝ) (x : sobolevSpace Λ 0) :
    mulL a x = mulₗ a x :=
  LinearMap.mkContinuousOfExistsBound_apply _ _ _

/-- `mulL a x` is the class of the product `a x`. -/
theorem mulL_ae_eq (ha : IsMultiplier Λ a) (x : sobolevSpace Λ 0) :
    (mulL a x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      fun z ↦ a z * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  rw [mulL_apply]
  exact mulₗ_ae_eq ha x

/-- The operator of a function that is not a multiplier is zero by convention. -/
theorem mulL_of_not_isMultiplier (ha : ¬ IsMultiplier Λ a) :
    (mulL a : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = 0 := by
  ext1 x
  rw [mulL_apply, mulₗ, dite_eq_right ha, LinearMap.zero_apply, zero_apply]

/-- Multiplication by a function with `|a| ≤ C` almost everywhere increases the norm at most by the
factor `C`. -/
theorem norm_mulL_apply_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ z, |a z| ≤ C) (x : sobolevSpace Λ 0) :
    ‖mulL a x‖ ≤ C * ‖x‖ := by
  rw [mulL_apply]
  exact norm_mulₗ_le hC0 hC x

/-- Multiplication by `0` is zero. -/
@[simp]
theorem mulL_zero : (mulL (fun _ ↦ 0) : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = 0 :=
  ContinuousLinearMap.ext fun x ↦ norm_le_zero_iff.1
    ((norm_mulL_apply_le le_rfl (by simp) x).trans_eq (zero_mul _))

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem mulL_one : (mulL (fun _ ↦ 1) : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = .id ℝ _ :=
  ContinuousLinearMap.ext fun x ↦ sobolevSpace.ext <| by
    filter_upwards [mulL_ae_eq (.const 1) x] with z hz
    rw [hz, one_mul, ContinuousLinearMap.id_apply]

/-- Multiplication by a sum of two multipliers. -/
theorem mulL_add (ha : IsMultiplier Λ a) (hb : IsMultiplier Λ b) :
    (mulL (fun z ↦ a z + b z) : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = mulL a + mulL b :=
  ContinuousLinearMap.ext fun x ↦ sobolevSpace.ext <| by
    filter_upwards [mulL_ae_eq (ha.add hb) x, mulL_ae_eq ha x, mulL_ae_eq hb x,
      AEEqFun.coeFn_add (mulL a x).val (mulL b x).val] with z h₁ h₂ h₃ h₄
    rw [h₁, add_mul, ← h₂, ← h₃]
    exact h₄.symm

/-- Multiplication by a constant multiple of a function. -/
theorem mulL_const_mul (c : ℝ) (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    (mulL (fun z ↦ c * a z) : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = c • mulL a := by
  rcases eq_or_ne c 0 with rfl | hc
  · ext1 x
    simp
  by_cases ha : IsMultiplier Λ a
  · refine ContinuousLinearMap.ext fun x ↦ sobolevSpace.ext ?_
    filter_upwards [mulL_ae_eq (ha.const_mul c) x, mulL_ae_eq ha x,
      AEEqFun.coeFn_smul c (mulL a x).val] with z h₁ h₂ h₃
    rw [h₁, mul_assoc, ← h₂]
    exact h₃.symm
  · rw [mulL_of_not_isMultiplier ha, mulL_of_not_isMultiplier]
    · exact ContinuousLinearMap.ext fun _ ↦ (smul_zero c).symm
    exact fun h ↦ ha (by simpa [← mul_assoc, inv_mul_cancel₀ hc] using h.const_mul c⁻¹)

/-- Multiplication by the negative of a function. -/
theorem mulL_neg (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    (mulL (fun z ↦ -a z) : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = -mulL a := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h := congr($(mulL_const_mul (Λ := Λ) (-1) a) x)
  simpa only [neg_one_mul, smul_apply, neg_one_smul, neg_apply] using h

/-- Multiplication by a difference of two multipliers. -/
theorem mulL_sub (ha : IsMultiplier Λ a) (hb : IsMultiplier Λ b) :
    (mulL (fun z ↦ a z - b z) : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = mulL a - mulL b := by
  simp only [sub_eq_add_neg, mulL_add ha hb.neg, mulL_neg]

/-- Multiplication by a finite sum of multipliers. -/
theorem mulL_sum {ι : Type*} {s : Finset ι} {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, IsMultiplier Λ (f i)) :
    (mulL (fun z ↦ ∑ i ∈ s, f i z) : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) =
      ∑ i ∈ s, mulL (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mulL_zero]
  | insert i s hi ih =>
    have hs := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [mulL_add (hf i (Finset.mem_insert_self i s)) (.sum hs), ih hs]

/-- The inner product of `a x` and `y` is the integral of `a x y` over any fundamental domain. -/
theorem inner_mulL_left (hF : IsAddFundamentalDomain Λ F volume) (ha : IsMultiplier Λ a)
    (x y : sobolevSpace Λ 0) :
    ⟪mulL a x, y⟫_ℝ = ∫ z in F, a z * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z *
      (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  rw [inner_eq_setIntegral hF]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [mulL_ae_eq ha x] with z hz
  rw [hz]

/-- **Multiplication operators are symmetric.** -/
theorem inner_mulL_comm (a : EuclideanSpace ℝ (Fin n) → ℝ) (x y : sobolevSpace Λ 0) :
    ⟪mulL a x, y⟫_ℝ = ⟪x, mulL a y⟫_ℝ := by
  by_cases ha : IsMultiplier Λ a
  · obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
    rw [real_inner_comm (mulL a y) x, inner_mulL_left hF ha, inner_mulL_left hF ha]
    exact integral_congr_ae (.of_forall fun z ↦ by ring)
  · simp [mulL_of_not_isMultiplier ha]

/-! ### Dependence on a parameter -/

section Parameter

variable {ι : Type*} {l : Filter ι} {c : ι → EuclideanSpace ℝ (Fin n) → ℝ}
  {x : ι → sobolevSpace Λ 0} {x₀ : sobolevSpace Λ 0}

private theorem tendsto_mulL_zero [l.IsCountablyGenerated] {C : ℝ}
    (hc : ∀ᶠ s in l, IsMultiplier Λ (c s)) (hC : ∀ᶠ s in l, ∀ᵐ z, |c s z| ≤ C)
    (hlim : ∀ᵐ z, Tendsto (fun s ↦ c s z) l (𝓝 0)) (y : sobolevSpace Λ 0) :
    Tendsto (fun s ↦ mulL (c s) y) l (𝓝 0) := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  have hym : AEStronglyMeasurable (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) volume :=
    AEEqFun.aestronglyMeasurable _
  have h : Tendsto (fun s ↦ ∫ z in F, (c s z * (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z) ^ 2)
      l (𝓝 (∫ _ in F, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ C ^ 2 * (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z ^ 2)
      (hc.mono fun s hs ↦ ((hs.aestronglyMeasurable.mul hym).pow 2).restrict)
      (hC.mono fun s hs ↦ ae_restrict_of_ae ?_)
      ((memLp_two_restrict hF y).integrable_sq.const_mul _) (ae_restrict_of_ae ?_)
    · filter_upwards [hs] with z hz
      rw [mul_pow, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 hz).1 (abs_le.1 hz).2) (sq_nonneg _)
    · filter_upwards [hlim] with z hz
      simpa using (hz.mul_const _).pow 2
  have hn : Tendsto (fun s ↦ ‖mulL (c s) y‖ ^ 2) l (𝓝 0) := by
    rw [integral_zero] at h
    refine h.congr' (hc.mono fun s hs ↦ ?_)
    simp only [← real_inner_self_eq_norm_sq, inner_eq_setIntegral hF]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [mulL_ae_eq hs y] with z hz
    rw [hz, sq]
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using hn.sqrt)

/-- **Strong convergence of multiplication operators.** If the multipliers `c s` are uniformly
bounded and converge almost everywhere to a multiplier `b`, and `x s → x₀` in `L²_Λ`, then
`c s • x s → b • x₀` in `L²_Λ`. The convergence of the coefficients need not be uniform. -/
theorem tendsto_mulL [l.IsCountablyGenerated] {C : ℝ} (hc : ∀ᶠ s in l, IsMultiplier Λ (c s))
    (hC : ∀ᶠ s in l, ∀ᵐ z, |c s z| ≤ C) (hb : IsMultiplier Λ b)
    (hlim : ∀ᵐ z, Tendsto (fun s ↦ c s z) l (𝓝 (b z))) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun s ↦ mulL (c s) (x s)) l (𝓝 (mulL b x₀)) := by
  obtain ⟨D, hD⟩ := hb.exists_bound
  have h₁ : Tendsto (fun s ↦ mulL (c s) (x s - x₀)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s ↦ max C 0 * ‖x s - x₀‖) (hC.mono fun s hs ↦
      norm_mulL_apply_le (le_max_right _ _) (hs.mono fun _ h ↦ h.trans (le_max_left _ _)) _) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx).const_mul (max C 0)
  have h₂ : Tendsto (fun s ↦ mulL (fun z ↦ c s z - b z) x₀) l (𝓝 0) := by
    refine tendsto_mulL_zero (C := C + D) (hc.mono fun s hs ↦ hs.sub hb) (hC.mono fun s hs ↦ ?_) ?_
      x₀
    · filter_upwards [hs, hD] with z hz hz' using (abs_sub _ _).trans (add_le_add hz hz')
    · filter_upwards [hlim] with z hz using by simpa using hz.sub_const (b z)
  have h₃ := (h₁.add h₂).add_const (mulL b x₀)
  rw [add_zero, zero_add] at h₃
  refine h₃.congr' (hc.mono fun s hs ↦ ?_)
  rw [mulL_sub hs hb, sub_apply, map_sub]
  abel

/-- **The product rule for multiplication operators.** Let `x` be a differentiable curve in `L²_Λ`
and let `c s` be uniformly bounded multipliers for `s` near `t`, differentiable in `s` at every
point of space with derivative `c' s` bounded uniformly. Then `s ↦ c s • x s` is differentiable at
`t`, although `s ↦ mulL (c s)` need not be differentiable in the operator norm. -/
theorem hasDerivAt_mulL {c c' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {x : ℝ → sobolevSpace Λ 0}
    {x' : sobolevSpace Λ 0} {t C D : ℝ} (hc : ∀ᶠ s in 𝓝 t, IsMultiplier Λ (c s))
    (hC : ∀ᶠ s in 𝓝 t, ∀ᵐ z, |c s z| ≤ C) (hc't : IsMultiplier Λ (c' t))
    (hderiv : ∀ᶠ s in 𝓝 t, ∀ z, HasDerivAt (fun r ↦ c r z) (c' s z) s)
    (hD : ∀ᶠ s in 𝓝 t, ∀ z, |c' s z| ≤ D) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ mulL (c s) (x s)) (mulL (c t) x' + mulL (c' t) (x t)) t := by
  have hct := hc.self_of_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hderiv.and hD)
  rw [hasDerivAt_iff_tendsto_slope] at hx ⊢
  have h₁ : Tendsto (fun s ↦ mulL (c s) (slope x t s)) (𝓝[≠] t) (𝓝 (mulL (c t) x')) := by
    refine tendsto_mulL (hc.filter_mono nhdsWithin_le_nhds) (hC.filter_mono nhdsWithin_le_nhds) hct
      (.of_forall fun z ↦ ?_) hx
    exact (hderiv.self_of_nhds z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun s ↦ mulL (fun z ↦ (s - t)⁻¹ * (c s z - c t z)) (x t)) (𝓝[≠] t)
      (𝓝 (mulL (c' t) (x t))) := by
    refine tendsto_mulL (C := D) ((hc.filter_mono nhdsWithin_le_nhds).mono fun s hs ↦
      (hs.sub hct).const_mul _) ?_ hc't (.of_forall fun z ↦ ?_) tendsto_const_nhds
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hε), self_mem_nhdsWithin]
        with s hs hst
      refine .of_forall fun z ↦ ?_
      have h := (convex_ball t ε).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ ((hball r hr).1 z).hasDerivWithinAt) (fun r hr ↦ (hball r hr).2 z)
        (Metric.mem_ball_self hε) hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      rwa [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hst)), mul_comm]
    · refine (hasDerivAt_iff_tendsto_slope.1 (hderiv.self_of_nhds z)).congr fun s ↦ ?_
      rw [slope_def_field, div_eq_inv_mul]
  refine (h₁.add h₂).congr' ((hc.filter_mono nhdsWithin_le_nhds).mono fun s hs ↦ ?_)
  rw [mulL_const_mul, mulL_sub hs hct, slope_def_module, slope_def_module, map_smul, map_sub,
    smul_apply, sub_apply, ← smul_add]
  abel_nf

end Parameter

/-! ### Integration by parts -/

/-- **Integration by parts with a variable coefficient**: if `a` is a `C¹` multiplier whose `i`-th
partial derivative is a multiplier, then `⟪a ∂ᵢx, y⟫ + ⟪a x, ∂ᵢy⟫ = -⟪(∂ᵢa) x, y⟫` for
`x y : H¹_Λ`. The other partial derivatives of `a` may be unbounded. -/
theorem inner_mulL_weakDeriv_add (i : Fin n) (ha : IsMultiplier Λ a)
    (ha1 : ContDiff ℝ 1 a)
    (ha' : IsMultiplier Λ fun z ↦ fderiv ℝ a z (EuclideanSpace.single i 1))
    (x y : sobolevSpace Λ 1) :
    ⟪mulL a (weakDeriv i x), inclusion zero_le_one y⟫_ℝ +
        ⟪mulL a (inclusion zero_le_one x), weakDeriv i y⟫_ℝ =
      -⟪mulL (fun z ↦ fderiv ℝ a z (EuclideanSpace.single i 1)) (inclusion zero_le_one x),
        inclusion zero_le_one y⟫_ℝ := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  -- The product `a x` has the weak derivative `a ∂ᵢx + (∂ᵢa) x`.
  have hd : HasWeakLineDerivOn volume ⊤
      (mulL a (inclusion zero_le_one x) : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      (mulL a (weakDeriv i x) +
        mulL (fun z ↦ fderiv ℝ a z (EuclideanSpace.single i 1)) (inclusion zero_le_one x) :
          sobolevSpace Λ 0).val (EuclideanSpace.single i 1) := by
    refine (((hasWeakLineDerivOn_weakDeriv i x).contDiffOn_smul_of_ne_zero ha1.contDiffOn
      one_ne_zero).congr_ae (ae_restrict_of_ae ?_)).congr_ae_deriv (ae_restrict_of_ae ?_)
    · filter_upwards [mulL_ae_eq ha (inclusion zero_le_one x)] with z hz
      rw [hz, coe_inclusion, smul_eq_mul]
    · filter_upwards [mulL_ae_eq ha (weakDeriv i x), mulL_ae_eq ha' (inclusion zero_le_one x),
        AEEqFun.coeFn_add (mulL a (weakDeriv i x)).val
          (mulL (fun z ↦ fderiv ℝ a z (EuclideanSpace.single i 1)) (inclusion zero_le_one x)).val]
        with z h₁ h₂ h₃
      rw [Submodule.coe_add, h₃, Pi.add_apply, h₁, h₂, coe_inclusion, smul_eq_mul, smul_eq_mul]
  have h := hF.setIntegral_mul_eq_neg_of_hasWeakLineDerivOn hd (hasWeakLineDerivOn_weakDeriv i y)
    (fun _ hℓ ↦ ae_periodic _ hℓ) (fun _ hℓ ↦ ae_periodic y hℓ) (memLp_two_restrict hF _)
    (memLp_two_restrict hF _) (memLp_two_restrict hF y) (memLp_two_restrict hF _)
  rw [← coe_inclusion zero_le_one y, ← inner_eq_setIntegral hF, ← inner_eq_setIntegral hF,
    inner_add_left] at h
  linarith

end TauCeti.PartiallyPeriodicSobolev
