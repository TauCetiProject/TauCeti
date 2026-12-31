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

/-- Being a multiplier depends only on the almost everywhere class of the function. -/
theorem congr_ae (ha : IsMultiplier Λ a) (h : a =ᵐ[volume] b) : IsMultiplier Λ b := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  refine ⟨ha.aestronglyMeasurable.congr h, fun ℓ hℓ ↦ ?_, C, ?_⟩
  · exact ((measurePreserving_add_right volume ℓ).quasiMeasurePreserving.ae_eq_comp h).symm.trans
      ((ha.ae_periodic ℓ hℓ).trans h)
  · filter_upwards [hC, h] with x h₁ h₂ using h₂ ▸ h₁

/-- The sum of two multipliers is a multiplier. -/
theorem add (ha : IsMultiplier Λ a) (hb : IsMultiplier Λ b) : IsMultiplier Λ fun x ↦ a x + b x := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  obtain ⟨D, hD⟩ := hb.exists_bound
  refine ⟨ha.aestronglyMeasurable.add hb.aestronglyMeasurable,
    fun ℓ hℓ ↦ (ha.ae_periodic ℓ hℓ).add (hb.ae_periodic ℓ hℓ), C + D, ?_⟩
  filter_upwards [hC, hD] with x h₁ h₂ using (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- The product of two multipliers is a multiplier. -/
theorem mul (ha : IsMultiplier Λ a) (hb : IsMultiplier Λ b) : IsMultiplier Λ fun x ↦ a x * b x := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  obtain ⟨D, hD⟩ := hb.exists_bound
  refine ⟨ha.aestronglyMeasurable.mul hb.aestronglyMeasurable,
    fun ℓ hℓ ↦ (ha.ae_periodic ℓ hℓ).mul (hb.ae_periodic ℓ hℓ), C * D, ?_⟩
  filter_upwards [hC, hD] with x h₁ h₂
  rw [abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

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

/-- An almost everywhere limit of uniformly bounded multipliers is a multiplier. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {c : ι → EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hc : ∀ᶠ s in l, IsMultiplier Λ (c s))
    (hC : ∀ᶠ s in l, ∀ᵐ x, |c s x| ≤ C)
    (hlim : ∀ᵐ x, Tendsto (fun s ↦ c s x) l (𝓝 (b x))) : IsMultiplier Λ b := by
  -- Along a sequence, countably many null sets can be discarded.
  obtain ⟨u, hu⟩ := exists_seq_tendsto l
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hu.eventually (hc.and hC))
  have hu' : Tendsto (fun m ↦ u (m + k)) atTop l := hu.comp (tendsto_add_atTop_nat k)
  have hv (m : ℕ) := hk (m + k) (Nat.le_add_left k m)
  have hlim' : ∀ᵐ x, Tendsto (fun m ↦ c (u (m + k)) x) atTop (𝓝 (b x)) :=
    hlim.mono fun x hx ↦ hx.comp hu'
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hv m).1.aestronglyMeasurable) hlim',
    fun ℓ hℓ ↦ ?_, C, ?_⟩
  · filter_upwards [hlim', (measurePreserving_add_right volume ℓ).quasiMeasurePreserving.ae hlim',
      ae_all_iff.2 fun m ↦ (hv m).1.ae_periodic ℓ hℓ] with x h₁ h₂ h₃
    exact tendsto_nhds_unique (h₂.congr h₃) h₁
  · filter_upwards [hlim', ae_all_iff.2 fun m ↦ (hv m).2] with x h₁ h₂
    exact le_of_tendsto' h₁.abs h₂

end IsMultiplier

/-- Of two functions that agree almost everywhere, one is a multiplier if and only if the other
is. -/
theorem isMultiplier_congr_ae (h : a =ᵐ[volume] b) : IsMultiplier Λ a ↔ IsMultiplier Λ b :=
  ⟨fun ha ↦ ha.congr_ae h, fun hb ↦ hb.congr_ae h.symm⟩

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

private theorem norm_mulₗ_le {C : ℝ} (hC : ∀ᵐ z, |a z| ≤ C) (x : sobolevSpace Λ 0) :
    ‖mulₗ a x‖ ≤ C * ‖x‖ := by
  have hC0 : 0 ≤ C := have ⟨_, hz⟩ := hC.exists; (abs_nonneg _).trans hz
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
  · exact ha.exists_bound.imp fun _ ↦ norm_mulₗ_le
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
theorem norm_mulL_apply_le {C : ℝ} (hC : ∀ᵐ z, |a z| ≤ C) (x : sobolevSpace Λ 0) :
    ‖mulL a x‖ ≤ C * ‖x‖ := by
  rw [mulL_apply]
  exact norm_mulₗ_le hC x

/-- Functions that agree almost everywhere have the same multiplication operator. -/
theorem mulL_congr_ae (h : a =ᵐ[volume] b) :
    (mulL a : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = mulL b := by
  by_cases ha : IsMultiplier Λ a
  · refine ContinuousLinearMap.ext fun x ↦ sobolevSpace.ext ?_
    filter_upwards [mulL_ae_eq ha x, mulL_ae_eq (ha.congr_ae h) x, h] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  · rw [mulL_of_not_isMultiplier ha, mulL_of_not_isMultiplier (mt (isMultiplier_congr_ae h).2 ha)]

/-- Multiplication by `0` is zero. -/
@[simp]
theorem mulL_zero : (mulL (fun _ ↦ 0) : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = 0 :=
  ContinuousLinearMap.ext fun x ↦ norm_le_zero_iff.1
    ((norm_mulL_apply_le (C := 0) (by simp) x).trans_eq (zero_mul _))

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
    rw [h₁, add_mul, _root_.add_apply, Submodule.coe_add, h₄, Pi.add_apply, h₂, h₃]

/-- Multiplication by a product of two multipliers is the composition of the operators. -/
theorem mulL_mul (ha : IsMultiplier Λ a) (hb : IsMultiplier Λ b) :
    (mulL (fun z ↦ a z * b z) : sobolevSpace Λ 0 →L[ℝ] sobolevSpace Λ 0) = mulL a ∘L mulL b :=
  ContinuousLinearMap.ext fun x ↦ sobolevSpace.ext <| by
    filter_upwards [mulL_ae_eq (ha.mul hb) x, mulL_ae_eq ha (mulL b x), mulL_ae_eq hb x]
      with z h₁ h₂ h₃
    rw [h₁, ContinuousLinearMap.comp_apply, h₂, h₃, mul_assoc]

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
    rw [h₁, _root_.smul_apply, Submodule.coe_smul, h₃, Pi.smul_apply, h₂, smul_eq_mul, mul_assoc]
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
theorem inner_mulL_eq_setIntegral (hF : IsAddFundamentalDomain Λ F volume) (ha : IsMultiplier Λ a)
    (x y : sobolevSpace Λ 0) :
    ⟪mulL a x, y⟫_ℝ = ∫ z in F, a z * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z *
      (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  rw [inner_eq_setIntegral hF]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [mulL_ae_eq ha x] with z hz
  rw [hz]

/-- **Multiplication operators are symmetric.** -/
theorem inner_mulL_left_eq_right (a : EuclideanSpace ℝ (Fin n) → ℝ) (x y : sobolevSpace Λ 0) :
    ⟪mulL a x, y⟫_ℝ = ⟪x, mulL a y⟫_ℝ := by
  by_cases ha : IsMultiplier Λ a
  · obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
    rw [real_inner_comm (mulL a y) x, inner_mulL_eq_setIntegral hF ha,
      inner_mulL_eq_setIntegral hF ha]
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
bounded and converge almost everywhere to `b`, and `x s → x₀` in `L²_Λ`, then
`c s • x s → b • x₀` in `L²_Λ`. The convergence of the coefficients need not be uniform. -/
theorem tendsto_mulL [l.IsCountablyGenerated] {C : ℝ} (hc : ∀ᶠ s in l, IsMultiplier Λ (c s))
    (hC : ∀ᶠ s in l, ∀ᵐ z, |c s z| ≤ C) (hlim : ∀ᵐ z, Tendsto (fun s ↦ c s z) l (𝓝 (b z)))
    (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun s ↦ mulL (c s) (x s)) l (𝓝 (mulL b x₀)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hb : IsMultiplier Λ b := .of_tendsto hc hC hlim
  obtain ⟨D, hD⟩ := hb.exists_bound
  have h₁ : Tendsto (fun s ↦ mulL (c s) (x s - x₀)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s ↦ C * ‖x s - x₀‖)
      (hC.mono fun s hs ↦ norm_mulL_apply_le hs _) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx).const_mul C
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
and let `c s` be multipliers for `s` near `t`. Suppose that, at almost every point of space, `c s`
is differentiable in `s` on a fixed neighbourhood `U` of `t`, with derivative `c' s` bounded
uniformly. Then `s ↦ c s • x s` is differentiable at `t`, although `s ↦ mulL (c s)` need not be
differentiable in the operator norm. -/
theorem hasDerivAt_mulL {c c' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {x : ℝ → sobolevSpace Λ 0}
    {x' : sobolevSpace Λ 0} {t D : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hc : ∀ᶠ s in 𝓝 t, IsMultiplier Λ (c s))
    (hderiv : ∀ᵐ z, ∀ s ∈ U, HasDerivAt (fun r ↦ c r z) (c' s z) s)
    (hD : ∀ᵐ z, ∀ s ∈ U, |c' s z| ≤ D) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ mulL (c s) (x s)) (mulL (c t) x' + mulL (c' t) (x t)) t := by
  have hct := hc.self_of_nhds
  have hc' : ∀ᶠ s in 𝓝[≠] t, IsMultiplier Λ (c s) := hc.filter_mono nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := hct.exists_bound
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hball' : ∀ᶠ s in 𝓝[≠] t, s ∈ Metric.ball t ε :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds t hε)
  -- The mean value estimate bounds both `c s` and its difference quotients.
  have hmv : ∀ᵐ z, ∀ s ∈ Metric.ball t ε, |c s z - c t z| ≤ D * |s - t| := by
    filter_upwards [hderiv, hD] with z h₁ h₂ s hs
    exact (convex_ball t ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (h₁ r (hball hr)).hasDerivWithinAt) (fun r hr ↦ h₂ r (hball hr))
      (Metric.mem_ball_self hε) hs
  rw [hasDerivAt_iff_tendsto_slope] at hx ⊢
  have h₁ : Tendsto (fun s ↦ mulL (c s) (slope x t s)) (𝓝[≠] t) (𝓝 (mulL (c t) x')) := by
    refine tendsto_mulL (C := C + |D| * ε) hc' (hball'.mono fun s hs ↦ ?_) ?_ hx
    · filter_upwards [hC, hmv] with z hz hz'
      have hs' : |s - t| ≤ ε := (Metric.mem_ball.1 hs).le
      have h : D * |s - t| ≤ |D| * ε :=
        mul_le_mul (le_abs_self D) hs' (abs_nonneg _) (abs_nonneg D)
      linarith [abs_sub_abs_le_abs_sub (c s z) (c t z), hz' s hs]
    · filter_upwards [hderiv] with z hz
      exact (hz t (mem_of_mem_nhds hU)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun s ↦ mulL (fun z ↦ (s - t)⁻¹ * (c s z - c t z)) (x t)) (𝓝[≠] t)
      (𝓝 (mulL (c' t) (x t))) := by
    refine tendsto_mulL (C := D) (hc'.mono fun s hs ↦ (hs.sub hct).const_mul _) ?_ ?_
      tendsto_const_nhds
    · filter_upwards [hball', self_mem_nhdsWithin] with s hs hst
      filter_upwards [hmv] with z hz
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hst)), mul_comm]
      exact hz s hs
    · filter_upwards [hderiv] with z hz
      refine (hasDerivAt_iff_tendsto_slope.1 (hz t (mem_of_mem_nhds hU))).congr fun s ↦ ?_
      rw [slope_def_field, div_eq_inv_mul]
  refine (h₁.add h₂).congr' (hc'.mono fun s hs ↦ ?_)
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
