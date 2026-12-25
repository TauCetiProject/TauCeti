/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import TauCeti.Probability.WhiteNoise.SpaceTime
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Martingale.Basic

/-!
# The cylindrical Wiener process and the martingale measure of a space-time noise

Let `W` be a white noise on space-time `ℝ × E`, time first, for the measure `dt ⊗ ν`, and let `t₀`
be a time. Testing `W` against `1_{(t₀, t₀ + r]} ⊗ φ`, with `φ ∈ L²(ν)`, gives the
**cylindrical Wiener process** `W_r(φ)`: for a unit vector `φ` it is a pre-Brownian motion in `r`,
so it has a continuous modification, and orthogonal vectors give independent processes. For the
indicator of a set `A ⊆ E` of finite measure it is Walsh's **martingale measure**
`M_r(A) = W(1_{(t₀, t₀ + r] × A})`. These are the integrators of the stochastic integral of Walsh
and of the integral in a Hilbert space.

Additivity of `M_r` in the set holds almost surely, with a null set that depends on the sets.

## Main definitions

* `TauCeti.WhiteNoise.cylindricalWiener W t₀ r φ`: the variable `W_r(φ)`.
* `TauCeti.WhiteNoise.martingaleMeasure W t₀ r hA hνA`: the variable `M_r(A)`.

## Main results

* `TauCeti.IsIsonormal.integral_cylindricalWiener_mul`: `E[W_r(φ) W_r'(ψ)] = min r r' ⟪φ, ψ⟫`.
* `TauCeti.IsIsonormal.iIndepFun_cylindricalWiener`: pairwise orthogonal vectors give independent
  processes.
* `TauCeti.IsSpaceTimeWhiteNoise.isFilteredPreBrownianReal_cylindricalWiener`: for `‖φ‖ = 1` the
  process `r ↦ W_r(φ)` is a pre-Brownian motion relative to the filtration of the noise. So it has
  a continuous modification, by
  `ProbabilityTheory.IsPreBrownianReal.exists_continuous_modification`.
* `TauCeti.IsSpaceTimeWhiteNoise.isFilteredPreBrownianVector_cylindricalWiener`: along an
  orthonormal family these are the coordinates of a vector pre-Brownian motion relative to the
  filtration of the noise.
* `TauCeti.IsSpaceTimeWhiteNoise.martingale_cylindricalWiener` and
  `TauCeti.IsSpaceTimeWhiteNoise.martingale_martingaleMeasure`: `r ↦ W_r(φ)` and `r ↦ M_r(A)` are
  martingales.
* `TauCeti.IsSpaceTimeWhiteNoise.integral_mul_cylindricalWiener_sub_mul`: the isometry for
  increments of `W_r(φ)` weighted by random variables known at their starting times.
* `TauCeti.IsIsonormal.integral_martingaleMeasure_mul`:
  `E[M_r(A) M_r'(B)] = min r r' ν(A ∩ B)`, and `TauCeti.IsIsonormal.hasLaw_martingaleMeasure`:
  `M_r(A)` has law `N(0, r ν(A))`.
* `TauCeti.IsIsonormal.martingaleMeasure_union`: `M_r(A ∪ B) = M_r(A) + M_r(B)` almost surely for
  disjoint `A` and `B`.

## References

* R. C. Dalang, L. Quer-Sardanyons, *Stochastic integrals for spde's: a comparison*,
  Expositiones Mathematicae 29 (2011), 67–109, §2: (2.5), Definition 2.1 and Proposition 2.5.
* J. B. Walsh, *An introduction to stochastic partial differential equations*, École d'Été de
  Probabilités de Saint-Flour XIV, Lecture Notes in Mathematics 1180, Springer, 1986.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ν : Measure E} {ℱ : Filtration ℝ≥0 mΩ} {t₀ : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ}

namespace WhiteNoise

/-- The **cylindrical Wiener process** of a space-time noise `W` after the time `t₀`:
`W_r(φ) = W (1_{(t₀, t₀ + r]} ⊗ φ)`. -/
noncomputable def cylindricalWiener (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ)
    (r : ℝ≥0) (φ : Lp ℝ 2 ν) : Ω → ℝ :=
  W (timeTensor ν t₀ (t₀ + r) φ)

/-- The defining formula of the cylindrical Wiener process. -/
theorem cylindricalWiener_def (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ)
    (r : ℝ≥0) (φ : Lp ℝ 2 ν) :
    cylindricalWiener W t₀ r φ = W (timeTensor ν t₀ (t₀ + r) φ) :=
  (rfl)

/-- Walsh's **martingale measure** of a space-time noise `W` after the time `t₀`:
`M_r(A) = W (1_{(t₀, t₀ + r] × A})`, for `A` measurable of finite measure. -/
noncomputable def martingaleMeasure
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ) (r : ℝ≥0) {A : Set E}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞) : Ω → ℝ :=
  W (indicatorConstLp 2 ((measurableSet_Ioc (a := t₀) (b := t₀ + r)).prod hA)
    (Measure.prod_prod_ne_top (by finiteness) hνA) 1)

/-- The defining formula of the martingale measure. -/
theorem martingaleMeasure_def
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ) (r : ℝ≥0) {A : Set E}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    martingaleMeasure W t₀ r hA hνA =
      W (indicatorConstLp 2 ((measurableSet_Ioc (a := t₀) (b := t₀ + r)).prod hA)
        (Measure.prod_prod_ne_top (by finiteness) hνA) 1) :=
  (rfl)

/-- The martingale measure is the cylindrical Wiener process at the indicator of a set. -/
theorem martingaleMeasure_eq_cylindricalWiener
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (t₀ : ℝ) (r : ℝ≥0) {A : Set E}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    martingaleMeasure W t₀ r hA hνA = cylindricalWiener W t₀ r (indicatorConstLp 2 hA hνA 1) := by
  rw [martingaleMeasure, cylindricalWiener, timeTensor_indicatorConstLp]

/-- The cylindrical Wiener process of the noise restricted to `ℝ × s` is that of the noise on
`ℝ × E` at the extension by zero. -/
@[simp]
theorem cylindricalWiener_extendSpace [SFinite ν] {s : Set E} (hs : MeasurableSet s) (t₀ : ℝ)
    (r : ℝ≥0) (φ : Lp ℝ 2 (ν.restrict s)) :
    cylindricalWiener (fun ψ ↦ W (extendSpace ν hs ψ)) t₀ r φ =
      cylindricalWiener W t₀ r (extendByZeroRestrict ℝ ν hs.nullMeasurableSet φ) := by
  simp [cylindricalWiener]

/-- The cylindrical Wiener process after `t₀ + c` of the noise translated by `c` is that of the
noise after `t₀`. -/
@[simp]
theorem cylindricalWiener_translateTime (t₀ c : ℝ) (r : ℝ≥0) (φ : Lp ℝ 2 ν) :
    cylindricalWiener (fun ψ ↦ W (translateTime ν c ψ)) (t₀ + c) r φ =
      cylindricalWiener W t₀ r φ := by
  simp [cylindricalWiener, add_right_comm t₀ c]

end WhiteNoise

open WhiteNoise

namespace IsIsonormal

/-- At each time the cylindrical Wiener process is a linear random field indexed by `L²(ν)`. -/
theorem isLinearRandomField_cylindricalWiener (hW : IsIsonormal W P) (t₀ : ℝ) (r : ℝ≥0) :
    IsLinearRandomField (cylindricalWiener W t₀ r) P :=
  hW.isLinearRandomField.comp_linearMap (timeTensor ν t₀ (t₀ + r)).toLinearMap

/-- The increment of the cylindrical Wiener process over `(r, r']` is the noise tested against
`1_{(t₀ + r, t₀ + r']} ⊗ φ`. -/
theorem cylindricalWiener_sub_ae_eq (hW : IsIsonormal W P) (t₀ : ℝ) {r r' : ℝ≥0} (h : r ≤ r')
    (φ : Lp ℝ 2 ν) :
    cylindricalWiener W t₀ r' φ - cylindricalWiener W t₀ r φ =ᵐ[P]
      W (timeTensor ν (t₀ + r) (t₀ + r') φ) := by
  rw [cylindricalWiener, cylindricalWiener,
    ← timeTensor_add_timeTensor (a := t₀) (b := t₀ + r) (c := t₀ + r') (by simp) (by gcongr)]
  filter_upwards [hW.isLinearRandomField.apply_add (timeTensor ν t₀ (t₀ + r) φ)
    (timeTensor ν (t₀ + r) (t₀ + r') φ)] with ω hω
  simp [hω]

/-- **Almost sure additivity of the martingale measure**: `M_r(A ∪ B) = M_r(A) + M_r(B)` almost
surely for disjoint `A` and `B`. The null set depends on `A` and `B`. -/
theorem martingaleMeasure_union (hW : IsIsonormal W P) (t₀ : ℝ) (r : ℝ≥0) {A B : Set E}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞) (hB : MeasurableSet B) (hνB : ν B ≠ ∞)
    (hAB : Disjoint A B) :
    martingaleMeasure W t₀ r (hA.union hB) (measure_union_ne_top hνA hνB) =ᵐ[P]
      martingaleMeasure W t₀ r hA hνA + martingaleMeasure W t₀ r hB hνB := by
  simp only [martingaleMeasure_eq_cylindricalWiener]
  rw [indicatorConstLp_disjoint_union hA hB hνA hνB hAB]
  exact (hW.isLinearRandomField_cylindricalWiener t₀ r).apply_add _ _

/-- **Orthogonal vectors give independent processes.** For pairwise orthogonal vectors `v i` the
processes `r ↦ W_r(v i)` are mutually independent. -/
theorem iIndepFun_cylindricalWiener (hW : IsIsonormal W P) (t₀ : ℝ) {ι : Type*} {v : ι → Lp ℝ 2 ν}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0) :
    iIndepFun (fun i ω (r : ℝ≥0) ↦ cylindricalWiener W t₀ r (v i) ω) P := by
  have hX : IsGaussianProcess
      (fun (p : (_ : ι) × ℝ≥0) ω ↦ cylindricalWiener W t₀ p.2 (v p.1) ω) P :=
    hW.isGaussianProcess.comp_right fun p : (_ : ι) × ℝ≥0 ↦ timeTensor ν t₀ (t₀ + p.2) (v p.1)
  refine hX.iIndepFun_of_covariance_eq_zero (X := fun i r ↦ cylindricalWiener W t₀ r (v i))
    (fun _ _ ↦ (hW.measurable _).aemeasurable) fun i j hij r r' ↦ ?_
  rw [cylindricalWiener, cylindricalWiener, hW.covariance_eq,
    inner_timeTensor_eq_zero _ _ _ _ (hv hij)]

variable [SFinite ν]

/-- **The covariance of the cylindrical Wiener process**:
`E[W_r(φ) W_r'(ψ)] = min r r' ⟪φ, ψ⟫`. -/
theorem integral_cylindricalWiener_mul (hW : IsIsonormal W P) (t₀ : ℝ) (r r' : ℝ≥0)
    (φ ψ : Lp ℝ 2 ν) :
    ∫ ω, cylindricalWiener W t₀ r φ ω * cylindricalWiener W t₀ r' ψ ω ∂P =
      min r r' * ⟪φ, ψ⟫ := by
  rw [cylindricalWiener, cylindricalWiener, hW.integral_mul, inner_timeTensor, Ioc_inter_Ioc,
    Real.volume_real_Ioc_of_le (by simp)]
  simp [min_add_add_left]

/-- `W_r(φ)` has law `N(0, r ‖φ‖²)`. -/
theorem hasLaw_cylindricalWiener (hW : IsIsonormal W P) (t₀ : ℝ) (r : ℝ≥0) (φ : Lp ℝ 2 ν) :
    HasLaw (cylindricalWiener W t₀ r φ) (gaussianReal 0 (r * ‖φ‖₊ ^ 2)) P := by
  have hvar : r * ‖φ‖₊ ^ 2 = ‖timeTensor ν t₀ (t₀ + r) φ‖₊ ^ 2 := by
    ext
    have h := inner_timeTensor t₀ (t₀ + r) t₀ (t₀ + r) φ φ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    simp [h]
  rw [cylindricalWiener, hvar]
  exact hW.hasLaw _

/-- **The covariance of the martingale measure**: `E[M_r(A) M_r'(B)] = min r r' ν(A ∩ B)`. -/
theorem integral_martingaleMeasure_mul (hW : IsIsonormal W P) (t₀ : ℝ) (r r' : ℝ≥0) {A B : Set E}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞) (hB : MeasurableSet B) (hνB : ν B ≠ ∞) :
    ∫ ω, martingaleMeasure W t₀ r hA hνA ω * martingaleMeasure W t₀ r' hB hνB ω ∂P =
      min r r' * ν.real (A ∩ B) := by
  rw [martingaleMeasure_eq_cylindricalWiener, martingaleMeasure_eq_cylindricalWiener,
    hW.integral_cylindricalWiener_mul, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]

/-- `M_r(A)` has law `N(0, r ν(A))`. -/
theorem hasLaw_martingaleMeasure (hW : IsIsonormal W P) (t₀ : ℝ) (r : ℝ≥0) {A : Set E}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    HasLaw (martingaleMeasure W t₀ r hA hνA) (gaussianReal 0 (r * (ν A).toNNReal)) P := by
  rw [martingaleMeasure_eq_cylindricalWiener]
  convert hW.hasLaw_cylindricalWiener t₀ r (indicatorConstLp 2 hA hνA 1) using 3
  ext
  have h := L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hA hA hνA hνA
  rw [real_inner_self_eq_norm_sq, inter_self] at h
  simp [h, Measure.real, ENNReal.coe_toNNReal_eq_toReal]

end IsIsonormal

namespace IsSpaceTimeWhiteNoise

/-- The cylindrical Wiener process is adapted to the filtration of the noise. -/
theorem adapted_cylindricalWiener (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (φ : Lp ℝ 2 ν) :
    Adapted ℱ fun r ↦ cylindricalWiener W t₀ r φ :=
  fun r ↦ hW.measurable_of_mem_zero r (timeTensor_mem_timeSlab _ _ φ)

/-- The increment of `W_r(φ)` over `(r, r']` is independent of `ℱ r`. -/
theorem indep_cylindricalWiener_sub (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (φ : Lp ℝ 2 ν)
    {r r' : ℝ≥0} (h : r ≤ r') :
    Indep (.comap (cylindricalWiener W t₀ r' φ - cylindricalWiener W t₀ r φ) inferInstance)
      (ℱ r) P :=
  (hW.indep_of_mem h _ (timeTensor_mem_timeSlab _ _ φ)).comap_congr_left
    (hW.cylindricalWiener_sub_ae_eq t₀ h φ).symm

/-- The increments over `(r, r']` of the processes `W_r(v i)`, jointly in `i`, are independent of
`ℱ r`. The family `v` is arbitrary. -/
theorem indep_pi_cylindricalWiener_sub (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {ι : Type*}
    (v : ι → Lp ℝ 2 ν) {r r' : ℝ≥0} (h : r ≤ r') :
    Indep (.comap (fun ω i ↦ cylindricalWiener W t₀ r' (v i) ω - cylindricalWiener W t₀ r (v i) ω)
      inferInstance) (ℱ r) P := by
  have := hW.isProbabilityMeasure
  -- The increments over `(r, r']` form a linear random field on `L²(ν)`.
  have hind := ((hW.isLinearRandomField_cylindricalWiener t₀ r').sub
    (hW.isLinearRandomField_cylindricalWiener t₀ r)).indep_blockSigma (ℱ.le r) ⊤
      fun φ _ ↦ (hW.indep_cylindricalWiener_sub φ h).symm
  simp only [Probability.blockSigma_eq_comap_restrict, Pi.sub_apply] at hind
  have hv : Measurable fun (x : ↥((⊤ : Submodule ℝ (Lp ℝ 2 ν)) : Set (Lp ℝ 2 ν)) → ℝ) (i : ι) ↦
      x ⟨v i, Submodule.mem_top⟩ := .of_eval fun _ ↦ measurable_pi_apply _
  refine indep_of_indep_of_le_left hind.symm (Measurable.comap_le ?_)
  exact hv.comp (comap_measurable _)

/-- A square-integrable random variable known at the time `r` times the increment of `W_r(φ)` over
`(r, r']` is square integrable. -/
theorem memLp_two_mul_cylindricalWiener_sub (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {r r' : ℝ≥0}
    (h : r ≤ r') {X : Ω → ℝ} (hX : Measurable[ℱ r] X) (hX₂ : MemLp X 2 P) (φ : Lp ℝ 2 ν) :
    MemLp (fun ω ↦ X ω * (cylindricalWiener W t₀ r' φ ω - cylindricalWiener W t₀ r φ ω)) 2 P :=
  (hW.memLp_two_mul hX hX₂
    (timeSlab_mono Ioc_subset_Ioi_self (timeTensor_mem_timeSlab _ _ φ))).ae_eq
    ((hW.cylindricalWiener_sub_ae_eq t₀ h φ).symm.mono fun ω hω ↦ by
      rw [Pi.mul_apply, hω, Pi.sub_apply])

/-- A random variable known at the time `r` times the increment of `W_r(φ)` over `(r, r']` has mean
zero. -/
theorem integral_mul_cylindricalWiener_sub_eq_zero (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    {r r' : ℝ≥0} (h : r ≤ r') {X : Ω → ℝ} (hX : Measurable[ℱ r] X) (φ : Lp ℝ 2 ν) :
    ∫ ω, X ω * (cylindricalWiener W t₀ r' φ ω - cylindricalWiener W t₀ r φ ω) ∂P = 0 := by
  rw [← hW.integral_mul_eq_zero hX
    (timeSlab_mono Ioc_subset_Ioi_self (timeTensor_mem_timeSlab (t₀ + r) (t₀ + r') φ))]
  refine integral_congr_ae ((hW.cylindricalWiener_sub_ae_eq t₀ h φ).mono fun ω hω ↦ ?_)
  simp only [← hω, Pi.sub_apply]

/-- The case `r ≤ s` of `integral_mul_cylindricalWiener_sub_mul`. -/
private theorem integral_mul_cylindricalWiener_sub_mul_of_le (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    {r r' s s' : ℝ≥0} (hr : r ≤ r') (hrs : r ≤ s) {X Y : Ω → ℝ}
    (hX : Measurable[ℱ r] X) (hY : Measurable[ℱ s] Y) (hX₂ : MemLp X 2 P) (hY₂ : MemLp Y 2 P)
    (φ ψ : Lp ℝ 2 ν) :
    ∫ ω, X ω * W (timeTensor ν (t₀ + r) (t₀ + r') φ) ω *
        (Y ω * W (timeTensor ν (t₀ + s) (t₀ + s') ψ) ω) ∂P =
      (∫ ω, X ω * Y ω ∂P) *
        ⟪timeTensor ν (t₀ + r) (t₀ + r') φ, timeTensor ν (t₀ + s) (t₀ + s') ψ⟫ := by
  -- Split the earlier increment at `s`: the part before `s` is known at `s`.
  set φ₁ := timeTensor ν (t₀ + r) (t₀ + (min r' s : ℝ≥0)) φ
  set φ₂ := timeTensor ν (t₀ + (min r' s : ℝ≥0)) (t₀ + r') φ
  set ψ' := timeTensor ν (t₀ + s) (t₀ + s') ψ
  have hrm : r ≤ min r' s := le_min hr hrs
  have hsplit : timeTensor ν (t₀ + r) (t₀ + r') φ = φ₁ + φ₂ :=
    (timeTensor_add_timeTensor (by gcongr) (by gcongr; exact min_le_left _ _) φ).symm
  have hφ₁ : φ₁ ∈ timeSlab ν (Ioc (t₀ + r) (t₀ + (min r' s : ℝ≥0))) := timeTensor_mem_timeSlab _ _ φ
  have hφ₂ : φ₂ ∈ timeSlab ν (Ioi (t₀ + s)) := by
    rcases le_total r' s with h | h
    · have : φ₂ = 0 := by
        simpa [φ₂, min_eq_left h] using
          timeTensor_add_timeTensor (a := t₀ + r') (le_refl _) (le_refl _) φ
      exact this ▸ Submodule.zero_mem _
    · simpa only [φ₂, min_eq_right h] using
        timeSlab_mono Ioc_subset_Ioi_self (timeTensor_mem_timeSlab _ _ φ)
  have hψ' : ψ' ∈ timeSlab ν (Ioi (t₀ + s)) :=
    timeSlab_mono Ioc_subset_Ioi_self (timeTensor_mem_timeSlab _ _ ψ)
  have hWφ₁ : Measurable[ℱ s] (W φ₁) :=
    (hW.measurable_of_mem hrm φ₁ hφ₁).mono (ℱ.mono (min_le_right _ _)) le_rfl
  have hXs : Measurable[ℱ s] X := hX.mono (ℱ.mono hrs) le_rfl
  have hY' := hW.memLp_two_mul hY hY₂ hψ'
  have h₁ := (hW.memLp_two_mul hX hX₂ (timeSlab_mono Ioc_subset_Ioi_self hφ₁)).integrable_mul hY'
  have h₂ := (hW.memLp_two_mul hXs hX₂ hφ₂).integrable_mul hY'
  have horth : ⟪φ₁, ψ'⟫ = 0 := inner_eq_zero_of_mem_timeSlab
    (Ioc_disjoint_Ioc_of_le (by gcongr; exact min_le_right _ _)) hφ₁ (timeTensor_mem_timeSlab _ _ ψ)
  calc
    _ = ∫ ω, (X * W φ₁ * (Y * W ψ')) ω + (X * W φ₂ * (Y * W ψ')) ω ∂P := by
      refine integral_congr_ae ((hW.isLinearRandomField.apply_add φ₁ φ₂).mono fun ω hω ↦ ?_)
      simp only [hsplit, hω, Pi.add_apply, Pi.mul_apply]
      ring
    _ = ∫ ω, X ω * W φ₁ ω * Y ω * W ψ' ω ∂P + ∫ ω, X ω * Y ω * (W φ₂ ω * W ψ' ω) ∂P := by
      rw [integral_add h₁ h₂]
      congr 1 <;> exact integral_congr_ae (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)
    _ = _ := by
      have h₃ : ∫ ω, X ω * W φ₁ ω * Y ω * W ψ' ω ∂P = 0 :=
        hW.integral_mul_eq_zero (X := fun ω ↦ X ω * W φ₁ ω * Y ω) ((hXs.mul hWφ₁).mul hY) hψ'
      rw [h₃, hW.integral_mul_mul (X := fun ω ↦ X ω * Y ω) (hXs.mul hY) hφ₂ hψ', hsplit,
        inner_add_left, horth, zero_add, zero_add]

/-- **The isometry for weighted increments.** For `X` known at the time `r` and `Y` known at the
time `s`, the products of `X` with the increment of `W_r(φ)` over `(r, r']` and of `Y` with the
increment of `W_s(ψ)` over `(s, s']` have the scalar product
`E[X Y] ⟪1_{(t₀ + r, t₀ + r']} ⊗ φ, 1_{(t₀ + s, t₀ + s']} ⊗ ψ⟫`. The two intervals may overlap. -/
theorem integral_mul_cylindricalWiener_sub_mul (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    {r r' s s' : ℝ≥0} (hr : r ≤ r') (hs : s ≤ s') {X Y : Ω → ℝ}
    (hX : Measurable[ℱ r] X) (hY : Measurable[ℱ s] Y) (hX₂ : MemLp X 2 P) (hY₂ : MemLp Y 2 P)
    (φ ψ : Lp ℝ 2 ν) :
    ∫ ω, X ω * (cylindricalWiener W t₀ r' φ ω - cylindricalWiener W t₀ r φ ω) *
        (Y ω * (cylindricalWiener W t₀ s' ψ ω - cylindricalWiener W t₀ s ψ ω)) ∂P =
      (∫ ω, X ω * Y ω ∂P) *
        ⟪timeTensor ν (t₀ + r) (t₀ + r') φ, timeTensor ν (t₀ + s) (t₀ + s') ψ⟫ := by
  have hae : ∀ᵐ ω ∂P,
      X ω * (cylindricalWiener W t₀ r' φ ω - cylindricalWiener W t₀ r φ ω) *
        (Y ω * (cylindricalWiener W t₀ s' ψ ω - cylindricalWiener W t₀ s ψ ω)) =
      X ω * W (timeTensor ν (t₀ + r) (t₀ + r') φ) ω *
        (Y ω * W (timeTensor ν (t₀ + s) (t₀ + s') ψ) ω) := by
    filter_upwards [hW.cylindricalWiener_sub_ae_eq t₀ hr φ,
      hW.cylindricalWiener_sub_ae_eq t₀ hs ψ] with ω h₁ h₂
    simp only [← h₁, ← h₂, Pi.sub_apply]
  rw [integral_congr_ae hae]
  rcases le_total r s with hrs | hsr
  · exact hW.integral_mul_cylindricalWiener_sub_mul_of_le hr hrs hX hY hX₂ hY₂ φ ψ
  · rw [real_inner_comm]
    simpa only [mul_comm] using
      hW.integral_mul_cylindricalWiener_sub_mul_of_le hs hsr hY hX hY₂ hX₂ ψ φ

/-- **`r ↦ W_r(φ)` is a martingale** for the filtration of the noise. -/
theorem martingale_cylindricalWiener (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (φ : Lp ℝ 2 ν) :
    Martingale (fun r ↦ cylindricalWiener W t₀ r φ) ℱ P := by
  have := hW.isProbabilityMeasure
  simpa only [cylindricalWiener_def, hW.integral_eq_zero, sub_zero] using
    (hW.adapted_cylindricalWiener φ).stronglyAdapted.martingale_sub_integral_of_indep_sub
      (fun r ↦ (hW.memLp_two _).integrable one_le_two)
      fun _ _ h ↦ hW.indep_cylindricalWiener_sub φ h

/-- **Walsh's martingale measure is a martingale** in the time variable. -/
theorem martingale_martingaleMeasure (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {A : Set E}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    Martingale (fun r ↦ martingaleMeasure W t₀ r hA hνA) ℱ P := by
  simpa only [martingaleMeasure_eq_cylindricalWiener] using hW.martingale_cylindricalWiener _

variable [SFinite ν]

/-- **For a unit vector `φ`, the process `r ↦ W_r(φ)` is a pre-Brownian motion** relative to the
filtration of the noise. -/
theorem isFilteredPreBrownianReal_cylindricalWiener (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    {φ : Lp ℝ 2 ν} (hφ : ‖φ‖ = 1) :
    Probability.IsFilteredPreBrownianReal ℱ (fun r ↦ cylindricalWiener W t₀ r φ) P :=
  (hW.adapted_cylindricalWiener φ).isFilteredPreBrownianReal
    (fun r ↦ by
      simpa [show ‖φ‖₊ = 1 from NNReal.eq hφ] using hW.hasLaw_cylindricalWiener t₀ r φ)
    fun _ _ h ↦ hW.indep_cylindricalWiener_sub φ h

/-- **Along an orthonormal family the cylindrical Wiener process is a vector pre-Brownian motion**
relative to the filtration of the noise: its coordinates are independent, and their joint
increments are independent of the past. -/
theorem isFilteredPreBrownianVector_cylindricalWiener (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    {ι : Type*} {v : ι → Lp ℝ 2 ν} (hv : Orthonormal ℝ v) :
    Probability.IsFilteredPreBrownianVector ℱ (fun i r ↦ cylindricalWiener W t₀ r (v i)) P where
  isPreBrownianReal i :=
    (hW.isFilteredPreBrownianReal_cylindricalWiener (hv.norm_eq_one i)).toIsPreBrownianReal
  iIndepFun := hW.iIndepFun_cylindricalWiener t₀ fun _ _ hij ↦ hv.inner_eq_zero hij
  adapted i := hW.adapted_cylindricalWiener (v i)
  indep_sub _ _ h := hW.indep_pi_cylindricalWiener_sub v h

end IsSpaceTimeWhiteNoise

end TauCeti
