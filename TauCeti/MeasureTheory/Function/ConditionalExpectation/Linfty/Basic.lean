/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpOrder
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.WithDensity.Trim

/-!
# Conditional expectation on `L∞`

Let `m ≤ m0` be a sub-σ-algebra such that the trimmed measure `μ.trim hm` is σ-finite. Mathlib's
conditional expectation `μ[g | m]` is defined only for integrable `g`, and a bounded function on a
space of infinite measure need not be integrable. This file constructs the conditional expectation
on the native space `L∞(μ; F)` of a real Banach space `F`,

`TauCeti.condExpLinftyCLM 𝕜 F hm μ : L∞(μ; F) →L[𝕜] L∞(μ; F)`,

a contraction taking values in `m`-measurable classes, and shows that it is the adjoint of the
conditional expectation on `L¹`.

The construction uses a weight: σ-finiteness of `μ.trim hm` gives an `m`-measurable, everywhere
positive, `μ`-integrable function `w`. For bounded `g` the product `w • g` is integrable, and the
conditional expectation of `g` is `w⁻¹ • μ[w • g | m]`. Since `w` is `m`-measurable, the pull-out
property makes this independent of the weight, and it is bounded by the essential supremum of `g`
because `‖μ[w • g | m]‖ ≤ μ[‖w • g‖ | m] ≤ ‖g‖_∞ w`.

## Main definitions

* `TauCeti.condExpLinftyCLM 𝕜 F hm μ`: the conditional expectation on `L∞(μ; F)`.

## Main results

* `TauCeti.norm_condExpLinftyCLM_le`: it is a contraction.
* `TauCeti.aestronglyMeasurable_condExpLinftyCLM`: its values are `m`-measurable classes.
* `TauCeti.integral_bilin_condExpLinftyCLM_of_aestronglyMeasurable`,
  `TauCeti.integral_smul_condExpLinftyCLM_of_aestronglyMeasurable` and
  `TauCeti.setIntegral_condExpLinftyCLM`: it preserves pairings with integrable `m`-measurable
  functions, in particular integrals against scalar functions and over `m`-measurable sets of
  finite measure.
* `TauCeti.ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq`: these properties characterize it.
* `TauCeti.integral_bilin_condExpLinftyCLM` and
  `TauCeti.integral_bilin_condExpLinftyCLM_eq_condExpL1CLM`: the adjoint formula
  `∫ B f (E∞ g) = ∫ B (E₁ f) g` for integrable Banach-valued `f` and a continuous bilinear map `B`,
  where `E₁` is the native conditional expectation on `L¹`.
* `TauCeti.integral_smul_condExpLinftyCLM` and
  `TauCeti.integral_smul_condExpLinftyCLM_eq_condExpL1CLM`: its case `∫ f • E∞ g = ∫ E₁ f • g` for
  integrable real or complex `f`.
* `TauCeti.ae_eq_condExpLinftyCLM_of_forall_integral_smul`: the adjoint formula characterizes it,
  so it is the adjoint of `E₁` under the integral pairing of `L¹` and `L∞`.
* `TauCeti.condExpLinftyCLM_ae_eq_condExp`, `TauCeti.condExpLinftyCLM_eq_condExpLpCLM` and
  `TauCeti.condExpLinftyCLM_ae_eq_condExpL2`: it agrees with the native conditional expectation
  on integrable classes, with the conditional expectation on `Lᵖ` of a finite measure, and with the
  `L²` projection on `L² ∩ L∞`.
* `TauCeti.condExpLinftyCLM_of_aestronglyMeasurable`, `TauCeti.condExpLinftyCLM_condExpLinftyCLM`
  and `TauCeti.condExpLinftyCLM_comp_self`: it is a projection onto the `m`-measurable classes.
* `TauCeti.condExpLinftyCLM_nonneg` and `TauCeti.condExpLinftyCLM_mono`: it is positive for an
  ordered Banach space `F`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, the construction of conditional expectations on pp. 50–51.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

-- `m0` comes after `m` so that it is the measurable-space instance used for `α`.
variable {α : Type*} (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedSpace 𝕜 F]
  {m m0 : MeasurableSpace α} (hm : m ≤ m0) (μ : Measure α) [SigmaFinite (μ.trim hm)]

/-! ### The weight -/

/-- An everywhere positive, `m`-measurable, `μ`-integrable function. -/
private def condExpWeight : α → ℝ :=
  fun x ↦ ((exists_pos_lintegral_lt_of_sigmaFinite_trim hm μ one_ne_zero).choose x : ℝ)

private theorem condExpWeight_pos (x : α) : 0 < condExpWeight hm μ x :=
  NNReal.coe_pos.2
    ((exists_pos_lintegral_lt_of_sigmaFinite_trim hm μ one_ne_zero).choose_spec.1 x)

private theorem stronglyMeasurable_condExpWeight :
    StronglyMeasurable[m] (condExpWeight hm μ) :=
  (exists_pos_lintegral_lt_of_sigmaFinite_trim hm μ one_ne_zero).choose_spec.2.1.coe_nnreal_real
    |>.stronglyMeasurable

private theorem stronglyMeasurable_inv_condExpWeight :
    StronglyMeasurable[m] (fun x ↦ (condExpWeight hm μ x)⁻¹) :=
  (exists_pos_lintegral_lt_of_sigmaFinite_trim hm μ one_ne_zero).choose_spec.2.1.coe_nnreal_real.inv
    |>.stronglyMeasurable

private theorem integrable_condExpWeight : Integrable (condExpWeight hm μ) μ := by
  refine ⟨(stronglyMeasurable_condExpWeight hm μ).mono hm |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  convert (exists_pos_lintegral_lt_of_sigmaFinite_trim hm μ one_ne_zero).choose_spec.2.2.trans
    ENNReal.one_lt_top using 3 with x
  simp [condExpWeight]

variable {hm μ}

omit [CompleteSpace F] in
private theorem integrable_condExpWeight_smul {g : α → F} (hg : MemLp g ∞ μ) :
    Integrable (condExpWeight hm μ • g) μ :=
  (integrable_condExpWeight hm μ).smul_of_top_left hg

/-- The weighted conditional expectation is bounded by the essential supremum times the weight. -/
private theorem ae_norm_condExp_condExpWeight_smul_le {g : α → F} {C : ℝ}
    (hg : AEStronglyMeasurable g μ) (hgC : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖μ[condExpWeight hm μ • g | m] x‖ ≤ C * condExpWeight hm μ x := by
  have hgm : MemLp g ∞ μ := memLp_top_of_bound hg C hgC
  have hw := integrable_condExpWeight hm μ
  have hwm : StronglyMeasurable[m] (fun x ↦ C * condExpWeight hm μ x) :=
    (stronglyMeasurable_condExpWeight hm μ).const_mul C
  have hmono : μ[fun x ↦ ‖(condExpWeight hm μ • g) x‖ | m] ≤ᵐ[μ]
      μ[fun x ↦ C * condExpWeight hm μ x | m] := by
    refine condExp_mono (integrable_condExpWeight_smul hgm).norm (hw.const_mul C) ?_
    filter_upwards [hgC] with x hx
    rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (condExpWeight_pos hm μ x).le, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (condExpWeight_pos hm μ x).le
  rw [condExp_of_stronglyMeasurable hm hwm (hw.const_mul C)] at hmono
  filter_upwards [norm_condExp_le (m := m) (μ := μ) (condExpWeight hm μ • g), hmono]
    with x h₁ h₂ using h₁.trans h₂

/-- The conditional expectation of a bounded function, as a function. -/
private def condExpLinftyFun (g : α → F) : α → F :=
  fun x ↦ (condExpWeight hm μ x)⁻¹ • μ[condExpWeight hm μ • g | m] x

omit [CompleteSpace F] in
private theorem stronglyMeasurable_condExpLinftyFun (g : α → F) :
    StronglyMeasurable[m] (condExpLinftyFun (hm := hm) (μ := μ) g) :=
  (stronglyMeasurable_inv_condExpWeight hm μ).smul stronglyMeasurable_condExp

private theorem ae_norm_condExpLinftyFun_le {g : α → F} {C : ℝ} (hg : AEStronglyMeasurable g μ)
    (hgC : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖condExpLinftyFun (hm := hm) (μ := μ) g x‖ ≤ C := by
  filter_upwards [ae_norm_condExp_condExpWeight_smul_le (hm := hm) hg hgC] with x hx
  have hw := condExpWeight_pos hm μ x
  rw [condExpLinftyFun, norm_smul, norm_inv, Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hw,
    mul_comm]
  exact hx

private theorem memLp_condExpLinftyFun {g : α → F} (hg : MemLp g ∞ μ) :
    MemLp (condExpLinftyFun (hm := hm) (μ := μ) g) ∞ μ :=
  memLp_top_of_bound ((stronglyMeasurable_condExpLinftyFun g).mono hm).aestronglyMeasurable _
    (ae_norm_condExpLinftyFun_le hg.aestronglyMeasurable (ae_le_lpNorm_exponent_top hg))

/-- The weighted formula is invariant under a.e. equality. -/
private theorem condExpLinftyFun_congr_ae {g g' : α → F} (h : g =ᵐ[μ] g') :
    condExpLinftyFun (hm := hm) (μ := μ) g =ᵐ[μ] condExpLinftyFun (hm := hm) (μ := μ) g' := by
  have : condExpWeight hm μ • g =ᵐ[μ] condExpWeight hm μ • g' := by
    filter_upwards [h] with x hx
    simp [hx]
  filter_upwards [condExp_congr_ae (m := m) this] with x hx
  simp [condExpLinftyFun, hx]

private theorem condExpLinftyFun_add {g g' : α → F} (hg : MemLp g ∞ μ) (hg' : MemLp g' ∞ μ) :
    condExpLinftyFun (hm := hm) (μ := μ) (g + g') =ᵐ[μ]
      condExpLinftyFun (hm := hm) (μ := μ) g + condExpLinftyFun (hm := hm) (μ := μ) g' := by
  have h := condExp_add (integrable_condExpWeight_smul (hm := hm) hg)
    (integrable_condExpWeight_smul (hm := hm) hg') m
  rw [← smul_add] at h
  filter_upwards [h] with x hx
  simp only [condExpLinftyFun, Pi.add_apply]
  rw [hx, Pi.add_apply, smul_add]

private theorem condExpLinftyFun_smul (c : 𝕜) (g : α → F) :
    condExpLinftyFun (hm := hm) (μ := μ) (c • g) =ᵐ[μ]
      c • condExpLinftyFun (hm := hm) (μ := μ) g := by
  have h := condExp_smul (m := m) (μ := μ) c (condExpWeight hm μ • g)
  rw [smul_comm] at h
  filter_upwards [h] with x hx
  simp [condExpLinftyFun, hx, smul_comm c]

/-! ### The operator -/

variable (F hm μ) in
/-- The conditional expectation on `L∞(μ; F)` with respect to a sub-σ-algebra `m ≤ m0` such that
`μ.trim hm` is σ-finite. It is a contraction (`TauCeti.norm_condExpLinftyCLM_le`) characterized
by its values being `m`-measurable and by preservation of integrals over `m`-measurable sets of
finite measure (`TauCeti.ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq`). -/
def condExpLinftyCLM : Lp F ∞ μ →L[𝕜] Lp F ∞ μ :=
  LinearMap.mkContinuous
    { toFun g := (memLp_condExpLinftyFun (Lp.memLp g)).toLp _
      map_add' g g' := by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_condExpLinftyFun (hm := hm) (Lp.memLp (g + g'))),
          MemLp.coeFn_toLp (memLp_condExpLinftyFun (hm := hm) (Lp.memLp g)),
          MemLp.coeFn_toLp (memLp_condExpLinftyFun (hm := hm) (Lp.memLp g')),
          Lp.coeFn_add ((memLp_condExpLinftyFun (hm := hm) (Lp.memLp g)).toLp _)
            ((memLp_condExpLinftyFun (hm := hm) (Lp.memLp g')).toLp _),
          condExpLinftyFun_congr_ae (hm := hm) (Lp.coeFn_add g g'),
          condExpLinftyFun_add (hm := hm) (Lp.memLp g) (Lp.memLp g')]
          with x h₁ h₂ h₃ h₄ h₅ h₆
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, h₆, Pi.add_apply]
      map_smul' c g := by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_condExpLinftyFun (hm := hm) (Lp.memLp (c • g))),
          MemLp.coeFn_toLp (memLp_condExpLinftyFun (hm := hm) (Lp.memLp g)),
          Lp.coeFn_smul c ((memLp_condExpLinftyFun (hm := hm) (Lp.memLp g)).toLp _),
          condExpLinftyFun_congr_ae (hm := hm) (Lp.coeFn_smul c g),
          condExpLinftyFun_smul 𝕜 (hm := hm) (μ := μ) c g] with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂, h₄, h₅, Pi.smul_apply] }
    1 fun g ↦ by
      rw [one_mul]
      refine Lp.norm_le_of_ae_bound_top (norm_nonneg g) ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_condExpLinftyFun (hm := hm) (Lp.memLp g)),
        ae_norm_condExpLinftyFun_le (hm := hm) (Lp.aestronglyMeasurable g)
          (Lp.ae_norm_le_norm_top g)] with x h₁ h₂
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, h₁] using h₂

private theorem coeFn_condExpLinftyCLM (g : Lp F ∞ μ) :
    condExpLinftyCLM 𝕜 F hm μ g =ᵐ[μ] condExpLinftyFun (hm := hm) (μ := μ) g :=
  MemLp.coeFn_toLp (memLp_condExpLinftyFun (hm := hm) (Lp.memLp g))

/-- The conditional expectation on `L∞` is a contraction. -/
theorem norm_condExpLinftyCLM_le : ‖condExpLinftyCLM 𝕜 F hm μ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The conditional expectation on `L∞` takes values in `m`-measurable classes. -/
theorem aestronglyMeasurable_condExpLinftyCLM (g : Lp F ∞ μ) :
    AEStronglyMeasurable[m] (condExpLinftyCLM 𝕜 F hm μ g) μ :=
  ⟨_, stronglyMeasurable_condExpLinftyFun _, coeFn_condExpLinftyCLM 𝕜 g⟩

section Pairing

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The conditional expectation on `L∞` preserves pairings with integrable `m`-measurable functions
through a continuous bilinear map: `∫ B φ (E∞ g) = ∫ B φ g`. -/
theorem integral_bilin_condExpLinftyCLM_of_aestronglyMeasurable (B : E →L[ℝ] F →L[ℝ] G)
    (g : Lp F ∞ μ) {φ : α → E} (hφm : AEStronglyMeasurable[m] φ μ) (hφ : Integrable φ μ) :
    ∫ x, B (φ x) (condExpLinftyCLM 𝕜 F hm μ g x) ∂μ = ∫ x, B (φ x) (g x) ∂μ := by
  by_cases hG : CompleteSpace G
  swap
  · simp only [integral_of_not_completeSpace hG]
  set w := condExpWeight hm μ
  -- Write `B φ g` as `B (w⁻¹ • φ) (w • g)` with an `m`-measurable first factor.
  have hψm : AEStronglyMeasurable[m] (fun x ↦ (w x)⁻¹ • φ x) μ :=
    (stronglyMeasurable_inv_condExpWeight hm μ).aestronglyMeasurable.smul hφm
  have hψg : (fun x ↦ B ((w x)⁻¹ • φ x) ((w • ⇑g) x)) = fun x ↦ B (φ x) (g x) := by
    ext x
    simp [smul_smul, mul_inv_cancel₀ (condExpWeight_pos hm μ x).ne', w]
  have hφg : Integrable (fun x ↦ B (φ x) (g x)) μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (memLp_one_iff_integrable.2 hφ) (Lp.memLp g))
  calc ∫ x, B (φ x) (condExpLinftyCLM 𝕜 F hm μ g x) ∂μ
      = ∫ x, B ((w x)⁻¹ • φ x) (μ[w • ⇑g | m] x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_condExpLinftyCLM 𝕜 (hm := hm) g] with x hx
        simp [hx, condExpLinftyFun, w]
    _ = ∫ x, μ[fun x ↦ B ((w x)⁻¹ • φ x) ((w • ⇑g) x) | m] x ∂μ :=
        integral_congr_ae (condExp_bilin_of_aestronglyMeasurable_left B hψm (hψg ▸ hφg)
          (integrable_condExpWeight_smul (Lp.memLp g))).symm
    _ = ∫ x, B (φ x) (g x) ∂μ := by rw [integral_condExp hm, hψg]

/-- The conditional expectation on `L∞` preserves integrals against integrable `m`-measurable
scalar functions, with values in any `RCLike` field `𝕜'` acting on `F`. -/
theorem integral_smul_condExpLinftyCLM_of_aestronglyMeasurable {𝕜' : Type*} [RCLike 𝕜']
    [NormedSpace 𝕜' F] (g : Lp F ∞ μ) {φ : α → 𝕜'} (hφm : AEStronglyMeasurable[m] φ μ)
    (hφ : Integrable φ μ) :
    ∫ x, φ x • condExpLinftyCLM 𝕜 F hm μ g x ∂μ = ∫ x, φ x • g x ∂μ := by
  simpa only [ContinuousLinearMap.lsmul_apply] using
    integral_bilin_condExpLinftyCLM_of_aestronglyMeasurable 𝕜 (hm := hm)
      (ContinuousLinearMap.lsmul ℝ 𝕜') g hφm hφ

end Pairing

/-- The conditional expectation on `L∞` preserves integrals over `m`-measurable sets of finite
measure. -/
theorem setIntegral_condExpLinftyCLM (g : Lp F ∞ μ) {s : Set α} (hs : MeasurableSet[m] s)
    (hμs : μ s ≠ ∞) :
    ∫ x in s, condExpLinftyCLM 𝕜 F hm μ g x ∂μ = ∫ x in s, g x ∂μ := by
  have hind : Integrable (s.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_indicator_iff (hm s hs)).2 (integrableOn_const hμs)
  have h := integral_smul_condExpLinftyCLM_of_aestronglyMeasurable 𝕜 g
    ((stronglyMeasurable_const.indicator hs).aestronglyMeasurable) hind
  rwa [integral_indicator_one_smul (hm s hs), integral_indicator_one_smul (hm s hs)] at h

/-- **Uniqueness of the conditional expectation on `L∞`.** An `m`-measurable function, integrable
on sets of finite measure, with the same integrals as `g` over `m`-measurable sets of finite
measure, is almost everywhere the conditional expectation of `g`. -/
theorem ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq (g : Lp F ∞ μ) {h : α → F}
    (hh : ∀ s, MeasurableSet[m] s → μ s < ∞ → IntegrableOn h s μ)
    (hgh : ∀ s, MeasurableSet[m] s → μ s < ∞ → ∫ x in s, h x ∂μ = ∫ x in s, g x ∂μ)
    (hhm : AEStronglyMeasurable[m] h μ) :
    h =ᵐ[μ] condExpLinftyCLM 𝕜 F hm μ g :=
  ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm hh
    (fun _ _ hs ↦ integrableOn_Lp_of_measure_ne_top _ le_top hs.ne)
    (fun s hs hμs ↦ (hgh s hs hμs).trans (setIntegral_condExpLinftyCLM 𝕜 g hs hμs.ne).symm) hhm
    (aestronglyMeasurable_condExpLinftyCLM 𝕜 g)

/-- On integrable classes, the conditional expectation on `L∞` is the native conditional
expectation. -/
theorem condExpLinftyCLM_ae_eq_condExp (g : Lp F ∞ μ) (hg : Integrable g μ) :
    condExpLinftyCLM 𝕜 F hm μ g =ᵐ[μ] μ[g | m] :=
  (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 g
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun _ hs _ ↦ setIntegral_condExp hm hg hs)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm

/-- For a finite measure, the conditional expectation on `L∞` is the conditional expectation on
`Lᵖ` at `p = ∞`. -/
theorem condExpLinftyCLM_eq_condExpLpCLM [IsFiniteMeasure μ] :
    condExpLinftyCLM 𝕜 F hm μ = condExpLpCLM 𝕜 ∞ m μ := by
  ext1 g
  refine Lp.ext <| (condExpLinftyCLM_ae_eq_condExp 𝕜 g ?_).trans (coeFn_condExpLpCLM g).symm
  exact (Lp.memLp g).integrable le_top

/-- The conditional expectation on `L∞` fixes the classes of `m`-measurable functions. -/
theorem condExpLinftyCLM_of_aestronglyMeasurable {g : Lp F ∞ μ}
    (hg : AEStronglyMeasurable[m] g μ) : condExpLinftyCLM 𝕜 F hm μ g = g :=
  Lp.ext (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 g
    (fun _ _ hs ↦ integrableOn_Lp_of_measure_ne_top _ le_top hs.ne) (fun _ _ _ ↦ rfl) hg).symm

/-- The conditional expectation on `L∞` is idempotent. -/
@[simp]
theorem condExpLinftyCLM_condExpLinftyCLM (g : Lp F ∞ μ) :
    condExpLinftyCLM 𝕜 F hm μ (condExpLinftyCLM 𝕜 F hm μ g) = condExpLinftyCLM 𝕜 F hm μ g :=
  condExpLinftyCLM_of_aestronglyMeasurable 𝕜 (aestronglyMeasurable_condExpLinftyCLM 𝕜 g)

/-- The conditional expectation on `L∞` is a projection. -/
theorem condExpLinftyCLM_comp_self :
    (condExpLinftyCLM 𝕜 F hm μ).comp (condExpLinftyCLM 𝕜 F hm μ) = condExpLinftyCLM 𝕜 F hm μ :=
  ContinuousLinearMap.ext (condExpLinftyCLM_condExpLinftyCLM 𝕜)

/-! ### The adjoint formula -/

section Adjoint

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The conditional expectation on `L∞` is the adjoint of the conditional expectation on `L¹`.**
For an integrable `f` with values in a Banach space `E`, a class `g ∈ L∞(μ; F)` and a continuous
bilinear map `B`, `∫ B f (E∞ g) = ∫ B μ[f | m] g`. -/
theorem integral_bilin_condExpLinftyCLM (B : E →L[ℝ] F →L[ℝ] G) (g : Lp F ∞ μ) {f : α → E}
    (hf : Integrable f μ) :
    ∫ x, B (f x) (condExpLinftyCLM 𝕜 F hm μ g x) ∂μ = ∫ x, B (μ[f | m] x) (g x) ∂μ := by
  by_cases hG : CompleteSpace G
  swap
  · simp only [integral_of_not_completeSpace hG]
  set e := condExpLinftyCLM 𝕜 F hm μ g
  have hfe : Integrable (fun x ↦ B (f x) (e x)) μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (memLp_one_iff_integrable.2 hf) (Lp.memLp e))
  calc ∫ x, B (f x) (e x) ∂μ = ∫ x, μ[fun x ↦ B (f x) (e x) | m] x ∂μ :=
        (integral_condExp hm).symm
    _ = ∫ x, B (μ[f | m] x) (e x) ∂μ := integral_congr_ae
        (condExp_bilin_of_aestronglyMeasurable_right B
          (aestronglyMeasurable_condExpLinftyCLM 𝕜 g) hfe hf)
    _ = ∫ x, B (μ[f | m] x) (g x) ∂μ :=
        integral_bilin_condExpLinftyCLM_of_aestronglyMeasurable 𝕜 B g
          stronglyMeasurable_condExp.aestronglyMeasurable integrable_condExp

/-- The adjoint formula with the native conditional expectation `condExpL1CLM` on `L¹(μ; E)`. -/
theorem integral_bilin_condExpLinftyCLM_eq_condExpL1CLM (B : E →L[ℝ] F →L[ℝ] G) (g : Lp F ∞ μ)
    (f : Lp E 1 μ) :
    ∫ x, B (f x) (condExpLinftyCLM 𝕜 F hm μ g x) ∂μ =
      ∫ x, B (condExpL1CLM E hm μ f x) (g x) ∂μ := by
  rw [integral_bilin_condExpLinftyCLM 𝕜 B g (L1.integrable_coeFn f)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_ae_eq_condExpL1CLM hm (L1.integrable_coeFn f)] with x hx
  rw [hx, Integrable.toL1_coeFn]

/-- The adjoint formula for scalar functions: for an integrable `f` with values in an `RCLike` field
`𝕜'` acting on `F` and `g ∈ L∞(μ; F)`, `∫ f • E∞ g = ∫ μ[f | m] • g`. -/
theorem integral_smul_condExpLinftyCLM {𝕜' : Type*} [RCLike 𝕜'] [NormedSpace 𝕜' F] (g : Lp F ∞ μ)
    {f : α → 𝕜'} (hf : Integrable f μ) :
    ∫ x, f x • condExpLinftyCLM 𝕜 F hm μ g x ∂μ = ∫ x, μ[f | m] x • g x ∂μ := by
  simpa only [ContinuousLinearMap.lsmul_apply] using
    integral_bilin_condExpLinftyCLM 𝕜 (hm := hm) (ContinuousLinearMap.lsmul ℝ 𝕜') g hf

/-- The adjoint formula for scalar classes, with the native conditional expectation `condExpL1CLM`
on `L¹(μ; 𝕜')`. -/
theorem integral_smul_condExpLinftyCLM_eq_condExpL1CLM {𝕜' : Type*} [RCLike 𝕜'] [NormedSpace 𝕜' F]
    (g : Lp F ∞ μ) (f : Lp 𝕜' 1 μ) :
    ∫ x, f x • condExpLinftyCLM 𝕜 F hm μ g x ∂μ =
      ∫ x, condExpL1CLM 𝕜' hm μ f x • g x ∂μ := by
  simpa only [ContinuousLinearMap.lsmul_apply] using
    integral_bilin_condExpLinftyCLM_eq_condExpL1CLM 𝕜 (hm := hm)
      (ContinuousLinearMap.lsmul ℝ 𝕜') g f

end Adjoint

/-- **The adjoint formula characterizes the conditional expectation on `L∞`.** A function,
integrable on sets of finite measure, that satisfies `∫ f • h = ∫ μ[f | m] • g` for every
integrable real `f` is almost everywhere the conditional expectation of `g`. -/
theorem ae_eq_condExpLinftyCLM_of_forall_integral_smul (g : Lp F ∞ μ) {h : α → F}
    (hh : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn h s μ)
    (hgh : ∀ f : α → ℝ, Integrable f μ → ∫ x, f x • h x ∂μ = ∫ x, μ[f | m] x • g x ∂μ) :
    h =ᵐ[μ] condExpLinftyCLM 𝕜 F hm μ g := by
  have : SigmaFinite μ := SigmaFinite.of_trim hm
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite hh
    (fun _ _ hs ↦ integrableOn_Lp_of_measure_ne_top _ le_top hs.ne) fun s hs hμs ↦ ?_
  have hind : Integrable (s.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_indicator_iff hs).2 (integrableOn_const hμs.ne)
  have h₁ := hgh _ hind
  rw [← integral_smul_condExpLinftyCLM 𝕜 g hind] at h₁
  rwa [integral_indicator_one_smul hs, integral_indicator_one_smul hs] at h₁

/-! ### Comparison with the `L²` projection and positivity -/

/-- On `L² ∩ L∞`, the conditional expectation on `L∞` agrees with the `L²` projection
`condExpL2`. -/
theorem condExpLinftyCLM_ae_eq_condExpL2 {𝕜' E : Type*} [RCLike 𝕜'] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜' E] [CompleteSpace E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] (g : Lp E ∞ μ)
    (hg : MemLp g 2 μ) :
    condExpLinftyCLM 𝕜 E hm μ g =ᵐ[μ] condExpL2 E 𝕜' hm (hg.toLp g) :=
  (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 g
    (fun _ _ hs ↦ integrableOn_condExpL2_of_measure_ne_top hm hs.ne _)
    (fun s hs hμs ↦ (integral_condExpL2_eq hm _ hs hμs.ne).trans
      (setIntegral_congr_ae (hm s hs) (hg.coeFn_toLp.mono fun _ hx _ ↦ hx)))
    (aestronglyMeasurable_condExpL2 hm _)).symm

section Order

variable [PartialOrder F] [ClosedIciTopology F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]

/-- The conditional expectation on `L∞` is positive. -/
theorem condExpLinftyCLM_nonneg {g : Lp F ∞ μ} (hg : 0 ≤ g) :
    0 ≤ condExpLinftyCLM 𝕜 F hm μ g := by
  rw [← Lp.coeFn_nonneg] at hg ⊢
  have hwg : 0 ≤ᵐ[μ] condExpWeight hm μ • ⇑g := by
    filter_upwards [hg] with x hx
    exact smul_nonneg (condExpWeight_pos hm μ x).le hx
  filter_upwards [coeFn_condExpLinftyCLM 𝕜 (hm := hm) g, condExp_nonneg (m := m) hwg] with x h₁ h₂
  rw [h₁]
  exact smul_nonneg (inv_nonneg.2 (condExpWeight_pos hm μ x).le) h₂

/-- The conditional expectation on `L∞` is monotone. -/
theorem condExpLinftyCLM_mono {g g' : Lp F ∞ μ} (hgg' : g ≤ g') :
    condExpLinftyCLM 𝕜 F hm μ g ≤ condExpLinftyCLM 𝕜 F hm μ g' := by
  rw [← sub_nonneg, ← map_sub]
  exact condExpLinftyCLM_nonneg 𝕜 (sub_nonneg.2 hgg')

end Order

end TauCeti
