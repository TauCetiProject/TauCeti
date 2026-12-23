/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import TauCeti.Geometry.Manifold.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Holder
public import TauCeti.LinearAlgebra.BilinearForm.ContinuousProd
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.Regularity
import TauCeti.Geometry.Manifold.ContMDiff.Holder.ChartRange
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp.PositiveOrder
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder classes of metrics: checks

* For `0 < α < 1` the metric `−dt² + (1 + t |t|^α) dx²` on the strip `(−1/2, 1/2) × ℝ` is Lorentzian
  (`isLorentzian_strip`) and of class `C^{1,α}_loc` (`isLocallyCkHolder_strip`), but not of class
  `C²` at any point with `t = 0` (`not_contMDiffAt_two_strip`). The derivative `(1 + α) |t|^α` of
  the component is `α`-Hölder with constant `1 + α` (`holderWith_deriv_mulAbsRpow`), so with
  constant `3/2` for `α = 1/2` (`holderWith_deriv_mulAbsRpow_one_half`), and not `β`-Hölder near `0`
  for any `β > α`, and the metric is not `C^{1,β}` there for `α < β ≤ 1`
  (`not_isLocallyCkHolderAt_strip`). For `α = 1/2` it is of class `C^{1,1/2}` and not `C^{1,1}`
  (`isLocallyCkHolder_strip_one_half`, `not_isLocallyCkHolder_one_strip_one_half`).
* Exponents `α > 1` are excluded: a metric on a normed space that is `C^{0,α}_loc` for some `α > 1`
  is constant (`chartMetric_eq_of_isLocallyCkHolder_of_one_lt`).
-/

public section

noncomputable section

open Filter Set TopologicalSpace TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold NNReal Topology InnerProductSpace

namespace TauCeti.Examples.HolderMetric

/-! ### The function `t |t|^α` -/

/-- The function `t |t|^α` on the line. -/
def mulAbsRpow (α : ℝ≥0) (t : ℝ) : ℝ := t * |t| ^ (α : ℝ)

theorem mulAbsRpow_apply (α : ℝ≥0) (t : ℝ) : mulAbsRpow α t = t * |t| ^ (α : ℝ) :=
  (rfl)

/-- The function `t |t|^α` has derivative `(1 + α) |t|^α`. -/
theorem hasDerivAt_mulAbsRpow (α : ℝ≥0) (t : ℝ) :
    HasDerivAt (mulAbsRpow α) ((1 + α) * |t| ^ (α : ℝ)) t := by
  have h := hasDerivAt_abs_rpow_mul_self α.coe_nonneg t
  rw [add_comm (1 : ℝ)]
  exact h.congr_of_eventuallyEq (.of_eq <| funext fun s ↦ by rw [mulAbsRpow_apply, mul_comm])

theorem deriv_mulAbsRpow (α : ℝ≥0) :
    deriv (mulAbsRpow α) = fun t : ℝ ↦ (1 + α : ℝ) * |t| ^ (α : ℝ) :=
  funext fun t ↦ (hasDerivAt_mulAbsRpow α t).deriv

/-- **Check.** For `α ≤ 1`, the derivative of `t |t|^α` is `α`-Hölder with constant `1 + α`. -/
theorem holderWith_deriv_mulAbsRpow {α : ℝ≥0} (hα1 : α ≤ 1) :
    HolderWith (1 + α) α (deriv (mulAbsRpow α)) := by
  have h := (holderWith_norm_rpow (E := ℝ) hα1).smul ((1 + α : ℝ≥0) : ℝ)
  rw [one_mul, NNReal.nnNorm_eq] at h
  rw [deriv_mulAbsRpow]
  simpa only [Pi.smul_def, smul_eq_mul, Real.norm_eq_abs, NNReal.coe_add, NNReal.coe_one] using h

/-- **Check.** The derivative `(3/2) |t|^{1/2}` of `t |t|^{1/2}` is `1/2`-Hölder with constant
`3/2`. -/
theorem holderWith_deriv_mulAbsRpow_one_half :
    HolderWith (3 / 2) (1 / 2) (deriv (mulAbsRpow (1 / 2))) := by
  have h := holderWith_deriv_mulAbsRpow (half_le_self (zero_le_one (α := ℝ≥0)))
  rwa [show (1 + 1 / 2 : ℝ≥0) = 3 / 2 by norm_num] at h

theorem contDiff_mulAbsRpow (α : ℝ≥0) : ContDiff ℝ 1 (mulAbsRpow α) := by
  rw [contDiff_one_iff_deriv, deriv_mulAbsRpow]
  exact ⟨fun t ↦ (hasDerivAt_mulAbsRpow α t).differentiableAt,
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ .inr α.coe_nonneg)⟩

/-- **Check.** For `α ≤ 1`, the function `t |t|^α` is `C^{1,α}`. -/
theorem contMDiffHolder_mulAbsRpow {α : ℝ≥0} (hα1 : α ≤ 1) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ) 1 α (mulAbsRpow α) := by
  have hH : HolderWith (1 + α) α (iteratedFDeriv ℝ 1 (mulAbsRpow α)) := by
    rw [iteratedFDeriv_eq_equiv_comp, iteratedDeriv_one]
    exact (LinearIsometryEquiv.isometry _).comp_holderWith (holderWith_deriv_mulAbsRpow hα1)
  refine contMDiffHolder_iff.2 fun t ↦ (contMDiffHolderAt_iff_exists_mem_nhds
    (contDiff_mulAbsRpow α).contMDiff.contMDiffAt).2 ⟨univ, univ_mem, 1 + α, ?_⟩
  rw [writtenInExtChartAt_model_space, modelWithCornersSelf_coe, range_id, univ_inter,
    iteratedFDerivWithin_univ]
  exact hH.holderOnWith univ

/-- **Check.** For `0 < α < β`, the function `t |t|^α` is not `C^{1,β}` at `0`. -/
theorem not_contMDiffHolderAt_mulAbsRpow {α β : ℝ≥0} (hα0 : 0 < α) (hαβ : α < β) :
    ¬ ContMDiffHolderAt 𝓘(ℝ) 𝓘(ℝ) 1 β (mulAbsRpow α) 0 := by
  intro h
  obtain ⟨r, hr, C, hC⟩ := h.exists_holderOnWith_iteratedFDeriv_ball
  -- The first derivative, read as a function, satisfies the same bound.
  have hd : HolderOnWith C β (deriv (mulAbsRpow α)) (Metric.ball 0 r) := by
    rw [← iteratedDeriv_one, iteratedDeriv_eq_equiv_comp]
    exact (LinearIsometryEquiv.isometry _).comp_holderOnWith hC
  exact not_holderOnWith_of_eqOn_add_mul_norm_rpow (NNReal.coe_pos.2 hα0).ne'
    (NNReal.coe_lt_coe.2 hαβ) (Metric.ball_mem_nhds 0 hr) 0 (1 + α) (by positivity)
    (fun t _ ↦ by simp only [deriv_mulAbsRpow, Real.norm_eq_abs, zero_add]) C hd

/-! ### The metric `−dt² + (1 + t |t|^α) dx²` -/

/-- The strip `(−1/2, 1/2) × ℝ`, with coordinates `(t, x)`. -/
def stripDomain : Opens (ℝ × ℝ) where
  carrier := {p | |p.1| < 1 / 2}
  is_open' := isOpen_lt (by fun_prop) continuous_const

@[simp]
theorem mem_stripDomain {p : ℝ × ℝ} : p ∈ stripDomain ↔ |p.1| < 1 / 2 :=
  Iff.rfl

/-- The coefficient `1 + t |t|^α` is positive for `|t| < 1`. -/
theorem one_add_mulAbsRpow_pos (α : ℝ≥0) {t : ℝ} (ht : |t| < 1) : 0 < 1 + mulAbsRpow α t := by
  have h : |mulAbsRpow α t| < 1 := by
    rw [mulAbsRpow_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    exact (mul_le_of_le_one_right (abs_nonneg t)
      (Real.rpow_le_one (abs_nonneg t) ht.le α.coe_nonneg)).trans_lt ht
  linarith [(abs_lt.1 h).1]

/-- The bilinear form `−dt² + (1 + t |t|^α) dx²` at the point `p = (t, x)` of the plane. -/
def stripForm (α : ℝ≥0) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (-innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).prodForm ((1 + mulAbsRpow α p.1) • innerSL ℝ)

theorem stripForm_apply (α : ℝ≥0) (p v w : ℝ × ℝ) :
    stripForm α p v w = -(v.1 * w.1) + (1 + mulAbsRpow α p.1) * (v.2 * w.2) := by
  simp [stripForm, innerSL_apply_apply ℝ, mul_comm]

/-- The form `dx²` on the plane. -/
private def dxSq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).prodForm (innerSL ℝ)

/-- The form `−dt² + (1 + t |t|^α) dx²` is `(−dt² + dx²) + t |t|^α dx²`. -/
private theorem stripForm_eq_add_smul (α : ℝ≥0) (p : ℝ × ℝ) :
    stripForm α p = (-innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).prodForm (innerSL ℝ) +
      (ContinuousLinearMap.id ℝ ℝ).smulRight dxSq (mulAbsRpow α p.1) := by
  ext <;> simp [stripForm, dxSq, innerSL_apply_apply ℝ]

theorem contDiff_stripForm (α : ℝ≥0) : ContDiff ℝ 1 (stripForm α) := by
  rw [funext (stripForm_eq_add_smul α)]
  have h : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ mulAbsRpow α p.1 :=
    (contDiff_mulAbsRpow α).comp contDiff_fst
  exact contDiff_const.add (h.continuousLinearMap_comp _)

theorem isSymm_stripForm (α : ℝ≥0) (p : ℝ × ℝ) : (stripForm α p).toBilinForm.IsSymm :=
  ⟨fun v w ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, stripForm_apply]
    ring⟩

theorem nondegenerate_stripForm (α : ℝ≥0) {p : ℝ × ℝ} (hp : p ∈ stripDomain) :
    (stripForm α p).toBilinForm.Nondegenerate := by
  have hc : 1 + mulAbsRpow α p.1 ≠ 0 :=
    (one_add_mulAbsRpow_pos α ((mem_stripDomain.1 hp).trans (by norm_num))).ne'
  have hneg : (-innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).toBilinForm.Nondegenerate := by
    rw [← neg_one_smul ℝ (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)]
    exact nondegenerate_toBilinForm_smul_innerSL (neg_ne_zero.2 one_ne_zero)
  rw [stripForm, ContinuousLinearMap.toBilinForm_prodForm,
    LinearMap.BilinForm.nondegenerate_prod_iff]
  exact ⟨hneg, nondegenerate_toBilinForm_smul_innerSL hc⟩

/-- The metric `−dt² + (1 + t |t|^α) dx²` on `(−1/2, 1/2) × ℝ`, of class `C¹`. -/
def strip (α : ℝ≥0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := stripDomain) 1 :=
  ofContDiffOn stripDomain (stripForm α) (contDiff_stripForm α).contDiffOn
    (fun p _ ↦ isSymm_stripForm α p) fun _ hp ↦ nondegenerate_stripForm α hp

theorem strip_apply (α : ℝ≥0) (p : stripDomain) (v w : ℝ × ℝ) :
    strip α p v w = -(v.1 * w.1) + (1 + mulAbsRpow α (p : ℝ × ℝ).1) * (v.2 * w.2) :=
  (ofContDiffOn_apply ..).trans (stripForm_apply α p v w)

/-- In the chart at any point, the metric `−dt² + (1 + t |t|^α) dx²` is `stripForm α` on the
strip. -/
@[simp]
theorem chartMetric_strip (α : ℝ≥0) (a : stripDomain) {z : ℝ × ℝ} (hz : z ∈ stripDomain) :
    (strip α).chartMetric a z = stripForm α z :=
  chartMetric_ofContDiffOn _ _ _ _ _ a hz

/-- **Check.** The metric `−dt² + (1 + t |t|^α) dx²` is Lorentzian. -/
theorem isLorentzian_strip (α : ℝ≥0) : (strip α).IsLorentzian := by
  refine (isLorentzian_iff_signature _).2 fun p ↦ ?_
  have hc : 0 < 1 + mulAbsRpow α (p : ℝ × ℝ).1 :=
    one_add_mulAbsRpow_pos α ((mem_stripDomain.1 p.property).trans (by norm_num))
  rw [strip, signature_ofContDiffOn, stripForm, ContinuousLinearMap.toBilinForm_prodForm,
    ContinuousLinearMap.toBilinForm_neg, ContinuousLinearMap.toBilinForm_smul]
  simp [QuadraticForm.sigPos_eq_finrank_of_posDef posDef_toQuadraticMap_innerₗ,
    QuadraticForm.sigNeg_eq_zero_of_posDef posDef_toQuadraticMap_innerₗ,
    QuadraticForm.sigNeg_smul_of_pos _ hc]

/-- **Check.** For `α ≤ 1`, the metric `−dt² + (1 + t |t|^α) dx²` is of class `C^{1,α}_loc`. -/
theorem isLocallyCkHolder_strip {α : ℝ≥0} (hα1 : α ≤ 1) : (strip α).IsLocallyCkHolder 1 α := by
  refine (isLocallyCkHolder_ofContDiffOn_iff _ _ _ _ _).2 (contMDiffHolderOn_iff.2 fun p _ ↦ ?_)
  rw [funext (stripForm_eq_add_smul α)]
  have h := (contMDiffHolder_iff.1 (contMDiffHolder_mulAbsRpow hα1) p.1).comp_contMDiffAt
    (f := (Prod.fst : ℝ × ℝ → ℝ)) (x := p) hα1 contDiff_fst.contMDiff.contMDiffAt
  exact (contMDiffHolder_iff.1 (contMDiffHolder_const _) _).add
    (h.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight dxSq))

/-- **Check.** For `0 < α < β ≤ 1`, the metric `−dt² + (1 + t |t|^α) dx²` is not of class `C^{1,β}`
near any point with `t = 0`. -/
theorem not_isLocallyCkHolderAt_strip {α β : ℝ≥0} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1)
    {p : stripDomain} (hp : (p : ℝ × ℝ).1 = 0) : ¬ (strip α).IsLocallyCkHolderAt 1 β p := by
  intro h
  have hb := (isLocallyCkHolderAt_ofContDiffOn_iff _ _ _ _ _ p).1 h
  -- Evaluate the form on `(∂ₓ, ∂ₓ)` along the line `t ↦ (t, x)`: this gives `1 + t |t|^α`.
  let L : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).comp
      (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) ((0, 1) : ℝ × ℝ))
  have hline : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (1 + 1 : ℕ) (fun t : ℝ ↦ (t, (p : ℝ × ℝ).2)) 0 :=
    (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  have hb' : ContMDiffHolderAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 1 β (L ∘ stripForm α)
      ((0 : ℝ), (p : ℝ × ℝ).2) := by
    rw [← hp]
    exact hb.continuousLinearMap_comp L
  have hcomp := (hb'.comp_contMDiffAt (x := (0 : ℝ)) (f := fun t : ℝ ↦ (t, (p : ℝ × ℝ).2)) hβ1
    hline).sub (contMDiffHolder_iff.1 (contMDiffHolder_const (1 : ℝ)) 0)
  refine not_contMDiffHolderAt_mulAbsRpow hα0 hαβ (hcomp.congr_of_eventuallyEq (.of_eq ?_))
  funext t
  simp [L, stripForm_apply]

/-- **Check.** For `0 < α < 1`, the metric `−dt² + (1 + t |t|^α) dx²` is not of class `C²` at any
point with `t = 0`. -/
theorem not_contMDiffAt_two_strip {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {p : stripDomain}
    (hp : (p : ℝ × ℝ).1 = 0) :
    ¬ ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)) 2
      (fun q : stripDomain ↦ Bundle.TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
        (E := fun q : stripDomain ↦
          TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℝ) q (strip α q)) p :=
  fun h ↦ not_isLocallyCkHolderAt_strip hα0 hα1 le_rfl hp
    (isLocallyCkHolderAt_of_contMDiffAt _ le_rfl h)

/-- **Check.** The metric `−dt² + (1 + t |t|^{1/2}) dx²` is of class `C^{1,1/2}_loc`. -/
theorem isLocallyCkHolder_strip_one_half : (strip (1 / 2)).IsLocallyCkHolder 1 (1 / 2) :=
  isLocallyCkHolder_strip (half_le_self zero_le_one)

/-- **Check.** The metric `−dt² + (1 + t |t|^{1/2}) dx²` is not of class `C^{1,1}_loc`. -/
theorem not_isLocallyCkHolder_one_strip_one_half : ¬ (strip (1 / 2)).IsLocallyCkHolder 1 1 :=
  fun h ↦ not_isLocallyCkHolderAt_strip (p := ⟨0, by simp⟩) (half_pos one_pos)
    (half_lt_self one_pos) le_rfl rfl (h.isLocallyCkHolderAt _)

/-! ### Exponents above one -/

/-- **Check.** Exponents above one are excluded: for `α > 1`, a metric on a normed space that is of
class `C^{0,α}_loc` has constant coefficients. -/
theorem chartMetric_eq_of_isLocallyCkHolder_of_one_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k)
    {α : ℝ≥0} (hg : g.IsLocallyCkHolder 0 α) (hα : 1 < α) (x y z : E) :
    g.chartMetric x y = g.chartMetric x z := by
  have hchart (w : E) : g.chartMetric w = g.chartMetric x :=
    funext fun p ↦ (g.chartMetric_model_space w (by simp)).trans
      (g.chartMetric_model_space x (by simp)).symm
  have hderiv (w : E) :
      HasFDerivAt (g.chartMetric x) (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) w := by
    obtain ⟨K, hK, C, hC⟩ :=
      (g.isLocallyCkHolderAt_iff_exists_mem_nhds (by simp)).1 (hg.isLocallyCkHolderAt w)
    rw [hchart, holderOnWith_iteratedFDerivWithin_zero_iff] at hC
    exact HolderOnWith.hasFDerivAt_zero_of_one_lt (𝕜 := ℝ) hC hα (by simpa using hK)
  exact is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun w ↦ (hderiv w).differentiableAt)
    (fun w ↦ (hderiv w).fderiv) y z

end TauCeti.Examples.HolderMetric
