/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Multiplication by cutoffs on `W^{1,2}_0` of a conformal metric

Let `U` be an open subset of the plane with a conformal weight `ρ`
(`TauCeti.ConformalSobolev.IsWeight`), and let `H1 V U ρ` be the Sobolev space `W^{1,2}_0(U, V)` of
the metric `ρ (ds² + dt²)`, the closure of the jets `(√ρ ξ, ∂s ξ, ∂t ξ)` of test sections
(`TauCeti.ConformalSobolev.H1`). Multiplying a test section `ξ` by a `C²` function `β` of the
plane acts on its jet through the coefficient field `TauCeti.ConformalSobolev.cutoffCoeff`,

`(a, b, c) ↦ (β a, β b + (∂s β / √ρ) a, β c + (∂t β / √ρ) a)`,

since the jet of `β ξ` is `(β √ρ ξ, β ∂s ξ + (∂s β) ξ, β ∂t ξ + (∂t β) ξ)` and `ξ = a / √ρ`
(`TauCeti.ConformalSobolev.jet_smul_eq_cutoffCoeff`). The derivative of `β` enters divided by
`√ρ`: in the metric `ρ (ds² + dt²)` its length is `‖dβ‖ / √ρ`. So if `|β| ≤ B` and
`‖dβ‖ ≤ B √ρ` on `U`, the coefficient field is essentially bounded, by `3 B`, and its operator maps
`H1 V U ρ` into itself (`TauCeti.ConformalSobolev.jetOperator_cutoffCoeff_mem_H1`). This is the
bounded operator `TauCeti.ConformalSobolev.cutoffL` of multiplication by `β` on `W^{1,2}_0(U, V)`,
of norm at most `3 B` (`TauCeti.ConformalSobolev.norm_cutoffL_apply_le`).

Two cutoffs with `β₁ + β₂ = 1` add up to the identity
(`TauCeti.ConformalSobolev.cutoffL_add_cutoffL`), and a cutoff equal to a constant `b` near
every point of a set acts there as multiplication by `b`
(`TauCeti.ConformalSobolev.indicatorMultiplication_cutoffL`). These are the operations by which
the elements of `W^{1,2}_0(U, V)` are cut into pieces supported near a part of the boundary of `U`
and away from it, as in the linear gluing of first-order operators on surfaces with cylindrical
ends. The analogue for the strip and the cylinder, with cutoffs depending on `s` only, is
`TauCeti.StripSobolev.cutoffL`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces and the cutoff arguments of
  linear gluing.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-! ### The coefficient field of a cutoff -/

variable (V) in
/-- The **coefficient field of multiplication by `β`** on conformal jets:
`(a, b, c) ↦ (β a, β b + (∂s β / √ρ) a, β c + (∂t β / √ρ) a)` at `z`. It sends the jet
`(√ρ ξ, ∂s ξ, ∂t ξ)` of `ξ` to the jet of `β ξ` wherever `ρ > 0`
(`TauCeti.ConformalSobolev.jet_smul_eq_cutoffCoeff`). -/
def cutoffCoeff (ρ β : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : V × V × V →L[ℝ] V × V × V :=
  β z • ContinuousLinearMap.id ℝ (V × V × V) +
    (ContinuousLinearMap.inr ℝ V (V × V)).comp
      (((fderiv ℝ β z (1, 0) / √(ρ z)) • ContinuousLinearMap.inl ℝ V V +
        (fderiv ℝ β z (0, 1) / √(ρ z)) • ContinuousLinearMap.inr ℝ V V).comp
          (ContinuousLinearMap.fst ℝ V (V × V)))

/-- The coefficient field of a cutoff on a jet `(a, b, c)`. -/
@[simp]
theorem cutoffCoeff_apply (ρ β : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (x : V × V × V) :
    cutoffCoeff V ρ β z x =
      (β z • x.1, β z • x.2.1 + (fderiv ℝ β z (1, 0) / √(ρ z)) • x.1,
        β z • x.2.2 + (fderiv ℝ β z (0, 1) / √(ρ z)) • x.1) := by
  obtain ⟨a, b, c⟩ := x
  simp [cutoffCoeff]

/-- **The jet of a product.** Where `ρ > 0`, the jet of `β ξ` is the coefficient field of `β`
applied to the jet of `ξ`. -/
theorem jet_smul_eq_cutoffCoeff {β : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hβ : DifferentiableAt ℝ β z) (hξ : DifferentiableAt ℝ ξ z) (hρ : 0 < ρ z) :
    jet ρ (fun w ↦ β w • ξ w) z = cutoffCoeff V ρ β z (jet ρ ξ z) := by
  have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  rw [cutoffCoeff_apply, jet_apply, jet_apply, fderiv_fun_smul hβ hξ]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_smul, div_mul_cancel₀ _ hs,
    FunLike.coe_smul, Pi.smul_apply]
  refine Prod.ext (by simp only [mul_comm]) (Prod.ext ?_ ?_) <;> simp

/-- The coefficient field of a cutoff with `|β| ≤ B` and `‖dβ‖ ≤ B √ρ` at `z` has norm at most
`3 B` there. -/
theorem norm_cutoffCoeff_le {β : ℝ × ℝ → ℝ} {B : ℝ} {z : ℝ × ℝ} (hβB : |β z| ≤ B)
    (hdβB : ‖fderiv ℝ β z‖ ≤ B * √(ρ z)) :
    ‖cutoffCoeff V ρ β z‖ ≤ 3 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hβB
  -- Each partial derivative of `β`, divided by `√ρ`, is at most `B`; where `√ρ = 0` it is `0`.
  have hpart (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : |fderiv ℝ β z v / √(ρ z)| ≤ B := by
    rcases (Real.sqrt_nonneg (ρ z)).eq_or_lt with hs | hs
    · rw [← hs, div_zero, abs_zero]
      exact hB
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc |fderiv ℝ β z v| = ‖fderiv ℝ β z v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ β z‖ * ‖v‖ := (fderiv ℝ β z).le_opNorm v
      _ ≤ B * √(ρ z) * 1 := mul_le_mul hdβB hv (norm_nonneg _) (by positivity)
      _ = B * √(ρ z) := mul_one _
  have h₁ := hpart (1, 0) (by simp)
  have h₂ := hpart (0, 1) (by simp)
  have hb : ‖β z‖ ≤ B := by rwa [Real.norm_eq_abs]
  refine ContinuousLinearMap.opNorm_le_bound_of_components _ (by positivity) (fun x ↦ ?_)
    (fun x ↦ ?_) (fun x ↦ ?_) <;> rw [cutoffCoeff_apply]
  · rw [norm_smul]
    nlinarith [mul_le_mul hb (norm_fst_le x) (norm_nonneg _) hB, norm_nonneg x]
  · have hx₂ : ‖x.2.1‖ ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs (fderiv ℝ β z (1, 0) / _)]
    nlinarith [mul_le_mul hb hx₂ (norm_nonneg _) hB,
      mul_le_mul h₁ (norm_fst_le x) (norm_nonneg _) hB, norm_nonneg x]
  · have hx₃ : ‖x.2.2‖ ≤ ‖x‖ := (norm_snd_le x.2).trans (norm_snd_le x)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs (fderiv ℝ β z (0, 1) / _)]
    nlinarith [mul_le_mul hb hx₃ (norm_nonneg _) hB,
      mul_le_mul h₂ (norm_fst_le x) (norm_nonneg _) hB, norm_nonneg x]

/-- Cutting a jet `v` off by `β` changes `β(z) v` by at most the gradient of `β` in the metric times
the value of the jet. -/
theorem norm_cutoffCoeff_sub_smul_le (β : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (v : V × V × V) :
    ‖cutoffCoeff V ρ β z v - β z • v‖ ≤ (√(ρ z))⁻¹ * ‖fderiv ℝ β z‖ * ‖v.1‖ := by
  have h (e : ℝ × ℝ) (he : ‖e‖ ≤ 1) :
      ‖(fderiv ℝ β z e / √(ρ z)) • v.1‖ ≤ (√(ρ z))⁻¹ * ‖fderiv ℝ β z‖ * ‖v.1‖ := by
    rw [norm_smul, norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
    gcongr
    exact ((fderiv ℝ β z).le_opNorm_of_le he).trans_eq (mul_one _)
  rw [cutoffCoeff_apply, Prod.smul_def, Prod.mk_sub_mk, Prod.smul_def, Prod.mk_sub_mk, sub_self,
    add_sub_cancel_left, add_sub_cancel_left]
  exact norm_prod_le_iff.2 ⟨by simpa using by positivity,
    norm_prod_le_iff.2 ⟨h _ (by simp), h _ (by simp)⟩⟩

/-- The coefficient fields of two cutoffs add up to that of their sum. -/
theorem cutoffCoeff_add_cutoffCoeff {β₁ β₂ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hβ₁ : DifferentiableAt ℝ β₁ z) (hβ₂ : DifferentiableAt ℝ β₂ z) :
    cutoffCoeff V ρ β₁ z + cutoffCoeff V ρ β₂ z = cutoffCoeff V ρ (β₁ + β₂) z := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [add_apply, cutoffCoeff_apply, cutoffCoeff_apply, cutoffCoeff_apply,
    fderiv_add hβ₁ hβ₂]
  simp only [Pi.add_apply, add_apply, add_div, add_smul, Prod.mk_add_mk]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> module

/-- The coefficient field of the constant cutoff `1` is the identity. -/
@[simp]
theorem cutoffCoeff_one (z : ℝ × ℝ) :
    cutoffCoeff V ρ 1 z = ContinuousLinearMap.id ℝ (V × V × V) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp [cutoffCoeff_apply, Pi.one_def]

/-- Near a point where the cutoff equals a constant `b`, its coefficient field is `b` times the
identity. -/
theorem cutoffCoeff_of_eventuallyEq {β : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {b : ℝ}
    (h : β =ᶠ[𝓝 z] fun _ ↦ b) :
    cutoffCoeff V ρ β z = b • ContinuousLinearMap.id ℝ (V × V × V) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [cutoffCoeff_apply, h.fderiv_eq, h.eq_of_nhds]
  ext <;> simp

/-- The coefficient field of a cutoff is continuous on a set on which the weight is continuous and
positive and the cutoff and its derivative are continuous. -/
theorem continuousOn_cutoffCoeff {β : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hρc : ContinuousOn ρ S)
    (hρ : ∀ z ∈ S, 0 < ρ z) (hβ : ContinuousOn β S) (hdβ : ContinuousOn (fderiv ℝ β) S) :
    ContinuousOn (cutoffCoeff V ρ β) S := by
  have hd (v : ℝ × ℝ) : ContinuousOn (fun z ↦ fderiv ℝ β z v / √(ρ z)) S :=
    (hdβ.clm_apply continuousOn_const).div hρc.sqrt fun z hz ↦ (Real.sqrt_pos.2 (hρ z hz)).ne'
  unfold cutoffCoeff
  exact (hβ.smul continuousOn_const).add (continuousOn_const.clm_comp
    ((((hd _).smul continuousOn_const).add ((hd _).smul continuousOn_const)).clm_comp
      continuousOn_const))

/-! ### Cutoffs on `W^{1,2}_0` -/

variable {β : ℝ × ℝ → ℝ} {B : ℝ}

/-- The coefficient field of a `C¹` cutoff with `|β| ≤ B` and `‖dβ‖ ≤ B √ρ` on `U` is essentially
bounded on `U`. -/
theorem memLp_cutoffCoeff (hρ : IsWeight U ρ) (hβ : ContDiff ℝ 1 β)
    (hβB : ∀ z ∈ U, |β z| ≤ B) (hdβB : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z)) :
    MemLp (cutoffCoeff V ρ β) ∞ (volume.restrict U) := by
  have hc : ContinuousOn (cutoffCoeff V ρ β) U :=
    continuousOn_cutoffCoeff hρ.continuousOn hρ.pos hβ.continuous.continuousOn
      (hβ.continuous_fderiv one_ne_zero).continuousOn
  refine memLp_top_of_bound (hc.aestronglyMeasurable hρ.isOpen.measurableSet) (3 * B) ?_
  filter_upwards [ae_restrict_mem hρ.isOpen.measurableSet] with z hz
  exact norm_cutoffCoeff_le (hβB z hz) (hdβB z hz)

/-- The product of a test section with a `C²` function is a test section. -/
theorem smul_mem_testSection (hβ : ContDiff ℝ 2 β) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ testSection V U) : (fun z ↦ β z • ξ z) ∈ testSection V U := by
  obtain ⟨hξ2, hξc, hξU⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨hβ.smul hξ2, hξc.smul_left,
    (tsupport_smul_subset_right β ξ).trans hξU⟩

/-- On the jet of a test section `ξ`, the operator of the coefficient field of a cutoff is the jet
of the product `β ξ`. -/
theorem jetOperator_cutoffCoeff_ae_eq (hρ : IsWeight U ρ) (hβ : ContDiff ℝ 2 β)
    (hβB : ∀ z ∈ U, |β z| ≤ B) (hdβB : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z))
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U) {f : Lp (V × V × V) 2 (volume.restrict U)}
    (hf : f =ᵐ[volume.restrict U] jet ρ ξ) :
    jetOperator 2 (volume.restrict U) (cutoffCoeff V ρ β) f =ᵐ[volume.restrict U]
      jet ρ fun z ↦ β z • ξ z := by
  have hξd := (mem_testSection_iff.1 hξ).1.differentiable (by norm_num)
  have hβd := hβ.differentiable (by norm_num)
  filter_upwards [coeFn_jetOperator (memLp_cutoffCoeff hρ (hβ.of_le one_le_two) hβB hdβB) f, hf,
    ae_restrict_mem hρ.isOpen.measurableSet] with z h₁ h₂ hz
  rw [h₁, h₂, jet_smul_eq_cutoffCoeff (hβd z) (hξd z) (hρ.pos z hz)]

/-- **Cutoffs preserve `W^{1,2}_0`.** For a `C²` cutoff with `|β| ≤ B` and `‖dβ‖ ≤ B √ρ` on `U`,
the operator of the coefficient field of `β` maps `H1 V U ρ` into itself. -/
theorem jetOperator_cutoffCoeff_mem_H1 (hρ : IsWeight U ρ) (hβ : ContDiff ℝ 2 β)
    (hβB : ∀ z ∈ U, |β z| ≤ B) (hdβB : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z))
    {f : Lp (V × V × V) 2 (volume.restrict U)} (hf : f ∈ H1 V U ρ) :
    jetOperator 2 (volume.restrict U) (cutoffCoeff V ρ β) f ∈ H1 V U ρ := by
  refine H1_subset_of_isClosed (S := jetOperator 2 (volume.restrict U) (cutoffCoeff V ρ β) ⁻¹'
      (H1 V U ρ : Set (Lp (V × V × V) 2 (volume.restrict U))))
    (isClosed_H1.preimage (jetOperator 2 _ _).continuous) ?_ hf
  intro g hg
  obtain ⟨ξ, hξ, hg⟩ := mem_jetSubmodule_iff.1 hg
  exact jetSubmodule_le_H1 (mem_jetSubmodule_iff.2 ⟨_, smul_mem_testSection hβ hξ,
    jetOperator_cutoffCoeff_ae_eq hρ hβ hβB hdβB hξ hg⟩)

/-- **Multiplication by a cutoff** on `W^{1,2}_0(U, V)`: for a `C²` function `β` with `|β| ≤ B` and
`‖dβ‖ ≤ B √ρ` on `U`, the operator of the coefficient field `TauCeti.ConformalSobolev.cutoffCoeff`,
restricted to `H1 V U ρ` (`TauCeti.ConformalSobolev.coe_cutoffL`). On the jet of a test section `ξ`
it is the jet of `β ξ` (`TauCeti.ConformalSobolev.jetOperator_cutoffCoeff_ae_eq`). -/
def cutoffL (hρ : IsWeight U ρ) (hβ : ContDiff ℝ 2 β) (hβB : ∀ z ∈ U, |β z| ≤ B)
    (hdβB : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z)) : H1 V U ρ →L[ℝ] H1 V U ρ :=
  ((jetOperator 2 (volume.restrict U) (cutoffCoeff V ρ β)).comp (H1 V U ρ).subtypeL).codRestrict
    (H1 V U ρ) fun x ↦ jetOperator_cutoffCoeff_mem_H1 hρ hβ hβB hdβB x.property

/-- As an `L²` jet, `cutoffL` is the operator of the coefficient field of the cutoff. -/
@[simp]
theorem coe_cutoffL (hρ : IsWeight U ρ) (hβ : ContDiff ℝ 2 β) (hβB : ∀ z ∈ U, |β z| ≤ B)
    (hdβB : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z)) (x : H1 V U ρ) :
    (cutoffL hρ hβ hβB hdβB x : Lp (V × V × V) 2 (volume.restrict U)) =
      jetOperator 2 (volume.restrict U) (cutoffCoeff V ρ β) (x : Lp (V × V × V) 2 _) :=
  (rfl)

/-- Almost everywhere on `U`, the jet of `cutoffL x` is the coefficient field of the cutoff
applied to the jet of `x`. -/
theorem coeFn_cutoffL (hρ : IsWeight U ρ) (hβ : ContDiff ℝ 2 β) (hβB : ∀ z ∈ U, |β z| ≤ B)
    (hdβB : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z)) (x : H1 V U ρ) :
    (cutoffL hρ hβ hβB hdβB x : Lp (V × V × V) 2 (volume.restrict U)) =ᵐ[volume.restrict U]
      fun z ↦ cutoffCoeff V ρ β z ((x : Lp (V × V × V) 2 (volume.restrict U)) z) := by
  rw [coe_cutoffL]
  exact coeFn_jetOperator (memLp_cutoffCoeff hρ (hβ.of_le one_le_two) hβB hdβB) _

/-- The cutoff operator does not depend on the bound used to define it. -/
theorem cutoffL_congr (hρ : IsWeight U ρ) (hβ : ContDiff ℝ 2 β) {B' : ℝ}
    (hβB : ∀ z ∈ U, |β z| ≤ B) (hdβB : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z))
    (hβB' : ∀ z ∈ U, |β z| ≤ B') (hdβB' : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B' * √(ρ z)) :
    cutoffL (V := V) hρ hβ hβB hdβB = cutoffL hρ hβ hβB' hdβB' :=
  ContinuousLinearMap.ext fun x ↦ Subtype.ext (by rw [coe_cutoffL, coe_cutoffL])

/-- Multiplication by a cutoff with `|β| ≤ B` and `‖dβ‖ ≤ B √ρ` has norm at most `3 B` on
`W^{1,2}_0(U, V)`. -/
theorem norm_cutoffL_apply_le (hρ : IsWeight U ρ) (hβ : ContDiff ℝ 2 β)
    (hβB : ∀ z ∈ U, |β z| ≤ B) (hdβB : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z)) (x : H1 V U ρ) :
    ‖cutoffL hρ hβ hβB hdβB x‖ ≤ 3 * B * ‖x‖ := by
  have hb : ∀ᵐ z ∂(volume.restrict U), ‖cutoffCoeff V ρ β z‖ ≤ 3 * B := by
    filter_upwards [ae_restrict_mem hρ.isOpen.measurableSet] with z hz
    exact norm_cutoffCoeff_le (hβB z hz) (hdβB z hz)
  rw [← Submodule.norm_coe, coe_cutoffL, ← Submodule.norm_coe x]
  exact norm_jetOperator_apply_le hb _

/-- Two cutoff operators on `W^{1,2}_0(U, V)` with `β₁ + β₂ = 1` add up to the identity. -/
theorem cutoffL_add_cutoffL (hρ : IsWeight U ρ) {β₁ β₂ : ℝ × ℝ → ℝ} {B₁ B₂ : ℝ}
    (hβ₁ : ContDiff ℝ 2 β₁) (hβ₁B : ∀ z ∈ U, |β₁ z| ≤ B₁)
    (hdβ₁B : ∀ z ∈ U, ‖fderiv ℝ β₁ z‖ ≤ B₁ * √(ρ z)) (hβ₂ : ContDiff ℝ 2 β₂)
    (hβ₂B : ∀ z ∈ U, |β₂ z| ≤ B₂) (hdβ₂B : ∀ z ∈ U, ‖fderiv ℝ β₂ z‖ ≤ B₂ * √(ρ z))
    (h : β₁ + β₂ = 1) (x : H1 V U ρ) :
    cutoffL hρ hβ₁ hβ₁B hdβ₁B x + cutoffL hρ hβ₂ hβ₂B hdβ₂B x = x := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_add]
  filter_upwards [Lp.coeFn_add (cutoffL hρ hβ₁ hβ₁B hdβ₁B x : Lp (V × V × V) 2 _)
      (cutoffL hρ hβ₂ hβ₂B hdβ₂B x : Lp (V × V × V) 2 _),
    coeFn_cutoffL hρ hβ₁ hβ₁B hdβ₁B x, coeFn_cutoffL hρ hβ₂ hβ₂B hdβ₂B x] with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, ← add_apply,
    cutoffCoeff_add_cutoffCoeff (hβ₁.differentiable (by norm_num) z)
      (hβ₂.differentiable (by norm_num) z), h, cutoffCoeff_one, ContinuousLinearMap.id_apply]

/-- Multiplying by a cutoff equal to a constant `b` near every point of a measurable set `A` is
multiplication by `b` on `A`. -/
theorem indicatorMultiplication_cutoffL (hρ : IsWeight U ρ) (hβ : ContDiff ℝ 2 β)
    (hβB : ∀ z ∈ U, |β z| ≤ B) (hdβB : ∀ z ∈ U, ‖fderiv ℝ β z‖ ≤ B * √(ρ z))
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {b : ℝ} (h : ∀ z ∈ A, β =ᶠ[𝓝 z] fun _ ↦ b)
    (x : H1 V U ρ) :
    Lp.indicatorMultiplication ℝ 2 hA (cutoffL hρ hβ hβB hdβB x : Lp (V × V × V) 2 _) =
      b • Lp.indicatorMultiplication ℝ 2 hA (x : Lp (V × V × V) 2 (volume.restrict U)) := by
  refine Lp.ext ?_
  filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA
      (cutoffL hρ hβ hβB hdβB x : Lp (V × V × V) 2 _),
    Lp.coeFn_smul b (Lp.indicatorMultiplication ℝ 2 hA
      (x : Lp (V × V × V) 2 (volume.restrict U))),
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA (x : Lp (V × V × V) 2 (volume.restrict U)),
    coeFn_cutoffL hρ hβ hβB hdβB x] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply, h₃]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem hz, h₄, cutoffCoeff_of_eventuallyEq (h z hz),
      smul_apply, ContinuousLinearMap.id_apply]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]

end TauCeti.ConformalSobolev
