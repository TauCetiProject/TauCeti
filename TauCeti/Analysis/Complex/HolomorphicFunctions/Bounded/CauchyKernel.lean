/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
public import TauCeti.Analysis.Contour.Cycle.Basic
import TauCeti.Analysis.Contour.Cycle.Residue

/-!
# The Cauchy kernel as a holomorphic map into bounded holomorphic functions

Let `U ⊆ ℂ` be open. For a point `ζ` outside the closure of `U`, the Cauchy kernel
`z ↦ (ζ - z)⁻¹` is holomorphic on `U` and bounded there by the inverse of the distance from `ζ`
to `U`. This file packages it as an element
`TauCeti.BoundedHolomorphicFunctions.cauchyKernel U ζ` of the Banach space `H^∞(U)` and proves
that `ζ ↦ cauchyKernel U ζ` is holomorphic, as a map into `H^∞(U)`, off the closure of `U`
(`TauCeti.BoundedHolomorphicFunctions.differentiableOn_cauchyKernel`).

Together with the Cauchy integral formula, this writes a function holomorphic near the closure of
`U` as an `H^∞(U)`-valued contour integral of Cauchy kernels over a cycle outside the closure of `U`
(`TauCeti.BoundedHolomorphicFunctions.eqOn_extend_integral_smul_cauchyKernel`), so that a
continuous linear functional on `H^∞(U)` can be moved inside the Cauchy integral. Applied to
the functional `φ ↦ T(φ)` this gives the classical Fantappiè transform `ζ ↦ T((ζ - ·)⁻¹)` of an
analytic functional `T`, which is holomorphic and vanishes at infinity.

## References

* G. Köthe, *Dualität in der Funktionentheorie*, J. Reine Angew. Math. **191** (1953), 30–49.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology TopologicalSpace
open scoped BoundedContinuousFunction Real

namespace TauCeti.BoundedHolomorphicFunctions

variable {U : Opens ℂ} {ζ z : ℂ}

/-- Off the closure of `U`, the Cauchy kernel is bounded on `U` by the inverse distance to `U`. -/
private theorem norm_inv_sub_le (hζ : ζ ∉ closure (U : Set ℂ)) (hz : z ∈ U) :
    ‖(ζ - z)⁻¹‖ ≤ (infDist ζ U)⁻¹ := by
  rw [norm_inv, ← dist_eq_norm]
  exact inv_anti₀ ((infDist_pos_iff_notMem_closure ⟨z, hz⟩).1 hζ) (infDist_le_dist_of_mem hz)

/-- Off the closure of `U`, the Cauchy kernel is holomorphic on `U`. -/
private theorem differentiableOn_inv_sub (hζ : ζ ∉ closure (U : Set ℂ)) :
    DifferentiableOn ℂ (fun z ↦ (ζ - z)⁻¹) U := fun _ hz ↦
  ((differentiableAt_id.const_sub ζ).inv (sub_ne_zero.2 fun h ↦
    hζ (h ▸ subset_closure hz))).differentiableWithinAt

open scoped Classical in
/-- The **Cauchy kernel** `z ↦ (ζ - z)⁻¹` as a bounded holomorphic function on the open set `U`,
for a point `ζ` outside the closure of `U`. For `ζ` in the closure of `U` it is `0` by
convention. -/
def cauchyKernel (U : Opens ℂ) (ζ : ℂ) : boundedHolomorphicFunctions ℂ U :=
  if hζ : ζ ∈ closure (U : Set ℂ) then 0 else
    of U (fun z ↦ (ζ - z)⁻¹) (differentiableOn_inv_sub hζ) (infDist ζ U)⁻¹
      fun _ hz ↦ norm_inv_sub_le hζ hz

theorem cauchyKernel_apply (hζ : ζ ∉ closure (U : Set ℂ)) (z : U) :
    (cauchyKernel U ζ : U →ᵇ ℂ) z = (ζ - z)⁻¹ := by
  simp [cauchyKernel, hζ]

theorem extend_cauchyKernel (hζ : ζ ∉ closure (U : Set ℂ)) (hz : z ∈ U) :
    extend (cauchyKernel U ζ) z = (ζ - z)⁻¹ := by
  rw [extend_apply _ ⟨z, hz⟩, cauchyKernel_apply hζ]

theorem cauchyKernel_of_mem_closure (hζ : ζ ∈ closure (U : Set ℂ)) : cauchyKernel U ζ = 0 := by
  simp [cauchyKernel, hζ]

/-- The supremum norm of the Cauchy kernel on `U` is at most the inverse distance from `ζ`
to `U`. -/
theorem norm_cauchyKernel_le (U : Opens ℂ) (ζ : ℂ) : ‖cauchyKernel U ζ‖ ≤ (infDist ζ U)⁻¹ := by
  by_cases hζ : ζ ∈ closure (U : Set ℂ)
  · rw [cauchyKernel_of_mem_closure hζ, norm_zero]
    exact inv_nonneg.2 infDist_nonneg
  · rw [← Submodule.norm_coe]
    refine (BoundedContinuousFunction.norm_le (inv_nonneg.2 infDist_nonneg)).2 fun z ↦ ?_
    rw [cauchyKernel_apply hζ]
    exact norm_inv_sub_le hζ z.property

/-- The second-order remainder of the Cauchy kernel: for `a = ζ - z` and `b = ζ₀ - z`,
`a⁻¹ - b⁻¹ + (ζ - ζ₀) b⁻² = (ζ - ζ₀)² / (a b²)`, bounded by `‖ζ - ζ₀‖² / (r δ²)` when `r ≤ ‖a‖`
and `δ ≤ ‖b‖`. -/
private theorem norm_inv_sub_sub_inv_sub_add_le {ζ ζ₀ z : ℂ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ha : r ≤ ‖ζ - z‖) (hb : δ ≤ ‖ζ₀ - z‖) :
    ‖(ζ - z)⁻¹ - (ζ₀ - z)⁻¹ - (ζ - ζ₀) * -((ζ₀ - z) ^ 2)⁻¹‖ ≤
      (r * δ ^ 2)⁻¹ * ‖ζ - ζ₀‖ ^ 2 := by
  have ha₀ : ζ - z ≠ 0 := norm_pos_iff.1 (hr.trans_le ha)
  have hb₀ : ζ₀ - z ≠ 0 := norm_pos_iff.1 (hδ.trans_le hb)
  have key : (ζ - z)⁻¹ - (ζ₀ - z)⁻¹ - (ζ - ζ₀) * -((ζ₀ - z) ^ 2)⁻¹ =
      (ζ - ζ₀) ^ 2 * ((ζ - z) * (ζ₀ - z) ^ 2)⁻¹ := by
    field_simp
    ring
  rw [key, norm_mul, norm_pow, norm_inv, norm_mul, norm_pow, mul_comm]
  gcongr

/-- **The Cauchy kernel is holomorphic in its pole.** As a map into `H^∞(U)`, `ζ ↦ (ζ - ·)⁻¹` is
complex differentiable at every point outside the closure of `U`, with derivative
`-(ζ - ·)⁻²`. -/
theorem differentiableAt_cauchyKernel {ζ₀ : ℂ} (hζ₀ : ζ₀ ∉ closure (U : Set ℂ)) :
    DifferentiableAt ℂ (cauchyKernel U) ζ₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl ζ₀ hζ₀
  -- Points of `U`, hence of its closure, are at distance at least `δ` from `ζ₀`.
  have hfar : ∀ z ∈ U, δ ≤ ‖ζ₀ - z‖ := fun z hz ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact not_lt.1 fun h ↦ hball (mem_ball.2 h) (subset_closure hz)
  have hfar' : ∀ ζ ∈ ball ζ₀ (δ / 2), ∀ z ∈ U, δ / 2 ≤ ‖ζ - z‖ := fun ζ hζ z hz ↦ by
    have := norm_sub_le_norm_sub_add_norm_sub ζ₀ ζ z
    rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hζ
    linarith [hfar z hz]
  have hnot : ∀ ζ ∈ ball ζ₀ (δ / 2), ζ ∉ closure (U : Set ℂ) := fun ζ hζ hcl ↦ hball
    (mem_ball.2 ((mem_ball.1 hζ).trans (half_lt_self hδ))) hcl
  have hD : ∀ z ∈ U, ‖-((ζ₀ - z) ^ 2)⁻¹‖ ≤ (δ ^ 2)⁻¹ := fun z hz ↦ by
    rw [norm_neg, norm_inv, norm_pow]
    exact inv_anti₀ (pow_pos hδ 2) (pow_le_pow_left₀ hδ.le (hfar z hz) 2)
  obtain ⟨D, hDz⟩ : ∃ D : boundedHolomorphicFunctions ℂ U,
      ∀ z : U, (D : U →ᵇ ℂ) z = -((ζ₀ - z) ^ 2)⁻¹ :=
    ⟨of U (fun z ↦ -((ζ₀ - z) ^ 2)⁻¹) (fun z hz ↦
      ((by fun_prop : DifferentiableAt ℂ (fun y : ℂ ↦ (ζ₀ - y) ^ 2) z).inv
        (pow_ne_zero 2 (norm_pos_iff.1 (hδ.trans_le (hfar z hz))))).neg.differentiableWithinAt)
      _ hD, fun _ ↦ of_apply ..⟩
  refine HasDerivAt.differentiableAt (f' := D) <| hasDerivAt_iff_isLittleO.2 <|
    IsBigO.trans_isLittleO (IsBigO.of_bound ((δ / 2 * δ ^ 2)⁻¹) ?_)
      (isLittleO_pow_sub_sub ζ₀ one_lt_two)
  filter_upwards [ball_mem_nhds ζ₀ (half_pos hδ)] with ζ hζ
  rw [norm_pow, norm_norm, ← Submodule.norm_coe]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z ↦ ?_
  simp only [Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub, FunLike.coe_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [cauchyKernel_apply (hnot ζ hζ), cauchyKernel_apply hζ₀, hDz]
  exact norm_inv_sub_sub_inv_sub_add_le (half_pos hδ) hδ (hfar' ζ hζ z z.property)
    (hfar z z.property)

/-- As a map into `H^∞(U)`, the Cauchy kernel is holomorphic off the closure of `U`. -/
theorem differentiableOn_cauchyKernel (U : Opens ℂ) :
    DifferentiableOn ℂ (cauchyKernel U) (closure (U : Set ℂ))ᶜ :=
  fun _ hζ ↦ (differentiableAt_cauchyKernel hζ).differentiableWithinAt

open TauCeti.Contour in
/-- **Cauchy's integral formula in `H^∞`.** Let `f` be holomorphic on an open set `W`, and let `Γ`
be a cycle in `W` outside the closure of `U`, null-homologous in `W` and winding once around every
point of `U`. Then the `H^∞(U)`-valued contour integral `(2πi)⁻¹ ∮_Γ f(ζ) (ζ - ·)⁻¹ dζ` agrees
with `f` on `U`. -/
theorem eqOn_extend_integral_smul_cauchyKernel {W : Set ℂ} (hW : IsOpen W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) {Γ : Cycle} (hΓ : Γ.IsIn (W \ closure (U : Set ℂ)))
    (hΓW : Γ.IsNullHomologous W) (hΓU : ∀ z ∈ U, Cycle.windingNumber z Γ = 1) :
    EqOn (extend ((2 * π * Complex.I)⁻¹ • Cycle.integral (fun ζ ↦ f ζ • cauchyKernel U ζ) Γ))
      f U := by
  intro z hz
  have htrace : Cycle.trace Γ ⊆ W \ closure (U : Set ℂ) := Cycle.isIn_iff.1 hΓ
  have hcont : ContinuousOn (fun ζ ↦ f ζ • cauchyKernel U ζ) (Cycle.trace Γ) :=
    (hf.continuousOn.mono fun ζ hζ ↦ (htrace hζ).1).smul
      ((differentiableOn_cauchyKernel U).continuousOn.mono fun ζ hζ ↦ (htrace hζ).2)
  -- Evaluation at `z` is a continuous linear functional on `H^∞(U)`.
  let ev : boundedHolomorphicFunctions ℂ U →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ (⟨z, hz⟩ : U)).comp
      (boundedHolomorphicFunctions ℂ U).subtypeL
  have hev : ∀ F, ev F = extend F z := fun F ↦ (extend_apply F ⟨z, hz⟩).symm
  have hint : Cycle.integral (fun ζ ↦ ev (f ζ • cauchyKernel U ζ)) Γ =
      Cycle.integral (fun ζ ↦ f ζ / (ζ - z)) Γ :=
    Cycle.integral_congr fun ζ hζ ↦ by
      rw [map_smul, hev, extend_cauchyKernel (htrace hζ).2 hz, smul_eq_mul, div_eq_mul_inv]
  have hcomm : ev (Cycle.integral (fun ζ ↦ f ζ • cauchyKernel U ζ) Γ) =
      Cycle.integral (fun ζ ↦ ev (f ζ • cauchyKernel U ζ)) Γ :=
    (Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) ev).symm
  have hcauchy := Cycle.cauchyIntegralFormula_nullHomologous hW hf (hΓ.mono sdiff_subset) hΓW
    fun h ↦ (htrace h).2 (subset_closure hz)
  rw [extend_smul, Pi.smul_apply, ← hev, hcomm, hint, hcauchy, hΓU z hz, smul_eq_mul]
  field_simp

end TauCeti.BoundedHolomorphicFunctions
