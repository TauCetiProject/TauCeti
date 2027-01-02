/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Integral operators with continuous kernels on spaces of continuous functions

Let `G` be a compact space with a finite measure `μ` for which open sets are measurable, and let
`k` be a continuous kernel on `G × G` with values in `𝕜 = ℝ` or `ℂ`. The integral operator
`(A φ)(x) = ∫ k(x, y) φ(y) dμ(y)` is a bounded operator on `C(G, 𝕜)` with the sup norm. Its norm
is `‖A‖ = sup_x ∫ |k(x, y)| dμ(y)`, and it is a compact operator. These are the operators of
Fredholm's integral equations of the second kind `φ - A φ = f` with continuous kernels: their
compactness is what makes the Riesz–Fredholm theory apply to them.

## Main definitions

* `TauCeti.IsKernelOperator μ k A`: `A` is the integral operator with kernel `k` against `μ`, that
  is `A φ x = ∫ k x y * φ y ∂μ` for all continuous `φ` and all `x`.
* `TauCeti.kernelOperator μ k`: the integral operator of a continuous kernel `k : C(G × G, 𝕜)`.

## Main results

* `TauCeti.exists_continuousMap_ae_eq_of_ae_integral_kernel_smul_eq`: integrable eigenfunctions
  with nonzero eigenvalue have continuous representatives.
* `TauCeti.IsKernelOperator.unique`: an operator is determined by its kernel.
* `TauCeti.IsKernelOperator.apply_eq_zero_of_ae_eq_zero`: an integral operator vanishes on the
  functions that vanish `μ`-almost everywhere.
* `TauCeti.IsKernelOperator.integral_apply_mul`: the operators of a kernel integrable on the
  product and of the transposed kernel are adjoint for the pairing `∫ φ ψ dμ`.
* `TauCeti.isKernelOperator_iff_eq_kernelOperator`: an operator has the continuous kernel `k`
  exactly when it is `kernelOperator μ k`.
* `TauCeti.exists_norm_le_one_integral_norm_sub_le_norm_integral`: for each point `x`, test
  functions of sup norm at most `1` bring `‖∫ k(x, y) ψ(y) dμ(y)‖` arbitrarily close to
  `∫ |k(x, y)| dμ(y)`.
* `TauCeti.norm_kernelOperator`: `‖kernelOperator μ k‖ = ⨆ x, ∫ y, ‖k (x, y)‖ ∂μ`.
* `TauCeti.exists_isKernelOperator_of_continuous`: every continuous kernel is the kernel of an
  operator on `C(G, 𝕜)`, with the norm above.
* `TauCeti.isCompactOperator_of_continuousKernel`: an integral operator with a continuous kernel
  is compact.
* `TauCeti.exists_isCompactOperator_of_tendsto_integral_norm_sub`: a kernel whose sections are
  approximated in `L¹(μ)`, uniformly in `x`, by continuous kernels is the kernel of a compact
  operator, the limit in operator norm of the operators of the continuous kernels.

The lower bound for the norm tests the operator at a point `x` on the continuous functions
`y ↦ conj k(x, y) / max (|k(x, y)|, ε)`, which have sup norm at most `1`, and lets `ε → 0`; no
regularity of `μ` is needed. Compactness is the Arzelà–Ascoli theorem: the image of the unit
ball is bounded and equicontinuous because `x ↦ k(x, ·)` is continuous for the sup norm.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer 2014, Theorem 2.13 (the norm),
  Theorem 2.27 (compactness) and the proof of Theorem 2.29 (approximation by continuous kernels).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Topology

namespace TauCeti

section Eigenfunction

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] {f : X → E}

/-- **Eigenfunctions of a continuous kernel are continuous.** On a compact space `X`, let `f` be
integrable with `∫ k y x • f x dμ(x) = c • f y` for almost every `y`, where the kernel `k` is
continuous and `c ≠ 0`. Then `f` is almost everywhere equal to a continuous function `g` with
`∫ k y x • g x dμ(x) = c • g y` for every `y`. -/
theorem exists_continuousMap_ae_eq_of_ae_integral_kernel_smul_eq {k : X → X → 𝕜}
    (hk : Continuous (Function.uncurry k)) (hf : Integrable f μ) {c : 𝕜} (hc : c ≠ 0)
    (h : ∀ᵐ y ∂μ, ∫ x, k y x • f x ∂μ = c • f y) :
    ∃ g : C(X, E), f =ᵐ[μ] g ∧ ∀ y, ∫ x, k y x • g x ∂μ = c • g y := by
  have hcont : Continuous fun y ↦ ∫ x, k y x • f x ∂μ := by
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] using
      continuousOn_univ.1 (continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
        (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).flip isCompact_univ
        hk.continuousOn (fun _ _ _ h ↦ (h (mem_univ _)).elim) hf.integrableOn)
  let g : C(X, E) := ⟨fun y ↦ c⁻¹ • ∫ x, k y x • f x ∂μ,
    hcont.const_smul _⟩
  have hfg : f =ᵐ[μ] g := h.mono fun y hy ↦ by simp [g, hy, hc]
  refine ⟨g, hfg, fun y ↦ ?_⟩
  rw [← integral_congr_ae (hfg.mono fun x hx ↦ congrArg (k y x • ·) hx)]
  simp [g, hc]

end Eigenfunction

variable {𝕜 G : Type*} [RCLike 𝕜] [TopologicalSpace G] [MeasurableSpace G]

/-- An operator `A` on `C(G, 𝕜)` is the *integral operator with kernel `k`* against the measure
`μ` when `A φ x = ∫ k x y * φ y ∂μ` for every continuous `φ` and every `x`. -/
def IsKernelOperator (μ : Measure G) (k : G → G → 𝕜) (A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)) : Prop :=
  ∀ (φ : C(G, 𝕜)) (x : G), A φ x = ∫ y, k x y * φ y ∂μ

/-- Unfolding lemma for `IsKernelOperator`. -/
theorem isKernelOperator_iff {μ : Measure G} {k : G → G → 𝕜} {A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} :
    IsKernelOperator μ k A ↔ ∀ (φ : C(G, 𝕜)) (x : G), A φ x = ∫ y, k x y * φ y ∂μ :=
  Iff.rfl

/-- An integral operator is determined by its kernel. -/
theorem IsKernelOperator.unique {μ : Measure G} {k : G → G → 𝕜} {A B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)}
    (hA : IsKernelOperator μ k A) (hB : IsKernelOperator μ k B) : A = B := by
  ext φ x
  rw [hA, hB]

/-- The kernel `-k` belongs to the operator `-A`. -/
theorem IsKernelOperator.neg {μ : Measure G} {k : G → G → 𝕜} {A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)}
    (hA : IsKernelOperator μ k A) : IsKernelOperator μ (fun x y ↦ -k x y) (-A) := fun φ x ↦ by
  simp [hA φ x, ← integral_neg]

/-- An integral operator only sees its argument up to equality `μ`-almost everywhere: it sends a
continuous function vanishing `μ`-almost everywhere to `0`. -/
theorem IsKernelOperator.apply_eq_zero_of_ae_eq_zero {μ : Measure G} {k : G → G → 𝕜}
    {A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} (hA : IsKernelOperator μ k A) {φ : C(G, 𝕜)}
    (hφ : ⇑φ =ᵐ[μ] 0) : A φ = 0 := by
  ext x
  rw [hA, zero_apply]
  exact integral_eq_zero_of_ae (hφ.mono fun y hy ↦ by simp [hy])

/-- **An integral operator and the operator of the transposed kernel are adjoint** for the
bilinear pairing `∫ φ ψ dμ`, when the kernel is integrable on the product. -/
theorem IsKernelOperator.integral_apply_mul [CompactSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [SFinite μ] {k : G → G → 𝕜} {A B : C(G, 𝕜) →L[𝕜] C(G, 𝕜)}
    (hA : IsKernelOperator μ k A) (hB : IsKernelOperator μ (fun x y ↦ k y x) B)
    (hk : Integrable (Function.uncurry k) (μ.prod μ)) (φ ψ : C(G, 𝕜)) :
    ∫ x, A φ x * ψ x ∂μ = ∫ x, φ x * B ψ x ∂μ := by
  have hint : Integrable (Function.uncurry fun x y ↦ ψ x * (k x y * φ y)) (μ.prod μ) := by
    have hψ := ψ.continuous.aestronglyMeasurable (μ := μ)
    have hφ := φ.continuous.aestronglyMeasurable (μ := μ)
    exact (hk.mul_bdd hφ.comp_snd (.of_forall fun p ↦ φ.norm_coe_le_norm p.2)).bdd_mul
      hψ.comp_fst (.of_forall fun p ↦ ψ.norm_coe_le_norm p.1)
  simp_rw [hA φ, hB ψ, mul_comm _ (ψ _), ← integral_const_mul]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ by ring))

variable [CompactSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]

/-- The integral operator `φ ↦ (x ↦ ∫ k (x, y) * φ y ∂μ)` of a continuous kernel `k` on
`C(G, 𝕜)`. -/
def kernelOperator (k : C(G × G, 𝕜)) : C(G, 𝕜) →L[𝕜] C(G, 𝕜) :=
  LinearMap.mkContinuous
    { toFun φ := ⟨fun x ↦ ∫ y, k (x, y) * φ y ∂μ,
        continuous_parametric_integral_of_compactSpace μ (f := fun x y ↦ k (x, y) * φ y)
          (by fun_prop)⟩
      map_add' φ ψ := by
        ext x
        simpa [mul_add] using integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
          (Continuous.integrable_of_compactSpace (by fun_prop))
      map_smul' c φ := by
        ext x
        simp [mul_left_comm _ c, integral_const_mul] }
    (‖k‖ * μ.real univ) fun φ ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
      simpa [mul_right_comm _ ‖φ‖] using norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun y ↦ k (x, y) * φ y) <| ae_of_all μ fun y ↦ (norm_mul_le _ _).trans <|
          mul_le_mul (k.norm_coe_le_norm _) (φ.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _)

/-- The value of `kernelOperator μ k φ` at `x` is `∫ k (x, y) * φ y ∂μ`. -/
@[simp]
theorem kernelOperator_apply (k : C(G × G, 𝕜)) (φ : C(G, 𝕜)) (x : G) :
    kernelOperator μ k φ x = ∫ y, k (x, y) * φ y ∂μ :=
  (rfl)

/-- `kernelOperator μ k` is the integral operator with kernel `k`. -/
@[simp]
theorem isKernelOperator_kernelOperator (k : C(G × G, 𝕜)) :
    IsKernelOperator μ (fun x y ↦ k (x, y)) (kernelOperator μ k) :=
  fun φ x ↦ kernelOperator_apply μ k φ x

/-- An operator has the continuous kernel `k` exactly when it is `kernelOperator μ k`. -/
theorem isKernelOperator_iff_eq_kernelOperator {k : C(G × G, 𝕜)} {A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)} :
    IsKernelOperator μ (fun x y ↦ k (x, y)) A ↔ A = kernelOperator μ k :=
  ⟨fun hA ↦ hA.unique (isKernelOperator_kernelOperator μ k),
    fun h ↦ h ▸ isKernelOperator_kernelOperator μ k⟩

/-- **Norming test functions.** For a continuous kernel `k`, a point `x` and `δ > 0` there is a
continuous `ψ` with `‖ψ‖ ≤ 1` and `∫ |k(x, y)| dμ(y) - δ ≤ ‖∫ k(x, y) ψ(y) dμ(y)‖`. -/
theorem exists_norm_le_one_integral_norm_sub_le_norm_integral (k : C(G × G, 𝕜)) (x : G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : C(G, 𝕜), ‖ψ‖ ≤ 1 ∧ ∫ y, ‖k (x, y)‖ ∂μ - δ ≤ ‖∫ y, k (x, y) * ψ y ∂μ‖ := by
  set ε := δ / (μ.real univ + 1)
  have hε : 0 < ε := by positivity
  have hm : ∀ y, 0 < max ‖k (x, y)‖ ε := fun y ↦ hε.trans_le (le_max_right _ _)
  -- The test function `ψ = conj k(x, ·) / max (|k(x, ·)|, ε)` has sup norm at most `1`.
  let ψ : C(G, 𝕜) := ⟨fun y ↦ conj (k (x, y)) * ((max ‖k (x, y)‖ ε)⁻¹ : ℝ),
    (RCLike.continuous_conj.comp (by fun_prop)).mul
      (RCLike.continuous_ofReal.comp ((by fun_prop : Continuous fun y ↦ max ‖k (x, y)‖ ε).inv₀
        fun y ↦ (hm y).ne'))⟩
  have hψ : ‖ψ‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun y ↦ by
    simp only [ψ, ContinuousMap.coe_mk, norm_mul, RCLike.norm_conj, RCLike.norm_ofReal,
      abs_inv, abs_of_pos (hm y)]
    exact mul_inv_le_one_of_le₀ (le_max_left _ _) (hm y).le
  -- Against `ψ`, the integrand is the real function `|k|² / max (|k|, ε) ≥ |k| - ε`.
  set g : G → ℝ := fun y ↦ ‖k (x, y)‖ ^ 2 / max ‖k (x, y)‖ ε
  have hkψ : ∀ y, k (x, y) * ψ y = (g y : 𝕜) := fun y ↦ by
    simp only [ψ, g, ContinuousMap.coe_mk, ← mul_assoc, RCLike.mul_conj, div_eq_mul_inv]
    push_cast
    ring
  have hg : ∀ y, ‖k (x, y)‖ - ε ≤ g y := fun y ↦ by
    rw [le_div_iff₀ (hm y)]
    rcases max_cases ‖k (x, y)‖ ε with ⟨h, -⟩ | ⟨h, hlt⟩ <;> rw [h]
    · nlinarith [norm_nonneg (k (x, y))]
    · nlinarith [norm_nonneg (k (x, y))]
  have hgi : Integrable g μ := Continuous.integrable_of_compactSpace <|
    (by fun_prop : Continuous fun y ↦ ‖k (x, y)‖ ^ 2).div
      (by fun_prop : Continuous fun y ↦ max ‖k (x, y)‖ ε) fun y ↦ (hm y).ne'
  have hki : Integrable (fun y ↦ ‖k (x, y)‖) μ :=
    Continuous.integrable_of_compactSpace (by fun_prop)
  have hint : ∫ y, ‖k (x, y)‖ ∂μ - ε * μ.real univ ≤ ∫ y, g y ∂μ := calc
    _ = ∫ y, (‖k (x, y)‖ - ε) ∂μ := by
      rw [integral_sub hki (integrable_const ε), integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y, g y ∂μ := integral_mono (hki.sub (integrable_const ε)) hgi hg
  have hgψ : ∫ y, g y ∂μ ≤ ‖∫ y, k (x, y) * ψ y ∂μ‖ := calc
    ∫ y, g y ∂μ ≤ ‖((∫ y, g y ∂μ : ℝ) : 𝕜)‖ := by
      rw [RCLike.norm_ofReal]
      exact le_abs_self _
    _ = ‖∫ y, k (x, y) * ψ y ∂μ‖ := by
      rw [← integral_ofReal]
      simp_rw [hkψ]
  have hεδ : ε * μ.real univ ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [measureReal_nonneg (μ := μ) (s := univ)]
  exact ⟨ψ, hψ, by linarith⟩

/-- The integral of `|k(x, ·)|` at any point `x` is a lower bound for the norm of the integral
operator. -/
private theorem integral_norm_le_norm_kernelOperator (k : C(G × G, 𝕜)) (x : G) :
    ∫ y, ‖k (x, y)‖ ∂μ ≤ ‖kernelOperator μ k‖ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨ψ, hψ, hle⟩ := exists_norm_le_one_integral_norm_sub_le_norm_integral μ k x hδ
  have hA : ‖∫ y, k (x, y) * ψ y ∂μ‖ ≤ ‖kernelOperator μ k‖ := calc
    _ = ‖kernelOperator μ k ψ x‖ := by rw [kernelOperator_apply]
    _ ≤ ‖kernelOperator μ k ψ‖ := ContinuousMap.norm_coe_le_norm _ x
    _ ≤ ‖kernelOperator μ k‖ := (kernelOperator μ k).unit_le_opNorm ψ hψ
  linarith

/-- **The norm of an integral operator with a continuous kernel** is
`‖A‖ = sup_x ∫ |k(x, y)| dμ(y)` (Kress, Theorem 2.13). On an empty space both sides are `0`. -/
theorem norm_kernelOperator (k : C(G × G, 𝕜)) :
    ‖kernelOperator μ k‖ = ⨆ x, ∫ y, ‖k (x, y)‖ ∂μ := by
  have hcont : Continuous fun x ↦ ∫ y, ‖k (x, y)‖ ∂μ :=
    continuous_parametric_integral_of_compactSpace μ (f := fun x y ↦ ‖k (x, y)‖) (by fun_prop)
  have hbdd := (isCompact_range hcont).bddAbove
  have h0 : 0 ≤ ⨆ x, ∫ y, ‖k (x, y)‖ ∂μ :=
    Real.iSup_nonneg fun x ↦ integral_nonneg fun y ↦ norm_nonneg _
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ h0 fun φ ↦ ?_)
    (Real.iSup_le (integral_norm_le_norm_kernelOperator μ k) (norm_nonneg _))
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  calc ‖kernelOperator μ k φ x‖ ≤ ∫ y, ‖k (x, y) * φ y‖ ∂μ := by
        rw [kernelOperator_apply]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖k (x, y)‖ * ‖φ‖ ∂μ := by
        refine integral_mono (Continuous.integrable_of_compactSpace (by fun_prop))
          (Continuous.integrable_of_compactSpace (by fun_prop)) fun y ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm y) (norm_nonneg _)
    _ = (∫ y, ‖k (x, y)‖ ∂μ) * ‖φ‖ := integral_mul_const _ _
    _ ≤ (⨆ x, ∫ y, ‖k (x, y)‖ ∂μ) * ‖φ‖ :=
        mul_le_mul_of_nonneg_right (le_ciSup hbdd x) (norm_nonneg _)

/-- **Continuous kernels define integral operators** (Kress, Theorem 2.13): a continuous kernel
`k` on a compact space with a finite measure is the kernel of an operator `A` on `C(G, 𝕜)`, and
`‖A‖ = sup_x ∫ |k(x, y)| dμ(y)`. The operator is `kernelOperator μ k`. -/
theorem exists_isKernelOperator_of_continuous (k : C(G × G, 𝕜)) :
    ∃ A : C(G, 𝕜) →L[𝕜] C(G, 𝕜), IsKernelOperator μ (fun x y ↦ k (x, y)) A ∧
      ‖A‖ = ⨆ x, ∫ y, ‖k (x, y)‖ ∂μ :=
  ⟨kernelOperator μ k, isKernelOperator_kernelOperator μ k, norm_kernelOperator μ k⟩

/-- **Integral operators with continuous kernels are compact** (Kress, Theorem 2.27). -/
theorem isCompactOperator_of_continuousKernel (k : C(G × G, 𝕜)) {A : C(G, 𝕜) →L[𝕜] C(G, 𝕜)}
    (hA : IsKernelOperator μ (fun x y ↦ k (x, y)) A) : IsCompactOperator A := by
  obtain rfl := (isKernelOperator_iff_eq_kernelOperator μ).1 hA
  set A := kernelOperator μ k
  -- Arzelà–Ascoli: the image of the unit ball, seen in `G →ᵇ 𝕜`, is pointwise bounded and
  -- equicontinuous.
  have hT := isCompactOperator_of_equicontinuous
    (T := fun φ ↦ BoundedContinuousFunction.mkOfCompact (A φ)) (closedBall_mem_nhds 0 one_pos)
    (fun x ↦ ⟨closedBall 0 ‖A‖, isCompact_closedBall _ _, fun φ hφ ↦ ?_⟩) ?_
  · exact hT.continuous_comp (ContinuousMap.isometryEquivBoundedOfCompact G 𝕜).symm.continuous
  · -- The values at a point lie in the ball of radius `‖A‖`.
    rw [mem_closedBall_zero_iff, BoundedContinuousFunction.mkOfCompact_apply]
    exact (ContinuousMap.norm_coe_le_norm _ x).trans (A.unit_le_opNorm φ
      (mem_closedBall_zero_iff.1 hφ))
  · -- Equicontinuity: `|A φ x₀ - A φ x| ≤ μ(G) ‖k(x₀, ·) - k(x, ·)‖` for `‖φ‖ ≤ 1`, since
    -- `A φ x = ∫ (k(x, ·) * φ)` and integration on `C(G, 𝕜)` is `μ(G)`-Lipschitz.
    refine fun x₀ ↦ Metric.equicontinuousAt_of_continuity_modulus
      (fun x ↦ (μ univ).toNNReal * dist (k.curry x₀) (k.curry x)) ?_ _ (Eventually.of_forall
        fun x φ ↦ ?_)
    · simpa using ((tendsto_const_nhds (x := k.curry x₀)).dist
        (k.curry.continuous.tendsto x₀)).const_mul ((μ univ).toNNReal : ℝ)
    have hφ : ‖(φ : C(G, 𝕜))‖ ≤ 1 := mem_closedBall_zero_iff.1 φ.property
    have hf : ∀ x, BoundedContinuousFunction.mkOfCompact (A φ) x = ∫ y, (k.curry x * φ) y ∂μ :=
      fun x ↦ by simp [A]
    rw [hf, hf]
    refine (μ.lipschitzWith_integral_continuousMap.dist_le_mul _ _).trans ?_
    gcongr
    rw [dist_eq_norm, ← sub_mul, dist_eq_norm (k.curry x₀)]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right dist_nonneg hφ)

/-- **Kernels approximable by continuous kernels define compact operators.** Let `k` be a kernel
with integrable sections `k x`, and let `kₙ` be continuous kernels with
`∫ |k(x, y) - kₙ(x, y)| dμ(y) ≤ εₙ` for every `x`, where `εₙ → 0`. Then `k` is the kernel of a
compact operator `A` on `C(G, 𝕜)`, and the integral operators of the `kₙ` converge to `A` in
operator norm. -/
theorem exists_isCompactOperator_of_tendsto_integral_norm_sub (k : G → G → 𝕜)
    (hk : ∀ x, Integrable (k x) μ) (kₙ : ℕ → C(G × G, 𝕜)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hkₙ : ∀ n x, ∫ y, ‖k x y - kₙ n (x, y)‖ ∂μ ≤ ε n) :
    ∃ A : C(G, 𝕜) →L[𝕜] C(G, 𝕜), IsKernelOperator μ k A ∧ IsCompactOperator A ∧
      Tendsto (fun n ↦ kernelOperator μ (kₙ n)) atTop (𝓝 A) := by
  set B := fun n ↦ kernelOperator μ (kₙ n)
  -- `B n φ` approximates the integral of `k(x, ·) φ` uniformly in `x`.
  have hB : ∀ n φ x, ‖∫ y, k x y * φ y ∂μ - B n φ x‖ ≤ |ε n| * ‖φ‖ := fun n φ x ↦ by
    have hkn : Integrable (fun y ↦ kₙ n (x, y)) μ :=
      Continuous.integrable_of_compactSpace (by fun_prop)
    have hkφ : Integrable (fun y ↦ k x y * φ y) μ :=
      (hk x).mul_bdd φ.continuous.aestronglyMeasurable (ae_of_all _ φ.norm_coe_le_norm)
    have hknφ : Integrable (fun y ↦ kₙ n (x, y) * φ y) μ :=
      Continuous.integrable_of_compactSpace (by fun_prop)
    rw [kernelOperator_apply, ← integral_sub hkφ hknφ]
    calc ‖∫ y, (k x y * φ y - kₙ n (x, y) * φ y) ∂μ‖
        ≤ ∫ y, ‖k x y - kₙ n (x, y)‖ * ‖φ‖ ∂μ := by
          refine norm_integral_le_of_norm_le (((hk x).sub hkn).norm.mul_const _)
            (ae_of_all _ fun y ↦ ?_)
          rw [← sub_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm y) (norm_nonneg _)
      _ = (∫ y, ‖k x y - kₙ n (x, y)‖ ∂μ) * ‖φ‖ := integral_mul_const _ _
      _ ≤ |ε n| * ‖φ‖ :=
          mul_le_mul_of_nonneg_right ((hkₙ n x).trans (le_abs_self _)) (norm_nonneg _)
  -- Hence `‖B n - B m‖ ≤ |ε n| + |ε m|`, so `B` is a Cauchy sequence.
  have hdist : ∀ n m, dist (B n) (B m) ≤ |ε n| + |ε m| := fun n m ↦ by
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
    have h := norm_sub_le (∫ y, k x y * φ y ∂μ - B m φ x) (∫ y, k x y * φ y ∂μ - B n φ x)
    rw [sub_sub_sub_cancel_left] at h
    simpa [add_mul, add_comm] using h.trans (add_le_add (hB m φ x) (hB n φ x))
  have hcauchy : CauchySeq B := by
    refine Metric.cauchySeq_iff'.2 fun η hη ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hε (η / 2) (half_pos hη)
    refine ⟨N, fun n hn ↦ (hdist n N).trans_lt ?_⟩
    have h₁ := hN n hn
    have h₂ := hN N le_rfl
    rw [Real.dist_0_eq_abs] at h₁ h₂
    linarith
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨A, fun φ x ↦ tendsto_nhds_unique
    (((continuous_eval_const x).comp (continuous_eval_const φ)).continuousAt.tendsto.comp hA) ?_,
    isCompactOperator_of_tendsto hA (Eventually.of_forall fun n ↦
      isCompactOperator_of_continuousKernel μ (kₙ n) (isKernelOperator_kernelOperator μ (kₙ n))),
    hA⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n ↦ norm_nonneg _)
    (fun n ↦ ?_) (by simpa using hε.abs.mul_const ‖φ‖))
  rw [norm_sub_rev]
  exact hB n φ x

end TauCeti
