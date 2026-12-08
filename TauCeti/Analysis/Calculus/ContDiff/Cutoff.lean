/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Support

/-!
# Cutting off a map that is smooth on an open set

Multiplying a map `u` that is `C^n` on an open set `W` by a scalar cutoff `g` that is `C^n` near
every point of a set `U` and vanishes near every point of `U` outside `W` gives a map that is
`C^n` on all of `U` (`TauCeti.contDiffOn_smul_of_eventuallyEq_zero`). This is how a map defined
on a punctured domain is extended across a puncture by a cutoff vanishing near it. The same holds
for a map `C^n` only on a set that is not open, on the part of the domain covered by open sets
where the cutoff vanishes or where the map's domain of smoothness is met
(`TauCeti.contDiffOn_smul_of_eqOn_zero`), in particular when the cutoff is smooth on an open set
containing its closed support (`TauCeti.contDiffOn_smul_of_tsupport_subset`). Every derivative
within a set vanishes off the closed support of the function
(`TauCeti.iteratedFDerivWithin_of_notMem_tsupport`). Similarly, if
no zero of `φ` lies in the closed support of `χ`, the quotient `χ / φ` is as smooth as `χ` and `φ`
(`ContDiff.mul_inv_of_forall_notMem_tsupport`). A real cutoff vanishing near `0` and equal to
`1` on `(c, ∞)` has `c ≥ 0` (`TauCeti.nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one`).

The cutoff perturbation `x ↦ x + χ x • (f x - x)` is `C^n` when `f` is `C^n` near
`tsupport χ`. Its derivative error is controlled by the value and derivative errors of `f`.

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

/-- Multiplying a map that is `C^n` on an open set `W` by a cutoff that is `C^n` at every point of
a set `U` and vanishes near every point of `U` outside `W` gives a map that is `C^n` on `U`. -/
theorem contDiffOn_smul_of_eventuallyEq_zero {U W : Set E} (hW : IsOpen W) {g : E → 𝕜}
    {u : E → F} (hg : ∀ z ∈ U, ContDiffAt 𝕜 n g z) (hu : ContDiffOn 𝕜 n u W)
    (h : ∀ z ∈ U, z ∉ W → g =ᶠ[𝓝 z] fun _ ↦ 0) :
    ContDiffOn 𝕜 n (fun z ↦ g z • u z) U := by
  intro z hz
  by_cases hzW : z ∈ W
  · exact ((hg z hz).smul (hu.contDiffAt (hW.mem_nhds hzW))).contDiffWithinAt
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [h z hz hzW] with z' hz'
    rw [hz', zero_smul]

/-- A cut-off map `χ • f` is `C^n` on `t` if `t` is covered by an open set `U` on which the cutoff
`χ` vanishes and an open set `V` on which `χ` is `C^n` and whose trace on `t` lies in a set on
which `f` is `C^n`. Unlike `TauCeti.contDiffOn_smul_of_eventuallyEq_zero`, `f` need only be `C^n`
on a set that is not open, such as a closed slab. -/
theorem contDiffOn_smul_of_eqOn_zero {χ : E → 𝕜} {f : E → F} {s t U V : Set E}
    (hχ : ContDiffOn 𝕜 n χ V) (hf : ContDiffOn 𝕜 n f s) (hU : IsOpen U) (hV : IsOpen V)
    (hχU : Set.EqOn χ 0 U) (htV : t ∩ V ⊆ s) (ht : t ⊆ U ∪ V) :
    ContDiffOn 𝕜 n (fun z ↦ χ z • f z) t := by
  refine contDiffOn_of_locally_contDiffOn fun z hz ↦ (ht hz).elim (fun hzU ↦ ?_) fun hzV ↦ ?_
  · refine ⟨U, hU, hzU, (contDiffOn_const (c := (0 : F))).congr fun w hw ↦ ?_⟩
    rw [hχU hw.2, Pi.zero_apply, zero_smul]
  · exact ⟨V, hV, hzV, (hχ.mono Set.inter_subset_right).smul (hf.mono htV)⟩

/-- A cut-off map `χ • f` is `C^n` on `t` when the cutoff is `C^n` on an open set `U` containing
its closed support and `f` is `C^n` on `t ∩ U`. -/
theorem contDiffOn_smul_of_tsupport_subset {χ : E → 𝕜} {f : E → F} {t U : Set E}
    (hχ : ContDiffOn 𝕜 n χ U) (hf : ContDiffOn 𝕜 n f (t ∩ U)) (hU : IsOpen U)
    (hχU : tsupport χ ⊆ U) : ContDiffOn 𝕜 n (fun z ↦ χ z • f z) t :=
  contDiffOn_smul_of_eqOn_zero hχ hf (isClosed_tsupport χ).isOpen_compl hU
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz) subset_rfl
    fun z _ ↦ (em (z ∈ tsupport χ)).elim (fun h ↦ Or.inr (hχU h)) Or.inl

/-- Every derivative within a set vanishes off the closed support of the function. -/
theorem iteratedFDerivWithin_of_notMem_tsupport {f : E → F} {s : Set E} {x : E}
    (hx : x ∉ tsupport f) (m : ℕ) : iteratedFDerivWithin 𝕜 m f s x = 0 := by
  have hf : f =ᶠ[𝓝[s] x] fun _ ↦ 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hx).filter_mono nhdsWithin_le_nhds
  rw [hf.iteratedFDerivWithin_eq (image_eq_zero_of_notMem_tsupport hx) m]
  simp

/-- **Smooth quotients.** If no zero of `φ` lies in the closed support of `χ`, then the quotient
`χ / φ`, which vanishes near the zeros of `φ`, is as smooth as `χ` and `φ`. -/
theorem _root_.ContDiff.mul_inv_of_forall_notMem_tsupport {𝕜' : Type*} [NormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] {χ φ : E → 𝕜'} (hχ : ContDiff 𝕜 n χ) (hφ : ContDiff 𝕜 n φ)
    (h : ∀ y, φ y = 0 → y ∉ tsupport χ) : ContDiff 𝕜 n fun y ↦ χ y * (φ y)⁻¹ := by
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  by_cases hy : φ y = 0
  · refine (contDiffAt_const (c := (0 : 𝕜'))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (h y hy)] with z hz
    simp [hz]
  · exact hχ.contDiffAt.mul (hφ.contDiffAt.inv hy)

/-- A cutoff vanishing near `0` and equal to `1` on `(c, ∞)` has `c ≥ 0`. -/
theorem nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one {χ : ℝ → ℝ} {c : ℝ}
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχc : Set.EqOn χ 1 (Set.Ioi c)) : 0 ≤ c := by
  by_contra h
  have h₁ := hχc (show (0 : ℝ) ∈ Set.Ioi c from not_le.1 h)
  rw [hχ₀.eq_of_nhds] at h₁
  exact zero_ne_one h₁

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C^n` scalar cutoff turns a map that is `C^n` near its closed support into a globally
`C^n` perturbation of the identity. -/
theorem _root_.ContDiff.contDiff_cutoff_perturbation_of_contDiffAt
    {χ : E → ℝ} (hχ : ContDiff ℝ n χ) {f : E → E}
    (hf : ∀ x ∈ tsupport χ, ContDiffAt ℝ n f x) :
    ContDiff ℝ n (fun x ↦ x + χ x • (f x - x)) := by
  refine contDiff_id.add (contDiff_iff_contDiffAt.mpr fun x ↦ ?_)
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul ((hf x hx).sub contDiffAt_id)
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_smul]

/-- Outside the closed support of the cutoff, the derivative of its perturbation is the identity. -/
theorem fderiv_cutoff_perturbation_eq_id_of_notMem_tsupport
    {χ : E → ℝ} {f : E → E} {x : E} (hx : x ∉ tsupport χ) :
    fderiv ℝ (fun y ↦ y + χ y • (f y - y)) x = ContinuousLinearMap.id ℝ E := by
  have heq : (fun y ↦ y + χ y • (f y - y)) =ᶠ[𝓝 x] id := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_smul, add_zero, id_eq]
  rw [heq.fderiv_eq, fderiv_id]

/-- Product-rule bound for the derivative error of a cutoff perturbation, in terms of the value and
derivative errors of the local map. -/
theorem _root_.DifferentiableAt.norm_fderiv_cutoff_perturbation_sub_id_le
    {χ : E → ℝ} {f : E → E} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y ↦ y + χ y • (f y - y)) x - ContinuousLinearMap.id ℝ E‖ ≤
      ‖χ x‖ * ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ +
        ‖fderiv ℝ χ x‖ * ‖f x - x‖ := by
  have hd := (hasFDerivAt_id x).add
    (hχ.hasFDerivAt.smul (hf.hasFDerivAt.sub (hasFDerivAt_id x)))
  -- Pointwise addition and subtraction identify the function with the product-rule expression.
  change HasFDerivAt (fun y ↦ y + χ y • (f y - y))
    (ContinuousLinearMap.id ℝ E +
      (χ x • (fderiv ℝ f x - ContinuousLinearMap.id ℝ E) +
        (fderiv ℝ χ x).smulRight (f x - x))) x at hd
  rw [hd.fderiv, add_sub_cancel_left]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply])

/-- Cutoff derivative error from bounds for the cutoff and the two local errors. -/
theorem _root_.DifferentiableAt.norm_fderiv_cutoff_perturbation_sub_id_le_of_bounds
    {χ : E → ℝ} {f : E → E} {x : E} {B₀ B₁ ε : ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x)
    (h₀ : ‖χ x‖ ≤ B₀) (h₁ : ‖fderiv ℝ χ x‖ ≤ B₁)
    (hf₀ : ‖f x - x‖ ≤ ε) (hf₁ : ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    ‖fderiv ℝ (fun y ↦ y + χ y • (f y - y)) x - ContinuousLinearMap.id ℝ E‖ ≤
      (B₀ + B₁) * ε := by
  calc
    _ ≤ ‖χ x‖ * ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ +
        ‖fderiv ℝ χ x‖ * ‖f x - x‖ :=
      hχ.norm_fderiv_cutoff_perturbation_sub_id_le hf
    _ ≤ B₀ * ε + B₁ * ε := add_le_add
      (mul_le_mul h₀ hf₁ (norm_nonneg _) ((norm_nonneg _).trans h₀))
      (mul_le_mul h₁ hf₀ (norm_nonneg _) ((norm_nonneg _).trans h₁))
    _ = _ := (add_mul _ _ _).symm

end Perturbation

end TauCeti
