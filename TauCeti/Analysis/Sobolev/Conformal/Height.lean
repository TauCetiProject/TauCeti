/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Rellich
public import TauCeti.Analysis.Sobolev.Conformal.WeakJet
import TauCeti.Algebra.Module.Submodule.FilteredIntersection
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Conformal.Averaging
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Height functions on a planar domain with a conformal metric

On a surface with cylindrical ends the coordinate along the ends extends to a `C¹` function with
bounded gradient, whose sublevel sets are compact and whose bands of fixed width have bounded area.
A **height function** (`TauCeti.ConformalSobolev.IsHeight`) for a conformal metric
`ρ (ds² + dt²)` on an open set `U` of the plane is a function `τ` with these properties. This file
derives what they give for Sobolev spaces on `U`.

* **Exhaustion.** Composing `τ` with cutoffs on the line exhausts `U` by compactly supported cutoffs
  with uniformly bounded gradients (`TauCeti.ConformalSobolev.IsHeight.exists_cutoff`), so every
  weak jet in `Lᵖ` lies in `W^{1,p}_0(U)` (`TauCeti.ConformalSobolev.IsWeakJet.toLp_mem_W1p`). For
  `p > 1` the cutoffs can be stretched so that their gradients tend to `0` in `Lᵖ`
  (`TauCeti.ConformalSobolev.IsHeight.exists_cutoff_tendsto_eLpNorm`).
* **Exponential weights.** For a rate `δ` and a centre `x` let
  `w_{δ,x}(z) = exp (-δ √(1 + (τ(z) - x)²))` (`TauCeti.ConformalSobolev.heightWeight`). Its gradient
  is at most `δ` times that of `τ` times `w_{δ,x}`, so multiplication by `w_{δ,x}` nearly commutes
  with first-order operators for small `δ`. For `δ > 0` its integral is bounded independently of
  `x`. It follows that multiplication by `w_{δ,x}` carries `Lᵖ` to `L²` for `p ≥ 2`, and, by Schur's
  test, that the function `z ↦ ‖w_{δ,τ(z)} f‖₂` has `Lᵖ` norm at most a constant times `‖f‖_p`.

These weights turn an `L²` estimate on `U` into an `Lᵖ` estimate, for `2 ≤ p < ∞`.

* **Semi-Fredholm operators.** An operator on `W^{1,p}_0(U)` with closed range and
  finite-dimensional kernel satisfies `‖x‖ ≤ C (‖D x‖ + ‖ξ‖_{Lᵖ(K)})` for a compact `K ⊆ U`: for
  large `n` restriction to the sublevel set `{|τ| ≤ n}` is injective on the kernel
  (`TauCeti.ConformalSobolev.IsHeight.exists_norm_le_mul_norm_add_norm_restrictValue`).

## Main definitions

* `TauCeti.ConformalSobolev.IsHeight`: height functions.
* `TauCeti.ConformalSobolev.heightWeight`: the exponential weight centred at a height.

## Main results

* `TauCeti.ConformalSobolev.IsHeight.exists_cutoff`: the exhaustion by cutoffs.
* `TauCeti.ConformalSobolev.IsHeight.exists_cutoff_tendsto_eLpNorm`: for `1 < p < ∞`, an exhaustion
  by cutoffs with gradients tending to `0` in `Lᵖ`.
* `TauCeti.ConformalSobolev.IsWeakJet.toLp_mem_W1p`: weak jets in `Lᵖ` lie in `W^{1,p}_0`.
* `TauCeti.ConformalSobolev.IsHeight.norm_fderiv_heightWeight_le`: the gradient of the weights.
* `TauCeti.ConformalSobolev.IsHeight.exists_lintegral_heightWeight_le`: the integral of the weights
  is bounded independently of the centre.
* `TauCeti.ConformalSobolev.IsHeight.memLp_two_heightWeight_smul`: the weights carry `Lᵖ` to `L²`.
* `TauCeti.ConformalSobolev.IsHeight.exists_lintegral_eLpNorm_heightWeight_smul_le`: Schur's test.
* `TauCeti.ConformalSobolev.IsHeight.exists_le_heightWeight`: on the balls of radius `c / √(ρ z)`
  the weight centred at the height of `z` is bounded below.
* `TauCeti.ConformalSobolev.IsHeight.exists_norm_le_mul_norm_add_norm_restrictValue`: the a priori
  estimate for an operator with closed range and finite-dimensional kernel.
* `TauCeti.ConformalSobolev.IsHeight.exists_eLpNorm_le_of_isClosed_range`: the same estimate for the
  weak jets of a first-order operator, in terms of functions.

## References

* R. Lockhart and R. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409-447, on exponential weights along cylindrical ends.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {U : Set (ℝ × ℝ)} {ρ τ : ℝ × ℝ → ℝ}

/-- A **height function** for the metric `ρ (ds² + dt²)` on an open set `U` of the plane is a
function `τ`, `C¹` on `U` with bounded gradient in the metric, whose sublevel sets
`{|τ| ≤ r}` are compact subsets of `U` and whose bands `{|τ - x| ≤ 1}` have uniformly bounded area.
On a surface with cylindrical ends it is, up to a bounded function, the coordinate along the
ends. -/
structure IsHeight (U : Set (ℝ × ℝ)) (ρ τ : ℝ × ℝ → ℝ) : Prop where
  /-- A height function is continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 1 τ U
  /-- The gradient of a height function in the metric is bounded. -/
  exists_norm_fderiv_le : ∃ B : ℝ, ∀ z ∈ U, ‖fderiv ℝ τ z‖ ≤ B * √(ρ z)
  /-- The sublevel sets of the absolute value of a height function are compact. -/
  isCompact_abs_le : ∀ r : ℝ, IsCompact {z ∈ U | |τ z| ≤ r}
  /-- The bands of a height function of unit half-width have uniformly bounded area. -/
  exists_areaMeasure_le : ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ x, areaMeasure U ρ {z ∈ U | |τ z - x| ≤ 1} ≤ A

/-! ### Exhaustion -/

/-- The chain rule for a function of the height: its gradient is its derivative times the gradient
of the height. -/
private theorem IsHeight.hasFDerivAt_comp (hU : IsOpen U) (hτ : IsHeight U ρ τ) {z : ℝ × ℝ}
    (hz : z ∈ U) {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (τ z)) :
    HasFDerivAt (fun y ↦ φ (τ y)) (φ' • fderiv ℝ τ z) z :=
  hφ.comp_hasFDerivAt z ((hτ.contDiffOn.contDiffAt (hU.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt

/-- The profile `t ↦ ψ(2 - √(1 + t²) / N)` of the cutoffs, for the smooth transition function `ψ`,
has derivative at most `L / N`, for a bound `L` of the derivative of `ψ`. -/
private theorem norm_deriv_smoothTransition_sub_sqrt_div_le {L : ℝ}
    (hL : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ L) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    ‖deriv (fun t : ℝ ↦ Real.smoothTransition (2 - √(1 + t ^ 2) / N)) t‖ ≤ L / N := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ 2 - √(1 + t ^ 2) / N) (-(t / √(1 + t ^ 2) / N)) t :=
    ((Real.hasDerivAt_sqrt_one_add_sq t).div_const N).const_sub _
  have h₂ := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 - √(1 + t ^ 2) / N)
  have h₃ := h₂.hasDerivAt.comp t h₁
  rw [Function.comp_def] at h₃
  rw [h₃.deriv, norm_mul, norm_neg, norm_div, Real.norm_of_nonneg hN.le, ← mul_div_assoc]
  gcongr
  refine (mul_le_mul (hL _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hL 0))).trans_eq (mul_one L)
  rw [Real.norm_eq_abs, add_comm]
  exact Real.abs_div_sqrt_sq_add_le_one zero_le_one t

/-- The function `ψ(2 - √(1 + τ²) / N)` of the height on `U`, extended by zero, for the smooth
transition function `ψ`, vanishes where `|τ| > 2 N`. -/
private theorem support_indicator_smoothTransition_subset {N : ℝ} (hN : 0 < N) :
    Function.support (U.indicator fun z ↦ Real.smoothTransition (2 - √(1 + τ z ^ 2) / N)) ⊆
      {z ∈ U | |τ z| ≤ 2 * N} := by
  classical
  intro z hz
  have hzU : z ∈ U := by
    by_contra h
    exact hz (indicator_of_notMem h _)
  refine ⟨hzU, ?_⟩
  rw [Function.mem_support, indicator_of_mem hzU] at hz
  by_contra! hlt
  refine hz (Real.smoothTransition.zero_of_nonpos ?_)
  have : |τ z| ≤ √(1 + τ z ^ 2) := Real.abs_le_sqrt (by linarith)
  rw [sub_nonpos, le_div_iff₀ hN]
  linarith

/-- The cutoffs `χ n` which are the functions `ψ(2 - √(1 + τ²) / (n + 1))` of the height on `U` and
vanish elsewhere, for the smooth transition function `ψ`. They are supported in
`{|τ| ≤ 2 (n + 1)}`, and their gradients are at most a constant times `1 / (n + 1)`. -/
private theorem IsHeight.exists_cutoff_aux (hU : IsOpen U) (hτ : IsHeight U ρ τ) :
    ∃ (χ : ℕ → ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B ∧ (∀ n, ContDiff ℝ 1 (χ n)) ∧
      (∀ n : ℕ, tsupport (χ n) ⊆ {z ∈ U | |τ z| ≤ 2 * (n + 1)}) ∧
      (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ U, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∀ n : ℕ, ∀ z ∈ U, ‖fderiv ℝ (χ n) z‖ ≤ B / (n + 1) * √(ρ z) := by
  classical
  obtain ⟨B, hB⟩ := hτ.exists_norm_fderiv_le
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let s : ℕ → ℝ → ℝ := fun n t ↦ Real.smoothTransition (2 - √(1 + t ^ 2) / (n + 1))
  let χ : ℕ → ℝ × ℝ → ℝ := fun n ↦ U.indicator fun z ↦ s n (τ z)
  have hs (n : ℕ) : ContDiff ℝ 1 (s n) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity).div_const _))
  have hsd (n : ℕ) (t : ℝ) : ‖deriv (s n) t‖ ≤ L / (n + 1) :=
    norm_deriv_smoothTransition_sub_sqrt_div_le hL n.cast_add_one_pos t
  have hK (n : ℕ) : tsupport (χ n) ⊆ {z ∈ U | |τ z| ≤ 2 * (n + 1)} :=
    closure_minimal (support_indicator_smoothTransition_subset n.cast_add_one_pos)
      (hτ.isCompact_abs_le _).isClosed
  have heq (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ U) : χ n =ᶠ[𝓝 z] fun y ↦ s n (τ y) :=
    (hU.eventually_mem hz).mono fun y hy ↦ indicator_of_mem hy _
  refine ⟨χ, L * max B 0, by positivity, fun n ↦ ?_, hK, fun n z ↦ ?_, fun z hz ↦ ?_,
    fun n z hz ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ U
    · have h := (hs n).contDiffAt.comp z (hτ.contDiffOn.contDiffAt (hU.mem_nhds hz))
      exact h.congr_of_eventuallyEq (heq n hz)
    · have hz' : z ∉ tsupport (χ n) := fun h ↦ hz (hK n h).1
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz')
  · by_cases hz : z ∈ U
    · simp only [χ, indicator_of_mem hz]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp [χ, hz]
  · obtain ⟨N, hN⟩ := exists_nat_gt √(1 + τ z ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc : ContinuousAt (fun y ↦ √(1 + τ y ^ 2)) z :=
      ((continuousAt_const.add ((hτ.contDiffOn.continuousOn.continuousAt
        (hU.mem_nhds hz)).pow 2))).sqrt
    filter_upwards [heq n hz, hc.eventually_lt_const hN] with y hy hy'
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : √(1 + τ y ^ 2) / (n + 1) ≤ 1 := (div_le_one n.cast_add_one_pos).2 (by linarith)
    rw [hy]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · rw [(heq n hz).fderiv_eq, (hτ.hasFDerivAt_comp hU hz
      ((hs n).differentiable (by simp) (τ z)).hasDerivAt).fderiv, norm_smul, mul_div_right_comm,
      mul_assoc]
    exact mul_le_mul (hsd n _) ((hB z hz).trans (by gcongr; exact le_max_left _ _))
      (norm_nonneg _) (by positivity)

/-- **Cutoffs from a height function.** On the domain of a height function there are `C¹` cutoffs
`χ n` with values in `[0, 1]`, compactly supported in `U`, equal to `1` near every point of `U` for
large `n`, with gradients in the metric bounded uniformly in `n`. -/
theorem IsHeight.exists_cutoff (hU : IsOpen U) (hτ : IsHeight U ρ τ) :
    ∃ (χ : ℕ → ℝ × ℝ → ℝ) (B : ℝ), (∀ n, ContDiff ℝ 1 (χ n)) ∧
      (∀ n, HasCompactSupport (χ n)) ∧ (∀ n, tsupport (χ n) ⊆ U) ∧
      (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ U, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∀ n, ∀ z ∈ U, ‖fderiv ℝ (χ n) z‖ ≤ B * √(ρ z) := by
  obtain ⟨χ, B, hB, h₁, h₂, h₃, h₄, h₅⟩ := hτ.exists_cutoff_aux hU
  refine ⟨χ, B, h₁, fun n ↦ (hτ.isCompact_abs_le _).of_isClosed_subset (isClosed_tsupport _) (h₂ n),
    fun n ↦ (h₂ n).trans (sep_subset _ _), h₃, h₄, fun n z hz ↦ (h₅ n z hz).trans ?_⟩
  gcongr
  exact div_le_self hB (by simp)

/-- The sublevel sets of a height function have at most linear area growth. -/
private theorem IsHeight.areaMeasure_abs_le_le {A : ℝ≥0∞}
    (hA : ∀ x, areaMeasure U ρ {z ∈ U | |τ z - x| ≤ 1} ≤ A) (n : ℕ) :
    areaMeasure U ρ {z ∈ U | |τ z| ≤ n} ≤ (2 * n + 1 : ℕ) * A := by
  have hsub : {z ∈ U | |τ z| ≤ n} ⊆
      ⋃ k ∈ Finset.range (2 * n + 1), {z ∈ U | |τ z - (k - n)| ≤ 1} := fun z ⟨hz, h⟩ ↦ by
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    have h₀ : 0 ≤ τ z + n := by linarith
    have h₃ := Nat.floor_le h₀
    have h₄ := Nat.lt_floor_add_one (τ z + n)
    refine mem_iUnion₂.2 ⟨⌊τ z + n⌋₊, Finset.mem_range.2 (Nat.lt_succ_iff.2
      (Nat.floor_le_of_le (by push_cast; linarith))), hz, abs_le.2 ⟨by linarith, by linarith⟩⟩
  calc _ ≤ ∑ k ∈ Finset.range (2 * n + 1), areaMeasure U ρ {z ∈ U | |τ z - (k - n)| ≤ 1} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _ ∈ Finset.range (2 * n + 1), A := Finset.sum_le_sum fun k _ ↦ hA _
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Cutoffs with small gradients.** For `1 < p < ∞`, on the domain of a height function there are
`C¹` cutoffs `χ n` with values in `[0, 1]`, compactly supported in `U`, equal to `1` near every
point of `U` for large `n`, whose gradients in the metric tend to zero in `Lᵖ(U, ρ ds dt)`: they are
of order `1 / n`, on a set whose area is of order `n`. -/
theorem IsHeight.exists_cutoff_tendsto_eLpNorm (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ χ : ℕ → ℝ × ℝ → ℝ, (∀ n, ContDiff ℝ 1 (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n, tsupport (χ n) ⊆ U) ∧ (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ U, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      Tendsto (fun n ↦ eLpNorm (fun z ↦ (√(ρ z))⁻¹ * ‖fderiv ℝ (χ n) z‖) p (areaMeasure U ρ))
        atTop (𝓝 0) := by
  obtain ⟨χ, B, hB, h₁, h₂, h₃, h₄, h₅⟩ := hτ.exists_cutoff_aux hρ.isOpen
  obtain ⟨A, hA, hAb⟩ := hτ.exists_areaMeasure_le
  refine ⟨χ, h₁, fun n ↦ (hτ.isCompact_abs_le _).of_isClosed_subset (isClosed_tsupport _) (h₂ n),
    fun n ↦ (h₂ n).trans (sep_subset _ _), h₃, h₄, ?_⟩
  have hP : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp
  set q := p.toReal⁻¹
  have hq : 0 < q := by positivity
  have hq1 : 0 < 1 - q := sub_pos.2 (inv_lt_one_of_one_lt₀ hP)
  -- The norm of the gradient of `χ n` is at most `B / (n + 1)` times `(5 (n + 1) A) ^ (1 / p)`.
  have hbound (n : ℕ) :
      eLpNorm (fun z ↦ (√(ρ z))⁻¹ * ‖fderiv ℝ (χ n) z‖) p (areaMeasure U ρ) ≤
        ENNReal.ofReal (B * 5 ^ q * ((n : ℝ) + 1) ^ (-(1 - q))) * A ^ q := by
    have hn : (0 : ℝ) < n + 1 := n.cast_add_one_pos
    set S := {z ∈ U | |τ z| ≤ (2 * (n + 1) : ℕ)}
    have hS : MeasurableSet S := (hτ.isCompact_abs_le _).isClosed.measurableSet
    have hSA : areaMeasure U ρ S ≤ ENNReal.ofReal (5 * (n + 1)) * A := by
      refine (IsHeight.areaMeasure_abs_le_le hAb _).trans (mul_le_mul_left ?_ A)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
    calc _ ≤ eLpNorm (S.indicator fun _ ↦ B / ((n : ℝ) + 1)) p (areaMeasure U ρ) := ?_
      _ ≤ ‖B / ((n : ℝ) + 1)‖ₑ * areaMeasure U ρ S ^ (1 / p.toReal) :=
        eLpNorm_indicator_const_le _ _ hS.nullMeasurableSet
      _ ≤ ENNReal.ofReal (B / (n + 1)) * (ENNReal.ofReal (5 * (n + 1)) * A) ^ q := by
        rw [one_div, Real.eNorm_of_nonneg (by positivity)]
        gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg (by positivity)
          hq.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num)
          hn.le, neg_sub, Real.rpow_sub hn, Real.rpow_one]
        congr 2
        ring
    refine eLpNorm_mono_ae_real ((hρ.aemeasurable.sqrt.inv.mul
      ((h₁ n).continuous_fderiv one_ne_zero).norm.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [ae_areaMeasure_mem hρ.isOpen.measurableSet] with z hz
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (Real.sqrt_pos.2 (hρ.pos z hz)), mul_comm]
      exact h₅ n z hz
    · have h : z ∉ tsupport (χ n) := fun h ↦ hzS (by simpa [S] using h₂ n h)
      simp [indicator_of_notMem hzS, (notMem_tsupport_iff_eventuallyEq.1 h).fderiv_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hbound
  have h : Tendsto (fun n : ℕ ↦ B * 5 ^ q * ((n : ℝ) + 1) ^ (-(1 - q))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hq1).comp (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (B * 5 ^ q)
  simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h)
    (.inr (ENNReal.rpow_ne_top_of_nonneg hq.le hA))

/-- **Weak jets in `Lᵖ` lie in `W^{1,p}_0`** on a domain with a height function. -/
theorem IsWeakJet.toLp_mem_W1p {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ × ℝ → V × V × V}
    (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    (hf : IsWeakJet hρ.isOpen ρ f) (hpt : p ≠ ∞) (hfp : MemLp f p (areaMeasure U ρ)) :
    hfp.toLp f ∈ W1p V U ρ p := by
  obtain ⟨χ, B, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hτ.exists_cutoff hρ.isOpen
  exact hf.toLp_mem_W1p_of_exhaustion hρ hpt hfp h₁ h₂ h₃ h₄ h₅ h₆

/-! ### Exponential weights -/

/-- The weight `exp (-δ √(1 + (τ - x)²))`, which decays exponentially in the distance of the height
`τ` from `x`. -/
def heightWeight (τ : ℝ × ℝ → ℝ) (δ x : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(δ * √(1 + (τ z - x) ^ 2)))

/-- The definition of an exponential weight. -/
theorem heightWeight_def (τ : ℝ × ℝ → ℝ) (δ x : ℝ) (z : ℝ × ℝ) :
    heightWeight τ δ x z = Real.exp (-(δ * √(1 + (τ z - x) ^ 2))) :=
  (rfl)

/-- The exponential weight centred at the height of `y`, evaluated at `z`, is the one centred at the
height of `z`, evaluated at `y`. -/
theorem heightWeight_comm (τ : ℝ × ℝ → ℝ) (δ : ℝ) (y z : ℝ × ℝ) :
    heightWeight τ δ (τ y) z = heightWeight τ δ (τ z) y := by
  rw [heightWeight_def, heightWeight_def, ← neg_sub (τ y) (τ z), neg_sq]

/-- An exponential weight is positive. -/
theorem heightWeight_pos (τ : ℝ × ℝ → ℝ) (δ x : ℝ) (z : ℝ × ℝ) : 0 < heightWeight τ δ x z :=
  Real.exp_pos _

/-- An exponential weight of nonnegative rate is at most `1`. -/
theorem heightWeight_le_one {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) (z : ℝ × ℝ) :
    heightWeight τ δ x z ≤ 1 :=
  Real.exp_le_one_iff.2 (by simpa using mul_nonneg hδ (Real.sqrt_nonneg _))

/-- The square of an exponential weight is the exponential weight of twice the rate. -/
theorem heightWeight_sq (τ : ℝ × ℝ → ℝ) (δ x : ℝ) (z : ℝ × ℝ) :
    heightWeight τ δ x z ^ 2 = heightWeight τ (2 * δ) x z := by
  rw [heightWeight, heightWeight, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The exponential weights converge to `1` as the rate tends to `0`. -/
theorem tendsto_heightWeight {ι : Type*} {l : Filter ι} {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (τ : ℝ × ℝ → ℝ) (x : ℝ) (z : ℝ × ℝ) :
    Tendsto (fun i ↦ heightWeight τ (δ i) x z) l (𝓝 1) := by
  simpa [heightWeight] using ((hδ.mul_const √(1 + (τ z - x) ^ 2)).neg).rexp

/-- An exponential weight is continuously differentiable. -/
theorem IsHeight.contDiffOn_heightWeight (hτ : IsHeight U ρ τ) (δ x : ℝ) :
    ContDiffOn ℝ 1 (heightWeight τ δ x) U := by
  have h : ContDiff ℝ 1 fun t : ℝ ↦ Real.exp (-(δ * √(1 + (t - x) ^ 2))) :=
    Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_const.add
      ((contDiff_id.sub contDiff_const).pow 2)).sqrt fun t ↦ by positivity)).neg
  exact h.comp_contDiffOn hτ.contDiffOn

/-- The gradient of an exponential weight is at most the rate, times the gradient of the height,
times the weight. -/
theorem IsHeight.norm_fderiv_heightWeight_le (hU : IsOpen U) (hτ : IsHeight U ρ τ) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : ℝ) {z : ℝ × ℝ} (hz : z ∈ U) :
    ‖fderiv ℝ (heightWeight τ δ x) z‖ ≤ δ * ‖fderiv ℝ τ z‖ * heightWeight τ δ x z := by
  set t := τ z - x
  have h₁ : HasDerivAt (fun s : ℝ ↦ √(1 + (s - x) ^ 2)) (t / √(1 + t ^ 2)) (τ z) := by
    have h := (Real.hasDerivAt_sqrt_one_add_sq t).comp (τ z) ((hasDerivAt_id (τ z)).sub_const x)
    rwa [mul_one] at h
  have h₂ : HasFDerivAt (heightWeight τ δ x) ((Real.exp (-(δ * √(1 + (τ z - x) ^ 2))) *
      -(δ * (t / √(1 + t ^ 2)))) • fderiv ℝ τ z) z :=
    hτ.hasFDerivAt_comp hU hz ((h₁.const_mul δ).neg.exp)
  have h₃ : |t / √(1 + t ^ 2)| ≤ 1 := by
    simpa [add_comm] using Real.abs_div_sqrt_sq_add_le_one zero_le_one t
  rw [h₂.fderiv, norm_smul, norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg hδ, Real.norm_eq_abs]
  calc Real.exp (-(δ * √(1 + (τ z - x) ^ 2))) * (δ * |t / √(1 + t ^ 2)|) * ‖fderiv ℝ τ z‖
      ≤ Real.exp (-(δ * √(1 + (τ z - x) ^ 2))) * (δ * 1) * ‖fderiv ℝ τ z‖ := by gcongr
    _ = _ := by rw [heightWeight]; ring

/-- The integrals of the exponential weights of a positive rate over the domain of a height function
are bounded uniformly in the centre. -/
theorem IsHeight.exists_lintegral_heightWeight_le (hU : IsOpen U) (hτ : IsHeight U ρ τ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ x, ∫⁻ z, ENNReal.ofReal (heightWeight τ δ x z) ∂areaMeasure U ρ ≤ A := by
  obtain ⟨A, hA, hAb⟩ := hτ.exists_areaMeasure_le
  set q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-δ)) with hq
  have hq1 : q < 1 := ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 (by linarith))
  refine ⟨(1 - q)⁻¹ * (2 * A), ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne')
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hA), fun x ↦ ?_⟩
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ {z ∈ U | n ≤ |τ z - x| ∧ |τ z - x| ≤ n + 1}
  have hcov : U ⊆ ⋃ n, S n := fun z hz ↦ mem_iUnion.2 ⟨⌊|τ z - x|⌋₊, hz,
    Nat.floor_le (abs_nonneg _), (Nat.lt_floor_add_one _).le⟩
  have hcont : ContinuousOn (fun z ↦ |τ z - x|) U :=
    (hτ.contDiffOn.continuousOn.sub continuousOn_const).abs
  have hSmeas (n : ℕ) : MeasurableSet (S n) := by
    have h : S n = (U \ (U ∩ (fun z ↦ |τ z - x|) ⁻¹' Iio n)) \
        (U ∩ (fun z ↦ |τ z - x|) ⁻¹' Ioi (n + 1)) := by
      ext z
      simp only [S, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi]
      grind
    rw [h]
    exact (hU.measurableSet.diff (hcont.isOpen_inter_preimage hU isOpen_Iio).measurableSet).diff
      (hcont.isOpen_inter_preimage hU isOpen_Ioi).measurableSet
  -- each shell lies in two bands, and the weight is at most `exp (-δ n)` on the `n`th one
  have hSA (n : ℕ) : areaMeasure U ρ (S n) ≤ 2 * A := by
    have hsub : S n ⊆ {z ∈ U | |τ z - (x + n)| ≤ 1} ∪ {z ∈ U | |τ z - (x - n)| ≤ 1} :=
      fun z ⟨hzU, h₁, h₂⟩ ↦ by
        rcases abs_cases (τ z - x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at h₁ h₂
        · exact .inl ⟨hzU, abs_le.2 ⟨by linarith, by linarith⟩⟩
        · exact .inr ⟨hzU, abs_le.2 ⟨by linarith, by linarith⟩⟩
    calc _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ A + A := add_le_add (hAb _) (hAb _)
      _ = 2 * A := (two_mul A).symm
  have hSq (n : ℕ) : ∀ z ∈ S n, ENNReal.ofReal (heightWeight τ δ x z) ≤ q ^ n := fun z hz ↦ by
    rw [hq, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h₁ : |τ z - x| ≤ √(1 + (τ z - x) ^ 2) := Real.abs_le_sqrt (by linarith)
    nlinarith [hz.2.1]
  calc ∫⁻ z, ENNReal.ofReal (heightWeight τ δ x z) ∂areaMeasure U ρ
      = ∫⁻ z in U, ENNReal.ofReal (heightWeight τ δ x z) ∂areaMeasure U ρ := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_areaMeasure_mem hU.measurableSet)]
    _ ≤ ∑' n, ∫⁻ z in S n, ENNReal.ofReal (heightWeight τ δ x z) ∂areaMeasure U ρ :=
        (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' n, q ^ n * (2 * A) := tsum_le_tsum fun n ↦
        (setLIntegral_mono' (hSmeas n) (hSq n)).trans (by
          rw [setLIntegral_const]
          gcongr
          exact hSA n)
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-- A height function is almost everywhere measurable for the area measure. -/
private theorem IsHeight.aemeasurable (hU : IsOpen U) (hτ : IsHeight U ρ τ) :
    AEMeasurable τ (areaMeasure U ρ) :=
  (hτ.contDiffOn.continuousOn.aemeasurable hU.measurableSet).mono_ac
    areaMeasure_absolutelyContinuous

/-- An exponential weight is almost everywhere strongly measurable for the area measure. -/
theorem IsHeight.aestronglyMeasurable_heightWeight (hU : IsOpen U) (hτ : IsHeight U ρ τ)
    (δ x : ℝ) : AEStronglyMeasurable (heightWeight τ δ x) (areaMeasure U ρ) :=
  ((hτ.contDiffOn_heightWeight δ x).continuousOn.aestronglyMeasurable
    hU.measurableSet).mono_ac areaMeasure_absolutelyContinuous

/-- For `2 ≤ p`, the product of an exponential weight of positive rate with a function in `Lᵖ` lies
in `L²`. -/
theorem IsHeight.memLp_two_heightWeight_smul (hU : IsOpen U) (hτ : IsHeight U ρ τ) {δ : ℝ}
    (hδ : 0 < δ) (x : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}
    (hp : 2 ≤ p) {f : ℝ × ℝ → E} (hf : MemLp f p (areaMeasure U ρ)) :
    MemLp (heightWeight τ δ x • f) 2 (areaMeasure U ρ) := by
  obtain ⟨A, hA, hAb⟩ := hτ.exists_lintegral_heightWeight_le hU hδ
  have hm := hτ.aestronglyMeasurable_heightWeight hU δ x
  have h₁ : MemLp (heightWeight τ δ x) 1 (areaMeasure U ρ) := by
    refine memLp_one_iff_integrable.2 ⟨hm, (lintegral_congr fun z ↦ ?_).trans_lt
      ((hAb x).trans_lt hA.lt_top)⟩
    exact Real.eNorm_of_nonneg (heightWeight_pos τ δ x z).le
  have h₂ : MemLp (heightWeight τ δ x) ∞ (areaMeasure U ρ) :=
    memLp_top_of_bound hm 1 (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (heightWeight_pos τ δ x z).le]
      exact heightWeight_le_one hδ.le x z)
  have hinv : p⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.2 hp
  have : ENNReal.HolderTriple (2⁻¹ - p⁻¹)⁻¹ p 2 := ⟨by rw [inv_inv, tsub_add_cancel_of_le hinv]⟩
  have h : 1 ≤ (2⁻¹ - p⁻¹)⁻¹ := ENNReal.one_le_inv.2
    (tsub_le_self.trans (ENNReal.inv_le_one.2 one_le_two))
  exact (h₁.of_le_of_le h₂ one_ne_zero h le_top).smul hf

/-- The square of the weighted `L²` norm of `f` is the integral of `‖f‖²` against the exponential
weight of twice the rate. -/
private theorem IsHeight.eLpNorm_heightWeight_smul_rpow_two (hU : IsOpen U) (hτ : IsHeight U ρ τ)
    (δ x : ℝ) {ν : Measure (ℝ × ℝ)} (hν : ν ≤ areaMeasure U ρ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} (hf : AEStronglyMeasurable f ν) :
    eLpNorm (heightWeight τ δ x • f) 2 ν ^ (2 : ℝ) =
      ∫⁻ y, ENNReal.ofReal (heightWeight τ (2 * δ) x y) * ‖f y‖ₑ ^ (2 : ℝ) ∂ν := by
  have hw : AEStronglyMeasurable (heightWeight τ δ x • f) ν :=
    ((hτ.aestronglyMeasurable_heightWeight hU δ x).mono_measure hν).smul hf
  have h₂ := lintegral_rpow_enorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top hw
  rw [ENNReal.toReal_ofNat] at h₂
  rw [← h₂]
  refine lintegral_congr fun y ↦ ?_
  rw [Pi.smul_apply', eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ two_pos.le,
    Real.eNorm_of_nonneg (heightWeight_pos τ δ x y).le,
    ENNReal.ofReal_rpow_of_nonneg (heightWeight_pos τ δ x y).le two_pos.le, Real.rpow_two,
    heightWeight_sq]

/-- The exponential weights centred at the heights of the points form a measurable kernel. -/
private theorem IsHeight.aemeasurable_uncurry_heightWeight (hU : IsOpen U) (hτ : IsHeight U ρ τ)
    (δ : ℝ) {ν : Measure (ℝ × ℝ)} (hν : ν ≤ areaMeasure U ρ) :
    AEMeasurable (Function.uncurry fun z y ↦ ENNReal.ofReal (heightWeight τ δ (τ z) y))
      ((areaMeasure U ρ).prod ν) := by
  have h₁ : AEMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ τ q.1) ((areaMeasure U ρ).prod ν) :=
    (hτ.aemeasurable hU).comp_fst
  have h₂ : AEMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ τ q.2) ((areaMeasure U ρ).prod ν) :=
    ((hτ.aemeasurable hU).mono_measure hν).comp_snd
  have hφ : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(δ * √(1 + t ^ 2)))) := by
    fun_prop
  exact hφ.comp_aemeasurable (h₂.sub h₁)

/-- The weighted `L²` norm of a function depends measurably on the point at whose height the
exponential weight is centred. -/
theorem IsHeight.aemeasurable_eLpNorm_heightWeight_smul (hU : IsOpen U) (hτ : IsHeight U ρ τ)
    (δ : ℝ) {ν : Measure (ℝ × ℝ)} (hν : ν ≤ areaMeasure U ρ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} (hf : AEStronglyMeasurable f ν) :
    AEMeasurable (fun z ↦ eLpNorm (heightWeight τ δ (τ z) • f) 2 ν) (areaMeasure U ρ) := by
  have : SFinite ν := sfinite_of_absolutelyContinuous (Measure.absolutelyContinuous_of_le hν)
  have h := (((hτ.aemeasurable_uncurry_heightWeight hU (2 * δ) hν).mul
    (hf.eNorm.pow_const (2 : ℝ)).comp_snd).lintegral_prod_right').pow_const (2⁻¹ : ℝ)
  refine h.congr (.of_forall fun z ↦ ?_)
  simp only [Function.uncurry_apply_pair, Pi.mul_apply]
  rw [← hτ.eLpNorm_heightWeight_smul_rpow_two hU δ (τ z) hν hf, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]

/-- **Schur's test for the exponential weights.** For `2 ≤ p < ∞` and a positive rate, the integral
over `z` of the `p`th powers of the weighted `L²` norms of `f` centred at the height of `z` is at
most a constant times the `p`th power of the `Lᵖ` norm of `f`, for every measure below the area
measure. -/
theorem IsHeight.exists_lintegral_eLpNorm_heightWeight_smul_le (hU : IsOpen U)
    (hτ : IsHeight U ρ τ) {δ : ℝ} (hδ : 0 < δ) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (ν : Measure (ℝ × ℝ)), ν ≤ areaMeasure U ρ → ∀ {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × ℝ → E), AEStronglyMeasurable f ν →
        ∫⁻ z, eLpNorm (heightWeight τ δ (τ z) • f) 2 ν ^ p.toReal ∂areaMeasure U ρ ≤
          A * eLpNorm f p ν ^ p.toReal := by
  obtain ⟨A, hA, hAb⟩ := hτ.exists_lintegral_heightWeight_le hU (mul_pos two_pos hδ)
  have hp0 : p ≠ 0 := (two_pos.trans_le hp).ne'
  have hP : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  refine ⟨A ^ (p.toReal / 2 - 1) * A, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (by linarith) hA) hA, fun ν hν E _ _ f hf ↦ ?_⟩
  have : SFinite ν := sfinite_of_absolutelyContinuous (Measure.absolutelyContinuous_of_le hν)
  have h := lintegral_rpow_lintegral_mul_le (p := p.toReal / 2)
    (hτ.aemeasurable_uncurry_heightWeight hU (2 * δ) hν)
    (hf.eNorm.pow_const (2 : ℝ)) (by linarith) (A := A) (B := A)
    (.of_forall fun z ↦ (lintegral_mono' hν le_rfl).trans (hAb (τ z)))
    (.of_forall fun x ↦ by simpa only [heightWeight_comm τ (2 * δ) _ x] using hAb (τ x))
  have h2 : 2 * (p.toReal / 2) = p.toReal := mul_div_cancel₀ _ two_ne_zero
  simp_rw [← ENNReal.rpow_mul, h2, lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hpt hf,
    ← hτ.eLpNorm_heightWeight_smul_rpow_two hU δ _ hν hf, ← ENNReal.rpow_mul, h2] at h
  exact h

/-- On the ball of radius `c / √(ρ z)` about `z`, the exponential weight centred at the height of
`z` is bounded below, uniformly in `z`. -/
theorem IsHeight.exists_le_heightWeight (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ) {c C : ℝ}
    (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ κ > 0, ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), κ ≤ heightWeight τ δ (τ z) y := by
  obtain ⟨B, hB⟩ := hτ.exists_norm_fderiv_le
  refine ⟨Real.exp (-(δ * √(1 + (|B| * (c * √C)) ^ 2))), Real.exp_pos _, fun z hz y hy ↦ ?_⟩
  have hs := Real.sqrt_pos.2 (hρ.pos z hz)
  have hr : 0 < c / √(ρ z) := div_pos hc hs
  have hC0 : 0 < C := one_pos.trans_le (hρ.one_le_of_ball hc hC hz)
  have hbound : ∀ x ∈ ball z (c / √(ρ z)), ‖fderiv ℝ τ x‖ ≤ |B| * (√C * √(ρ z)) := fun x hx ↦ by
    obtain ⟨hxU, h₁, -⟩ := hC z hz x hx
    rw [← Real.sqrt_mul hC0.le]
    exact (hB x hxU).trans (mul_le_mul (le_abs_self B) (Real.sqrt_le_sqrt h₁)
      (Real.sqrt_nonneg _) (abs_nonneg B))
  have h := (convex_ball z (c / √(ρ z))).norm_image_sub_le_of_norm_fderiv_le (fun x hx ↦
    (hτ.contDiffOn.contDiffAt (hρ.isOpen.mem_nhds (hC z hz x hx).1)).differentiableAt (by simp))
      hbound (mem_ball_self hr) hy
  have h₂ : |τ y - τ z| ≤ |B| * (c * √C) := by
    refine h.trans ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hy).le (by positivity)).trans_eq
      ?_)
    field_simp
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hδ))
  gcongr 1 + ?_
  exact sq_le_sq.2 (h₂.trans (le_abs_self _))

/-! ### The a priori estimate of a semi-Fredholm operator -/

section Estimate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}

/-- An element of `W^{1,p}_0(U, V)` whose restricted values vanish on the sublevel sets of a height
function vanishes. -/
private theorem eq_zero_of_forall_restrictValue_eq_zero [Fact (1 ≤ p)] (hρ : IsWeight U ρ)
    {x : W1p V U ρ p}
    (h : ∀ n : ℕ, restrictValue V U ρ p {z ∈ U | |τ z| ≤ n} (x : Lp (V × V × V) p _) = 0) :
    x = 0 := by
  have h₁ (n : ℕ) : ∀ᵐ z ∂(areaMeasure U ρ).restrict {z ∈ U | |τ z| ≤ n},
      ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 = 0 := by
    have h₂ := coeFn_restrictValue (V := V) (U := U) (ρ := ρ) (p := p) {z ∈ U | |τ z| ≤ n}
      (x : Lp (V × V × V) p (areaMeasure U ρ))
    rw [h n] at h₂
    filter_upwards [h₂, Lp.coeFn_zero V p ((areaMeasure U ρ).restrict {z ∈ U | |τ z| ≤ n})]
      with z hz hz'
    rw [← hz, hz', Pi.zero_apply]
  have hcov : U = ⋃ n : ℕ, {z ∈ U | |τ z| ≤ n} := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset fun n ↦ sep_subset _ _)
    obtain ⟨n, hn⟩ := exists_nat_ge |τ z|
    exact mem_iUnion.2 ⟨n, hz, hn⟩
  have h₂ := (ae_restrict_iUnion_iff _ _).2 h₁
  rw [← hcov] at h₂
  have h₃ : ∀ᵐ z ∂volume.restrict U, ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 = 0 := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_areaMeasure_mem hρ.isOpen.measurableSet)] at h₂
    exact hρ.volume_restrict_absolutelyContinuous.ae_le h₂
  have h₄ := (isWeakJet_iff.2 (hasWeakFDerivOn_of_mem_W1p hρ x)).ae_eq_zero hρ h₃
  exact Subtype.ext (Lp.ext ((areaMeasure_absolutelyContinuous.ae_eq h₄).trans
    (Lp.coeFn_zero _ _ _).symm))

/-- For a finite-dimensional subspace of `W^{1,p}_0(U, V)` there is a sublevel set of the height
function such that no nonzero element of the subspace has vanishing value on it. -/
private theorem exists_disjoint_ker_restrictValue [Fact (1 ≤ p)] (hρ : IsWeight U ρ)
    (S : Submodule ℝ (W1p V U ρ p)) [FiniteDimensional ℝ S] :
    ∃ n : ℕ, Disjoint S
      ((restrictValue V U ρ p {z ∈ U | |τ z| ≤ n}).comp (W1p V U ρ p).subtypeL).ker := by
  have : IsArtinian ℝ S := isArtinian_of_fg_of_artinian' (R := ℝ) (M := S)
  refine Submodule.exists_disjoint_of_directed S _
    (directed_of_isDirected_le fun m n hmn x hx ↦ ?_) (Submodule.disjoint_def.2 fun x _ hx ↦ ?_)
  · have hmn' : {z ∈ U | |τ z| ≤ m} ⊆ {z ∈ U | |τ z| ≤ n} := fun z hz ↦
      ⟨hz.1, hz.2.trans (Nat.cast_le.2 hmn)⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply] at hx ⊢
    exact LinearMap.mem_ker.1 (ker_restrictValue_anti hmn' (LinearMap.mem_ker.2 hx))
  · refine eq_zero_of_forall_restrictValue_eq_zero (τ := τ) hρ fun n ↦ ?_
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] using (Submodule.mem_iInf _).1 hx n

/-- **The a priori estimate of a semi-Fredholm operator.** Let `D` be a bounded operator on
`W^{1,p}_0(U, V)` with closed range and finite-dimensional kernel. On a domain with a height
function there are a compact subset `K` of `U` and a constant `C` with
`‖x‖ ≤ C (‖D x‖ + ‖ξ‖_{Lᵖ(K)})` for the elements `x = (ξ, ξ_s, ξ_t)`. -/
theorem IsHeight.exists_norm_le_mul_norm_add_norm_restrictValue [Fact (1 ≤ p)]
    (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {D : W1p V U ρ p →L[ℝ] F} (hker : FiniteDimensional ℝ D.ker)
    (hcl : IsClosed (D.range : Set F)) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ C > 0, ∀ x, ‖x‖ ≤
      C * (‖D x‖ + ‖restrictValue V U ρ p K (x : Lp (V × V × V) p (areaMeasure U ρ))‖) := by
  obtain ⟨n, hdisj⟩ := exists_disjoint_ker_restrictValue (τ := τ) hρ D.ker
  obtain ⟨_, P, hP, hPb⟩ := D.exists_compact_estimate_of_isClosed_range hcl
  obtain ⟨C, hC, hCb⟩ := D.exists_norm_le_mul_norm_add_norm_of_compact_estimate hP hPb hdisj
  exact ⟨{z ∈ U | |τ z| ≤ n}, sep_subset _ _, hτ.isCompact_abs_le n, C + 1, by positivity, fun x ↦
    (hCb x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))⟩

/-- **The a priori estimate of a semi-Fredholm first-order operator, for weak jets.** Let `M` be a
bounded field of coefficients whose first-order operator on `W^{1,p}_0(U, V)`, `p < ∞`, has closed
range and finite-dimensional kernel. On a domain with a height function there are a compact subset
`K` of `U` and a constant `C` with `‖h‖_{Lᵖ} ≤ C (‖M h‖_{Lᵖ} + ‖ξ‖_{Lᵖ(K)})` for the weak jets
`h = (ξ, ξ_s, ξ_t)` in `Lᵖ`. This is
`TauCeti.ConformalSobolev.IsHeight.exists_norm_le_mul_norm_add_norm_restrictValue` in terms of
functions. -/
theorem IsHeight.exists_eLpNorm_le_of_isClosed_range [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (areaMeasure U ρ))
    (hker : FiniteDimensional ℝ
      ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).ker)
    (hcl : IsClosed (((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).range :
      Set (Lp W p (areaMeasure U ρ)))) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : ℝ × ℝ → V × V × V,
      IsWeakJet hρ.isOpen ρ h → MemLp h p (areaMeasure U ρ) →
        eLpNorm h p (areaMeasure U ρ) ≤ C * (eLpNorm (fun z ↦ M z (h z)) p (areaMeasure U ρ) +
          eLpNorm (fun z ↦ (h z).1) p ((areaMeasure U ρ).restrict K)) := by
  obtain ⟨K, hKU, hK, C, hC, hCb⟩ := hτ.exists_norm_le_mul_norm_add_norm_restrictValue hρ hker hcl
  refine ⟨K, hKU, hK, ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun h hh hhp ↦ ?_⟩
  let x : W1p V U ρ p := ⟨hhp.toLp h, hh.toLp_mem_W1p hρ hτ hpt hhp⟩
  have hx := hhp.coeFn_toLp
  have h₀ := ENNReal.ofReal_le_ofReal (hCb x)
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm,
    ofReal_norm, ofReal_norm] at h₀
  convert h₀ using 2
  · exact (Lp.eNorm_toLp hhp).symm
  · congr 1
    · refine (eLpNorm_congr_ae ?_).trans (Lp.eNorm_def _).symm
      filter_upwards [coeFn_jetOperator hM (hhp.toLp h), hx] with z h₁ h₂
      rw [← h₂]
      exact h₁.symm
    · refine (eLpNorm_congr_ae ?_).trans (Lp.eNorm_def _).symm
      filter_upwards [coeFn_restrictValue (V := V) (U := U) (ρ := ρ) (p := p) K (hhp.toLp h),
        ae_restrict_of_ae hx] with z h₁ h₂
      rw [← h₂]
      exact h₁.symm

end Estimate

end TauCeti.ConformalSobolev
