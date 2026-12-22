/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Weighted extended norms of functions supported in a compact set

For a weight `W : E → ℝ≥0∞` and an order `j`, the weighted extended norm of `f ∈ 𝓓^{n}_{K}(E, F)`
is

`f.weightedENorm W j = ⨆ x, W x * ‖∇ʲ f x‖ₑ`

(`ContDiffMapSupportedIn.weightedENorm`), read through Mathlib's structure maps, so that it is `0`
when `j > n` (`ContDiffMapSupportedIn.weightedENorm_eq_zero_of_lt`). Weights may take the value
`∞`: in `ℝ≥0∞`, `∞ * 0 = 0`. A weighted extended norm is a lower semicontinuous
(`ContDiffMapSupportedIn.lowerSemicontinuous_weightedENorm`), subadditive and absolutely
homogeneous function of `f`, possibly infinite, as a supremum of continuous functions. Unlike the
best-constant seminorm `Seminorm.weightedSup`, which takes the junk value `⊥` on unbounded
families, it keeps the value `∞`, as lower semicontinuous controls of a weighted synthesis must.

For `j ≤ n`, finiteness of the weighted extended norm for a weight infinite at `x` forces the
`j`-th derivative to vanish at `x`
(`ContDiffMapSupportedIn.iteratedFDeriv_eq_zero_of_weightedENorm_ne_top`), and finiteness for the
weight `ρ⁻ᵐ` makes it `O(ρᵐ)`
(`ContDiffMapSupportedIn.eNorm_iteratedFDeriv_le_of_weightedENorm_inv_pow_le`).

## Main definitions

* `ContDiffMapSupportedIn.weightedENorm`: the weighted extended norm `⨆ x, W x * ‖∇ʲ f x‖ₑ`.

## Main results

* `ContDiffMapSupportedIn.lowerSemicontinuous_weightedENorm`: weighted extended norms are lower
  semicontinuous.
* `ContDiffMapSupportedIn.weightedENorm_le_of_tsupport_subset`: a weight bounded on the support
  bounds the weighted extended norm by a defining seminorm.
-/

public section

open TopologicalSpace
open scoped Distributions NNReal ENNReal

namespace ContDiffMapSupportedIn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ∞} {K : Compacts E} {f g : 𝓓^{n}_{K}(E, F)} {W W' : E → ℝ≥0∞} {j : ℕ}

/-- The **weighted extended norm** `⨆ x, W x * ‖∇ʲ f x‖ₑ` of the `j`-th derivative of
`f ∈ 𝓓^{n}_{K}(E, F)` for a weight `W : E → ℝ≥0∞`. The derivative is read through Mathlib's
structure map `ContDiffMapSupportedIn.structureMapCLM`, so that it is the iterated derivative when
`j ≤ n` (`ContDiffMapSupportedIn.weightedENorm_eq_iSup`) and `0` otherwise. The weight may be
infinite, where it forces the derivative to vanish. -/
noncomputable def weightedENorm (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  ⨆ x, W x * ‖structureMapCLM ℝ n j f x‖ₑ

theorem weightedENorm_def (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) (j : ℕ) :
    f.weightedENorm W j = ⨆ x, W x * ‖structureMapCLM ℝ n j f x‖ₑ := (rfl)

/-- Up to the order `n`, the weighted extended norm is the weighted supremum of the iterated
derivative. -/
theorem weightedENorm_eq_iSup (hj : j ≤ n) (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) :
    f.weightedENorm W j = ⨆ x, W x * ‖iteratedFDeriv ℝ j f x‖ₑ := by
  simp [weightedENorm_def, hj]

/-- Above the order `n`, every weighted extended norm vanishes. -/
theorem weightedENorm_eq_zero_of_lt (hj : n < j) (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) :
    f.weightedENorm W j = 0 := by
  simp [weightedENorm_def, not_le.2 hj, eNorm_zero (E := E [×j]→L[ℝ] F)]

/-- The weighted extended norm bounds the weighted `j`-th derivative at every point. -/
theorem mul_eNorm_iteratedFDeriv_le_weightedENorm (hj : j ≤ n) (f : 𝓓^{n}_{K}(E, F))
    (W : E → ℝ≥0∞) (x : E) : W x * ‖iteratedFDeriv ℝ j f x‖ₑ ≤ f.weightedENorm W j := by
  rw [weightedENorm_eq_iSup hj]
  exact le_iSup (fun x ↦ W x * ‖iteratedFDeriv ℝ j f x‖ₑ) x

/-- The weighted extended norm is the least bound of the weighted `j`-th derivative. -/
theorem weightedENorm_le_iff (hj : j ≤ n) {c : ℝ≥0∞} :
    f.weightedENorm W j ≤ c ↔ ∀ x, W x * ‖iteratedFDeriv ℝ j f x‖ₑ ≤ c := by
  rw [weightedENorm_eq_iSup hj, iSup_le_iff]

/-- The weighted extended norm is monotone in the weight. -/
theorem weightedENorm_mono (hW : W ≤ W') (f : 𝓓^{n}_{K}(E, F)) (j : ℕ) :
    f.weightedENorm W j ≤ f.weightedENorm W' j :=
  iSup_mono fun x ↦ by gcongr; exact hW x

@[simp]
theorem weightedENorm_zero (W : E → ℝ≥0∞) (j : ℕ) :
    (0 : 𝓓^{n}_{K}(E, F)).weightedENorm W j = 0 := by
  simp [weightedENorm_def, eNorm_zero (E := E [×j]→L[ℝ] F)]

/-- The weighted extended norm is subadditive. -/
theorem weightedENorm_add_le (f g : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) (j : ℕ) :
    (f + g).weightedENorm W j ≤ f.weightedENorm W j + g.weightedENorm W j := by
  refine iSup_le fun x ↦ ?_
  calc W x * ‖structureMapCLM ℝ n j (f + g) x‖ₑ
      ≤ W x * ‖structureMapCLM ℝ n j f x‖ₑ + W x * ‖structureMapCLM ℝ n j g x‖ₑ := by
        rw [map_add, FunLike.coe_add, Pi.add_apply, ← mul_add]
        gcongr
        exact eNorm_add_le (E := E [×j]→L[ℝ] F) _ _
    _ ≤ f.weightedENorm W j + g.weightedENorm W j :=
        add_le_add (le_iSup (fun x ↦ W x * ‖structureMapCLM ℝ n j f x‖ₑ) x)
          (le_iSup (fun x ↦ W x * ‖structureMapCLM ℝ n j g x‖ₑ) x)

/-- The weighted extended norm is absolutely homogeneous. -/
@[simp]
theorem weightedENorm_smul (r : ℝ) (f : 𝓓^{n}_{K}(E, F)) (W : E → ℝ≥0∞) (j : ℕ) :
    (r • f).weightedENorm W j = ‖r‖ₑ * f.weightedENorm W j := by
  simp_rw [weightedENorm_def, ENNReal.mul_iSup, map_smul, FunLike.coe_smul,
    Pi.smul_apply, eNorm_smul, mul_left_comm]

/-- **Weighted extended norms are lower semicontinuous** on `𝓓^{n}_{K}(E, F)`: each is the
supremum over the points `x` and the natural numbers `N` of the continuous functions
`f ↦ min (W x) N * ‖∇ʲ f x‖ₑ`. -/
theorem lowerSemicontinuous_weightedENorm (W : E → ℝ≥0∞) (j : ℕ) :
    LowerSemicontinuous fun f : 𝓓^{n}_{K}(E, F) ↦ f.weightedENorm W j := by
  have h (x : E) (t : ℝ≥0∞) : W x * t = ⨆ N : ℕ, min (W x) N * t := by
    rw [← ENNReal.iSup_mul, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  simp_rw [weightedENorm_def, h]
  refine lowerSemicontinuous_iSup fun x ↦ lowerSemicontinuous_iSup fun N ↦ ?_
  refine Continuous.lowerSemicontinuous ?_
  exact (ENNReal.continuous_const_mul (min_lt_of_right_lt (ENNReal.natCast_lt_top N)).ne).comp
    (continuous_eNorm.comp ((continuous_eval_const x).comp (structureMapCLM ℝ n j).continuous))

/-- A function supported in a set `L` on which the weight is at most `C` has weighted extended norm
at most `C` times its `j`-th defining seminorm. -/
theorem weightedENorm_le_of_tsupport_subset {L : Set E} (hf : tsupport f ⊆ L) {C : ℝ≥0}
    (hW : ∀ x ∈ L, W x ≤ C) (j : ℕ) :
    f.weightedENorm W j ≤ C * ENNReal.ofReal (ContDiffMapSupportedIn.seminorm ℝ E F n K j f) := by
  refine iSup_le fun x ↦ ?_
  by_cases hx : x ∈ L
  · rw [ContDiffMapSupportedIn.seminorm_apply, ← ofReal_norm]
    gcongr
    · exact hW x hx
    · exact BoundedContinuousFunction.norm_coe_le_norm _ x
  · have hzero : structureMapCLM ℝ n j f x = 0 := by
      by_cases hj : j ≤ n
      · simp only [structureMapCLM_apply, hj, ↓reduceIte]
        exact Function.notMem_support.1 fun h ↦ hx (hf (support_iteratedFDeriv_subset j h))
      · simp [structureMapCLM_apply, hj]
    simp [hzero, eNorm_zero (E := E [×j]→L[ℝ] F)]

/-- For `j ≤ n`, if the weighted extended norm is finite, the `j`-th derivative vanishes wherever
the weight is infinite. -/
theorem iteratedFDeriv_eq_zero_of_weightedENorm_ne_top (hj : j ≤ n) (h : f.weightedENorm W j ≠ ∞)
    {x : E} (hx : W x = ∞) : iteratedFDeriv ℝ j f x = 0 := by
  have hle := mul_eNorm_iteratedFDeriv_le_weightedENorm hj f W x
  rw [hx] at hle
  by_contra hne
  have hne' : ‖iteratedFDeriv ℝ j f x‖ₑ ≠ 0 := by
    rw [eNorm_eq_nnNorm]
    exact ENNReal.coe_ne_zero.2 (nnNorm_ne_zero_iff.2 hne)
  rw [ENNReal.top_mul hne', top_le_iff] at hle
  exact h hle

/-- A bound `B < ∞` on the weighted extended norm for the weight `ρ⁻ᵐ` makes the `j`-th derivative
`O(ρᵐ)`: `‖∇ʲ f x‖ₑ ≤ B * ρ x ^ m` wherever `ρ x < ∞`. -/
theorem eNorm_iteratedFDeriv_le_of_weightedENorm_inv_pow_le (hj : j ≤ n) {ρ : E → ℝ≥0∞} {m : ℕ}
    {B : ℝ≥0∞} (h : f.weightedENorm (fun y ↦ (ρ y)⁻¹ ^ m) j ≤ B) (hB : B ≠ ∞) {x : E}
    (hx : ρ x ≠ ∞) : ‖iteratedFDeriv ℝ j f x‖ₑ ≤ B * ρ x ^ m := by
  have hle := mul_eNorm_iteratedFDeriv_le_weightedENorm hj f (fun y ↦ (ρ y)⁻¹ ^ m) x
  rcases eq_or_ne (ρ x ^ m) 0 with h0 | h0
  · -- At a zero of `ρ ^ m` the weight is infinite, so the derivative vanishes.
    have hinf : (ρ x)⁻¹ ^ m = ∞ := by rw [← ENNReal.inv_pow, h0, ENNReal.inv_zero]
    rw [iteratedFDeriv_eq_zero_of_weightedENorm_ne_top hj (ne_top_of_le_ne_top hB h) hinf,
      eNorm_zero (E := E [×j]→L[ℝ] F)]
    exact zero_le
  · have hfin : ρ x ^ m ≠ ∞ := ENNReal.pow_ne_top hx
    calc ‖iteratedFDeriv ℝ j f x‖ₑ
        = (ρ x)⁻¹ ^ m * ‖iteratedFDeriv ℝ j f x‖ₑ * ρ x ^ m := by
          rw [mul_right_comm ((ρ x)⁻¹ ^ m), ← ENNReal.inv_pow, ENNReal.inv_mul_cancel h0 hfin,
            one_mul]
      _ ≤ B * ρ x ^ m := by gcongr; exact hle.trans h

end ContDiffMapSupportedIn
