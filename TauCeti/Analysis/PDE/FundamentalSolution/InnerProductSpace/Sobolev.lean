/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.InnerProductSpace.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The weak derivative of the fundamental solution of the Laplace equation

Let `Φ = TauCeti.laplaceFundamentalSolution F` be the fundamental solution of the negative
Laplacian on a real inner product space `F` of dimension `m = 2` or `m = 3`, and let
`G = TauCeti.divergenceKernel volume` be the field `z / (ω ‖z‖^m)`, so that `∇Φ = -G` off the
origin. Both are locally integrable, and the classical derivative of `Φ` off the origin is its weak
derivative on the whole space, although `Φ` is singular at the origin. For a `C¹` function `ψ`
with compact support this is the integration by parts

`∫ ∂ᵥψ(x) Φ(x - y) dx = ∫ ψ(x) ⟪G(x - y), v⟫ dx`.

On bounded sets `Φ`, like `G`, is at most a multiple of `‖z‖^(1 - m)`. This bound is not sharp for
`Φ`; it allows a potential of `Φ` and its gradient to be estimated together.

## Main declarations

* `TauCeti.exists_enorm_laplaceFundamentalSolution_le`: on a bounded set `|Φ z| ≤ A ‖z‖^(1 - m)`.
* `TauCeti.locallyIntegrable_laplaceFundamentalSolution`: `Φ` is locally integrable.
* `TauCeti.hasWeakFDerivOn_laplaceFundamentalSolution`: the weak derivative of `Φ` is
  `-⟪G z, ·⟫`.
* `TauCeti.integral_fderiv_mul_laplaceFundamentalSolution_sub`: integration by parts against a
  translate of `Φ`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 4.1.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The fundamental solution on a bounded set** is at most a multiple of `‖z‖^(1 - m)`, the size
of its gradient in dimensions two and three. At the origin the right side is `∞` for `m ≥ 2`. In
dimension one the formula defining `Φ` is `(4π ‖z‖)⁻¹`, which is unbounded near the origin, and the
estimate fails. -/
theorem exists_enorm_laplaceFundamentalSolution_le (hF : finrank ℝ F ≠ 1) (D : ℝ) :
    ∃ A : ℝ≥0, ∀ z : F, ‖z‖ ≤ D →
      ‖laplaceFundamentalSolution F z‖ₑ ≤ A * ‖z‖ₑ ^ (1 - (finrank ℝ F : ℝ)) := by
  rcases subsingleton_or_nontrivial F with hs | hn
  · exact ⟨0, fun z _ ↦ by simp [Subsingleton.elim z 0]⟩
  have hm2 : 2 ≤ finrank ℝ F := by have := finrank_pos (R := ℝ) (M := F); omega
  have hm : (2 : ℝ) ≤ finrank ℝ F := Nat.ofNat_le_cast.2 hm2
  -- It suffices to prove the bound with real norms, off the origin.
  suffices ∃ A : ℝ, 0 ≤ A ∧ ∀ z : F, z ≠ 0 → ‖z‖ ≤ D →
      |laplaceFundamentalSolution F z| ≤ A * ‖z‖ ^ (1 - (finrank ℝ F : ℝ)) by
    obtain ⟨A, hA, h⟩ := this
    refine ⟨A.toNNReal, fun z hz ↦ ?_⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    rw [← ofReal_norm z, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz0), Real.eNorm_eq_ofReal_abs,
      ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (h z hz0 hz)
  by_cases h2 : finrank ℝ F = 2
  · -- In the plane `|log r|` is at most a multiple of `r⁻¹` for `r ≤ 1`, and of `1` on `[1, D]`.
    obtain ⟨A, hA, hΦ⟩ := exists_abs_laplaceFundamentalSolution_le (Or.inl h2)
      (s := (finrank ℝ F : ℝ) - 1) (by linarith)
    refine ⟨A + (2 * Real.pi)⁻¹ * D ^ 2, by positivity, fun z hz0 hz ↦ ?_⟩
    have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rcases le_total ‖z‖ 1 with hz1 | hz1
    · refine (hΦ z hz1).trans ?_
      rw [neg_sub]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · have hlog : Real.log ‖z‖ ≤ ‖z‖ := (Real.log_le_sub_one_of_pos hz0').trans (by linarith)
      rw [laplaceFundamentalSolution_of_finrank_eq_two h2, h2, abs_mul, abs_neg,
        abs_of_pos (by positivity), abs_of_nonneg (Real.log_nonneg hz1),
        show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
      calc (2 * Real.pi)⁻¹ * Real.log ‖z‖ ≤ (2 * Real.pi)⁻¹ * ‖z‖ ^ 2 * ‖z‖⁻¹ := by
            rw [mul_assoc, sq, mul_inv_cancel_right₀ hz0'.ne']
            gcongr
        _ ≤ _ := by
            gcongr
            exact (by gcongr : (2 * Real.pi)⁻¹ * ‖z‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * D ^ 2).trans
              (le_add_of_nonneg_left hA)
  · refine ⟨(4 * Real.pi)⁻¹ * |D| ^ ((finrank ℝ F : ℝ) - 2), by positivity, fun z hz0 hz ↦ ?_⟩
    have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [laplaceFundamentalSolution_of_finrank_ne_two h2, abs_of_pos (by positivity), mul_inv,
      mul_assoc, ← Real.rpow_neg_one ‖z‖,
      show (-1 : ℝ) = ((finrank ℝ F : ℝ) - 2) + (1 - (finrank ℝ F : ℝ)) by ring,
      Real.rpow_add hz0']
    gcongr
    exact hz.trans (le_abs_self D)

variable [MeasurableSpace F] [BorelSpace F]

/-- The fundamental solution of the Laplace equation is locally integrable. In dimension one the
formula defining it is `(4π ‖z‖)⁻¹`, which is not. -/
theorem locallyIntegrable_laplaceFundamentalSolution (hF : finrank ℝ F ≠ 1) :
    LocallyIntegrable (laplaceFundamentalSolution F) := by
  rcases subsingleton_or_nontrivial F with hs | hn
  · rw [show laplaceFundamentalSolution F = 0 from funext fun z ↦ by simp [Subsingleton.elim z 0]]
    exact locallyIntegrable_zero
  refine (locallyIntegrable_iff).2 fun K hK ↦ ?_
  obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨A, hA⟩ := exists_enorm_laplaceFundamentalSolution_le hF D
  have hG : IntegrableOn (fun z : F ↦ ‖0 - z‖ ^ (1 - (finrank ℝ F : ℝ))) K :=
    (locallyIntegrable_norm_sub_rpow (by linarith) 0).integrableOn_isCompact hK
  refine (hG.const_mul (A : ℝ)).mono measurable_laplaceFundamentalSolution.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae (volume.ae_ne (0 : F))]
    with z hzK hz0
  have h := hA z (by simpa using hD hzK)
  rw [← ofReal_norm z, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz0),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul A.coe_nonneg,
    ← ofReal_norm (laplaceFundamentalSolution F z)] at h
  rw [zero_sub, norm_neg, Real.norm_of_nonneg (r := _ * _) (by positivity)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **The weak derivative of the fundamental solution**: on every open set, in the plane and in
space, the derivative `-⟪G z, ·⟫` of `Φ` off the origin, `G = TauCeti.divergenceKernel volume`, is
a weak derivative of `Φ`, although `Φ` is singular at the origin. -/
theorem hasWeakFDerivOn_laplaceFundamentalSolution (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (Ω : Opens F) :
    HasWeakFDerivOn volume Ω (laplaceFundamentalSolution F)
      fun z ↦ -innerSL ℝ (divergenceKernel volume z) := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hU : LocallyIntegrable (fun z : F ↦ -innerSL ℝ (divergenceKernel volume z)) :=
    ((locallyIntegrable_divergenceKernel volume).mono (by fun_prop)
      (ae_of_all _ fun z ↦ by simp))
  have hΦ := locallyIntegrable_laplaceFundamentalSolution (F := F) (by omega)
  have hcompl : HasWeakFDerivOn volume ⟨{0}ᶜ, isOpen_compl_singleton⟩
      (laplaceFundamentalSolution F) fun z ↦ -innerSL ℝ (divergenceKernel volume z) :=
    hasWeakFDerivOn_of_hasFDerivAt_off_countable countable_empty
      (fun z hz ↦ (hasFDerivAt_laplaceFundamentalSolution hF hz).continuousAt.continuousWithinAt)
      (hU.locallyIntegrableOn _) fun z hz ↦ hasFDerivAt_laplaceFundamentalSolution hF hz.1
  -- The origin is removable: near it `|Φ z| ≤ A ‖z‖^(-(m - 3/2))`, and `-(m - 3/2) > 1 - m`.
  obtain ⟨A, -, hA⟩ := exists_abs_laplaceFundamentalSolution_le hF
    (s := (finrank ℝ F : ℝ) - 3 / 2) (by linarith)
  refine hcompl.of_diff_singleton (p := 0) (fun z hz ↦ hz.2) (hΦ.locallyIntegrableOn _)
    (hU.locallyIntegrableOn _)
    (tendsto_inv_mul_setIntegral_norm_ball_of_ae_norm_le_mul_norm_sub_rpow
      (s := -((finrank ℝ F : ℝ) - 3 / 2)) (C := A) (by linarith) 0 one_pos ?_)
  refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
  rw [zero_sub, norm_neg, Real.norm_eq_abs]
  exact hA z (mem_ball_zero_iff.1 hz).le

/-- **Integration by parts against the fundamental solution** with pole `y`, in the plane and in
space: `∫ ∂ᵥψ(x) Φ(x - y) dx = ∫ ψ(x) ⟪G(x - y), v⟫ dx` for every `C¹` function `ψ` with compact
support, where `G = TauCeti.divergenceKernel volume = -∇Φ`. -/
theorem integral_fderiv_mul_laplaceFundamentalSolution_sub
    (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) {ψ : F → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (y v : F) :
    ∫ x, fderiv ℝ ψ x v * laplaceFundamentalSolution F (x - y) =
      ∫ x, ψ x * ⟪divergenceKernel volume (x - y), v⟫ := by
  have h := ((hasWeakFDerivOn_laplaceFundamentalSolution hF ⊤).hasWeakLineDerivOn
    v).integral_fderiv_smul_eq_neg_integral_smul (hψ.comp (contDiff_id.add contDiff_const))
    (hψc.comp_homeomorph (Homeomorph.addRight y)) (by simp)
  rw [← integral_add_right_eq_self _ y, ← integral_add_right_eq_self (fun x ↦ ψ x * _) y]
  simpa [Function.comp_def, fderiv_comp_add_right, integral_neg] using h

end TauCeti
