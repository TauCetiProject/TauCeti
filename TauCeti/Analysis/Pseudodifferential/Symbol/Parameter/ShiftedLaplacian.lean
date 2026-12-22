/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Elliptic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The shifted Laplacian and its resolvent symbol

For `s ≥ 0`, the symbol `((s + ‖ξ‖²) - z) • id` of the family `s - Δ - z` on `V`-valued functions
is a strongly parameter-dependent symbol of order `2` (`TauCeti.ParameterSymbol.shiftedLaplacian`).
It is elliptic with parameter on every sector `Re z ≤ c ‖z‖`, `c < 1`, where `s + ‖z‖` is bounded
below by a positive constant (`TauCeti.ParameterSymbol.isElliptic_shiftedLaplacian`), and also on
every half plane `Re z ≤ s - δ`, `δ > 0`, which for `δ < s` contains the closed negative real axis
(`TauCeti.ParameterSymbol.isElliptic_shiftedLaplacian_of_re_le`). Hence its pointwise inverse
`((s + ‖ξ‖²) - z)⁻¹ • id` has order `-2`
(`TauCeti.ParameterSymbol.coefficient_inverse_shiftedLaplacian`). For `s = 0` it is the principal
resolvent symbol `(‖ξ‖² - z)⁻¹`, which keeps its low-frequency values: at `ξ = 0` it is `1` for
`z = -1` and `1 / 2` for `z = -2`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §9.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V]

open scoped Classical in
variable (V) in
/-- The parameter-dependent symbol `((s + ‖ξ‖²) - z) • id` of order `2` of the family `s - Δ - z`
acting on `V`-valued functions, where `Δ` is the Euclidean Laplacian. -/
def shiftedLaplacian (s : ℝ) : ParameterSymbol n Λ V V 2 where
  coefficient p := if p.2 ∈ Λ then
    (((s + ‖p.1.2‖ ^ 2 : ℝ) : ℂ) - p.2) • ContinuousLinearMap.id ℂ V else 0
  contDiffOn_coefficient := by
    have hcont : ContDiff ℝ ∞ fun p : (CoordinateSpace n × CoordinateSpace n) × ℂ =>
        (((s + ‖p.1.2‖ ^ 2 : ℝ) : ℂ) - p.2) • ContinuousLinearMap.id ℂ V :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
        ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_fst)))).sub contDiff_snd).smul
        contDiff_const
    exact hcont.contDiffOn.congr fun p hp => by simp [SetLike.mem_coe.1 hp.2]
  coefficient_of_notMem p hp := by simp [hp]
  exists_bound K hK k := by
    let a₁ : ParameterSymbol n Λ V V 2 := inclusion zero_le_two
      (ofSpatial (fun _ => (s : ℂ) • ContinuousLinearMap.id ℂ V) contDiff_const)
    let a₂ : ParameterSymbol n Λ V V 2 :=
      ofQuasiHomogeneous
        (fun p => (((‖p.1.2‖ ^ 2 : ℝ) : ℂ) - p.2) • ContinuousLinearMap.id ℂ V)
        (((Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).comp
          (contDiff_snd.comp contDiff_fst))).sub contDiff_snd).smul contDiff_const)
        (fun t ht p => by
          simp [parameterDilation_apply, norm_smul, abs_of_pos ht, mul_pow, ← smul_assoc,
            smul_sub, Complex.real_smul])
    have hcoeff : (fun p : (CoordinateSpace n × CoordinateSpace n) × ℂ => if p.2 ∈ Λ then
        (((s + ‖p.1.2‖ ^ 2 : ℝ) : ℂ) - p.2) • ContinuousLinearMap.id ℂ V else 0) =
        (a₁ + a₂).coefficient := by
      funext ⟨⟨x, ξ⟩, z⟩
      by_cases hz : z ∈ Λ
      · simp [a₁, a₂, hz, Complex.ofReal_add, add_sub_assoc, add_smul]
      · simp [hz, (a₁ + a₂).coefficient_of_notMem ((x, ξ), z) hz]
    simpa only [hcoeff] using (a₁ + a₂).exists_bound K hK k

@[simp]
theorem coefficient_shiftedLaplacian (s : ℝ) (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    (shiftedLaplacian V s : ParameterSymbol n Λ V V 2).coefficient ((x, ξ), z) =
      (((s + ‖ξ‖ ^ 2 : ℝ) : ℂ) - z) • ContinuousLinearMap.id ℂ V :=
  by simp [shiftedLaplacian, hz]

/-- **Parameter-ellipticity of the shifted Laplacian.** For `0 ≤ s`, the symbol of `s - Δ - z`
is elliptic with parameter on every open set `Λ` of spectral parameters in a sector
`Re z ≤ c ‖z‖`, `c < 1`, around the negative real axis, on which moreover `δ ≤ s + ‖z‖` for some
`δ > 0`. The last condition holds for every such sector when `s > 0` and for its part outside
the ball of radius `δ` about `0` when `s = 0`. -/
theorem isElliptic_shiftedLaplacian {s c δ : ℝ} (hs : 0 ≤ s) (hc : c < 1) (hδ : 0 < δ)
    (hΛ : ∀ z ∈ Λ, z.re ≤ c * ‖z‖ ∧ δ ≤ s + ‖z‖) :
    (shiftedLaplacian V s : ParameterSymbol n Λ V V 2).IsElliptic := by
  have h (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :=
    isInvertible_ofReal_sub_smul_id_and_norm_inverse_le V one_pos hc hδ
      (q := s + ‖ξ‖ ^ 2) (by linarith) (hΛ z hz).1 (by linarith [(hΛ z hz).2, sq_nonneg ‖ξ‖])
  refine ⟨fun x ξ z hz => ?_, fun K _ =>
    ⟨((1 - max c (-1)) / 2 / (3 * (1 + 1⁻¹ + δ⁻¹)))⁻¹, fun x _ ξ z hz => ?_⟩⟩
  · rw [coefficient_shiftedLaplacian s x ξ hz]
    exact (h x ξ hz).1
  · rw [coefficient_shiftedLaplacian s x ξ hz]
    exact (h x ξ hz).2

/-- **Parameter-ellipticity of the shifted Laplacian near the negative real axis.** For `δ > 0`,
the symbol of `s - Δ - z` is elliptic with parameter on every open set `Λ` of spectral parameters
in the half plane `Re z ≤ s - δ`. Unlike the sectors of
`TauCeti.ParameterSymbol.isElliptic_shiftedLaplacian`, such a set may contain `0` when `δ < s`,
and so a neighbourhood of the closed negative real axis. -/
theorem isElliptic_shiftedLaplacian_of_re_le {s δ : ℝ} (hδ : 0 < δ)
    (hΛ : ∀ z ∈ Λ, z.re ≤ s - δ) :
    (shiftedLaplacian V s : ParameterSymbol n Λ V V 2).IsElliptic := by
  -- Write `(s + ‖ξ‖²) - z = (δ + ‖ξ‖²) - (z - (s - δ))`, with `z - (s - δ)` in the left half plane.
  have heq (ξ : CoordinateSpace n) (z : ℂ) :
      (((δ + ‖ξ‖ ^ 2 : ℝ) : ℂ) - (z - (s - δ : ℝ))) = ((s + ‖ξ‖ ^ 2 : ℝ) : ℂ) - z := by
    push_cast
    ring
  have h (ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :=
    isInvertible_ofReal_sub_smul_id_and_norm_inverse_le V one_pos zero_lt_one hδ
      (q := δ + ‖ξ‖ ^ 2) (z := z - (s - δ : ℝ)) (by linarith)
      (by simp only [Complex.sub_re, Complex.ofReal_re, zero_mul]; linarith [hΛ z hz])
      (by linarith [norm_nonneg (z - (s - δ : ℝ)), sq_nonneg ‖ξ‖])
  refine ⟨fun x ξ z hz ↦ ?_, fun K _ ↦
    ⟨((1 - max 0 (-1)) / 2 / (3 * (1 + 1⁻¹ + δ⁻¹)))⁻¹ * (1 + Real.sqrt ‖((s - δ : ℝ) : ℂ)‖) ^ 2,
      fun x _ ξ z hz ↦ ?_⟩⟩
  · rw [coefficient_shiftedLaplacian s x ξ hz, ← heq]
    exact (h ξ hz).1
  · rw [coefficient_shiftedLaplacian s x ξ hz, ← heq, mul_assoc]
    refine (h ξ hz).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num; positivity))
    simpa using parameterWeight_rpow_le_mul_parameterWeight_add_rpow ξ (z - (s - δ : ℝ))
      ((s - δ : ℝ) : ℂ) (by norm_num : (-2 : ℝ) ≤ 0)

/-- The coefficient of the resolvent symbol: the inverse of the symbol of `s - Δ - z` is
`((s + ‖ξ‖²) - z)⁻¹ • id`, a parameter-dependent symbol of order `-2`. -/
theorem coefficient_inverse_shiftedLaplacian [CompleteSpace V] {s : ℝ}
    (h : (shiftedLaplacian V s : ParameterSymbol n Λ V V 2).IsElliptic) (x ξ : CoordinateSpace n)
    {z : ℂ} (hz : z ∈ Λ) :
    ((shiftedLaplacian V s).inverse h).coefficient ((x, ξ), z) =
      (((s + ‖ξ‖ ^ 2 : ℝ) : ℂ) - z)⁻¹ • ContinuousLinearMap.id ℂ V := by
  rw [coefficient_inverse, coefficient_shiftedLaplacian s x ξ hz,
    ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id]

/-- The symbol of `s - Δ - z` does not depend on the position. -/
@[simp]
theorem spatialDeriv_shiftedLaplacian (s : ℝ) (v : CoordinateSpace n) :
    (shiftedLaplacian V s : ParameterSymbol n Λ V V 2).spatialDeriv v = 0 :=
  ext_of_mem fun x ξ z hz => by simp [coefficient_spatialDeriv _ _ _ _ hz, hz]

end ParameterSymbol

end TauCeti
