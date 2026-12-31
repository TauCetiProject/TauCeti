/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Convolution
public import TauCeti.RepresentationTheory.Automorphic.Smoothing.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Integrable
import TauCeti.RepresentationTheory.Automorphic.SchwartzFunction

/-!
# Smoothing by a convolution

Let `R(Φ)` be the operator `(R(Φ) φ) x = ∫ p, Φ p * φ (x * p) ∂(μ.prod m)` of an adelic Schwartz
function `Φ` on the measurable functions of moderate growth on `G × Gf`. By Fubini's theorem
`R(Φ) (R(Φ') φ) = R(Φ * Φ') φ`, where `(Φ * Φ') p = ∫ q, Φ q * Φ' (q⁻¹ * p) ∂(μ.prod m)`. In
particular the convolution algebras of adelic Schwartz functions and of adelic test functions act on
functions of moderate growth.

## Main results

* `TauCeti.AdelicSchwartzFunction.smoothing_smoothing`: `R(Φ) (R(Φ') φ) = R(Ψ) φ` if `Ψ` is the
  convolution of `Φ` and `Φ'`.
* `TauCeti.AdelicSchwartzFunction.smoothing_convolution`: `R(Φ * Φ') φ = R(Φ) (R(Φ') φ)` for the
  convolution `TauCeti.AdelicSchwartzFunction.convolution`.
* `TauCeti.AdelicSchwartzFunction.smoothing_ofTestFunction_convolution`: the case of adelic test
  functions.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open Function MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsMulLeftInvariant]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf]
  [SecondCountableTopology Gf] [MeasurableSpace Gf] [BorelSpace Gf]
  {m : Measure Gf} [SFinite m] [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]
  {K : GroupHeight (G × Gf)} (hK : K.restrictFst.HasIntegrableInvPow μ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
include hK in
/-- The integrand of `R(Φ) (R(Φ') φ)`, after the substitution `q ↦ p⁻¹ * q`, is integrable on the
square of `G × Gf`. -/
private theorem integrable_mul_inv_mul_mul (Φ Φ' : AdelicSchwartzFunction I K.restrictFst Gf)
    {φ : G × Gf → ℂ} (hφ : φ ∈ K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) (x : G × Gf) :
    Integrable (fun z : (G × Gf) × (G × Gf) ↦ Φ z.1 * (Φ' (z.1⁻¹ * z.2) * φ (x * z.2)))
      ((μ.prod m).prod (μ.prod m)) := by
  have := hK.sigmaFinite
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨hφm, hφg⟩ := GroupHeight.mem_moderateGrowthSubmodule.1 hφ
  obtain ⟨N, -, A, hA, hN⟩ := hasModerateGrowth_iff.1 hφg
  obtain ⟨C, k, hC, hmul⟩ := K.exists_mul_rpow_le N
  have hw := (((integrable_pow_mul_norm hK Φ k (m := m)).mul_prod
    (integrable_pow_mul_norm hK Φ' k (m := m))).const_mul (A * C * C * K x ^ N))
  refine ((measurePreserving_prod_inv_mul (μ.prod m) (μ.prod m)).integrable_comp_of_integrable
    hw).mono' ?_ (.of_forall fun ⟨p, q⟩ ↦ ?_)
  · refine (Φ.continuous.comp continuous_fst).aestronglyMeasurable.mul
      ((Φ'.continuous.comp (by fun_prop)).aestronglyMeasurable.mul ?_)
    exact (hφm.comp_quasiMeasurePreserving
      (measurePreserving_mul_left (μ.prod m) x).quasiMeasurePreserving).comp_snd
  · have := Real.rpow_nonneg (K.nonneg x) N
    have h₁ : ‖φ (x * q)‖ ≤ A * (C * (C * (K x ^ N * K p ^ k) * K (p⁻¹ * q) ^ k)) := by
      refine (hN _).trans ?_
      have h := hmul (x * p) (p⁻¹ * q)
      rw [mul_assoc x, mul_inv_cancel_left] at h
      have := K.nonneg (p⁻¹ * q)
      gcongr
      exact h.trans (by gcongr; exact hmul x p)
    simp only [comp_apply, norm_mul]
    calc ‖Φ p‖ * (‖Φ' (p⁻¹ * q)‖ * ‖φ (x * q)‖)
        ≤ ‖Φ p‖ * (‖Φ' (p⁻¹ * q)‖ * (A * (C * (C * (K x ^ N * K p ^ k) * K (p⁻¹ * q) ^ k)))) := by
          gcongr
      _ = _ := by ring

variable (Φ Φ' : AdelicSchwartzFunction I K.restrictFst Gf)
  (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m))

/-- **Composition of smoothing operators.** If the adelic Schwartz function `Ψ` is the convolution
of `Φ` and `Φ'`, then `R(Φ) (R(Φ') φ) = R(Ψ) φ`. -/
theorem smoothing_smoothing {Ψ : AdelicSchwartzFunction I K.restrictFst Gf}
    (hΨ : ∀ p, Ψ p = ∫ q, Φ q * Φ' (q⁻¹ * p) ∂μ.prod m) :
    smoothing hK Φ ⟨_, smoothing_mem_moderateGrowthSubmodule hK Φ' φ⟩ = smoothing hK Ψ φ := by
  have := hK.sigmaFinite
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  refine Subtype.ext <| funext fun x ↦ ?_
  have h (p : G × Gf) : (smoothing hK Φ' φ).val (x * p) =
      ∫ q, Φ' (p⁻¹ * q) * φ.val (x * q) ∂μ.prod m := by
    simpa [smoothing_apply, mul_assoc] using integral_mul_left_eq_self (μ := μ.prod m)
      (fun q ↦ Φ' (p⁻¹ * q) * φ.val (x * q)) p
  simp only [smoothing_apply hK Φ, smoothing_apply hK Ψ, h, hΨ, ← integral_const_mul,
    ← integral_mul_const]
  rw [integral_integral_swap (integrable_mul_inv_mul_mul hK Φ Φ' φ.property x)]
  simp only [mul_assoc]

/-- **The convolution algebra of adelic Schwartz functions acts** on functions of moderate growth:
`R(Φ * Φ') φ = R(Φ) (R(Φ') φ)`. -/
theorem smoothing_convolution [T2Space Gf] :
    smoothing hK (convolution hK (.ofMeasureRCLike ℂ m) Φ Φ') φ =
      smoothing hK Φ ⟨_, smoothing_mem_moderateGrowthSubmodule hK Φ' φ⟩ :=
  .symm <| smoothing_smoothing hK Φ Φ' φ <| convolution_ofMeasureRCLike_apply hK Φ Φ'

/-- **The convolution algebra of adelic test functions acts** on functions of moderate growth:
`R(F * F') φ = R(F) (R(F') φ)`. -/
theorem smoothing_ofTestFunction_convolution [T2Space Gf] [IsFiniteMeasureOnCompacts μ]
    (F F' : AdelicTestFunction I G Gf) :
    smoothing hK (ofTestFunction I K.restrictFst Gf
      (AdelicTestFunction.convolution μ (.ofMeasureRCLike ℂ m) F F')) φ =
      smoothing hK (ofTestFunction I K.restrictFst Gf F)
        ⟨_, smoothing_mem_moderateGrowthSubmodule hK (ofTestFunction I K.restrictFst Gf F') φ⟩ := by
  rw [ofTestFunction_convolution hK, smoothing_convolution]

end TauCeti.AdelicSchwartzFunction
