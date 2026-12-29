/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.NormalizedDilation
import TauCeti.Analysis.Fourier.LittlewoodPaley.LocalSquareFunction
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Pairing.Continuity
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The dyadic symbol of `T1`

Let the bilinear form `B` have a standard kernel `K` on a real inner product space `V` of finite
dimension `n`, let `ψ` be a Schwartz function of integral zero with topological support in the open
unit ball, and let `ψ_j x = |(2 ^ j) ^ n| * ψ (2 ^ j x)`. This file studies the functions
`b j x = ⟨T1, ψ_j (· - x)⟩`, where the pairing is `TauCeti.pairingOne`, under the condition
`T1 ∈ BMO` with constant `A` (`TauCeti.HasPairingOneBMO`).

* `TauCeti.exists_dyadic_symbol_of_hasPairingOneBMO`: the functions `b j` are continuous, bounded
  by a multiple of `A`, and satisfy the Carleson condition with a multiple of `A`.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The function `ψ_j (· - x)`, where `ψ_j x = |(2 ^ j) ^ dim V| * ψ (2 ^ j x)`. -/
private noncomputable abbrev dyadicTranslate (ψ : 𝓢(V, ℂ)) (j : ℤ) (x : V) : 𝓢(V, ℂ) :=
  (|((2 : ℝ) ^ j) ^ finrank ℝ V| • ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The function `ψ_j (· - x)` is supported in `ball x (2 ^ (-j))`. -/
private theorem tsupport_dyadicTranslate_subset {ψ : 𝓢(V, ℂ)} (hψ : tsupport ψ ⊆ ball 0 1)
    (j : ℤ) (x : V) : tsupport (dyadicTranslate ψ j x) ⊆ ball x (2 ^ (-j)) := by
  have hc : (0 : ℝ) < 2 ^ j := by positivity
  simpa only [mul_one, zpow_neg, abs_of_pos hc] using
    tsupport_compSubConstCLM_abs_pow_finrank_smul_dilate_subset ℂ hψ hc.ne' x

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The function `ψ_j (· - x)` depends continuously on `x`. -/
private theorem continuous_dyadicTranslate (ψ : 𝓢(V, ℂ)) (j : ℤ) :
    Continuous (dyadicTranslate ψ j) :=
  continuous_compSubConstCLM (𝕜 := ℂ) _

/-- If `∫ ψ = 0`, the integral of `ψ_j (· - x)` is zero. -/
private theorem integral_dyadicTranslate {ψ : 𝓢(V, ℂ)} (hψ : ∫ x, ψ x = 0) (j : ℤ) (x : V) :
    ∫ y, dyadicTranslate ψ j x y = 0 :=
  (integral_compSubConstCLM_abs_pow_finrank_smul_dilate ℂ ψ (zpow_ne_zero j two_ne_zero) x).trans hψ

/-- The `L²` norm of `ψ_j (· - x)` is `(2 ^ (-j)) ^ (-n / 2) * ‖ψ‖₂`. -/
private theorem sqrt_pow_mul_eLpNorm_dyadicTranslate (ψ : 𝓢(V, ℂ)) (j : ℤ) (x : V) :
    √((2 : ℝ) ^ (-j)) ^ finrank ℝ V * (eLpNorm (dyadicTranslate ψ j x) 2).toReal =
      (eLpNorm ψ 2).toReal := by
  have hc : (0 : ℝ) < 2 ^ j := by positivity
  have hpow : √((2 : ℝ) ^ (-j)) ^ finrank ℝ V *
      ((2 : ℝ) ^ j) ^ ((finrank ℝ V : ℝ) - finrank ℝ V / 2) = 1 := by
    have hinv : √((2 : ℝ) ^ (-j)) = (√((2 : ℝ) ^ j))⁻¹ := by rw [zpow_neg, Real.sqrt_inv]
    have hhalf : ((2 : ℝ) ^ j) ^ ((finrank ℝ V : ℝ) - finrank ℝ V / 2) =
        √((2 : ℝ) ^ j) ^ finrank ℝ V := by
      rw [sub_half, Real.rpow_div_two_eq_sqrt _ hc.le, Real.rpow_natCast]
    rw [hinv, hhalf, inv_pow, inv_mul_cancel₀ (pow_pos (Real.sqrt_pos.2 hc) _).ne']
  rw [eLpNorm_compSubConstCLM_abs_pow_finrank_smul_dilate ℂ ψ hc.ne' x 2, abs_of_pos hc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]
  linear_combination (eLpNorm ψ 2).toReal * hpow

/-- The pairings `b j x = ⟨T1, ψ_j (· - x)⟩` do not depend on the centre and the cutoff. On every
ball they are given, for the scales up to the radius, by one continuous functional. -/
private theorem exists_symbol_eq_pairingOne {ψ : 𝓢(V, ℂ)} (hψs : tsupport ψ ⊆ ball 0 1)
    (hψ : ∫ x, ψ x = 0) {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K : ℝ≥0} {δ : ℝ}
    (hc : ∀ f, Continuous (B f)) (hB : HasOffDiagKernel B K volume)
    (hK : IsStandardKernel K (finrank ℝ V) C_K δ) :
    ∃ b : ℤ → V → ℂ,
      (∀ {j x x₀ r} {η : 𝓢(V, ℂ)},
        HasCompactSupport η → (∀ u ∈ ball x₀ (2 * r), η u = 1) →
          tsupport (dyadicTranslate ψ j x) ⊆ ball x₀ r →
            b j x = pairingOne B K volume x₀ η (dyadicTranslate ψ j x)) ∧
      ∀ (x₀ : V) {r : ℝ}, 0 < r → ∃ (η : 𝓢(V, ℂ)) (u : 𝓢(V, ℂ) →L[ℂ] ℂ), HasCompactSupport η ∧
        (∀ y ∈ ball x₀ (2 * (3 * r)), η y = 1) ∧
        (∀ g : 𝓢(V, ℂ), tsupport g ⊆ ball x₀ (3 * r) → u g = pairingOne B K volume x₀ η g) ∧
        ∀ j : ℤ, (2 : ℝ) ^ (-j) ≤ r → ∀ x ∈ ball x₀ r,
          b j x = u (dyadicTranslate ψ j x) := by
  have hs := tsupport_dyadicTranslate_subset hψs
  have hμ := (volume : Measure V).addHaar_closedBall_le_mul_ofReal_rpow
  choose η u hηc hη hu using fun (x : V) (r : ℝ) ↦
    hK.exists_cutoff_clm_apply_eq_pairingOne hc (hμ x) r
  obtain ⟨b, hb⟩ : ∃ b : ℤ → V → ℂ, ∀ {j x x₀ r} {η' : 𝓢(V, ℂ)}, HasCompactSupport η' →
      (∀ u ∈ ball x₀ (2 * r), η' u = 1) → tsupport (dyadicTranslate ψ j x) ⊆ ball x₀ r →
        b j x = pairingOne B K volume x₀ η' (dyadicTranslate ψ j x) :=
    ⟨fun j x ↦ pairingOne B K volume x (η x (2 ^ (-j))) (dyadicTranslate ψ j x),
      fun hc' h1 hs' ↦ hB.pairingOne_eq_pairingOne hK hμ (hηc _ _) (hη _ _) (hs _ _) hc' h1 hs'
        (integral_dyadicTranslate hψ _ _)⟩
  refine ⟨b, hb, fun x₀ r hr ↦
    ⟨η x₀ (3 * r), u x₀ (3 * r), hηc x₀ _, hη x₀ _, hu x₀ _, fun j hj x hx ↦ ?_⟩⟩
  have hsx := (hs j x).trans (ball_subset_ball' (ε₂ := 3 * r) (by linarith [mem_ball.1 hx, hr]))
  rw [hu x₀ _ _ hsx]
  exact hb (hηc x₀ _) (hη x₀ _) hsx

/-- **The Carleson condition for a continuous functional.** Let `u` be a continuous linear
functional on the Schwartz functions that satisfies the `BMO` bound with constant `A` on the
functions of integral zero with topological support in `ball x₀ (3 * r)`. Then the functions
`x ↦ u (ψ_j (· - x))` satisfy the Carleson condition on `ball x₀ r`, with a multiple of `A`, for the
scales up to `r`. -/
private theorem exists_sum_setLIntegral_apply_compSubConstCLM_sq_le {ψ : 𝓢(V, ℂ)}
    (hψs : tsupport ψ ⊆ ball 0 1) (hψ : ∫ x, ψ x = 0) :
    ∃ S : ℝ≥0, ∀ {u : 𝓢(V, ℂ) →L[ℂ] ℂ} {A : ℝ≥0} {x₀ : V} {r : ℝ}, 0 < r →
      (∀ g : 𝓢(V, ℂ), tsupport g ⊆ ball x₀ (3 * r) → ∫ x, g x = 0 →
        ‖u g‖ ≤ A * √(3 * r) ^ finrank ℝ V * (eLpNorm g 2).toReal) →
      ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖u (dyadicTranslate ψ j x)‖ₑ ^ 2 ≤
          (S * A : ℝ≥0) ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V) := by
  obtain ⟨C, hC⟩ :=
    ψ.exists_sum_setIntegral_norm_apply_compSubConstCLM_abs_pow_finrank_smul_dilate_two_zpow_sq_le
      ((subset_tsupport ψ).trans (hψs.trans ball_subset_closedBall)) hψ
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, (S : ℝ) ^ 2 = C * 3 ^ finrank ℝ V :=
    ⟨NNReal.sqrt (C * 3 ^ finrank ℝ V), by exact_mod_cast NNReal.sq_sqrt (C * 3 ^ finrank ℝ V)⟩
  refine ⟨S, fun {u A x₀ r} hr hu s hs ↦ ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : 𝓢'(V, ℂ), ∀ g, w g = u g :=
    ⟨toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ u, fun g ↦ by
      rewrite [toPointwiseConvergenceCLM_apply]
      exact congrFun (ContinuousLinearMap.coe_coe u) g⟩
  have hsum := hC (u := w) (A := A * √3 ^ finrank ℝ V) hr (fun g hg hg0 ↦ by
    rw [hw]
    exact (hu g hg hg0).trans_eq (by rw [Real.sqrt_mul (by positivity), mul_pow]; ring)) s hs
  simp only [hw] at hsum
  have hint (j : ℤ) : IntegrableOn (fun x ↦ ‖u (dyadicTranslate ψ j x)‖ ^ 2) (ball x₀ r) :=
    (((u.continuous.comp
      (continuous_dyadicTranslate ψ j)).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  have h3 : (√3 ^ finrank ℝ V) ^ 2 = 3 ^ finrank ℝ V := by
    rw [pow_right_comm, Real.sq_sqrt zero_le_three]
  calc ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖u (dyadicTranslate ψ j x)‖ₑ ^ 2
    _ = ENNReal.ofReal (∑ j ∈ s, ∫ x in ball x₀ r, ‖u (dyadicTranslate ψ j x)‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [MeasureTheory.ofReal_setIntegral_norm_sq_eq (hint j), ENNReal.rpow_two]
    _ ≤ ENNReal.ofReal (((S * A : ℝ≥0) : ℝ) ^ 2 * r ^ finrank ℝ V) := by
      refine ENNReal.ofReal_le_ofReal (hsum.trans_eq ?_)
      rw [NNReal.coe_mul]
      linear_combination (C * A ^ 2 * r ^ finrank ℝ V : ℝ) * h3 -
        (A : ℝ) ^ 2 * r ^ finrank ℝ V * hS
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]

/-- **The dyadic symbol of `T1`.** Let `V` be a real inner product space of dimension `n`, and let
`ψ` be a Schwartz function with topological support in the open unit ball and `∫ ψ = 0`. There is a
constant `C`, depending only on `V` and `ψ`, with the following property. Let the bilinear form `B`
be continuous in the second variable and have the off-diagonal kernel `K`, a standard kernel, and
let `T1 ∈ BMO` with constant `A` (`TauCeti.HasPairingOneBMO`). Then there are continuous functions
`b j`, `j ∈ ℤ`, bounded by `C * A`, with `b j x = ⟨T1, ψ_j (· - x)⟩` for
`ψ_j x = |(2 ^ j) ^ n| * ψ (2 ^ j x)`, that satisfy the Carleson condition
`∑ j ∈ s, ∫_(ball x₀ r) |b j| ^ 2 ≤ (C * A) ^ 2 * r ^ n` for every ball of radius `r > 0` and every
finite set `s` of integers `j` with `2 ^ (-j) ≤ r`. -/
theorem exists_dyadic_symbol_of_hasPairingOneBMO {ψ : 𝓢(V, ℂ)} (hψs : tsupport ψ ⊆ ball 0 1)
    (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K A : ℝ≥0} {δ : ℝ},
      (∀ f, Continuous (B f)) → HasOffDiagKernel B K volume →
      IsStandardKernel K (finrank ℝ V) C_K δ →
      HasPairingOneBMO B K volume A →
      ∃ b : ℤ → V → ℂ, (∀ j, Continuous (b j)) ∧ (∀ j x, ‖b j x‖ ≤ (C * A : ℝ≥0)) ∧
        (∀ (x₀ : V) (r : ℝ), 0 < r → ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
          ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2 ≤
            (C * A : ℝ≥0) ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V)) ∧
        ∀ {j x x₀ r} {η : 𝓢(V, ℂ)},
          letI g : 𝓢(V, ℂ) := (|((2 : ℝ) ^ j) ^ finrank ℝ V| •
            ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x
          HasCompactSupport η → (∀ u ∈ ball x₀ (2 * r), η u = 1) → tsupport g ⊆ ball x₀ r →
            b j x = pairingOne B K volume x₀ η g := by
  obtain ⟨S, hS⟩ := exists_sum_setLIntegral_apply_compSubConstCLM_sq_le hψs hψ
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, (M : ℝ) = (eLpNorm ψ 2).toReal :=
    ⟨_, ENNReal.coe_toNNReal_eq_toReal _⟩
  refine ⟨S + M, fun {B K C_K A δ} hc hB hK hT ↦ ?_⟩
  rw [hasPairingOneBMO_iff] at hT
  obtain ⟨b, hb, hu⟩ := exists_symbol_eq_pairingOne hψs hψ hc hB hK
  have hs := tsupport_dyadicTranslate_subset hψs
  have h2 (j : ℤ) : (0 : ℝ) < 2 ^ (-j) := by positivity
  refine ⟨b, fun j ↦ continuous_iff_continuousAt.2 fun x₀ ↦ ?_, fun j x ↦ ?_,
    fun x₀ r hr s hsr ↦ ?_, hb⟩
  · obtain ⟨_, u, _, _, _, hbu⟩ := hu x₀ (h2 j)
    exact (u.continuous.comp (continuous_dyadicTranslate ψ j)).continuousAt.congr
      (Filter.eventually_of_mem (ball_mem_nhds x₀ (h2 j)) fun x hx ↦ (hbu j le_rfl x hx).symm)
  · obtain ⟨η, u, hη, hη1, hup, hbu⟩ := hu x (h2 j)
    rw [hbu j le_rfl x (mem_ball_self (h2 j)),
      hup _ ((hs j x).trans (ball_subset_ball (by linarith [h2 j])))]
    refine (hT hη (fun v hv ↦ hη1 v (ball_subset_ball (by linarith [h2 j]) hv)) (hs j x)
      (integral_dyadicTranslate hψ j x)).trans ?_
    rw [mul_assoc, sqrt_pow_mul_eLpNorm_dyadicTranslate, ← hM]
    push_cast; linarith [mul_nonneg S.coe_nonneg A.coe_nonneg]
  obtain ⟨η, u, hη, hη1, hup, hbu⟩ := hu x₀ hr
  calc ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2
    _ = ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖u (dyadicTranslate ψ j x)‖ₑ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ setLIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        simp only [hbu j (hsr j hj) x hx]
    _ ≤ (S * A : ℝ≥0) ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V) :=
      hS hr (fun g hg hg0 ↦ by rw [hup g hg]; exact hT hη hη1 hg hg0) s hsr
    _ ≤ _ := by
      gcongr
      exact le_self_add

end TauCeti
