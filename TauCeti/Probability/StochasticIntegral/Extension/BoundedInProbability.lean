/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Probability.Process.SimpleProcess.Density
import TauCeti.Probability.Process.SimpleProcess.MapTime
import TauCeti.Probability.Process.SimpleProcess.NormalForm

/-!
# Extensions of the elementary integral are bounded in probability

Let `I` be an extension of the elementary integral against a process `X`
(`TauCeti.IsElementaryIntegralExtension`). The dominated convergence theorem is stated for one
sequence of integrands at a time. This file shows that it is uniform in the integrand, and deduces
that `I` is bounded in probability, uniformly on compacts, on the processes dominated by a fixed
process of its domain.

As a consequence, `X` is a good integrator in the sense of the Bichteler–Dellacherie theorem: for
every time `T` and every bound `c`, the elementary integrals at time `T` of the simple processes
bounded by `c` are bounded in probability. So the elementary integral can be extended, with a
dominated convergence theorem, only if its integrator is a good integrator. Nothing else is assumed:
neither the integrator, nor the filtration, nor the measure is restricted, and the domain of the
extension may be as small as the definition allows.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.tendsto_iSup_measure_le_iSup_eNorm`: the **dominated
  convergence theorem, uniformly in the integrand**. If `r n → 0` pointwise and `r n` is dominated
  by a process of the domain, then `P (sup_{t ≤ T} ‖I V t‖ ≥ ε) → 0`, uniformly in the processes `V`
  of the domain with `‖V‖ ≤ r n`.
* `TauCeti.IsElementaryIntegralExtension.exists_forall_measure_le_iSup_eNorm_le`: the integrals of
  the processes dominated by a process of the domain are bounded in probability, uniformly on
  compacts.
* `TauCeti.IsElementaryIntegralExtension.exists_forall_measure_le_iSup_eNorm_integral_le`,
  `TauCeti.IsElementaryIntegralExtension.isBoundedInProbabilityAlong_integral`: the elementary
  integrals of the simple processes bounded by `c` are bounded in probability, uniformly on compacts
  and at each time.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).

## Provenance

That an extension makes its integrator a good integrator is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: `BrownianMotion/BichtelerDellacherie/Corollaries.lean`. The argument by rescaled integrands
is the same. There the domain of the extension is assumed to contain a process which dominates the
unit ball. The uniform statements, and the proofs here, were written for this file.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology TauCeti.SimpleProcess

namespace TauCeti.IsElementaryIntegralExtension

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)}
  {Φ : ι → Ω → E}

/-- **Dominated convergence, uniformly in the integrand.** Let `r n` be bounds which converge to `0`
pointwise and are dominated by the norm of a process `Φ` of the domain. Then
`P (sup_{t ≤ T} ‖I V t‖ ≥ ε)` tends to `0`, uniformly in the processes `V` of the domain with
`‖V‖ ≤ r n`. -/
theorem tendsto_iSup_measure_le_iSup_eNorm (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hΦ : Φ ∈ S) {r : ℕ → ι → Ω → ℝ} (hr : ∀ n t ω, r n t ω ≤ ‖Φ t ω‖)
    (hr_lim : ∀ t ω, Tendsto (r · t ω) atTop (𝓝 0)) (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n ↦ ⨆ V ∈ {V ∈ S | ∀ t ω, ‖V t ω‖ ≤ r n t ω},
      P {ω | ε ≤ ⨆ t ≤ T, ‖I V t ω‖ₑ}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  -- at each rank, choose an integrand which violates the bound `δ` if there is one
  have h_choice (n : ℕ) : ∃ W ∈ S, (∀ t ω, ‖W t ω‖ ≤ max (r n t ω) 0) ∧
      (P {ω | ε ≤ ⨆ t ≤ T, ‖I W t ω‖ₑ} ≤ δ → ∀ V ∈ {V ∈ S | ∀ t ω, ‖V t ω‖ ≤ r n t ω},
        P {ω | ε ≤ ⨆ t ≤ T, ‖I V t ω‖ₑ} ≤ δ) := by
    by_cases h : ∃ V ∈ {V ∈ S | ∀ t ω, ‖V t ω‖ ≤ r n t ω}, δ < P {ω | ε ≤ ⨆ t ≤ T, ‖I V t ω‖ₑ}
    · obtain ⟨V, hV, hVδ⟩ := h
      exact ⟨V, hV.1, fun t ω ↦ (hV.2 t ω).trans (le_max_left _ _), fun h ↦ absurd h hVδ.not_ge⟩
    · exact ⟨0, hI.zero_mem, by simp, fun _ V hV ↦ not_lt.1 fun hVδ ↦ h ⟨V, hV, hVδ⟩⟩
  choose W hWS hWr hW using h_choice
  have hW_lim (t : ι) (ω : Ω) : Tendsto (W · t ω) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ hWr n t ω)
      (by simpa using (hr_lim t ω).max (tendsto_const_nhds (x := 0)))
  have h_ucp := (hI.tendstoUcp (V := 0) hWS hΦ
    (fun n t ω ↦ (hWr n t ω).trans (max_le (hr n t ω) (norm_nonneg _))) hW_lim).congr_right hI.zero
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (tendstoUcp_iff.1 h_ucp T ε hε) δ hδ] with n hn
  exact iSup₂_le (hW n (by simpa using hn))

/-- **The integral is bounded in probability, uniformly on compacts**, on the processes dominated by
a process `Φ` of the domain: for every time `T` and every `ε > 0`, some constant `C` satisfies
`P (sup_{t ≤ T} ‖I V t‖ ≥ C) ≤ ε` for all `V` in the domain with `‖V‖ ≤ ‖Φ‖`. -/
theorem exists_forall_measure_le_iSup_eNorm_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hΦ : Φ ∈ S) (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ V ∈ S, (∀ t ω, ‖V t ω‖ ≤ ‖Φ t ω‖) → P {ω | C ≤ ⨆ t ≤ T, ‖I V t ω‖ₑ} ≤ ε := by
  -- apply the uniform dominated convergence theorem to the processes `(n + 1)⁻¹ V`
  have h_lim := hI.tendsto_iSup_measure_le_iSup_eNorm hΦ
    (r := fun n t ω ↦ ((n : ℝ) + 1)⁻¹ * ‖Φ t ω‖)
    (fun n t ω ↦ mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp)))
    (fun t ω ↦ by simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)).mul_const ‖Φ t ω‖)
    T one_pos
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h_lim ε hε).exists
  refine ⟨n + 1, fun V hV hVΦ ↦ le_trans (measure_mono_ae ?_) ((le_iSup₂_of_le
    (((n : ℝ) + 1)⁻¹ • V) ⟨hI.smul_mem _ hV, fun t ω ↦ ?_⟩ le_rfl).trans hn)⟩
  · filter_upwards [hI.smul ((n : ℝ) + 1)⁻¹ hV] with ω hω (h : _ ≤ _)
    have hc : ‖((n : ℝ) + 1)⁻¹‖ₑ = ((n + 1 : ℝ≥0) : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.coe_inv (by positivity), eNorm_eq_nnNorm]
      congr 1
      ext
      simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
    change 1 ≤ _
    simp only [hω, Pi.smul_apply, eNorm_smul, ← ENNReal.mul_iSup, hc]
    calc (1 : ℝ≥0∞) = ((n + 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * (n + 1 : ℝ≥0) :=
          (ENNReal.inv_mul_cancel (by positivity) ENNReal.coe_ne_top).symm
      _ ≤ _ := by gcongr
  · rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hVΦ t ω

/-- **An extension of the elementary integral exists only against good integrators**, uniformly on
compacts: if the elementary integral against `X` has an extension, then for every bound `c`, every
time `T` and every `ε > 0`, some constant `C` satisfies `P (sup_{t ≤ T} ‖(V ●[B] X) t‖ ≥ C) ≤ ε`
for all simple processes `V` bounded by `c`. -/
theorem exists_forall_measure_le_iSup_eNorm_integral_le
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (c : ℝ) (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ V : SimpleProcess E 𝓕, (∀ t ω, ‖V t ω‖ ≤ c) →
      P {ω | C ≤ ⨆ t ≤ T, ‖(V ●[B] X) t ω‖ₑ} ≤ ε := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, fun V _ ↦ ?_⟩
    have hV : (V ●[B] X) = 0 := by
      rw [SimpleProcess.integral_congr_coe (W := (0 : SimpleProcess E 𝓕)) (Subsingleton.elim _ _),
        SimpleProcess.integral_zero_left]
    simp [hV]
  obtain ⟨e, he⟩ := exists_norm_eq E (le_max_left 0 c)
  obtain ⟨W, hW⟩ := 𝓕.exists_simpleProcess_eq_indicator_Iic_prod_univ T e
  obtain ⟨C, hC⟩ := hI.exists_forall_measure_le_iSup_eNorm_le (hI.mem_simple W) T hε
  refine ⟨C, fun V hV ↦ ?_⟩
  -- up to time `T`, the elementary integral is that of `V` with its intervals truncated at `T`
  have hφ : Monotone (min · T) := fun _ _ h ↦ min_le_min_right T h
  have hφ_le ⦃s t : ι⦄ (h : min s T < min t T) : s ≤ min s T := by
    rcases le_total s T with hs | hs
    · simp [hs]
    · exact absurd h (by simp [hs])
  set V' : SimpleProcess E 𝓕 := V.mapTime (min · T) hφ
  have hV'W (t : ι) (ω : Ω) : ‖V' t ω‖ ≤ ‖W t ω‖ := by
    rw [show W t ω = Function.uncurry ⇑W (t, ω) from rfl, hW]
    rcases le_or_gt t T with ht | ht
    · simpa [ht, he] using Or.inr (V.norm_mapTime_apply_le hφ hφ_le (hV · ω) t)
    · have : V' t ω = 0 := by
        rw [V.mapTime_apply_of_ne_bot hφ hφ_le (bot_le.trans_lt ht).ne']
        exact Finset.sum_eq_zero fun p _ ↦ indicator_of_notMem
          (fun h ↦ (h.2.trans (min_le_right _ _)).not_gt ht) _
      simp [this]
  refine le_trans (measure_mono_ae ?_) (hC V' (hI.mem_simple V') hV'W)
  filter_upwards [hI.simple V'] with ω hω (h : _ ≤ _)
  refine h.trans (iSup₂_mono fun t ht ↦ le_of_eq ?_)
  rw [hω t, V.integral_mapTime_apply hφ hφ_le, SimpleProcess.integral_apply]
  simp only [min_assoc, min_eq_right ht]

/-- **An extension of the elementary integral exists only against good integrators**: if the
elementary integral against `X` has an extension, then at every time `t` the elementary integrals
`(V ●[B] X) t` of the simple processes `V` bounded by `c` are bounded in probability, uniformly in
`V`. -/
theorem isBoundedInProbabilityAlong_integral (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (c : ℝ) (t : ι) :
    IsBoundedInProbabilityAlong (fun _ : {V : SimpleProcess E 𝓕 // ∀ s ω, ‖V s ω‖ ≤ c} ↦ P)
      (fun V ↦ (V.val ●[B] X) t) ⊤ := by
  refine isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ :=
    hI.exists_forall_measure_le_iSup_eNorm_integral_le c t (ENNReal.ofReal_pos.2 hε)
  refine ⟨C + 1, by positivity, eventually_top.2 fun V ↦
    ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono fun ω hω ↦ ?_).trans (hC V V.property))⟩
  refine le_iSup₂_of_le (f := fun s (_ : s ≤ t) ↦ ‖(V.val ●[B] X) s ω‖ₑ) t le_rfl ?_
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
  exact (le_add_of_nonneg_right zero_le_one).trans hω.le

end TauCeti.IsElementaryIntegralExtension
