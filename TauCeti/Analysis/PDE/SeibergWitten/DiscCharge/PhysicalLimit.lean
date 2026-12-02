/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Limit
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Limit
import TauCeti.MeasureTheory.Function.VagueCompactness
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The zero sets, framed charges, cutoff currents and defect measures along one subsequence

Consider solutions of the Seiberg–Witten equations at parameters `r k → ∞`, written in a flat
chart `E` of dimension four with an additive Haar measure `μ`: a connection `a = i b k`, the
section `α k` and the off-diagonal component `β k` of the normalized spinor. Taubes's passage
from these solutions to pseudoholomorphic curves takes, along a single subsequence, the limits of
four objects attached to them:

* the zero sets `(α k)⁻¹(0)`, in the sense of Kuratowski (`TauCeti.IsKuratowskiLimit`), with
  limit a closed set `Z`;
* the cutoff currents `Θ k = i F_{b k} + d(χ(|α k|²) τ k)`
  (`TauCeti.SeibergWitten.cutoffCurrent`), as distributions;
* the framed charges of discs, which then form a zero-charge limit with support `Z`
  (`TauCeti.IsZeroChargeLimit`);
* the defect measures `(r k / 4) |1 - |α k|² - |β k|²| μ`
  (`TauCeti.SeibergWitten.defectMeasure`), vaguely, with limit `ν`, which has quadratic lower
  density at the points of `Z`, so that `Z` has locally finite two-dimensional Hausdorff measure.

This file extracts that subsequence
(`TauCeti.SeibergWitten.exists_strictMono_isZeroChargeLimit_and_tendsto_integral_defectMeasure`).
Unlike `TauCeti.SeibergWitten.exists_strictMono_isKuratowskiLimit_and_isZeroChargeLimit`, which
assumes that the currents converge along the whole sequence, it derives their convergence along
the subsequence from a bound on the integrals `∫_K ‖Θ k‖` over compact sets `K`, independent of
`k`, by vague compactness
(`TauCeti.exists_subseq_tendsto_integral_smul_of_iSup_lintegral_ne_top`). For
solutions of the large-parameter equations such a bound is Taubes's `r`-independent mass bound
for the cutoff current (`TauCeti.SeibergWitten.integral_norm_le_of_inner_ιMulti_eq`). The other
inputs are those of the two limit theorems combined here: Taubes's off-zero bound on the vacuum
defect, which puts the complement of `Z` eventually in the vacuum region, and the mass bounds,
coarse bounds and monotonicity of the defect energy, which give the density of `ν`
(`TauCeti.SeibergWitten.`
`exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall`).

## Main results

* `TauCeti.SeibergWitten.exists_strictMono_isZeroChargeLimit_and_tendsto_integral_defectMeasure`:
  along one subsequence the zero sets converge to `Z`, the framing sections form a zero-charge
  limit with support `Z`, the cutoff currents converge as distributions, and the defect measures
  converge vaguely to a locally finite measure with quadratic lower density on `Z`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Lemma 5.2, Proposition 5.6 and Lemma 6.2.
-/

public section

open Complex Filter Set MeasureTheory Metric Module
open scoped Topology ENNReal CompactlySupported

namespace TauCeti.SeibergWitten

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] {χ : ℝ → ℝ}

/-- **The physical limits along one subsequence.** Let `E` be a flat chart of dimension four with
an additive Haar measure `μ`, and let `(b k, α k, β k)` be fields at parameters `r k → ∞`, with
`α k` of class `C²`, `b k` of class `C¹`, and cutoff currents `Θ k` built with a `C¹` cutoff `χ`
vanishing near `0` and equal to one above `σ < 1`. Suppose that:

* for `h k → 0⁺`, Taubes's off-zero bound
  `max (1 - |α k|²) 0 ≤ (C / r k) max (1 - |α k|²) 0 + C / r k + C exp (-c R / h k)` eventually
  holds at every point where `|α k|² ≤ σ`, for every radius `R ≥ c₀ h k` of a ball about that point
  missing the zeros of `α k`;
* the integrals `∫_K ‖Θ k‖ dμ` over each compact set `K` are bounded independently of `k`;
* the defect measures `μ_k = (r k / 4) |1 - |α k|² - |β k|²| μ` of each compact set are bounded
  independently of `k`;
* every point has a neighbourhood `U` and constants `C, C', C₁, K ≥ 0`, `c₀, σ₀ > 0` such that
  eventually, on `U`, the coarse bounds `|α|² ≤ 1 + C / r`, `|β|² ≤ (C / r) w₊ + C / r²` and
  `|∇_a α|² ≤ C r w₊ + C` hold, with `w₊ = max (1 - |α|²) 0`, and at every zero `y ∈ U` of `α k`
  the defect energy `E(σ) = μ_k (closedBall y σ)` satisfies Taubes's differential inequality
  `E(σ) ≤ (σ / 2) (1 + C' σ) (1 + C₁ (r k)^(-1/2)) E'(σ) + K σ⁴` at almost every
  `σ ∈ (c₀ (r k)^(-1/2), σ₀)`.

Then there are a subsequence `φ`, a set `Z` and a locally finite measure `ν` such that along `φ`
the zero sets of `α k` converge to `Z` in the sense of Kuratowski, the framing sections `α k`
form a zero-charge limit with support `Z`, the integrals `∫ g • Θ k dμ` converge for every
continuous compactly supported `g`, and the defect measures converge vaguely to `ν`; every point
has a neighbourhood `V` and constants `c, ρ₀ > 0` with `ν (closedBall y ρ) ≥ c ρ²` for
`y ∈ Z ∩ V` and `0 < ρ ≤ ρ₀`; and `Z` has locally finite two-dimensional Hausdorff measure. -/
theorem exists_strictMono_isZeroChargeLimit_and_tendsto_integral_defectMeasure
    (hE : finrank ℝ E = 4) {μ : Measure E} [μ.IsAddHaarMeasure] {α : ℕ → C(E, ℂ)}
    {b : ℕ → E → E [⋀^Fin 1]→L[ℝ] ℝ} {β : ℕ → E → F} {r h : ℕ → ℝ}
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {σ : ℝ} (hσ : σ < 1) (hχσ : EqOn χ 1 (Ioi σ)) (C c c₀ : ℝ)
    (hc : 0 < c) (hr : Tendsto r atTop atTop) (hh : Tendsto h atTop (𝓝 0))
    (hh₀ : ∀ᶠ k in atTop, 0 < h k)
    (hbound : ∀ᶠ k in atTop, ∀ x, normSq (α k x) ≤ σ → ∀ R, c₀ * h k ≤ R →
      (∀ z ∈ α k ⁻¹' {0}, R ≤ dist x z) → max (1 - normSq (α k x)) 0 ≤
        C / r k * max (1 - normSq (α k x)) 0 + C / r k + C * Real.exp (-(c * R / h k)))
    (hcurrent : ∀ K, IsCompact K → ⨆ k, ∫⁻ y in K, ‖cutoffCurrent χ (b k) (α k) y‖ₑ ∂μ ≠ ∞)
    (hmass : ∀ K, IsCompact K → ⨆ k, defectMeasure μ (r k) (α k) (β k) K ≠ ∞)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, ∃ C C' C₁ K c₀ σ₀ : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ 0 ≤ C₁ ∧ 0 ≤ K ∧
      0 < c₀ ∧ 0 < σ₀ ∧ ∀ᶠ k in atTop,
        (∀ y ∈ U, ‖α k y‖ ^ 2 ≤ 1 + C / r k ∧
          ‖β k y‖ ^ 2 ≤ C / r k * max (1 - ‖α k y‖ ^ 2) 0 + C / r k ^ 2 ∧
          ‖covariantDeriv (b k) (α k) y‖ ^ 2 ≤ C * r k * max (1 - ‖α k y‖ ^ 2) 0 + C) ∧
        ∀ y ∈ α k ⁻¹' {0} ∩ U, ∀ᵐ σ, σ ∈ Ioo (c₀ / √(r k)) σ₀ →
          (defectMeasure μ (r k) (α k) (β k) (closedBall y σ)).toReal ≤
            σ / 2 * (1 + C' * σ) * (1 + C₁ / √(r k)) *
              deriv (fun σ ↦ (defectMeasure μ (r k) (α k) (β k) (closedBall y σ)).toReal) σ +
                K * σ ^ 4) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set E, ∃ ν : Measure E,
      IsKuratowskiLimit atTop (fun k ↦ α (φ k) ⁻¹' {0}) Z ∧ IsZeroChargeLimit atTop (α ∘ φ) Z ∧
      (∀ g : C_c(E, ℝ), ∃ Θ : E [⋀^Fin 2]→L[ℝ] ℝ,
        Tendsto (fun k ↦ ∫ y, g y • cutoffCurrent χ (b (φ k)) (α (φ k)) y ∂μ) atTop (𝓝 Θ)) ∧
      IsLocallyFiniteMeasure ν ∧
      (∀ g : C_c(E, ℝ),
        Tendsto (fun k ↦ ∫ y, g y ∂defectMeasure μ (r (φ k)) (α (φ k)) (β (φ k))) atTop
          (𝓝 (∫ y, g y ∂ν))) ∧
      (∀ x, ∃ V ∈ 𝓝 x, ∃ c > 0, ∃ ρ₀ > 0, ∀ y ∈ Z ∩ V, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
        ENNReal.ofReal (c * ρ ^ 2) ≤ ν (closedBall y ρ)) ∧
      IsLocallyFiniteMeasure (μH[2].restrict Z) := by
  have hΘc (k : ℕ) : Continuous (cutoffCurrent χ (b k) (α k)) :=
    (contDiff_cutoffCurrent (n := 1) (m := 0) (hα k) (hb k) hχ hχ₀ (by norm_num)).continuous
  -- The zero sets converge along a subsequence `φ₁`.
  obtain ⟨φ₁, hφ₁, Z, hZ⟩ := exists_strictMono_isKuratowskiLimit fun k ↦ α k ⁻¹' {0}
  have hφ₁t := hφ₁.tendsto_atTop
  -- Along a further subsequence `φ₂`, the defect measures converge.
  obtain ⟨φ₂, hφ₂, ν, hν, hνlim, hνZ, hH⟩ :=
    exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall hE (μ := μ)
      (α := fun k ↦ α (φ₁ k)) (b := b ∘ φ₁) (β := β ∘ φ₁) (r := r ∘ φ₁) (hr.comp hφ₁t) hZ
      (fun K hK ↦ ne_top_of_le_ne_top (hmass K hK)
        (iSup_comp_le (fun k ↦ defectMeasure μ (r k) (α k) (β k) K) φ₁))
      fun x ↦ by
        obtain ⟨U, hU, C, C', C₁, K, c₀, σ₀, hC, hC', hC₁, hK, hc₀, hσ₀, hev⟩ := hlocal x
        exact ⟨U, hU, C, C', C₁, K, c₀, σ₀, hC, hC', hC₁, hK, hc₀, hσ₀,
          (hφ₁t.eventually hev).mono fun k hk ↦ ⟨fun y hy ↦
            ⟨((hα (φ₁ k)).differentiable (by norm_num)).differentiableAt, hk.1 y hy⟩, hk.2⟩⟩
  -- Along a further subsequence `φ₃`, the cutoff currents converge.
  obtain ⟨φ₃, hφ₃, hΘ⟩ := exists_subseq_tendsto_integral_smul_of_iSup_lintegral_ne_top (μ := μ)
    (f := fun k ↦ cutoffCurrent χ (b (φ₁ (φ₂ k))) (α (φ₁ (φ₂ k))))
    (fun k ↦ (hΘc _).aestronglyMeasurable) fun K hK ↦ ne_top_of_le_ne_top (hcurrent K hK)
      (iSup_comp_le (fun k ↦ ∫⁻ y in K, ‖cutoffCurrent χ (b k) (α k) y‖ₑ ∂μ) (φ₁ ∘ φ₂))
  have hφ₂₃ := (hφ₂.comp hφ₃).tendsto_atTop
  have hφt := (hφ₁.comp (hφ₂.comp hφ₃)).tendsto_atTop
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃), Z, ν, hZ.comp hφ₂₃, ?_, hΘ, hν,
    fun g ↦ (hνlim g).comp hφ₃.tendsto_atTop, hνZ, hH⟩
  -- The framed charges converge, since the currents converge along the subsequence.
  refine isZeroChargeLimit_of_isKuratowskiLimit (μ := μ) (b := b ∘ φ₁ ∘ φ₂ ∘ φ₃)
    (fun k ↦ hα _) (fun k ↦ hb _) hχ hχ₀ hσ hχσ C c c₀ hc (hr.comp hφt) (hh.comp hφt)
    (hφt.eventually hh₀) (hZ.comp hφ₂₃) (hφt.eventually hbound) fun ψ hψ hψc m ↦ ?_
  obtain ⟨Θ, hΘψ⟩ := hΘ ⟨⟨ψ, hψ.continuous⟩, hψc⟩
  refine ⟨Θ m, (((ContinuousAlternatingMap.apply ℝ E ℝ m).continuous.tendsto Θ).comp
    hΘψ).congr fun k ↦ ?_⟩
  -- Evaluation at `m` commutes with the integral.
  have hint : Integrable (fun y ↦ ψ y • cutoffCurrent χ (b (φ₁ (φ₂ (φ₃ k))))
      (α (φ₁ (φ₂ (φ₃ k)))) y) μ :=
    (hψ.continuous.smul (hΘc _)).integrable_of_hasCompactSupport hψc.smul_right
  have :=
    (ContinuousLinearMap.integral_comp_comm (ContinuousAlternatingMap.apply ℝ E ℝ m) hint).symm
  simp only [ContinuousAlternatingMap.apply_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul] at this
  exact this

end TauCeti.SeibergWitten
