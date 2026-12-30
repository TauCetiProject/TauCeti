/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import TauCeti.Analysis.Asymptotics.WeightedSup
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Weighted seminorms on vertical strips

For `μ : (ι → ℂ) → ℂ`, a width `M` and a real exponent `r`, the *vertical strip seminorm*

  `p_{M,r}(μ) = sup_{‖Re z‖ ≤ M} ‖μ z‖ (1 + ‖z‖) ^ r`

is the supremum over the vertical strip `{z | ‖Re z‖ ≤ M}`, where `Re z = (Re zᵢ)ᵢ` and both
norms are sup norms. It takes values in `ℝ≥0∞`, so it is defined for every function: an
arbitrary function, even an entire one, may have an infinite seminorm.

These are the seminorms of the spectral symbols of Beuzart-Plessis, Liu, Zhang and Zhu on the
complexified Cartan dual of a real reductive group, for the trivial real-form involution. An entire
function `μ` is a *moderate* symbol when for every `M` some `p_{M,r}(μ)` is finite, and a *rapid*
symbol when every `p_{M,r}(μ)` is finite. Polynomial difference operators widen the strip by a
bounded amount and shift the exponent, which is why the seminorm is defined for every width and
every real exponent before any finiteness is imposed.

Apart from the translation and pullback estimates, the properties of `p_{M,r}` hold for the
weighted supremum `p_{S,r}(μ) = sup_{z ∈ S} ‖μ z‖ (1 + ‖z‖) ^ r` over an arbitrary set `S`, and
are proved once for it in `TauCeti.Analysis.Asymptotics.WeightedSup`; the lattice-translated strips
of `TauCeti.Analysis.Complex.VerticalStrip.ShiftedSymbol` are another such set.

## Main declarations

* `TauCeti.eVerticalStripSeminorm M r μ`: the extended seminorm `p_{M,r}(μ)`, the weighted sup
  seminorm `TauCeti.eWeightedSupSeminorm` over the vertical strip.
* `TauCeti.eVerticalStripSeminorm_le_iff`, `TauCeti.eVerticalStripSeminorm_le_ofReal_iff`: a bound
  on `p_{M,r}(μ)` is a pointwise bound on the strip.
* `TauCeti.eVerticalStripSeminorm_mono`: `p_{M,r}` increases with the width and the exponent.
* `TauCeti.eVerticalStripSeminorm_le_of_tendsto`: `p_{M,r}` is lower semicontinuous for pointwise
  convergence.
* `TauCeti.eVerticalStripSeminorm_add_le`, `TauCeti.eVerticalStripSeminorm_const_mul`: `p_{M,r}`
  is an extended seminorm.
* `TauCeti.norm_re_add_le_and_rpow_le_mul`, `TauCeti.eVerticalStripSeminorm_comp_add_le`:
  translating by `a` widens the strip by `‖Re a‖` and costs the factor `(1 + ‖a‖) ^ |r|`.
* `TauCeti.eVerticalStripSeminorm_comp_le`: pulling back along a map that sends strips into
  strips and keeps `1 + ‖z‖` comparable costs only a constant factor.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.1, Definition 2.3,
  and §2.4.
-/

public section

open Filter Topology

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The extended **vertical strip seminorm** `p_{M,r}(μ) = sup_{‖Re z‖ ≤ M} ‖μ z‖ (1 + ‖z‖) ^ r`
of a function `μ : (ι → ℂ) → ℂ`, with values in `ℝ≥0∞`: the weighted sup seminorm
`TauCeti.eWeightedSupSeminorm` over the vertical strip. Here `Re z = (Re zᵢ)ᵢ`, both norms are
sup norms, and the exponent `r` is any real number. -/
noncomputable def eVerticalStripSeminorm (M r : ℝ) (μ : (ι → ℂ) → ℂ) : ℝ≥0∞ :=
  eWeightedSupSeminorm {z | ‖fun i ↦ (z i).re‖ ≤ M} r μ

variable {M M' r r' : ℝ} {μ ν : (ι → ℂ) → ℂ}

theorem eVerticalStripSeminorm_def (M r : ℝ) (μ : (ι → ℂ) → ℂ) :
    eVerticalStripSeminorm M r μ = eWeightedSupSeminorm {z | ‖fun i ↦ (z i).re‖ ≤ M} r μ := by
  rw [eVerticalStripSeminorm]

/-- Each point of the strip contributes to the seminorm. -/
theorem ofReal_le_eVerticalStripSeminorm {z : ι → ℂ} (hz : ‖fun i ↦ (z i).re‖ ≤ M) :
    ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) ≤ eVerticalStripSeminorm M r μ :=
  eVerticalStripSeminorm_def M r μ ▸ ofReal_le_eWeightedSupSeminorm hz

theorem eVerticalStripSeminorm_le_iff {C : ℝ≥0∞} :
    eVerticalStripSeminorm M r μ ≤ C ↔
      ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) ≤ C := by
  simp only [eVerticalStripSeminorm_def, eWeightedSupSeminorm_le_iff, Set.mem_ofPred_eq]

/-- For a real bound `C ≥ 0`, `p_{M,r}(μ) ≤ C` means `‖μ z‖ (1 + ‖z‖) ^ r ≤ C` on the strip. -/
theorem eVerticalStripSeminorm_le_ofReal_iff {C : ℝ} (hC : 0 ≤ C) :
    eVerticalStripSeminorm M r μ ≤ ENNReal.ofReal C ↔
      ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → ‖μ z‖ * (1 + ‖z‖) ^ r ≤ C := by
  simp only [eVerticalStripSeminorm_def, eWeightedSupSeminorm_le_ofReal_iff hC,
    Set.mem_ofPred_eq]

/-- A finite seminorm bounds the weighted function pointwise on the strip. -/
theorem norm_mul_rpow_le_toReal_eVerticalStripSeminorm (h : eVerticalStripSeminorm M r μ ≠ ∞)
    {z : ι → ℂ} (hz : ‖fun i ↦ (z i).re‖ ≤ M) :
    ‖μ z‖ * (1 + ‖z‖) ^ r ≤ (eVerticalStripSeminorm M r μ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).1 (ofReal_le_eVerticalStripSeminorm hz)

/-- The seminorm increases with the width of the strip and with the exponent. -/
theorem eVerticalStripSeminorm_mono (hM : M ≤ M') (hr : r ≤ r') :
    eVerticalStripSeminorm M r μ ≤ eVerticalStripSeminorm M' r' μ := by
  simpa only [eVerticalStripSeminorm_def] using
    eWeightedSupSeminorm_mono (Set.ofPred_subset_ofPred.2 fun _ hz ↦ hz.trans hM) hr

/-- **Lower semicontinuity.** If `μ n` converges pointwise to `ν` on the strip and eventually
`p_{M,r}(μ n) ≤ C`, then `p_{M,r}(ν) ≤ C`. -/
theorem eVerticalStripSeminorm_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {μ : α → (ι → ℂ) → ℂ}
    (h : ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → Tendsto (fun n ↦ μ n z) l (𝓝 (ν z)))
    {C : ℝ≥0∞} (hC : ∀ᶠ n in l, eVerticalStripSeminorm M r (μ n) ≤ C) :
    eVerticalStripSeminorm M r ν ≤ C := by
  simp only [eVerticalStripSeminorm_def] at hC ⊢
  exact eWeightedSupSeminorm_le_of_tendsto h hC

@[simp]
theorem eVerticalStripSeminorm_zero (M r : ℝ) :
    eVerticalStripSeminorm M r (0 : (ι → ℂ) → ℂ) = 0 := by
  simp [eVerticalStripSeminorm_def]

@[simp]
theorem eVerticalStripSeminorm_neg (M r : ℝ) (μ : (ι → ℂ) → ℂ) :
    eVerticalStripSeminorm M r (-μ) = eVerticalStripSeminorm M r μ := by
  simp [eVerticalStripSeminorm_def]

theorem eVerticalStripSeminorm_add_le (M r : ℝ) (μ ν : (ι → ℂ) → ℂ) :
    eVerticalStripSeminorm M r (μ + ν) ≤
      eVerticalStripSeminorm M r μ + eVerticalStripSeminorm M r ν := by
  simpa only [eVerticalStripSeminorm_def] using eWeightedSupSeminorm_add_le _ r μ ν

theorem eVerticalStripSeminorm_const_mul (M r : ℝ) (c : ℂ) (μ : (ι → ℂ) → ℂ) :
    eVerticalStripSeminorm M r (fun z ↦ c * μ z) = ‖c‖ₑ * eVerticalStripSeminorm M r μ := by
  have hc : (fun z ↦ c * μ z) = c • μ := funext fun _ ↦ (smul_eq_mul ..).symm
  rw [hc, eVerticalStripSeminorm_def, eVerticalStripSeminorm_def, eWeightedSupSeminorm_smul]

/-- Translating a point `z` of the strip of width `M` by `a` lands in the strip of width
`M + ‖Re a‖`, and changes the weight `(1 + ‖z‖) ^ r` by at most the factor `(1 + ‖a‖) ^ |r|`. -/
theorem norm_re_add_le_and_rpow_le_mul {z : ι → ℂ} (hz : ‖fun i ↦ (z i).re‖ ≤ M) (a : ι → ℂ)
    (r : ℝ) :
    ‖fun i ↦ ((z + a) i).re‖ ≤ M + ‖fun i ↦ (a i).re‖ ∧
      (1 + ‖z‖) ^ r ≤ (1 + ‖a‖) ^ |r| * (1 + ‖z + a‖) ^ r := by
  refine ⟨?_, ?_⟩
  · have h := norm_add_le (fun i ↦ (z i).re) (fun i ↦ (a i).re)
    simp only [Pi.add_apply, Complex.add_re]
    exact h.trans (by gcongr)
  · -- Peetre's inequality moves the weight from `z` to `z + a`.
    simpa [norm_neg] using one_add_norm_add_rpow_le_mul r (-a) (z + a)

/-- **Pullback.** Let `f` map the strip of width `M` into the strip of width `M'`, and let the
weights `1 + ‖z‖` and `1 + ‖f z‖` agree up to a factor `K` on the strip of width `M`, in both
directions. Then `p_{M,r}(μ ∘ f) ≤ K ^ |r| p_{M',r}(μ)` for every real exponent `r`. -/
theorem eVerticalStripSeminorm_comp_le {κ : Type*} [Fintype κ] {f : (ι → ℂ) → κ → ℂ} {K : ℝ}
    (hf : ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → ‖fun k ↦ (f z k).re‖ ≤ M')
    (hK : ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → 1 + ‖z‖ ≤ K * (1 + ‖f z‖))
    (hK' : ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → 1 + ‖f z‖ ≤ K * (1 + ‖z‖))
    (r : ℝ) (μ : (κ → ℂ) → ℂ) :
    eVerticalStripSeminorm M r (fun z ↦ μ (f z)) ≤
      ENNReal.ofReal (K ^ |r|) * eVerticalStripSeminorm M' r μ :=
  eVerticalStripSeminorm_le_iff.2 fun z hz ↦ by
    have h0 : 0 < 1 + ‖z‖ := by positivity
    have h1 : 0 < 1 + ‖f z‖ := by positivity
    have hK0 : 0 < K := by nlinarith [hK z hz]
    -- The weight at `z` is at most `K ^ |r|` times the weight at `f z`, whatever the sign of `r`.
    have hw : (1 + ‖z‖) ^ r ≤ K ^ |r| * (1 + ‖f z‖) ^ r := by
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr, ← Real.mul_rpow hK0.le h1.le]
        exact Real.rpow_le_rpow h0.le (hK z hz) hr
      · simpa [abs_of_nonpos hr] using
          Real.rpow_neg_le_mul_rpow_neg h1 hK0.le (neg_nonneg.2 hr) (hK' z hz)
    calc ENNReal.ofReal (‖μ (f z)‖ * (1 + ‖z‖) ^ r)
        ≤ ENNReal.ofReal (K ^ |r| * (‖μ (f z)‖ * (1 + ‖f z‖) ^ r)) :=
          ENNReal.ofReal_le_ofReal (by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact ofReal_le_eVerticalStripSeminorm (hf z hz)

/-- **Translation.** Translating by `a` widens the strip by `‖Re a‖` and costs the factor
`(1 + ‖a‖) ^ |r|`: `p_{M,r}(μ(· + a)) ≤ (1 + ‖a‖) ^ |r| p_{M + ‖Re a‖, r}(μ)`. A purely imaginary
`a` does not widen the strip. -/
theorem eVerticalStripSeminorm_comp_add_le (M r : ℝ) (μ : (ι → ℂ) → ℂ) (a : ι → ℂ) :
    eVerticalStripSeminorm M r (fun z ↦ μ (z + a)) ≤
      ENNReal.ofReal ((1 + ‖a‖) ^ |r|) *
        eVerticalStripSeminorm (M + ‖fun i ↦ (a i).re‖) r μ :=
  eVerticalStripSeminorm_comp_le (fun z hz ↦ (norm_re_add_le_and_rpow_le_mul hz a r).1)
    (fun z _ ↦ by nlinarith [norm_le_add_norm_add z a, norm_nonneg a, norm_nonneg (z + a)])
    (fun z _ ↦ by nlinarith [norm_add_le z a, norm_nonneg a, norm_nonneg z]) r μ

end TauCeti
