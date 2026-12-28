/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas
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
are proved once for it; the lattice-translated strips of
`TauCeti.Analysis.Complex.VerticalStrip.ShiftedSymbol` are another such set.

## Main declarations

* `TauCeti.eWeightedSupSeminorm S r μ`: the extended weighted sup seminorm `p_{S,r}(μ)` over a set
  `S`, with its extended-seminorm, monotonicity, lower semicontinuity and submultiplicativity API.
* `TauCeti.exists_eWeightedSupSeminorm_ne_top_iff_exists_norm_le`,
  `TauCeti.exists_eWeightedSupSeminorm_add_ne_top`,
  `TauCeti.exists_eWeightedSupSeminorm_mul_ne_top`: finiteness for some exponent is a polynomial
  bound on `S`, and is stable under sums and products.
* `TauCeti.eWeightedSupSeminorm_mul_ne_top`: if `p_{S,s}(μ)` and `p_{S,r-s}(ν)` are finite, so is
  `p_{S,r}(μ ν)`.
* `TauCeti.eVerticalStripSeminorm M r μ`: the extended seminorm `p_{M,r}(μ)`, the weighted sup
  seminorm over the vertical strip.
* `TauCeti.eVerticalStripSeminorm_le_iff`, `TauCeti.eVerticalStripSeminorm_le_ofReal_iff`: a bound
  on `p_{M,r}(μ)` is a pointwise bound on the strip; for the exponent `-k`, `k : ℕ`, it is a
  polynomial bound (`TauCeti.eVerticalStripSeminorm_neg_natCast_le_ofReal_iff`).
* `TauCeti.eVerticalStripSeminorm_mono`: `p_{M,r}` increases with the width and the exponent.
* `TauCeti.eVerticalStripSeminorm_le_of_tendsto`: `p_{M,r}` is lower semicontinuous for pointwise
  convergence.
* `TauCeti.eVerticalStripSeminorm_add_le`, `TauCeti.eVerticalStripSeminorm_const_mul`: `p_{M,r}`
  is an extended seminorm.
* `TauCeti.eVerticalStripSeminorm_mul_le`: `p_{M,r+s}(μν) ≤ p_{M,r}(μ) p_{M,s}(ν)`.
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

/-! ### Weighted suprema over a set -/

section WeightedSup

variable {E F : Type*} [SeminormedAddGroup E] {S S' : Set E} {r r' : ℝ} {z : E}

/-- The extended **weighted sup seminorm** `p_{S,r}(μ) = sup_{z ∈ S} ‖μ z‖ (1 + ‖z‖) ^ r` of a
function `μ : E → F` over a set `S`, with values in `ℝ≥0∞`; the exponent `r` is any real number.
The vertical strip seminorms are the case where `S` is a vertical strip. -/
noncomputable def eWeightedSupSeminorm [Norm F] (S : Set E) (r : ℝ) (μ : E → F) : ℝ≥0∞ :=
  ⨆ z ∈ S, ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r)

section Norm

variable [Norm F] {μ : E → F}

theorem eWeightedSupSeminorm_def (S : Set E) (r : ℝ) (μ : E → F) :
    eWeightedSupSeminorm S r μ = ⨆ z ∈ S, ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) := by
  rw [eWeightedSupSeminorm]

/-- Each point of `S` contributes to the seminorm. -/
theorem ofReal_le_eWeightedSupSeminorm (hz : z ∈ S) :
    ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) ≤ eWeightedSupSeminorm S r μ :=
  le_iSup₂ (f := fun z (_ : z ∈ S) ↦ ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r)) z hz

theorem eWeightedSupSeminorm_le_iff {C : ℝ≥0∞} :
    eWeightedSupSeminorm S r μ ≤ C ↔ ∀ z ∈ S, ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) ≤ C :=
  iSup₂_le_iff

/-- For a real bound `C ≥ 0`, `p_{S,r}(μ) ≤ C` means `‖μ z‖ (1 + ‖z‖) ^ r ≤ C` on `S`. -/
theorem eWeightedSupSeminorm_le_ofReal_iff {C : ℝ} (hC : 0 ≤ C) :
    eWeightedSupSeminorm S r μ ≤ ENNReal.ofReal C ↔ ∀ z ∈ S, ‖μ z‖ * (1 + ‖z‖) ^ r ≤ C := by
  simp only [eWeightedSupSeminorm_le_iff, ENNReal.ofReal_le_ofReal_iff hC]

/-- For a real bound `C ≥ 0` and a natural number `k`, `p_{S,-k}(μ) ≤ C` means the polynomial
bound `‖μ z‖ ≤ C (1 + ‖z‖) ^ k` on `S`. -/
theorem eWeightedSupSeminorm_neg_natCast_le_ofReal_iff {C : ℝ} (hC : 0 ≤ C) {k : ℕ} :
    eWeightedSupSeminorm S (-k) μ ≤ ENNReal.ofReal C ↔
      ∀ z ∈ S, ‖μ z‖ ≤ C * (1 + ‖z‖) ^ k := by
  refine (eWeightedSupSeminorm_le_ofReal_iff hC).trans (forall₂_congr fun z _ ↦ ?_)
  have hw : 0 < 1 + ‖z‖ := by positivity
  rw [Real.rpow_neg hw.le, Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]

/-- A finite seminorm bounds the weighted function pointwise on `S`. -/
theorem norm_mul_rpow_le_toReal_eWeightedSupSeminorm (h : eWeightedSupSeminorm S r μ ≠ ∞)
    (hz : z ∈ S) : ‖μ z‖ * (1 + ‖z‖) ^ r ≤ (eWeightedSupSeminorm S r μ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).1 (ofReal_le_eWeightedSupSeminorm hz)

/-- The seminorm increases with the set and with the exponent. -/
theorem eWeightedSupSeminorm_mono (hS : S ⊆ S') (hr : r ≤ r') :
    eWeightedSupSeminorm S r μ ≤ eWeightedSupSeminorm S' r' μ := by
  refine eWeightedSupSeminorm_le_iff.2 fun z hz ↦
    le_trans ?_ (ofReal_le_eWeightedSupSeminorm (hS hz))
  rcases le_total 0 ‖μ z‖ with h | h
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg z)) hr) h)
  · -- A norm that is not known to be nonnegative contributes `0`.
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (by positivity))]
    exact zero_le

/-- A function has a finite seminorm on `S` for some exponent if and only if it is bounded on `S`
by a multiple of `(1 + ‖z‖) ^ k` for some natural number `k`. -/
theorem exists_eWeightedSupSeminorm_ne_top_iff_exists_norm_le :
    (∃ r : ℝ, eWeightedSupSeminorm S r μ ≠ ∞) ↔
      ∃ C : ℝ, ∃ k : ℕ, ∀ z ∈ S, ‖μ z‖ ≤ C * (1 + ‖z‖) ^ k := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨C, k, hC⟩ ↦ ?_⟩
  · -- A finite seminorm with exponent `r` gives the degree `⌈-r⌉₊`, as `-⌈-r⌉₊ ≤ r`.
    refine ⟨(eWeightedSupSeminorm S r μ).toReal, ⌈-r⌉₊,
      (eWeightedSupSeminorm_neg_natCast_le_ofReal_iff ENNReal.toReal_nonneg).1 ?_⟩
    rw [ENNReal.ofReal_toReal hr]
    exact eWeightedSupSeminorm_mono subset_rfl (neg_le.2 (Nat.le_ceil _))
  · refine ⟨-k, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eWeightedSupSeminorm_neg_natCast_le_ofReal_iff (le_max_right C 0)).2 fun z hz ↦
        (hC z hz).trans (by gcongr; exact le_max_left C 0))⟩

/-- A constant function has seminorm at most `‖c‖` for every nonpositive exponent. -/
theorem eWeightedSupSeminorm_const_le (S : Set E) {r : ℝ} (hr : r ≤ 0) (c : F) :
    eWeightedSupSeminorm S r (fun _ ↦ c) ≤ ENNReal.ofReal ‖c‖ := by
  refine eWeightedSupSeminorm_le_iff.2 fun z _ ↦ ?_
  rcases le_total 0 ‖c‖ with h | h
  · exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right h
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg z)) hr))
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (by positivity))]
    exact zero_le

theorem eWeightedSupSeminorm_smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMul 𝕜 F]
    [NormSMulClass 𝕜 F] (S : Set E) (r : ℝ) (c : 𝕜) (μ : E → F) :
    eWeightedSupSeminorm S r (c • μ) = ‖c‖ₑ * eWeightedSupSeminorm S r μ := by
  simp only [eWeightedSupSeminorm_def, ENNReal.mul_iSup, Pi.smul_apply, norm_smul, mul_assoc]
  refine iSup_congr fun z ↦ iSup_congr fun _ ↦ ?_
  rw [ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

end Norm

section AddGroup

variable [SeminormedAddGroup F] {μ ν : E → F}

/-- **Lower semicontinuity.** If `μ n` converges pointwise to `ν` on `S` and eventually
`p_{S,r}(μ n) ≤ C`, then `p_{S,r}(ν) ≤ C`. -/
theorem eWeightedSupSeminorm_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {μ : α → E → F} (h : ∀ z ∈ S, Tendsto (fun n ↦ μ n z) l (𝓝 (ν z))) {C : ℝ≥0∞}
    (hC : ∀ᶠ n in l, eWeightedSupSeminorm S r (μ n) ≤ C) :
    eWeightedSupSeminorm S r ν ≤ C :=
  eWeightedSupSeminorm_le_iff.2 fun z hz ↦
    le_of_tendsto (ENNReal.tendsto_ofReal ((h z hz).norm.mul_const _))
      (hC.mono fun _ hn ↦ (ofReal_le_eWeightedSupSeminorm hz).trans hn)

@[simp]
theorem eWeightedSupSeminorm_zero (S : Set E) (r : ℝ) :
    eWeightedSupSeminorm S r (0 : E → F) = 0 := by
  simp [eWeightedSupSeminorm_def]

@[simp]
theorem eWeightedSupSeminorm_neg (S : Set E) (r : ℝ) (μ : E → F) :
    eWeightedSupSeminorm S r (-μ) = eWeightedSupSeminorm S r μ := by
  simp [eWeightedSupSeminorm_def]

theorem eWeightedSupSeminorm_add_le (S : Set E) (r : ℝ) (μ ν : E → F) :
    eWeightedSupSeminorm S r (μ + ν) ≤ eWeightedSupSeminorm S r μ + eWeightedSupSeminorm S r ν :=
  eWeightedSupSeminorm_le_iff.2 fun z hz ↦ by
    calc ENNReal.ofReal (‖(μ + ν) z‖ * (1 + ‖z‖) ^ r)
        ≤ ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r + ‖ν z‖ * (1 + ‖z‖) ^ r) :=
          ENNReal.ofReal_le_ofReal (by rw [← add_mul]; gcongr; exact norm_add_le _ _)
      _ ≤ _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add (ofReal_le_eWeightedSupSeminorm hz) (ofReal_le_eWeightedSupSeminorm hz)

/-- If `μ` and `ν` both have a finite seminorm on `S` for some exponent, so does `μ + ν`. -/
theorem exists_eWeightedSupSeminorm_add_ne_top (hμ : ∃ r : ℝ, eWeightedSupSeminorm S r μ ≠ ∞)
    (hν : ∃ r : ℝ, eWeightedSupSeminorm S r ν ≠ ∞) :
    ∃ r : ℝ, eWeightedSupSeminorm S r (μ + ν) ≠ ∞ := by
  obtain ⟨r, hr⟩ := hμ
  obtain ⟨s, hs⟩ := hν
  refine ⟨min r s, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hr, hs⟩) ?_⟩
  exact (eWeightedSupSeminorm_add_le S _ μ ν).trans (add_le_add
    (eWeightedSupSeminorm_mono subset_rfl (min_le_left r s))
    (eWeightedSupSeminorm_mono subset_rfl (min_le_right r s)))

end AddGroup

section Ring

variable [NonUnitalSeminormedRing F] {μ ν : E → F}

/-- **Submultiplicativity.** `p_{S,r+s}(μν) ≤ p_{S,r}(μ) p_{S,s}(ν)`. -/
theorem eWeightedSupSeminorm_mul_le (S : Set E) (r s : ℝ) (μ ν : E → F) :
    eWeightedSupSeminorm S (r + s) (μ * ν) ≤
      eWeightedSupSeminorm S r μ * eWeightedSupSeminorm S s ν :=
  eWeightedSupSeminorm_le_iff.2 fun z hz ↦ by
    have h : ‖(μ * ν) z‖ * (1 + ‖z‖) ^ (r + s) ≤
        (‖μ z‖ * (1 + ‖z‖) ^ r) * (‖ν z‖ * (1 + ‖z‖) ^ s) := by
      rw [Pi.mul_apply, Real.rpow_add (by positivity), mul_mul_mul_comm]
      gcongr
      exact norm_mul_le _ _
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ofReal_le_eWeightedSupSeminorm hz) (ofReal_le_eWeightedSupSeminorm hz)

/-- If `μ` and `ν` both have a finite seminorm on `S` for some exponent, so does `μ ν`. -/
theorem exists_eWeightedSupSeminorm_mul_ne_top (hμ : ∃ r : ℝ, eWeightedSupSeminorm S r μ ≠ ∞)
    (hν : ∃ r : ℝ, eWeightedSupSeminorm S r ν ≠ ∞) :
    ∃ r : ℝ, eWeightedSupSeminorm S r (μ * ν) ≠ ∞ := by
  obtain ⟨r, hr⟩ := hμ
  obtain ⟨s, hs⟩ := hν
  exact ⟨r + s, ne_top_of_le_ne_top (ENNReal.mul_ne_top hr hs)
    (eWeightedSupSeminorm_mul_le S r s μ ν)⟩

/-- If `p_{S,s}(μ)` and `p_{S,r-s}(ν)` are finite, so is `p_{S,r}(μ ν)`. This is the estimate
making rapid symbols an ideal of the moderate ones. -/
theorem eWeightedSupSeminorm_mul_ne_top {s : ℝ} (hμ : eWeightedSupSeminorm S s μ ≠ ∞)
    (hν : eWeightedSupSeminorm S (r - s) ν ≠ ∞) : eWeightedSupSeminorm S r (μ * ν) ≠ ∞ := by
  have h := eWeightedSupSeminorm_mul_le S s (r - s) μ ν
  rw [add_sub_cancel] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hμ hν) h

end Ring

end WeightedSup

/-! ### Vertical strips -/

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
  rw [eVerticalStripSeminorm_def, eWeightedSupSeminorm_le_iff]
  rfl

/-- For a real bound `C ≥ 0`, `p_{M,r}(μ) ≤ C` means `‖μ z‖ (1 + ‖z‖) ^ r ≤ C` on the strip. -/
theorem eVerticalStripSeminorm_le_ofReal_iff {C : ℝ} (hC : 0 ≤ C) :
    eVerticalStripSeminorm M r μ ≤ ENNReal.ofReal C ↔
      ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → ‖μ z‖ * (1 + ‖z‖) ^ r ≤ C := by
  rw [eVerticalStripSeminorm_def, eWeightedSupSeminorm_le_ofReal_iff hC]
  rfl

/-- For a real bound `C ≥ 0` and a natural number `k`, `p_{M,-k}(μ) ≤ C` means the polynomial
bound `‖μ z‖ ≤ C (1 + ‖z‖) ^ k` on the strip. -/
theorem eVerticalStripSeminorm_neg_natCast_le_ofReal_iff {C : ℝ} (hC : 0 ≤ C) {k : ℕ} :
    eVerticalStripSeminorm M (-k) μ ≤ ENNReal.ofReal C ↔
      ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → ‖μ z‖ ≤ C * (1 + ‖z‖) ^ k := by
  rw [eVerticalStripSeminorm_def, eWeightedSupSeminorm_neg_natCast_le_ofReal_iff hC]
  rfl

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
  rw [eVerticalStripSeminorm_def, eVerticalStripSeminorm_def, ← eWeightedSupSeminorm_smul]
  rfl

/-- **Submultiplicativity.** `p_{M,r+s}(μν) ≤ p_{M,r}(μ) p_{M,s}(ν)`. -/
theorem eVerticalStripSeminorm_mul_le (M r s : ℝ) (μ ν : (ι → ℂ) → ℂ) :
    eVerticalStripSeminorm M (r + s) (μ * ν) ≤
      eVerticalStripSeminorm M r μ * eVerticalStripSeminorm M s ν := by
  simpa only [eVerticalStripSeminorm_def] using eWeightedSupSeminorm_mul_le _ r s μ ν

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
