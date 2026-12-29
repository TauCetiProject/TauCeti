/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.ENNReal.Real
public import TauCeti.Analysis.Asymptotics.RapidDecay
public import TauCeti.Analysis.MvPolynomial.L1Norm
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Weighted sup seminorms over a set

For a set `S` in a seminormed group `E`, a function `μ : E → F` and a real exponent `r`, the
*weighted sup seminorm*

  `p_{S,r}(μ) = sup_{z ∈ S} ‖μ z‖ (1 + ‖z‖) ^ r`

takes values in `ℝ≥0∞`, so it is defined for every function. Its finiteness expresses growth and
decay of `μ` on `S` with respect to the height `1 + ‖z‖`: it is finite for some exponent exactly
when `μ` has moderate growth on `S` (`TauCeti.HasModerateGrowth`), and for every exponent exactly
when `μ` has rapid decay on `S` (`TauCeti.HasRapidDecay`).

The vertical strip seminorms of `TauCeti.Analysis.Complex.VerticalStrip.Seminorm` and the seminorms
over lattice-translated strips of `TauCeti.Analysis.Complex.VerticalStrip.ShiftedSymbol` are the
cases where `S` is such a strip.

## Main declarations

* `TauCeti.eWeightedSupSeminorm S r μ`: the extended weighted sup seminorm `p_{S,r}(μ)`.
* `TauCeti.eWeightedSupSeminorm_le_iff`, `TauCeti.eWeightedSupSeminorm_le_ofReal_iff`: a bound on
  `p_{S,r}(μ)` is a pointwise bound on `S`.
* `TauCeti.eWeightedSupSeminorm_mono`: `p_{S,r}` increases with the set and the exponent.
* `TauCeti.exists_eWeightedSupSeminorm_ne_top_iff_exists_norm_le`,
  `TauCeti.exists_eWeightedSupSeminorm_ne_top_iff_hasModerateGrowth`: finiteness for some exponent
  is a polynomial bound on `S`, that is, moderate growth on `S` for the height `1 + ‖z‖`.
* `TauCeti.forall_eWeightedSupSeminorm_ne_top_iff_hasRapidDecay`: finiteness for every exponent is
  rapid decay on `S` for the height `1 + ‖z‖`.
* `TauCeti.eWeightedSupSeminorm_le_of_tendsto`: `p_{S,r}` is lower semicontinuous for pointwise
  convergence on `S`.
* `TauCeti.eWeightedSupSeminorm_add_le`, `TauCeti.eWeightedSupSeminorm_smul`,
  `TauCeti.eWeightedSupSeminorm_mul_le`: `p_{S,r}` is an extended seminorm, and is submultiplicative
  when the exponents add.
* `MvPolynomial.eWeightedSupSeminorm_eval_le`: a polynomial `p` on `ι → ℂ` has seminorm at most
  `‖p‖₁` with the exponent `-deg p`, on every set.
-/

public section

open Filter Topology

open scoped ENNReal

namespace TauCeti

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

/-- A function has a finite seminorm on `S` for some exponent if and only if its restriction to `S`
has moderate growth with respect to the height `1 + ‖z‖`. -/
theorem exists_eWeightedSupSeminorm_ne_top_iff_hasModerateGrowth :
    (∃ r : ℝ, eWeightedSupSeminorm S r μ ≠ ∞) ↔
      HasModerateGrowth (fun z : S ↦ 1 + ‖(z : E)‖) (S.domRestrict μ) := by
  rw [exists_eWeightedSupSeminorm_ne_top_iff_exists_norm_le,
    HasModerateGrowth.iff_nat fun z ↦ le_add_of_nonneg_right (norm_nonneg _)]
  simp only [Subtype.forall, Set.domRestrict_apply]

/-- A function has a finite seminorm on `S` for every exponent if and only if its restriction to
`S` has rapid decay with respect to the height `1 + ‖z‖`. -/
theorem forall_eWeightedSupSeminorm_ne_top_iff_hasRapidDecay :
    (∀ r : ℝ, eWeightedSupSeminorm S r μ ≠ ∞) ↔
      HasRapidDecay (fun z : S ↦ 1 + ‖(z : E)‖) (S.domRestrict μ) := by
  rw [hasRapidDecay_iff]
  refine ⟨fun h k ↦ ⟨(eWeightedSupSeminorm S k μ).toReal, fun z ↦ ?_⟩, fun h r ↦ ?_⟩
  · rw [mul_comm, ← Real.rpow_natCast]
    exact norm_mul_rpow_le_toReal_eWeightedSupSeminorm (h k) z.property
  · -- The real exponent `r` is dominated by the natural exponent `⌈r⌉₊`.
    obtain ⟨C, hC⟩ := h ⌈r⌉₊
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
      ((eWeightedSupSeminorm_mono subset_rfl (Nat.le_ceil r)).trans
        (eWeightedSupSeminorm_le_iff.2 fun z hz ↦ ENNReal.ofReal_le_ofReal ?_))
    rw [mul_comm, Real.rpow_natCast]
    exact hC ⟨z, hz⟩

theorem eWeightedSupSeminorm_smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMul 𝕜 F]
    [NormSMulClass 𝕜 F] (S : Set E) (r : ℝ) (c : 𝕜) (μ : E → F) :
    eWeightedSupSeminorm S r (c • μ) = ‖c‖ₑ * eWeightedSupSeminorm S r μ := by
  simp only [eWeightedSupSeminorm_def, ENNReal.mul_iSup, Pi.smul_apply, norm_smul, mul_assoc]
  refine iSup_congr fun z ↦ iSup_congr fun _ ↦ ?_
  rw [ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

end Norm

section AddGroup

variable [SeminormedAddGroup F] {ν : E → F}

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

end AddGroup

section Ring

variable [NonUnitalSeminormedRing F]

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

end Ring

end TauCeti

namespace MvPolynomial

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- A polynomial `p` has weighted sup seminorm at most `‖p‖₁` with the exponent `-deg p`, on
every set, in particular on every vertical strip: `‖p z‖ ≤ ‖p‖₁ (1 + ‖z‖) ^ deg p` everywhere. -/
theorem eWeightedSupSeminorm_eval_le (p : MvPolynomial ι ℂ) (S : Set (ι → ℂ)) :
    eWeightedSupSeminorm S (-p.totalDegree) (fun z ↦ eval z p) ≤ ENNReal.ofReal p.l1Norm :=
  (eWeightedSupSeminorm_neg_natCast_le_ofReal_iff p.l1Norm_nonneg).2 fun z _ ↦
    p.norm_eval_le_l1Norm_mul_one_add_norm_pow z

end MvPolynomial
