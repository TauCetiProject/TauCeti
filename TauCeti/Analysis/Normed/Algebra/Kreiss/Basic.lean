/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.Normed.Algebra.Resolvent

/-!
# The Kreiss constant and the power bound

For an element `a` of a complex normed algebra `A`, the *Kreiss constant* is

`𝒦(a) = sup_{|z| > 1} (|z| - 1) ‖(z1 - a)⁻¹‖`,

with the value `⊤` as soon as a point of the spectrum lies in `|z| > 1`
(`TauCeti.kreissConstant`), and the *power bound* is `sup_k ‖aᵏ‖` (`TauCeti.powerBound`). Both
take values in `ℝ≥0∞`, since either may be infinite. A finite Kreiss constant `C` is the same as
the *Kreiss resolvent condition*: every `z` with `|z| > 1` lies in the resolvent set and
`‖(z1 - a)⁻¹‖ ≤ C / (|z| - 1)` (`TauCeti.kreissConstant_le_coe_iff`).

The Kreiss matrix theorem compares the two constants. Its easy half,
`𝒦(a) ≤ sup_k ‖aᵏ‖` (`TauCeti.kreissConstant_le_powerBound`), holds in every complex Banach
algebra: when the powers are bounded by `C`, the Neumann series `∑ z⁻⁽ᵏ⁺¹⁾ aᵏ` converges for
`|z| > 1` to the resolvent, and its norm is at most `C / (|z| - 1)`. The hard half, a bound of the
power bound by `e N 𝒦(a)` for operators on a space of dimension `N`
(`TauCeti.powerBound_le_exp_one_mul_finrank_mul_kreissConstant`), fails in infinite dimension; in a
general Banach algebra the Kreiss condition does not bound the powers.

At a spectral point the resolvent `Ring.inverse (z1 - a)` is the junk value `0`; giving such a
point the value `⊤` instead makes the Kreiss constant infinite exactly when the resolvent
condition fails, in agreement with the limit of `(|z| - 1) ‖(z1 - a)⁻¹‖` near a spectral point
outside the closed unit disc. The supremum is over the open exterior `|z| > 1`: for `a = 1` the
point `z = 1` is spectral, and over `|z| ≥ 1` the constant would be `⊤` although the powers of `1`
are bounded. In fact `𝒦(1) = 1 = sup_k ‖1ᵏ‖` in a normed algebra with `‖1‖ = 1`
(`TauCeti.kreissConstant_one`, `TauCeti.powerBound_one`).

## Main definitions

* `TauCeti.kreissConstant a`: the Kreiss constant `sup_{|z| > 1} (|z| - 1) ‖(z1 - a)⁻¹‖`.
* `TauCeti.powerBound a`: the power bound `sup_k ‖aᵏ‖`.

## Main results

* `TauCeti.kreissConstant_le_coe_iff`: a finite bound on the Kreiss constant is the Kreiss
  resolvent condition.
* `TauCeti.spectrum_subset_closedBall_of_kreissConstant_ne_top`: an element with finite Kreiss
  constant has its spectrum in the closed unit disc.
* `TauCeti.powerBound_le_coe_iff` and `TauCeti.powerBound_lt_top_iff`: the power bound in terms
  of bounds on the norms of the powers.
* `TauCeti.kreissConstant_le_powerBound`: the easy half of the Kreiss matrix theorem.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra*, Princeton University Press, 2005,
  (18.1), p. 176, and Theorem 18.1, p. 177.
* H.-O. Kreiss, *Über die Stabilitätsdefinition für Differenzengleichungen die partielle
  Differentialgleichungen approximieren*, BIT **2** (1962), 153–181.
-/

public section

noncomputable section

open Metric
open scoped NNReal ENNReal

namespace TauCeti

section PowerBound

variable {R : Type*} [SeminormedRing R]

/-- The **power bound** `sup_k ‖aᵏ‖` of an element `a` of a normed ring, in `ℝ≥0∞`; it is finite
exactly when the powers of `a` are bounded (`TauCeti.powerBound_lt_top_iff`). -/
def powerBound (a : R) : ℝ≥0∞ :=
  ⨆ k : ℕ, (‖a ^ k‖₊ : ℝ≥0∞)

/-- The defining formula of `TauCeti.powerBound`. -/
theorem powerBound_def (a : R) : powerBound a = ⨆ k : ℕ, (‖a ^ k‖₊ : ℝ≥0∞) :=
  (rfl)

/-- Every power of `a` has norm at most the power bound of `a`. -/
theorem coe_nnNorm_pow_le_powerBound (a : R) (k : ℕ) : (‖a ^ k‖₊ : ℝ≥0∞) ≤ powerBound a :=
  le_iSup (fun k : ℕ ↦ (‖a ^ k‖₊ : ℝ≥0∞)) k

/-- The power bound of `a` is at most `C` exactly when every power of `a` has norm at most `C`. -/
theorem powerBound_le_coe_iff {a : R} {C : ℝ≥0} : powerBound a ≤ C ↔ ∀ k : ℕ, ‖a ^ k‖ ≤ C := by
  simp only [powerBound_def, iSup_le_iff, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]

/-- The power bound of `a` is finite exactly when the powers of `a` are bounded in norm. -/
theorem powerBound_lt_top_iff {a : R} : powerBound a < ⊤ ↔ ∃ C : ℝ, ∀ k : ℕ, ‖a ^ k‖ ≤ C := by
  refine ⟨fun h ↦ ⟨(powerBound a).toNNReal,
    powerBound_le_coe_iff.1 (ENNReal.coe_toNNReal h.ne).ge⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  exact (powerBound_le_coe_iff (C := C.toNNReal).2 fun k ↦
    (hC k).trans (Real.le_coe_toNNReal C)).trans_lt ENNReal.coe_lt_top

/-- In a normed ring with `‖1‖ = 1`, the power bound of `1` is `1`. -/
@[simp]
theorem powerBound_one [NormOneClass R] : powerBound (1 : R) = 1 := by
  simp [powerBound_def]

end PowerBound

section Kreiss

variable {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A] {a : A}

open scoped Classical in
/-- The **Kreiss constant** of an element `a` of a complex normed algebra: the supremum over
`|z| > 1` of `(|z| - 1) ‖(z1 - a)⁻¹‖`, in `ℝ≥0∞`, where a point of the spectrum contributes `⊤`
(rather than the junk value `0` of the resolvent there). -/
def kreissConstant (a : A) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 1 < ‖z‖),
    if z ∈ spectrum ℂ a then ⊤ else ENNReal.ofReal ((‖z‖ - 1) * ‖resolvent a z‖)

open scoped Classical in
/-- The defining formula of `TauCeti.kreissConstant`. -/
theorem kreissConstant_def (a : A) :
    kreissConstant a = ⨆ (z : ℂ) (_ : 1 < ‖z‖),
      if z ∈ spectrum ℂ a then ⊤ else ENNReal.ofReal ((‖z‖ - 1) * ‖resolvent a z‖) :=
  (rfl)

/-- A point of the spectrum with `|z| > 1` makes the Kreiss constant infinite. -/
theorem kreissConstant_eq_top_of_mem_spectrum {z : ℂ} (hz : 1 < ‖z‖)
    (hσ : z ∈ spectrum ℂ a) : kreissConstant a = ⊤ := by
  refine top_unique ?_
  rw [kreissConstant_def]
  exact le_iSup₂_of_le z hz (by simp [hσ])

/-- For every `z` with `|z| > 1`, `(|z| - 1) ‖(z1 - a)⁻¹‖` is at most the Kreiss constant. -/
theorem ofReal_mul_norm_resolvent_le_kreissConstant (a : A) {z : ℂ} (hz : 1 < ‖z‖) :
    ENNReal.ofReal ((‖z‖ - 1) * ‖resolvent a z‖) ≤ kreissConstant a := by
  by_cases hσ : z ∈ spectrum ℂ a
  · rw [kreissConstant_eq_top_of_mem_spectrum hz hσ]
    exact le_top
  · rw [kreissConstant_def]
    exact le_iSup₂_of_le z hz (by simp [hσ])

/-- **The Kreiss resolvent condition.** The Kreiss constant of `a` is at most `C` exactly when
every `z` with `|z| > 1` lies in the resolvent set of `a` and `‖(z1 - a)⁻¹‖ ≤ C / (|z| - 1)`. -/
theorem kreissConstant_le_coe_iff {C : ℝ≥0} :
    kreissConstant a ≤ C ↔
      ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ a ∧ (‖z‖ - 1) * ‖resolvent a z‖ ≤ C := by
  constructor
  · intro h z hz
    refine ⟨spectrum.mem_resolventSet_iff.2 (spectrum.notMem_iff.1 fun hσ ↦ ?_), ?_⟩
    · exact ENNReal.coe_ne_top (top_unique (kreissConstant_eq_top_of_mem_spectrum hz hσ ▸ h))
    · rw [← ENNReal.ofReal_le_ofReal_iff C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact (ofReal_mul_norm_resolvent_le_kreissConstant a hz).trans h
  · intro h
    rw [kreissConstant_def]
    refine iSup₂_le fun z hz ↦ ?_
    have hσ : z ∉ spectrum ℂ a :=
      spectrum.notMem_iff.2 (spectrum.mem_resolventSet_iff.1 (h z hz).1)
    rw [← ENNReal.ofReal_coe_nnreal]
    simpa [hσ] using ENNReal.ofReal_le_ofReal (h z hz).2

/-- An element with finite Kreiss constant has its spectrum in the closed unit disc. -/
theorem spectrum_subset_closedBall_of_kreissConstant_ne_top (h : kreissConstant a ≠ ⊤) :
    spectrum ℂ a ⊆ closedBall (0 : ℂ) 1 := fun _ hσ ↦
  mem_closedBall_zero_iff.2 (not_lt.1 fun hz ↦ h (kreissConstant_eq_top_of_mem_spectrum hz hσ))

/-- In a complex normed algebra with `‖1‖ = 1`, the Kreiss constant of `1` is `1`, the supremum
of `(|z| - 1) / |z - 1|` over `|z| > 1`, attained on the real axis. -/
@[simp]
theorem kreissConstant_one [NormOneClass A] : kreissConstant (1 : A) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.coe_one, kreissConstant_le_coe_iff]
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [h] at hz
    have hu : algebraMap ℂ A z - 1 = algebraMap ℂ A (z - 1) := by rw [map_sub, map_one]
    have hres : z ∈ resolventSet ℂ (1 : A) :=
      spectrum.mem_resolventSet_iff.2 (hu ▸ (isUnit_iff_ne_zero.2 hz1).map (algebraMap ℂ A))
    have heq : resolvent (1 : A) z = algebraMap ℂ A (z - 1)⁻¹ := by
      rw [spectrum.resolvent_eq_iff_mul_left_eq_one hres, hu, ← map_mul, mul_inv_cancel₀ hz1,
        map_one]
    refine ⟨hres, ?_⟩
    rw [heq]
    simp only [norm_algebraMap', norm_inv, NNReal.coe_one, ← div_eq_mul_inv]
    exact (div_le_one (norm_pos_iff.2 hz1)).2 (by simpa using norm_sub_norm_le z 1)
  · have h2 : resolvent (1 : A) (2 : ℂ) = 1 := by
      rw [resolvent, map_ofNat, show (2 : A) - 1 = 1 by norm_num, Ring.inverse_one]
    have := ofReal_mul_norm_resolvent_le_kreissConstant (1 : A) (z := 2) (by norm_num)
    norm_num [h2] at this
    exact this

end Kreiss

/-- **The easy half of the Kreiss matrix theorem.** In a complex Banach algebra, the Kreiss
constant of `a` is at most its power bound: if `‖aᵏ‖ ≤ C` for every `k`, then every `z` with
`|z| > 1` lies in the resolvent set and `‖(z1 - a)⁻¹‖ ≤ C / (|z| - 1)`. -/
theorem kreissConstant_le_powerBound {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) : kreissConstant a ≤ powerBound a := by
  rcases eq_or_ne (powerBound a) ⊤ with h | h
  · exact h ▸ le_top
  set C := (powerBound a).toNNReal
  have hC : ∀ k : ℕ, ‖a ^ k‖ ≤ C := powerBound_le_coe_iff.1 (ENNReal.coe_toNNReal h).ge
  rw [← ENNReal.coe_toNNReal h]
  refine kreissConstant_le_coe_iff.2 fun z hz ↦
    ⟨spectrum.mem_resolventSet_of_norm_pow_le hC hz, ?_⟩
  have hz0 : 0 < ‖z‖ := one_pos.trans hz
  have hr1 : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  -- Bound the Neumann series of the resolvent termwise by a geometric series.
  have hle : ‖resolvent a z‖ ≤ C * ‖z‖⁻¹ * (1 - ‖z‖⁻¹)⁻¹ :=
    (spectrum.hasSum_resolvent_of_norm_pow_le hC hz).norm_le_of_bounded
      ((hasSum_geometric_of_lt_one (inv_nonneg.2 hz0.le) hr1).mul_left (C * ‖z‖⁻¹)) fun k ↦ by
        simp only [norm_smul, norm_pow, norm_inv]
        calc ‖z‖⁻¹ ^ (k + 1) * ‖a ^ k‖ ≤ ‖z‖⁻¹ ^ (k + 1) * C := by gcongr; exact hC k
          _ = C * ‖z‖⁻¹ * ‖z‖⁻¹ ^ k := by ring
  have hsum : (‖z‖ - 1) * (C * ‖z‖⁻¹ * (1 - ‖z‖⁻¹)⁻¹) = C := by
    have : ‖z‖ - 1 ≠ 0 := (sub_pos.2 hz).ne'
    field_simp
  calc (‖z‖ - 1) * ‖resolvent a z‖ ≤ (‖z‖ - 1) * (C * ‖z‖⁻¹ * (1 - ‖z‖⁻¹)⁻¹) := by
        gcongr
    _ = C := hsum

end TauCeti
