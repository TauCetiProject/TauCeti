/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Algebra.Algebra.Resolvent
import TauCeti.Analysis.Normed.Algebra.Exponential.HalfLineIntegral
import TauCeti.Analysis.Normed.Algebra.Kreiss.Basic

/-!
# The Kreiss constant for the left half-plane

For an element `a` of a complex normed algebra `A`, the *half-plane Kreiss constant* is

`𝒦(a) = sup_{Re z > 0} Re z ‖(z1 - a)⁻¹‖`,

with the value `⊤` as soon as a point of the spectrum lies in `Re z > 0`
(`TauCeti.halfPlaneKreissConstant`). It plays for the exponentials `exp (t a)`, `t ≥ 0`, the role
that `TauCeti.kreissConstant` plays for the powers of `a`. A finite value `C` is the same as the
resolvent condition that every `z` with `Re z > 0` lies in the resolvent set and
`Re z ‖(z1 - a)⁻¹‖ ≤ C` (`TauCeti.halfPlaneKreissConstant_le_coe_iff`).

In every complex Banach algebra `𝒦(a) ≤ sup_{t ≥ 0} ‖exp (t a)‖`
(`TauCeti.halfPlaneKreissConstant_le_iSup_nnnorm_exp`), because the resolvent is the Laplace
transform of the exponential. This is the easy half of the Kreiss matrix theorem for exponentials.

The supremum is over the open half-plane: for `a = 0` the point `z = 0` is spectral, although the
exponentials `exp (t 0) = 1` are bounded. The constant of a scalar `c1` is `⊤` if
`Re c > 0` and `A` is nontrivial, and `1` if `Re c ≤ 0` and `‖1‖ = 1`.

## Main definitions

* `TauCeti.halfPlaneKreissConstant a`: the constant `sup_{Re z > 0} Re z ‖(z1 - a)⁻¹‖`.

## Main results

* `TauCeti.halfPlaneKreissConstant_def`, `TauCeti.halfPlaneKreissConstant_eq_top_of_mem_spectrum`,
  `TauCeti.ofReal_mul_norm_resolvent_le_halfPlaneKreissConstant`: the defining formula, the value
  at a spectral point with `Re z > 0`, and the bound at a single point.
* `TauCeti.halfPlaneKreissConstant_le_coe_iff`: a finite bound on the constant is a resolvent
  condition on `Re z > 0`.
* `TauCeti.re_nonpos_of_halfPlaneKreissConstant_ne_top`: an element with finite constant has its
  spectrum in the closed left half-plane.
* `TauCeti.halfPlaneKreissConstant_algebraMap_of_re_nonpos`,
  `TauCeti.halfPlaneKreissConstant_algebraMap_of_re_pos`, with the special cases
  `TauCeti.halfPlaneKreissConstant_zero`, `TauCeti.halfPlaneKreissConstant_neg_one` and
  `TauCeti.halfPlaneKreissConstant_one`: the values at scalars.
* `TauCeti.halfPlaneKreissConstant_le_iSup_nnnorm_exp`: the easy half of the Kreiss matrix theorem
  for exponentials.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra*, Princeton University Press, 2005,
  Theorem 18.5, p. 183.
-/

public section

noncomputable section

open Filter NormedSpace Topology
open scoped NNReal ENNReal

namespace TauCeti

section Seminormed

variable {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A] {a : A}

open scoped Classical in
/-- The **Kreiss constant for the left half-plane** of an element `a` of a complex normed algebra:
the supremum over `Re z > 0` of `Re z ‖(z1 - a)⁻¹‖`, in `ℝ≥0∞`, where a point of the spectrum
contributes `⊤` (rather than the junk value `0` of the resolvent there). -/
def halfPlaneKreissConstant (a : A) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 0 < z.re),
    if z ∈ spectrum ℂ a then ⊤ else ENNReal.ofReal (z.re * ‖resolvent a z‖)

open scoped Classical in
/-- The defining formula of `TauCeti.halfPlaneKreissConstant`. -/
theorem halfPlaneKreissConstant_def (a : A) :
    halfPlaneKreissConstant a = ⨆ (z : ℂ) (_ : 0 < z.re),
      if z ∈ spectrum ℂ a then ⊤ else ENNReal.ofReal (z.re * ‖resolvent a z‖) :=
  (rfl)

/-- A point of the spectrum with `Re z > 0` makes the half-plane Kreiss constant infinite. -/
theorem halfPlaneKreissConstant_eq_top_of_mem_spectrum {z : ℂ} (hz : 0 < z.re)
    (hσ : z ∈ spectrum ℂ a) : halfPlaneKreissConstant a = ⊤ := by
  refine top_unique ?_
  rw [halfPlaneKreissConstant_def]
  exact le_iSup₂_of_le z hz (by simp [hσ])

/-- For every `z`, `Re z ‖(z1 - a)⁻¹‖` is at most the half-plane Kreiss constant; for `Re z ≤ 0`
the left side is `0` in `ℝ≥0∞`. -/
theorem ofReal_mul_norm_resolvent_le_halfPlaneKreissConstant (a : A) (z : ℂ) :
    ENNReal.ofReal (z.re * ‖resolvent a z‖) ≤ halfPlaneKreissConstant a := by
  rcases le_or_gt z.re 0 with hz | hz
  · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hz (norm_nonneg _))]
  rw [halfPlaneKreissConstant_def]
  refine le_iSup₂_of_le z hz ?_
  split_ifs
  exacts [le_top, le_rfl]

/-- The half-plane Kreiss constant of `a` is at most `C` exactly when every `z` with `Re z > 0`
lies in the resolvent set of `a` and `Re z ‖(z1 - a)⁻¹‖ ≤ C`. -/
theorem halfPlaneKreissConstant_le_coe_iff {C : ℝ≥0} :
    halfPlaneKreissConstant a ≤ C ↔
      ∀ z : ℂ, 0 < z.re → z ∈ resolventSet ℂ a ∧ z.re * ‖resolvent a z‖ ≤ C := by
  rw [halfPlaneKreissConstant_def, iSup_mul_norm_resolvent_le_coe_iff]

/-- An element with finite half-plane Kreiss constant has its spectrum in the closed left
half-plane. -/
theorem re_nonpos_of_halfPlaneKreissConstant_ne_top (h : halfPlaneKreissConstant a ≠ ⊤) {z : ℂ}
    (hσ : z ∈ spectrum ℂ a) : z.re ≤ 0 :=
  not_lt.1 fun hz ↦ h (halfPlaneKreissConstant_eq_top_of_mem_spectrum hz hσ)

section Scalar

/-- In a nontrivial complex normed algebra, the half-plane Kreiss constant of a scalar `c1` with
`Re c > 0` is `⊤`. -/
theorem halfPlaneKreissConstant_algebraMap_of_re_pos [Nontrivial A] {c : ℂ} (hc : 0 < c.re) :
    halfPlaneKreissConstant (algebraMap ℂ A c) = ⊤ :=
  halfPlaneKreissConstant_eq_top_of_mem_spectrum hc (by simp [spectrum.scalar_eq])

/-- In a nontrivial complex normed algebra, the half-plane Kreiss constant of `1` is `⊤`. -/
@[simp]
theorem halfPlaneKreissConstant_one [Nontrivial A] : halfPlaneKreissConstant (1 : A) = ⊤ := by
  simpa using halfPlaneKreissConstant_algebraMap_of_re_pos (A := A) (c := 1) (by simp)

variable [NormOneClass A]

/-- In a complex normed algebra with `‖1‖ = 1`, the half-plane Kreiss constant of a scalar `c1`
with `Re c ≤ 0` is `1`, the supremum of `Re z / |z - c|` over `Re z > 0`. -/
theorem halfPlaneKreissConstant_algebraMap_of_re_nonpos {c : ℂ} (hc : c.re ≤ 0) :
    halfPlaneKreissConstant (algebraMap ℂ A c) = 1 := by
  have : Nontrivial A := NormOneClass.nontrivial
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.coe_one, halfPlaneKreissConstant_le_coe_iff]
    intro z hz
    have hzc : z ≠ c := fun h ↦ (h ▸ hz).not_ge hc
    refine ⟨spectrum.mem_resolventSet_iff.2 (spectrum.notMem_iff.1 ?_), ?_⟩
    · rwa [spectrum.scalar_eq, Set.mem_singleton_iff]
    · rw [spectrum.resolvent_algebraMap, norm_algebraMap', norm_inv, ← div_eq_mul_inv,
        NNReal.coe_one, div_le_one (norm_pos_iff.2 (sub_ne_zero.2 hzc))]
      calc z.re ≤ (z - c).re := by rw [Complex.sub_re]; linarith
        _ ≤ ‖z - c‖ := Complex.re_le_norm _
  · -- Along `z = x + i Im c`, `x → ∞`, the quotient `Re z / |z - c| = x / (x - Re c)` tends to `1`.
    have hlim : Tendsto (fun x : ℝ ↦ 1 + c.re * (x - c.re)⁻¹) atTop (𝓝 1) := by
      simpa [sub_eq_add_neg] using ((tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (-c.re) tendsto_id)).const_mul c.re).const_add 1
    rw [← ENNReal.ofReal_one]
    refine le_of_tendsto (ENNReal.tendsto_ofReal hlim) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hxc : 0 < x - c.re := by linarith
    have hz : (⟨x, c.im⟩ : ℂ) - c = ((x - c.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
    refine le_trans (le_of_eq ?_) (ofReal_mul_norm_resolvent_le_halfPlaneKreissConstant
      (algebraMap ℂ A c) ⟨x, c.im⟩)
    rw [spectrum.resolvent_algebraMap, norm_algebraMap', norm_inv, hz,
      Complex.norm_of_nonneg hxc.le]
    congr 1
    field_simp
    ring

/-- In a complex normed algebra with `‖1‖ = 1`, the half-plane Kreiss constant of `0` is `1`. -/
@[simp]
theorem halfPlaneKreissConstant_zero : halfPlaneKreissConstant (0 : A) = 1 := by
  simpa using halfPlaneKreissConstant_algebraMap_of_re_nonpos (A := A) (c := 0) le_rfl

/-- In a complex normed algebra with `‖1‖ = 1`, the half-plane Kreiss constant of `-1` is `1`. -/
@[simp]
theorem halfPlaneKreissConstant_neg_one : halfPlaneKreissConstant (-1 : A) = 1 := by
  simpa using halfPlaneKreissConstant_algebraMap_of_re_nonpos (A := A) (c := -1) (by simp)

end Scalar

end Seminormed

/-- **The easy half of the Kreiss matrix theorem for exponentials.** In a complex Banach algebra,
the half-plane Kreiss constant of `a` is at most `sup_{t ≥ 0} ‖exp (t a)‖`. -/
theorem halfPlaneKreissConstant_le_iSup_nnnorm_exp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) :
    halfPlaneKreissConstant a ≤ ⨆ t : ℝ≥0, (‖exp ((t : ℂ) • a)‖₊ : ℝ≥0∞) := by
  rcases eq_or_ne (⨆ t : ℝ≥0, (‖exp ((t : ℂ) • a)‖₊ : ℝ≥0∞)) ⊤ with h | h
  · exact h ▸ le_top
  lift (⨆ t : ℝ≥0, (‖exp ((t : ℂ) • a)‖₊ : ℝ≥0∞)) to ℝ≥0 using h with C hC
  have hexp (t : ℝ) (ht : 0 < t) : ‖exp ((t : ℂ) • a)‖ ≤ C * Real.exp (0 * t) := by
    rw [zero_mul, Real.exp_zero, mul_one]
    exact_mod_cast hC ▸ le_iSup (fun t : ℝ≥0 ↦ (‖exp ((t : ℂ) • a)‖₊ : ℝ≥0∞)) ⟨t, ht.le⟩
  refine halfPlaneKreissConstant_le_coe_iff.2 fun z hz ↦
    ⟨spectrum.mem_resolventSet_of_norm_exp_smul_le hexp hz, ?_⟩
  rw [mul_comm, ← le_div_iff₀ hz]
  simpa using spectrum.norm_resolvent_le_of_norm_exp_smul_le hexp hz

end TauCeti
