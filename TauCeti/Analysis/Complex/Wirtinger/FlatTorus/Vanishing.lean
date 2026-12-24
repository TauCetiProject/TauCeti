/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.FlatTorus.Inverse

/-!
# Vanishing for Cauchy–Riemann equations with a dominant conjugate-linear term

Let `ω₁, ω₂ ∈ ℂ` be linearly independent over `ℝ`, and let `u : ℂ → ℂ` be a `C¹` function with
`u (z + ω₁) = ± u z` and `u (z + ω₂) = ± u z`: a section of a flat *real* line bundle, tensored
with `ℂ`, over the torus `ℂ / (ℤ ω₁ + ℤ ω₂)`. The conjugate `conj u` has the same twists, and
`∂ (conj u) = conj (∂bar u)`, so the formal adjointness of `∂bar` and `-∂` on a flat line
(`TauCeti.setIntegral_conjWirtingerDeriv_mul_conj_eq_neg_setIntegral_mul_conj_wirtingerDeriv`)
gives

`∫ u ∂bar u = 0`

over the fundamental domain in lattice coordinates
(`TauCeti.setIntegral_mul_conjWirtingerDeriv_eq_zero`). Hence
`∫ u (∂bar u + τ conj u) = τ ∫ |u|²` for every constant `τ`
(`TauCeti.setIntegral_mul_conjWirtingerDeriv_add_mul_conj`). If `u` nearly solves
`∂bar u = -τ conj u` for a constant `τ`, then `u ∂bar u` is nearly `-τ |u|²`, whose integral is not
zero unless `u` is: if `|∂bar u + τ conj u| < |τ| |u|` wherever `u ≠ 0`, then `u = 0`
(`TauCeti.eq_zero_of_norm_conjWirtingerDeriv_add_mul_conj_lt`).

In particular a real Cauchy–Riemann equation `∂bar u + ν u + μ conj u = 0` has no nonzero solution
of this kind as soon as `|ν| + |μ - τ| < |τ|` everywhere. The bound does not involve the periods,
so it holds on all finite covers of a torus at once. The twists are taken real so that `conj u` is a
section of the same flat line as `u`.

## Main results

* `TauCeti.setIntegral_mul_conjWirtingerDeriv_eq_zero`: `∫ u ∂bar u = 0` for real twists.
* `TauCeti.setIntegral_mul_conjWirtingerDeriv_add_mul_conj`: the energy identity
  `∫ u (∂bar u + τ conj u) = τ ∫ |u|²`.
* `TauCeti.eq_zero_of_norm_conjWirtingerDeriv_add_mul_conj_lt`: the vanishing theorem.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

open Complex ComplexConjugate MeasureTheory Set

namespace TauCeti

variable {ω₁ ω₂ : ℂ} {ε₁ ε₂ : ℤˣ} {u : ℂ → ℂ}

/-- **The square of a section of a flat real line has no `∂bar`-integral.** Let `ω₁, ω₂` be
linearly independent over `ℝ` and let `u` be `C¹` with `u (z + ω₁) = ± u z` and
`u (z + ω₂) = ± u z`. Then `∫ u ∂bar u = 0` over the fundamental domain in lattice coordinates. -/
theorem setIntegral_mul_conjWirtingerDeriv_eq_zero (hu : ContDiff ℝ 1 u)
    (hω : (conj ω₁ * ω₂).im ≠ 0) (hu₁ : ∀ z, u (z + ω₁) = ε₁ • u z)
    (hu₂ : ∀ z, u (z + ω₂) = ε₂ • u z) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      u (p.1 * ω₁ + p.2 * ω₂) * conjWirtingerDeriv u (p.1 * ω₁ + p.2 * ω₂) 1 = 0 := by
  have hnorm (ε : ℤˣ) : ‖((ε : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hsmul (ε : ℤˣ) (z : ℂ) : ε • z = ((ε : ℤ) : ℂ) * z := by
    rw [Units.smul_def, zsmul_eq_mul]
  have h := setIntegral_conjWirtingerDeriv_mul_conj_eq_neg_setIntegral_mul_conj_wirtingerDeriv
    (φ := fun z ↦ conj (u z)) hu (conjCLE.contDiff.comp hu) hω (hnorm ε₁) (hnorm ε₂)
    (fun z ↦ by rw [hu₁, hsmul]) (fun z ↦ by rw [hu₂, hsmul])
    (fun z ↦ by rw [hu₁, hsmul, map_mul, map_intCast])
    (fun z ↦ by rw [hu₂, hsmul, map_mul, map_intCast])
  simp only [wirtingerDeriv_conj_comp_apply, conj_conj, mul_comm _ (u _)] at h
  exact self_eq_neg.1 h

/-- A continuous function on the plane is integrable over the fundamental domain in lattice
coordinates. -/
private theorem integrableOn_comp_ofReal_fst_mul_add {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : Continuous f) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f (p.1 * ω₁ + p.2 * ω₂)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  (hf.comp continuous_ofReal_fst_mul_add_ofReal_snd_mul).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- **The energy identity for a constant conjugate-linear term.** Let `ω₁, ω₂` be linearly
independent over `ℝ`, let `u` be `C¹` with `u (z + ω₁) = ± u z` and `u (z + ω₂) = ± u z`, and let
`τ` be a complex constant. Then `∫ u (∂bar u + τ conj u) = τ ∫ |u|²` over the fundamental domain in
lattice coordinates. -/
theorem setIntegral_mul_conjWirtingerDeriv_add_mul_conj (hu : ContDiff ℝ 1 u)
    (hω : (conj ω₁ * ω₂).im ≠ 0) (hu₁ : ∀ z, u (z + ω₁) = ε₁ • u z)
    (hu₂ : ∀ z, u (z + ω₂) = ε₂ • u z) (τ : ℂ) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, u (p.1 * ω₁ + p.2 * ω₂) *
        (conjWirtingerDeriv u (p.1 * ω₁ + p.2 * ω₂) 1 + τ * conj (u (p.1 * ω₁ + p.2 * ω₂))) =
      τ * (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2 : ℝ) := by
  have hsplit (z : ℂ) : u z * (conjWirtingerDeriv u z 1 + τ * conj (u z)) =
      u z * conjWirtingerDeriv u z 1 + τ * ((‖u z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_pow, ← mul_conj']
    ring
  have h₁ : Continuous fun z ↦ u z * conjWirtingerDeriv u z 1 :=
    hu.continuous.mul (hu.continuous_conjWirtingerDeriv_apply 1)
  have h₂ : Continuous fun z ↦ τ * ((‖u z‖ ^ 2 : ℝ) : ℂ) :=
    (continuous_ofReal.comp (hu.continuous.norm.pow 2)).const_mul τ
  simp only [hsplit]
  rw [integral_add (integrableOn_comp_ofReal_fst_mul_add h₁)
      (integrableOn_comp_ofReal_fst_mul_add h₂),
    setIntegral_mul_conjWirtingerDeriv_eq_zero hu hω hu₁ hu₂, zero_add, integral_const_mul,
    integral_complex_ofReal]

/-- **Vanishing for a dominant conjugate-linear term.** Let `ω₁, ω₂` be linearly independent over
`ℝ`, let `u` be `C¹` with `u (z + ω₁) = ± u z` and `u (z + ω₂) = ± u z`, and let `τ` be a complex
constant. If `|∂bar u + τ conj u| < |τ| |u|` at every point where `u` does not vanish, then
`u = 0`. -/
theorem eq_zero_of_norm_conjWirtingerDeriv_add_mul_conj_lt (hu : ContDiff ℝ 1 u)
    (hω : (conj ω₁ * ω₂).im ≠ 0) (hu₁ : ∀ z, u (z + ω₁) = ε₁ • u z)
    (hu₂ : ∀ z, u (z + ω₂) = ε₂ • u z) {τ : ℂ}
    (hτ : ∀ z, u z ≠ 0 → ‖conjWirtingerDeriv u z 1 + τ * conj (u z)‖ < ‖τ‖ * ‖u z‖) :
    u = 0 := by
  by_contra hne
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hne
  -- Translate, so that `u` does not vanish at the corner `0` of the fundamental domain.
  wlog h0 : z₀ = 0 generalizing u z₀
  · refine this (u := fun z ↦ u (z + z₀)) (hu.comp (contDiff_id.add contDiff_const))
      (fun z ↦ by rw [add_right_comm, hu₁]) (fun z ↦ by rw [add_right_comm, hu₂]) (fun z hz ↦ ?_)
      (fun h ↦ hz₀ (by simpa using congrFun h 0)) 0 (by simpa using hz₀) rfl
    rw [conjWirtingerDeriv_comp_add_right]
    exact hτ _ hz
  subst h0
  -- The remainder `r = u (∂bar u + τ conj u)` and the nonnegative defect `|τ| |u|² - |r|`.
  set r : ℂ → ℂ := fun z ↦ u z * (conjWirtingerDeriv u z 1 + τ * conj (u z)) with hr
  have hrc : Continuous r := hu.continuous.mul
    ((hu.continuous_conjWirtingerDeriv_apply 1).add
      (continuous_const.mul (continuous_conj.comp hu.continuous)))
  have hsq : Continuous fun z ↦ ‖τ‖ * ‖u z‖ ^ 2 := (hu.continuous.norm.pow 2).const_mul ‖τ‖
  have hgc : Continuous fun z ↦ ‖τ‖ * ‖u z‖ ^ 2 - ‖r z‖ := hsq.sub hrc.norm
  have hpos {z : ℂ} (hz : u z ≠ 0) : 0 < ‖τ‖ * ‖u z‖ ^ 2 - ‖r z‖ := by
    have := mul_lt_mul_of_pos_left (hτ z hz) (norm_pos_iff.2 hz)
    rw [hr, norm_mul]
    linarith
  have hnonneg (z : ℂ) : 0 ≤ ‖τ‖ * ‖u z‖ ^ 2 - ‖r z‖ := by
    rcases eq_or_ne (u z) 0 with hz | hz
    · simp [hr, hz]
    · exact (hpos hz).le
  -- The integral of `r` is `τ ∫ |u|²`, so that of the defect is at most `0`.
  have hgint : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (‖τ‖ * ‖u (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2 - ‖r (p.1 * ω₁ + p.2 * ω₂)‖) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun p ↦ hnonneg _)
    have hle := norm_integral_le_integral_norm
      (μ := volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) fun p ↦ r (p.1 * ω₁ + p.2 * ω₂)
    rw [setIntegral_mul_conjWirtingerDeriv_add_mul_conj hu hω hu₁ hu₂, norm_mul, norm_real,
      Real.norm_of_nonneg (integral_nonneg fun p ↦ sq_nonneg _)] at hle
    rw [integral_sub (integrableOn_comp_ofReal_fst_mul_add hsq)
      (integrableOn_comp_ofReal_fst_mul_add hrc.norm), integral_const_mul]
    exact sub_nonpos.2 hle
  -- So the defect vanishes on the fundamental domain, in particular at `0`.
  have h0 := Measure.eqOn_of_ae_eq
    ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun p ↦ hnonneg _)
      (integrableOn_comp_ofReal_fst_mul_add hgc)).1 hgint)
    (hgc.comp continuous_ofReal_fst_mul_add_ofReal_snd_mul).continuousOn continuousOn_const
    (by rw [interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo zero_ne_one])
    (show ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 by simp)
  exact (hpos hz₀).ne' (by simpa using h0)

end TauCeti
