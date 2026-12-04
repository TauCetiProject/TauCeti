/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Transform
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# The concatenation law for the infinite-time scattering data

For a potential `q` square-integrable on `[0, ∞)`, a time `s ≥ 0` and `Im z > 0`, write
`(a₁, b₁) = (a(s, z), b(s, z))` for the scattering functions of `q` at time `s`,
`a₁#(z) = conj a₁(s, conj z)`, `b₁#(z) = conj b₁(s, conj z)`, and `(a₂, b₂, ρ₂)` for the
infinite-time data `a(∞, z)`, `b(∞, z)`, `ρ(∞, z)` of the tail potential `q(s + ·)`. The
finite-time concatenation law (`TauCeti.diracScatteringA_eq_add`,
`TauCeti.diracScatteringB_eq_add`) passes to the limit `t → ∞`:

* `a(∞, z) = e^{2isz} b₂ b₁# + a₂ a₁` (`TauCeti.diracScatteringALimit_eq_add`);
* `b(∞, z) = e^{2isz} b₂ a₁# + a₂ b₁` (`TauCeti.diracScatteringBLimit_eq_add`);
* `a(∞, z) = a₂ a₁ (1 + e^{2isz} ρ₂ b₁# / a₁)`
  (`TauCeti.diracScatteringALimit_eq_mul_one_add`);
* `ρ(∞, z) = (e^{2isz} ρ₂ a₁# / a₁ + ρ(s, z)) / (1 + e^{2isz} ρ₂ b₁# / a₁)`
  (`TauCeti.diracScatteringRhoLimit_eq_add_div`).

On the real line `a₁# = conj a₁` and `b₁# = conj b₁`, so with `u = e^{2isx} conj a₁ / a₁` the last
two formulas read `a(∞) = a₂ a₁ (1 + u ρ₂ conj ρ₁)` and `ρ(∞) = (u ρ₂ + ρ₁) / (1 + u ρ₂ conj ρ₁)`:
this is the form in which the concatenation law is passed to the boundary. For `|u| = 1` the
**pseudo-hyperbolic identity**
`1 - |(u ρ₂ + ρ₁) / (1 + u ρ₂ conj ρ₁)|² = (1 - |ρ₁|²)(1 - |ρ₂|²) / |1 + u ρ₂ conj ρ₁|²`
(`TauCeti.one_sub_norm_sq_add_div_one_add_mul_conj`) then compares the defects `1 - |ρ|²`.

The tail potential is again square-integrable on `[0, ∞)`
(`TauCeti.memLp_restrict_Ici_comp_add`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace TauCeti

variable {q : ℝ → ℂ} {s : ℝ} {z : ℂ}

/-- **The pseudo-hyperbolic identity.** If `|u| = 1` and `1 + u ρ₂ conj ρ₁ ≠ 0`, then
`1 - |(u ρ₂ + ρ₁) / (1 + u ρ₂ conj ρ₁)|² = (1 - |ρ₁|²)(1 - |ρ₂|²) / |1 + u ρ₂ conj ρ₁|²`. -/
theorem one_sub_norm_sq_add_div_one_add_mul_conj {u ρ₁ ρ₂ : ℂ} (hu : ‖u‖ = 1)
    (hd : 1 + u * ρ₂ * conj ρ₁ ≠ 0) :
    1 - ‖(u * ρ₂ + ρ₁) / (1 + u * ρ₂ * conj ρ₁)‖ ^ 2 =
      (1 - ‖ρ₁‖ ^ 2) * (1 - ‖ρ₂‖ ^ 2) / ‖1 + u * ρ₂ * conj ρ₁‖ ^ 2 := by
  have h := norm_sq_one_sub_conj_mul_sub_norm_sq_sub (u * ρ₂) (-ρ₁)
  have hD : ‖1 + u * ρ₂ * conj ρ₁‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have h1 : (1 : ℂ) - conj (-ρ₁) * (u * ρ₂) = 1 + u * ρ₂ * conj ρ₁ := by
    rw [map_neg]
    ring
  rw [h1, sub_neg_eq_add, norm_neg, norm_mul, hu, one_mul] at h
  rw [norm_div, div_pow, eq_div_iff (pow_ne_zero 2 hD), sub_mul, div_mul_cancel₀ _
    (pow_ne_zero 2 hD)]
  linear_combination h

/-- If `q` is square-integrable on `[0, ∞)` and `s ≥ 0`, then so is the tail potential
`q(s + ·)`. -/
theorem memLp_restrict_Ici_comp_add (hq : MemLp q 2 (volume.restrict (Ici 0))) (hs : 0 ≤ s) :
    MemLp (fun u ↦ q (s + u)) 2 (volume.restrict (Ici 0)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ s + u) (volume.restrict (Ici 0))
      (volume.restrict (Ici s)) := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) s).restrict_preimage
      (measurableSet_Ici (a := s))
    have hpre : (fun u : ℝ ↦ s + u) ⁻¹' Ici s = Ici 0 := by
      ext u
      simp
    rwa [hpre] at h
  exact (hq.mono_measure (Measure.restrict_mono (Ici_subset_Ici.2 hs) le_rfl))
    |>.comp_measurePreserving hmp

/-- The tail limits along `t ↦ t - s`. -/
private theorem tendsto_comp_sub (s : ℝ) {f : ℝ → ℂ} {c : ℂ} (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun t ↦ f (t - s)) atTop (𝓝 c) :=
  hf.comp (tendsto_atTop_add_const_right _ (-s) tendsto_id)

variable (hq : MemLp q 2 (volume.restrict (Ici 0))) (hs : 0 ≤ s) (hz : 0 < z.im)
include hq hs hz

/-- **Concatenation law for `a(∞, ·)`.** For `s ≥ 0` and `Im z > 0`,
`a(∞, z) = e^{2isz} b₂(∞, z) b₁#(s, z) + a₂(∞, z) a₁(s, z)`, where `(a₁, b₁)` are the scattering
functions of `q`, `b₁#(s, z) = conj b₁(s, conj z)` and `(a₂, b₂)` are the infinite-time data of the
tail potential `q(s + ·)`. -/
theorem diracScatteringALimit_eq_add :
    diracScatteringALimit q z =
      exp (2 * I * (s * z)) * diracScatteringBLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringB q s (conj z)) +
        diracScatteringALimit (fun u ↦ q (s + u)) z * diracScatteringA q s z := by
  have hq₂ := memLp_restrict_Ici_comp_add hq hs
  refine tendsto_nhds_unique (tendsto_diracScatteringA hq hz) ?_
  refine (((tendsto_comp_sub s (tendsto_diracScatteringB hq₂ hz)).const_mul _).mul_const _
    |>.add ((tendsto_comp_sub s (tendsto_diracScatteringA hq₂ hz)).mul_const _)).congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact (diracScatteringA_eq_add (hq.integrableOn_Icc_of_Ici one_le_two) ⟨hs, ht⟩ z).symm

/-- **Concatenation law for `b(∞, ·)`.** For `s ≥ 0` and `Im z > 0`,
`b(∞, z) = e^{2isz} b₂(∞, z) a₁#(s, z) + a₂(∞, z) b₁(s, z)`, where `(a₁, b₁)` are the scattering
functions of `q`, `a₁#(s, z) = conj a₁(s, conj z)` and `(a₂, b₂)` are the infinite-time data of the
tail potential `q(s + ·)`. -/
theorem diracScatteringBLimit_eq_add :
    diracScatteringBLimit q z =
      exp (2 * I * (s * z)) * diracScatteringBLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringA q s (conj z)) +
        diracScatteringALimit (fun u ↦ q (s + u)) z * diracScatteringB q s z := by
  have hq₂ := memLp_restrict_Ici_comp_add hq hs
  refine tendsto_nhds_unique (tendsto_diracScatteringB hq hz) ?_
  refine (((tendsto_comp_sub s (tendsto_diracScatteringB hq₂ hz)).const_mul _).mul_const _
    |>.add ((tendsto_comp_sub s (tendsto_diracScatteringA hq₂ hz)).mul_const _)).congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact (diracScatteringB_eq_add (hq.integrableOn_Icc_of_Ici one_le_two) ⟨hs, ht⟩ z).symm

/-- The transmission coefficient of `q` at time `s ≥ 0` does not vanish for `Im z > 0`. -/
private theorem diracScatteringA_ne_zero_of_memLp : diracScatteringA q s z ≠ 0 :=
  diracScatteringA_ne_zero_of_im_nonneg (hq.integrableOn_Icc_of_Ici one_le_two) hs hz.le

/-- **Factorization of `a(∞, ·)`.** For `s ≥ 0` and `Im z > 0`,
`a(∞, z) = a₂(∞, z) a₁(s, z) (1 + e^{2isz} ρ₂(∞, z) b₁#(s, z) / a₁(s, z))`, with the notation of
`TauCeti.diracScatteringALimit_eq_add` and `ρ₂` the infinite-time reflection ratio of the tail. -/
theorem diracScatteringALimit_eq_mul_one_add :
    diracScatteringALimit q z =
      diracScatteringALimit (fun u ↦ q (s + u)) z * diracScatteringA q s z *
        (1 + exp (2 * I * (s * z)) * diracScatteringRhoLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringB q s (conj z)) / diracScatteringA q s z) := by
  have ha := diracScatteringA_ne_zero_of_memLp hq hs hz
  rw [diracScatteringALimit_eq_add hq hs hz, diracScatteringBLimit_def]
  field_simp
  ring

/-- **Concatenation law for the non-linear Fourier transform.** For `s ≥ 0` and `Im z > 0`,
`ρ(∞, z) = (e^{2isz} ρ₂(∞, z) a₁#(s, z) / a₁(s, z) + ρ(s, z)) /
(1 + e^{2isz} ρ₂(∞, z) b₁#(s, z) / a₁(s, z))`, where `ρ(s, z) = b₁(s, z) / a₁(s, z)` and `ρ₂` is
the infinite-time reflection ratio of the tail potential `q(s + ·)`. -/
theorem diracScatteringRhoLimit_eq_add_div :
    diracScatteringRhoLimit q z =
      (exp (2 * I * (s * z)) * diracScatteringRhoLimit (fun u ↦ q (s + u)) z *
            conj (diracScatteringA q s (conj z)) / diracScatteringA q s z +
          diracScatteringRho q s z) /
        (1 + exp (2 * I * (s * z)) * diracScatteringRhoLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringB q s (conj z)) / diracScatteringA q s z) := by
  have ha := diracScatteringA_ne_zero_of_memLp hq hs hz
  have hA := diracScatteringALimit_eq_mul_one_add hq hs hz
  have hd : 1 + exp (2 * I * (s * z)) * diracScatteringRhoLimit (fun u ↦ q (s + u)) z *
      conj (diracScatteringB q s (conj z)) / diracScatteringA q s z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hA
    exact diracScatteringALimit_ne_zero q z hA
  rw [eq_div_iff hd, diracScatteringRhoLimit_eq_div, div_mul_eq_mul_div, div_eq_iff
    (diracScatteringALimit_ne_zero q z), hA, diracScatteringBLimit_eq_add hq hs hz,
    diracScatteringBLimit_def, diracScatteringRho_def]
  field_simp

end TauCeti
