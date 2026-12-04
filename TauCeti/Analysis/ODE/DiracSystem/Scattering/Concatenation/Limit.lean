/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Transform
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation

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

All of these are proved only for `Im z > 0`. The expected boundary form, not proved here, is
obtained at a real point `x` by replacing `a₁#`, `b₁#` with `conj a₁`, `conj b₁`: with
`u = e^{2isx} conj a₁ / a₁` the last two formulas would read `a(∞) = a₂ a₁ (1 + u ρ₂ conj ρ₁)`
and `ρ(∞) = (u ρ₂ + ρ₁) / (1 + u ρ₂ conj ρ₁)`. Passing to it requires the nontangential boundary
values of the infinite-time data. The purely algebraic pseudo-hyperbolic identity for `|u| = 1`
that compares the defects `1 - |ρ|²` in this form is
`TauCeti.one_sub_norm_sq_add_div_one_add_mul_conj`.

The tail potential is again square-integrable on `[0, ∞)`
(`MeasureTheory.MemLp.comp_add_left_restrict_Ici_of_nonneg`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace TauCeti

variable {q : ℝ → ℂ} {s : ℝ} {z : ℂ}

/-- Passing a concatenation law to the limit: if `F t → L`, `B t → β`, `A t → α` and eventually
`F t = e B(t - s) c + A(t - s) d`, then `L = e β c + α d`. -/
private theorem eq_add_of_tendsto (s : ℝ) {F B A : ℝ → ℂ} {L β α e c d : ℂ}
    (hF : Tendsto F atTop (𝓝 L)) (hB : Tendsto B atTop (𝓝 β)) (hA : Tendsto A atTop (𝓝 α))
    (h : ∀ᶠ t in atTop, F t = e * B (t - s) * c + A (t - s) * d) :
    L = e * β * c + α * d := by
  have hsub := tendsto_atTop_add_const_right atTop (-s) tendsto_id
  refine tendsto_nhds_unique hF ((((hB.comp hsub).const_mul e).mul_const c).add
    ((hA.comp hsub).mul_const d) |>.congr' ?_)
  filter_upwards [h] with t ht
  simp [ht, sub_eq_add_neg]

/-- For `q` square-integrable on `[0, ∞)`, the transmission coefficient of `q` at time `s ≥ 0`
does not vanish on the closed upper half-plane `Im z ≥ 0`. -/
theorem diracScatteringA_ne_zero_of_memLp (hq : MemLp q 2 (volume.restrict (Ici 0))) (hs : 0 ≤ s)
    (hz : 0 ≤ z.im) : diracScatteringA q s z ≠ 0 :=
  diracScatteringA_ne_zero_of_im_nonneg (hq.integrableOn_Icc_of_Ici one_le_two) hs hz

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
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hs
  refine eq_add_of_tendsto s (tendsto_diracScatteringA hq hz) (tendsto_diracScatteringB hq₂ hz)
    (tendsto_diracScatteringA hq₂ hz) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact diracScatteringA_eq_add (hq.integrableOn_Icc_of_Ici one_le_two) ⟨hs, ht⟩ z

/-- **Concatenation law for `b(∞, ·)`.** For `s ≥ 0` and `Im z > 0`,
`b(∞, z) = e^{2isz} b₂(∞, z) a₁#(s, z) + a₂(∞, z) b₁(s, z)`, where `(a₁, b₁)` are the scattering
functions of `q`, `a₁#(s, z) = conj a₁(s, conj z)` and `(a₂, b₂)` are the infinite-time data of the
tail potential `q(s + ·)`. -/
theorem diracScatteringBLimit_eq_add :
    diracScatteringBLimit q z =
      exp (2 * I * (s * z)) * diracScatteringBLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringA q s (conj z)) +
        diracScatteringALimit (fun u ↦ q (s + u)) z * diracScatteringB q s z := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hs
  refine eq_add_of_tendsto s (tendsto_diracScatteringB hq hz) (tendsto_diracScatteringB hq₂ hz)
    (tendsto_diracScatteringA hq₂ hz) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact diracScatteringB_eq_add (hq.integrableOn_Icc_of_Ici one_le_two) ⟨hs, ht⟩ z

/-- **Factorization of `a(∞, ·)`.** For `s ≥ 0` and `Im z > 0`,
`a(∞, z) = a₂(∞, z) a₁(s, z) (1 + e^{2isz} ρ₂(∞, z) b₁#(s, z) / a₁(s, z))`, with the notation of
`TauCeti.diracScatteringALimit_eq_add` and `ρ₂` the infinite-time reflection ratio of the tail. -/
theorem diracScatteringALimit_eq_mul_one_add :
    diracScatteringALimit q z =
      diracScatteringALimit (fun u ↦ q (s + u)) z * diracScatteringA q s z *
        (1 + exp (2 * I * (s * z)) * diracScatteringRhoLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringB q s (conj z)) / diracScatteringA q s z) := by
  have ha := diracScatteringA_ne_zero_of_memLp hq hs hz.le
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
  have ha := diracScatteringA_ne_zero_of_memLp hq hs hz.le
  have hA := diracScatteringALimit_eq_mul_one_add hq hs hz
  have hA₀ := diracScatteringALimit_ne_zero q z
  rw [hA] at hA₀
  rw [diracScatteringRhoLimit_eq_div, hA, diracScatteringBLimit_eq_add hq hs hz,
    diracScatteringBLimit_def, diracScatteringRho_def]
  field_simp

end TauCeti
