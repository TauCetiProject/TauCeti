/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Kato.Smoothed
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Smoothed.Basic
import TauCeti.Data.Int.Cast.Divisibility
import TauCeti.NumberTheory.ModularForms.SiegelFunction.LogDeriv

/-!
# The logarithmic derivative of a smoothed Siegel unit

For a level `N`, `b ∈ ℤ²`, the torsion index `(α, β) = (b₀ / N, b₁ / N)` and an integer `c ≥ 1`,
the logarithmic derivative of Kato's smoothed Siegel unit `c-g_(α,β)(τ) = c-θ(τ, α τ + β)` is
Kato's smoothed Eisenstein series of weight two:

`c-g_(α,β)' / c-g_(α,β) = -2πi c-F^(2)_(α,β)`, that is, `dlog c-g_(α,β) = -c-F^(2)_(α,β) dq / q`

with `q = e^{2πiτ}`, whenever `(cα, cβ) ∉ ℤ²`. Up to a sign, `c-g_(α,β)` is
`g_(α,β)^{c²} / g_(cα,cβ)` (`TauCeti.ModularForm.smoothedTheta_eq_siegelFunction`), so `dlog`
carries the rational smoothing `c²[g_(α,β)] - [g_(cα,cβ)]` of the Siegel units to the rational
smoothing `c² F^(2)_(α,β) - F^(2)_(cα,cβ)` of their logarithmic derivatives, which are
`-F^(2)_(α,β)` and `-F^(2)_(cα,cβ)` by Kato's identity
`TauCeti.ModularForm.logDeriv_siegelFunction_eq_katoEisensteinF2`. In particular, at an index
fixed by multiplication by `c`, `dlog c-g_(α,β) = -(c² - 1) F^(2)_(α,β)`.

The hypothesis `(cα, cβ) ∉ ℤ²` excludes the indices at which `g_(cα,cβ)` vanishes identically and
`c-g_(α,β)` is a junk value.

## Main results

* `TauCeti.ModularForm.logDeriv_smoothedTheta_eq_smoothedKatoEisensteinF2`:
  `c-g_(b/N)' / c-g_(b/N) = -2πi c-F^(2)_(b/N)` on the upper half-plane.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290: §1.4 (the smoothed Siegel units `c-g_(α,β)`), §3.5 and Proposition 3.11(2)
  (`dlog g_(α,β) = -F^(2)_(α,β)`), pp. 122–123 and 137–142.
-/

public section

open Complex
open UpperHalfPlane hiding I
open TauCeti.EisensteinSeries
open scoped Real

namespace TauCeti.ModularForm

variable {N : ℕ} [NeZero N]

/-- **`dlog c-g = -c-F^(2)`.** For `b ∈ ℤ²`, the torsion index `(α, β) = (b₀ / N, b₁ / N)` and an
integer `c` with `(cα, cβ) ∉ ℤ²`, the logarithmic derivative of the smoothed Siegel unit
`c-g_(α,β)(τ) = c-θ(τ, α τ + β)` is `-2πi c-F^(2)_(α,β)`: as differential forms,
`dlog c-g_(α,β) = -c-F^(2)_(α,β) dq / q` with `q = e^{2πiτ}`. -/
theorem logDeriv_smoothedTheta_eq_smoothedKatoEisensteinF2 (c : ℕ) {b : Fin 2 → ℤ}
    (hb : c • (fun i ↦ (b i : ZMod N)) ≠ 0) (τ : ℍ) :
    logDeriv (fun τ' ↦ smoothedTheta c τ' ((b 0 : ℂ) / N * τ' + (b 1 : ℂ) / N)) τ =
      -(2 * π * I) * smoothedKatoEisensteinF2 c (fun i ↦ (b i : ZMod N)) τ := by
  set r : Fin 2 → ℝ := fun i ↦ (b i : ℝ) / N with hr
  have hcr : (c : ℝ) • r = fun i ↦ ((c • b) i : ℝ) / N := by
    funext i
    simp [hr, mul_div_assoc]
  have hcb : (fun i ↦ ((c • b) i : ZMod N)) = c • fun i ↦ (b i : ZMod N) := by
    funext i
    simp
  -- `e / N ∉ ℤ²` for `e ∈ ℤ²` not vanishing modulo `N`
  have hint {e : Fin 2 → ℤ} (he : (fun i ↦ (e i : ZMod N)) ≠ 0) (s : Fin 2 → ℤ) :
      (fun i ↦ (e i : ℝ) / N) ≠ fun i ↦ (s i : ℝ) :=
    Int.fun_cast_div_natCast_ne_fun_cast (fun h ↦ he <| funext fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (h i)) s
  have hb₀ : (fun i ↦ (b i : ZMod N)) ≠ 0 := by
    rintro h
    exact hb (by rw [h, smul_zero])
  -- `c-g_(α,β)` is a sign times `g_(α,β)^{c²} / g_(cα,cβ)`
  have hθ : (fun τ' ↦ smoothedTheta c τ' ((b 0 : ℂ) / N * τ' + (b 1 : ℂ) / N)) =
      (fun τ' ↦ (-1) ^ (c.choose 2 + c ^ 2 + 1) * siegelFunction r τ' ^ (c ^ 2)) /
        siegelFunction ((c : ℝ) • r) := by
    funext τ'
    rw [Pi.div_apply, ← smoothedTheta_eq_siegelFunction]
    simp [hr]
  have hd (s : Fin 2 → ℝ) : DifferentiableAt ℂ (siegelFunction s) τ :=
    (differentiableOn_siegelFunction s).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hs : ((-1 : ℂ) ^ (c.choose 2 + c ^ 2 + 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hg : siegelFunction r τ ≠ 0 :=
    siegelFunction_ne_zero (hint hb₀) τ.im_pos
  have hgc : siegelFunction ((c : ℝ) • r) τ ≠ 0 :=
    siegelFunction_ne_zero (hcr ▸ hint (hcb ▸ hb)) τ.im_pos
  -- Kato's identity `dlog g = -F^(2)` at `(α, β)` and at `(cα, cβ)`
  have h₁ : logDeriv (siegelFunction r) τ =
      -(2 * π * I) * katoEisensteinF2 (fun i ↦ (b i : ZMod N)) τ :=
    logDeriv_siegelFunction_eq_katoEisensteinF2 b τ
  have h₂ : logDeriv (siegelFunction ((c : ℝ) • r)) τ =
      -(2 * π * I) * katoEisensteinF2 (c • fun i ↦ (b i : ZMod N)) τ := by
    rw [hcr, logDeriv_siegelFunction_eq_katoEisensteinF2, hcb]
  -- `dlog` of the quotient `± g_(α,β)^{c²} / g_(cα,cβ)`
  rw [hθ, logDeriv_div _ ?_ hgc ?_ (hd _), logDeriv_const_mul _ _ hs, logDeriv_fun_pow (hd r),
    h₁, h₂, smoothedKatoEisensteinF2_eq, sub_apply, smul_apply, smul_eq_mul]
  · push_cast
    ring
  · exact mul_ne_zero hs (pow_ne_zero _ hg)
  · exact ((hd r).pow _).const_mul _

end TauCeti.ModularForm
