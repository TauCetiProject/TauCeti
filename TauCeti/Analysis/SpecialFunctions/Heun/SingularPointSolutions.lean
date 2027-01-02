/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
public import TauCeti.Analysis.SpecialFunctions.Heun.Moebius
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.SpecialFunctions.Heun.FHomotopic

/-!
# Local solutions of Heun's equation at its singular points

Heun's equation has two exponents at each of its singular points: `{0, 1 - γ}` at `0`,
`{0, 1 - δ}` at `1`, `{0, 1 - ε}` at `a` and `{α, β}` at `∞`. The local Heun function
`Hl(a, q; α, β, γ, δ; z)` of `TauCeti.heunLocal` is the local solution at `0` belonging to the
exponent `0`. Applying the F-homotopic transformations and the homographies of the singular points
to it gives a local solution for each of the other seven pairs of a singular point and an exponent
(DLMF 31.3.5–31.3.11): a product of a power of the local variable with a local Heun function in
that variable, with transformed parameters.

Each statement asks only that the transformed `γ` not be a nonpositive integer, so that the local
Heun function it uses is defined and solves the equation. These hypotheses do not guarantee two
independent solutions: when the two exponents at a singular point differ by an integer, either they
coincide (for example `γ = 1` at `0`) and the two solutions are the same function, or the hypothesis
of one of the two solutions fails. The logarithmic second solution of these cases is not provided
here. The powers are principal (`Complex.cpow`), and each statement names the set on which their
bases lie in `Complex.slitPlane`.

## Main results

* `TauCeti.heunLocal_second_at_zero`: the solution at `0` belonging to `1 - γ` (DLMF 31.3.5).
* `TauCeti.heunLocal_at_one`, `TauCeti.heunLocal_second_at_one`: the solutions at `1` belonging to
  `0` and `1 - δ` (DLMF 31.3.6–31.3.7).
* `TauCeti.heunLocal_at_a`, `TauCeti.heunLocal_second_at_a`: the solutions at `a` belonging to `0`
  and `1 - ε` (DLMF 31.3.8–31.3.9).
* `TauCeti.heunLocal_at_infty`, `TauCeti.heunLocal_second_at_infty`: the solutions at `∞`
  belonging to `α` and `β` (DLMF 31.3.10–31.3.11, with the accessory parameter of the online
  DLMF, which is the negative of the value printed in 2010).

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A, §3.4,
  pp. 37–39.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, Table 8.1, p. 142.
* *NIST Digital Library of Mathematical Functions*, 31.3.5–31.3.11.
-/

public section

open Complex Metric

namespace TauCeti

variable {a q α β γ δ : ℂ}

/-! ### The singular point `0` -/

/-- **The second local solution at `0`** (DLMF 31.3.5): for `γ ∉ {2, 3, 4, …}`, the function
`z ^ (1 - γ) Hl(a, q + (aδ + ε)(1 - γ); α + 1 - γ, β + 1 - γ, 2 - γ, δ; z)`, belonging to the
exponent `1 - γ` at `0`, solves Heun's equation on the part of the disc `‖z‖ < min 1 ‖a‖` in the
slit plane. -/
theorem heunLocal_second_at_zero (hγ : ∀ n : ℕ, γ ≠ n + 2) :
    IsHeunSolutionOn a q α β γ δ
      (fun z ↦ z ^ (1 - γ) * heunLocal a (q + (a * δ + heunEps α β γ δ) * (1 - γ))
        (α + 1 - γ) (β + 1 - γ) (2 - γ) δ z)
      (ball 0 (min 1 ‖a‖) ∩ slitPlane) := by
  have h := (heun_fHomotopic_zero (U := ball 0 (min 1 ‖a‖) ∩ slitPlane) (a := a) (q := q)
    (α := α) (β := β) (γ := γ) (δ := δ) (w := heunLocal a (q + (a * δ + heunEps α β γ δ) * (1 - γ))
      (α + 1 - γ) (β + 1 - γ) (2 - γ) δ)
    (isOpen_ball.inter isOpen_slitPlane) (fun h ↦ by simpa using h.1) (fun h ↦ by simpa using h.1)
    Set.inter_subset_right).2
  simp only [heunFHomotopicZero_apply] at h
  exact h ((isHeunSolutionOn_heunLocal fun n h ↦ hγ n (by linear_combination -h)).mono
    fun z hz ↦ ⟨hz.1, slitPlane_ne_zero hz.2⟩)

/-! ### The singular point `1` -/

/-- `Hl(a, q; α, β, γ, δ; 1 - z)` is analytic on the disc `‖z - 1‖ < min 1 ‖a‖`. -/
theorem analyticOnNhd_heunLocal_one_sub :
    AnalyticOnNhd ℂ (fun z ↦ heunLocal a q α β γ δ (1 - z)) (ball 1 (min 1 ‖a‖)) := fun z hz ↦
  AnalyticAt.comp (g := heunLocal a q α β γ δ) (f := fun z ↦ 1 - z)
    (analyticOnNhd_heunLocal (1 - z) (by simpa [dist_eq_norm, norm_sub_rev] using hz))
    (analyticAt_const.sub analyticAt_id)

/-- **The local solution at `1`** (DLMF 31.3.6): for `δ ∉ {0, -1, -2, …}`, the function
`Hl(1 - a, αβ - q; α, β, δ, γ; 1 - z)`, belonging to the exponent `0` at `1`, solves Heun's
equation on the punctured disc `0 < ‖1 - z‖ < min 1 ‖1 - a‖`. -/
theorem heunLocal_at_one (hδ : ∀ n : ℕ, δ ≠ -n) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ heunLocal (1 - a) (α * β - q) α β δ γ (1 - z))
      ((fun z ↦ 1 - z) ⁻¹' (ball 0 (min 1 ‖1 - a‖) \ {0})) :=
  heun_moebius_one_sub ((isHeunSolutionOn_heunLocal hδ).mono (Set.image_preimage_subset _ _))

/-- **The second local solution at `1`** (DLMF 31.3.7): for `δ ∉ {2, 3, 4, …}`, the function
`(1 - z) ^ (1 - δ) Hl(1 - a, αβ - q + ((1 - a)γ + ε)(1 - δ); α + 1 - δ, β + 1 - δ, 2 - δ, γ;
1 - z)`, belonging to the exponent `1 - δ` at `1`, solves Heun's equation on the part of the disc
`‖1 - z‖ < min 1 ‖1 - a‖` on which `1 - z` lies in the slit plane. -/
theorem heunLocal_second_at_one (hδ : ∀ n : ℕ, δ ≠ n + 2) :
    IsHeunSolutionOn a q α β γ δ
      (fun z ↦ (1 - z) ^ (1 - δ) * heunLocal (1 - a)
        (α * β - q + ((1 - a) * γ + heunEps α β γ δ) * (1 - δ)) (α + 1 - δ) (β + 1 - δ) (2 - δ) γ
        (1 - z))
      ((fun z ↦ 1 - z) ⁻¹' (ball 0 (min 1 ‖1 - a‖) ∩ slitPlane)) := by
  have h := heunLocal_second_at_zero (a := 1 - a) (q := α * β - q) (α := α) (β := β) hδ
    (δ := γ)
  rw [heunEps_swap] at h
  exact heun_moebius_one_sub (h.mono (Set.image_preimage_subset _ _))

/-! ### The singular point `a` -/

/-- **The local solution at `a`** (DLMF 31.3.8): for `a ≠ 1` and `ε ∉ {0, -1, -2, …}`, the
function `Hl(a/(a - 1), (aαβ - q)/(a - 1); α, β, ε, δ; (a - z)/(a - 1))`, belonging to the
exponent `0` at `a`, solves Heun's equation where its variable `t = (a - z)/(a - 1)` satisfies
`0 < ‖t‖ < min 1 ‖a/(a - 1)‖`. -/
theorem heunLocal_at_a (ha : a ≠ 1) (hε : ∀ n : ℕ, heunEps α β γ δ ≠ -n) :
    IsHeunSolutionOn a q α β γ δ
      (fun z ↦ heunLocal (a / (a - 1)) ((a * α * β - q) / (a - 1)) α β (heunEps α β γ δ) δ
        ((a - z) / (a - 1)))
      ((fun z ↦ (a - z) / (a - 1)) ⁻¹' (ball 0 (min 1 ‖a / (a - 1)‖) \ {0})) :=
  heun_moebius_sub_div_sub_one ha
    ((isHeunSolutionOn_heunLocal hε).mono (Set.image_preimage_subset _ _))

/-- **The second local solution at `a`** (DLMF 31.3.9): for `a ≠ 1` and `ε ∉ {2, 3, 4, …}`, the
function `t ^ (1 - ε) Hl(a/(a - 1), (aαβ - q)/(a - 1) + (aδ/(a - 1) + γ)(1 - ε); α + 1 - ε,
β + 1 - ε, 2 - ε, δ; t)` of `t = (a - z)/(a - 1)`, belonging to the exponent `1 - ε` at `a`,
solves Heun's equation where `t` lies in the slit plane and satisfies `‖t‖ < min 1 ‖a/(a - 1)‖`. -/
theorem heunLocal_second_at_a (ha : a ≠ 1) (hε : ∀ n : ℕ, heunEps α β γ δ ≠ n + 2) :
    IsHeunSolutionOn a q α β γ δ
      (fun z ↦ ((a - z) / (a - 1)) ^ (1 - heunEps α β γ δ) * heunLocal (a / (a - 1))
        ((a * α * β - q) / (a - 1) + (a / (a - 1) * δ + γ) * (1 - heunEps α β γ δ))
        (α + 1 - heunEps α β γ δ) (β + 1 - heunEps α β γ δ) (2 - heunEps α β γ δ) δ
        ((a - z) / (a - 1)))
      ((fun z ↦ (a - z) / (a - 1)) ⁻¹' (ball 0 (min 1 ‖a / (a - 1)‖) ∩ slitPlane)) := by
  have h := heunLocal_second_at_zero (a := a / (a - 1)) (q := (a * α * β - q) / (a - 1))
    (α := α) (β := β) (δ := δ) hε
  rw [heunEps_heunEps_left] at h
  exact heun_moebius_sub_div_sub_one ha (h.mono (Set.image_preimage_subset _ _))

/-! ### The singular point `∞` -/

/-- **The local solution at `∞` belonging to `α`** (DLMF 31.3.10, as corrected in the online
DLMF): for `a ≠ 0` and `β - α ∉ {1, 2, 3, …}`, the function
`z ^ (-α) Hl(1/a, q/a - α(β - ε) - (α/a)(β - δ); α, α - γ + 1, α - β + 1, δ; 1/z)` solves Heun's
equation on the part of `‖z‖ > max 1 ‖a‖` in the slit plane. -/
theorem heunLocal_at_infty (ha : a ≠ 0) (hαβ : ∀ n : ℕ, β - α ≠ n + 1) :
    IsHeunSolutionOn a q α β γ δ
      (fun z ↦ z ^ (-α) * heunLocal a⁻¹ (q / a - α * (β - heunEps α β γ δ) - α / a * (β - δ)) α
        (α - γ + 1) (α - β + 1) δ z⁻¹)
      ({z | max 1 ‖a‖ < ‖z‖} ∩ slitPlane) := by
  refine heun_moebius_inv ha ((isOpen_lt continuous_const continuous_norm).inter isOpen_slitPlane)
    (fun h ↦ by simpa using h.1) (fun h ↦ by simpa using h.1) Set.inter_subset_right
    ((isHeunSolutionOn_heunLocal fun n h ↦ hαβ n (by linear_combination -h)).mono ?_)
  rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
  have hz : max 1 ‖a‖ < ‖z‖ := hz
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le (le_max_left _ _) |>.trans hz
  refine ⟨?_, inv_ne_zero (norm_pos_iff.1 hz0)⟩
  rw [mem_ball_zero_iff, norm_inv, norm_inv, lt_min_iff]
  exact ⟨inv_lt_one_of_one_lt₀ ((le_max_left _ _).trans_lt hz),
    inv_strictAnti₀ (norm_pos_iff.2 ha) ((le_max_right _ _).trans_lt hz)⟩

/-- **The local solution at `∞` belonging to `β`** (DLMF 31.3.11, as corrected in the online
DLMF): for `a ≠ 0` and `α - β ∉ {1, 2, 3, …}`, the function
`z ^ (-β) Hl(1/a, q/a - β(α - ε) - (β/a)(α - δ); β, β - γ + 1, β - α + 1, δ; 1/z)` solves Heun's
equation on the part of `‖z‖ > max 1 ‖a‖` in the slit plane. -/
theorem heunLocal_second_at_infty (ha : a ≠ 0) (hαβ : ∀ n : ℕ, α - β ≠ n + 1) :
    IsHeunSolutionOn a q α β γ δ
      (fun z ↦ z ^ (-β) * heunLocal a⁻¹ (q / a - β * (α - heunEps α β γ δ) - β / a * (α - δ)) β
        (β - γ + 1) (β - α + 1) δ z⁻¹)
      ({z | max 1 ‖a‖ < ‖z‖} ∩ slitPlane) := by
  have h := heunLocal_at_infty (q := q) (α := β) (β := α) (γ := γ) (δ := δ) ha hαβ
  rw [heunEps_comm] at h
  exact isHeunSolutionOn_comm.1 h

end TauCeti
