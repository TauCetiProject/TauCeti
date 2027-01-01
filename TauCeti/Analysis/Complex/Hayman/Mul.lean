/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Hayman.Admissible
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Products of Hayman-admissible functions

If `G` and `H` are Hayman-admissible on the same disc of radius `ρ`, so is their product `G H`
(`TauCeti.IsHaymanAdmissible.mul`). Hayman's saddle-point quantities add under products,
`a_{GH} = a_G + a_H` and `b_{GH} = b_G + b_H` (`TauCeti.haymanA_mul`, `TauCeti.haymanB_mul`), so
the product of the Gaussian approximations of `G` and `H` is the Gaussian approximation of `G H`.
The product is admissible with the smaller of the two angles, `θ₀ = min(θ₀_G, θ₀_H)`:

* on `|θ| ≤ θ₀` both factors are close to their Gaussian approximations, and so is the product;
* where `|θ|` exceeds both angles, both factors are small:
  `|G H| = o(G H/√(b_G b_H))`, and `b_G b_H ≥ (b_G + b_H)/2` once `b_G, b_H ≥ 1`;
* between the two angles, say `θ₀_G ≤ |θ| ≤ θ₀_H`, the factor `G` is `o(G(r)/√b_G)` and `H` is at
  most `2 H(r) e^{-θ² b_H/2}`. Since `θ² b_G ≥ θ₀_G(r)² b_G(r) ≥ 1` for `r` near `ρ`
  (`TauCeti.IsHaymanAdmissible.exists_tendsto_sq_mul_haymanB`), the Gaussian factor satisfies
  `e^{-θ² b_H/2}/√b_G ≤ 2/√(b_G + b_H)`.

For instance `e^z e^z = e^{2z}` is admissible, with `a(r) = b(r) = 2r`, and Hayman's theorem for
it is Stirling's formula for `[zⁿ] e^{2z} = 2ⁿ/n!`: see
`TauCeti.Examples.Analysis.Complex.HaymanChecks`.

## Main results

* `TauCeti.IsHaymanAdmissible.mul`: the product of two functions admissible on the same disc is
  admissible.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VIII: Theorem VIII.5 (i), p. 568.
* W. K. Hayman, *A generalisation of Stirling's formula*, J. Reine Angew. Math. 196 (1956), 67–95.
-/

public section

noncomputable section

open Complex Filter Topology Metric
open scoped ENNReal Real

namespace TauCeti

/-! ### Estimates at one point of one circle -/

section Circle

variable {u v : ℂ} {g h A₁ A₂ B₁ B₂ δ θ : ℝ}

/-- A value within `δ ‖p‖` of `p`, with `δ ≤ 1`, is at most `2 ‖p‖`. -/
private theorem norm_le_two_mul_of_norm_sub_le {p : ℂ} (hδ : δ ≤ 1) (hu : ‖u - p‖ ≤ δ * ‖p‖) :
    ‖u‖ ≤ 2 * ‖p‖ := by
  linarith [norm_le_norm_add_norm_sub' u p, mul_le_of_le_one_left (norm_nonneg p) hδ]

/-- If `u` and `v` are within `δ ‖p‖` and `δ ‖q‖` of `p` and `q`, with `0 ≤ δ ≤ 1`, then `u v` is
within `3 δ ‖p‖ ‖q‖` of `p q`. -/
private theorem norm_mul_sub_mul_le {p q : ℂ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hu : ‖u - p‖ ≤ δ * ‖p‖) (hv : ‖v - q‖ ≤ δ * ‖q‖) :
    ‖u * v - p * q‖ ≤ 3 * δ * (‖p‖ * ‖q‖) := by
  have hv' := norm_le_two_mul_of_norm_sub_le hδ hv
  calc ‖u * v - p * q‖ = ‖(u - p) * v + p * (v - q)‖ := by ring_nf
    _ ≤ ‖u - p‖ * ‖v‖ + ‖p‖ * ‖v - q‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
    _ ≤ δ * ‖p‖ * (2 * ‖q‖) + ‖p‖ * (δ * ‖q‖) := by gcongr
    _ = 3 * δ * (‖p‖ * ‖q‖) := by ring

/-- **Locality of the product.** If `u` and `v` are close to the Gaussian approximations with
parameters `(g, A₁, B₁)` and `(h, A₂, B₂)`, then `u v` is close to the Gaussian approximation with
parameters `(g h, A₁ + A₂, B₁ + B₂)`. -/
private theorem norm_mul_sub_gaussian_le (hg : 0 ≤ g) (hh : 0 ≤ h) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hu : ‖u - g * exp (θ * A₁ * I - θ ^ 2 * B₁ / 2)‖ ≤ δ * g * Real.exp (-(θ ^ 2 * B₁ / 2)))
    (hv : ‖v - h * exp (θ * A₂ * I - θ ^ 2 * B₂ / 2)‖ ≤ δ * h * Real.exp (-(θ ^ 2 * B₂ / 2))) :
    ‖u * v - ((g * h : ℝ) : ℂ) *
        exp (θ * ((A₁ + A₂ : ℝ) : ℂ) * I - θ ^ 2 * ((B₁ + B₂ : ℝ) : ℂ) / 2)‖ ≤
      3 * δ * (g * h) * Real.exp (-(θ ^ 2 * (B₁ + B₂) / 2)) := by
  have hprod : ((g * h : ℝ) : ℂ) *
      exp (θ * ((A₁ + A₂ : ℝ) : ℂ) * I - θ ^ 2 * ((B₁ + B₂ : ℝ) : ℂ) / 2) =
      (g * exp (θ * A₁ * I - θ ^ 2 * B₁ / 2)) * (h * exp (θ * A₂ * I - θ ^ 2 * B₂ / 2)) := by
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have hexp : Real.exp (-(θ ^ 2 * (B₁ + B₂) / 2)) =
      Real.exp (-(θ ^ 2 * B₁ / 2)) * Real.exp (-(θ ^ 2 * B₂ / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hprod]
  have hn₁ := norm_ofReal_mul_exp_ofReal_mul_I_sub_sq_mul_div_two hg A₁ B₁ θ
  have hn₂ := norm_ofReal_mul_exp_ofReal_mul_I_sub_sq_mul_div_two hh A₂ B₂ θ
  refine (norm_mul_sub_mul_le hδ₀ hδ (by rwa [hn₁, ← mul_assoc])
    (by rwa [hn₂, ← mul_assoc])).trans_eq ?_
  rw [hn₁, hn₂, hexp]
  ring

/-- `√(B₁ + B₂) ≤ 2 √(B₁ B₂)` for `B₁, B₂ ≥ 1`. -/
private theorem sqrt_add_le_two_mul_sqrt_mul (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) :
    √(B₁ + B₂) ≤ 2 * √(B₁ * B₂) := by
  rw [show (2 : ℝ) = √(2 ^ 2) by simp, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- **Decay of the product where both factors decay.** -/
private theorem norm_mul_le_of_decay (hg : 0 ≤ g) (hh : 0 ≤ h) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (hu : ‖u‖ ≤ δ * g / √B₁) (hv : ‖v‖ ≤ δ * h / √B₂) :
    ‖u * v‖ ≤ 4 * δ * (g * h) / √(B₁ + B₂) := by
  have hs : 0 < √(B₁ + B₂) := Real.sqrt_pos.2 (by linarith)
  rw [norm_mul, le_div_iff₀ hs]
  calc ‖u‖ * ‖v‖ * √(B₁ + B₂) ≤ δ * g / √B₁ * (δ * h / √B₂) * (2 * √(B₁ * B₂)) := by
        gcongr
        exact sqrt_add_le_two_mul_sqrt_mul hB₁ hB₂
    _ = 2 * δ * δ * (g * h) := by
        rw [Real.sqrt_mul (by linarith)]
        field_simp
    _ ≤ 4 * δ * (g * h) := by
        have : 0 ≤ δ * (g * h) := by positivity
        nlinarith

/-- The Gaussian factor `e^{-s B₂/2}` against `1/√B₁`, where `s B₁ ≥ 1`:
`e^{-s B₂/2} √(B₁ + B₂) ≤ 2 √B₁`. -/
private theorem exp_neg_mul_sqrt_add_le {s : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 ≤ B₂) (hs : 1 ≤ s * B₁) :
    Real.exp (-(s * B₂ / 2)) * √(B₁ + B₂) ≤ 2 * √B₁ := by
  -- `e^{-s B₂} (B₁ + B₂) ≤ 2 B₁`, because `B₂ ≤ s B₁ B₂ ≤ B₁ e^{s B₂}`.
  have hB : Real.exp (-(s * B₂)) * B₂ ≤ B₁ := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have h₁ := Real.add_one_le_exp (s * B₂)
    nlinarith [mul_le_mul_of_nonneg_right hs hB₂]
  have hE : Real.exp (-(s * B₂)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have key : Real.exp (-(s * B₂)) * (B₁ + B₂) ≤ 2 ^ 2 * B₁ := by nlinarith
  rw [show -(s * B₂ / 2) = -(s * B₂) / 2 by ring, Real.exp_half,
    ← Real.sqrt_mul (Real.exp_pos _).le, show (2 : ℝ) = √(2 ^ 2) by simp,
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt key

/-- **Decay of the product between the two angles**, where `u` decays and `v` is bounded by its
Gaussian envelope `2 h e^{-θ² B₂/2}`, and `θ² B₁ ≥ 1`. -/
private theorem norm_mul_le_of_decay_of_le_exp (hg : 0 ≤ g) (hh : 0 ≤ h) (hδ₀ : 0 ≤ δ)
    (hB₁ : 0 < B₁) (hB₂ : 0 ≤ B₂) (hθ : 1 ≤ θ ^ 2 * B₁) (hu : ‖u‖ ≤ δ * g / √B₁)
    (hv : ‖v‖ ≤ 2 * h * Real.exp (-(θ ^ 2 * B₂ / 2))) :
    ‖u * v‖ ≤ 4 * δ * (g * h) / √(B₁ + B₂) := by
  have hs : 0 < √(B₁ + B₂) := Real.sqrt_pos.2 (by linarith)
  have hE := exp_neg_mul_sqrt_add_le hB₁ hB₂ hθ
  rw [norm_mul, le_div_iff₀ hs]
  calc ‖u‖ * ‖v‖ * √(B₁ + B₂) ≤ δ * g / √B₁ * (2 * h * Real.exp (-(θ ^ 2 * B₂ / 2))) *
        √(B₁ + B₂) := by
        gcongr
    _ = 2 * (δ * g * h) / √B₁ * (Real.exp (-(θ ^ 2 * B₂ / 2)) * √(B₁ + B₂)) := by ring
    _ ≤ 2 * (δ * g * h) / √B₁ * (2 * √B₁) := by gcongr
    _ = 4 * δ * (g * h) := by field_simp; ring

/-- A value within `δ g e` of a Gaussian approximation `g E` with `‖E‖ = e` and `δ ≤ 1` is at
most `2 g e`. -/
private theorem norm_le_two_mul_exp_of_norm_sub_le (hg : 0 ≤ g) (hδ : δ ≤ 1)
    (hu : ‖u - g * exp (θ * A₁ * I - θ ^ 2 * B₁ / 2)‖ ≤ δ * g * Real.exp (-(θ ^ 2 * B₁ / 2))) :
    ‖u‖ ≤ 2 * g * Real.exp (-(θ ^ 2 * B₁ / 2)) := by
  have hn := norm_ofReal_mul_exp_ofReal_mul_I_sub_sq_mul_div_two hg A₁ B₁ θ
  rw [mul_assoc, ← hn]
  exact norm_le_two_mul_of_norm_sub_le hδ (by rwa [hn, ← mul_assoc])

/-- **Decay of the product off the smaller of two arcs.** Let `u` and `v` each be bounded by a
Gaussian envelope inside their arcs `|θ| ≤ t₁` and `|θ| ≤ t₂`, and decay outside them, with
`t₁² B₁, t₂² B₂ ≥ 1`. Then `u v` decays wherever `|θ| ≥ min t₁ t₂`. -/
private theorem norm_mul_le_of_min_le_abs {t₁ t₂ : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (hδ₀ : 0 ≤ δ)
    (hδ : δ ≤ 1) (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (htB₁ : 1 ≤ t₁ ^ 2 * B₁) (htB₂ : 1 ≤ t₂ ^ 2 * B₂) (hθ : min t₁ t₂ ≤ |θ|)
    (hu₁ : |θ| ≤ t₁ → ‖u‖ ≤ 2 * g * Real.exp (-(θ ^ 2 * B₁ / 2)))
    (hu₂ : t₁ ≤ |θ| → ‖u‖ ≤ δ * g / √B₁)
    (hv₁ : |θ| ≤ t₂ → ‖v‖ ≤ 2 * h * Real.exp (-(θ ^ 2 * B₂ / 2)))
    (hv₂ : t₂ ≤ |θ| → ‖v‖ ≤ δ * h / √B₂) :
    ‖u * v‖ ≤ 4 * δ * (g * h) / √(B₁ + B₂) := by
  -- Beyond an angle `t` with `t² B ≥ 1`, also `θ² B ≥ 1`.
  have hsq {t B : ℝ} (ht : 0 ≤ t) (htB : 1 ≤ t ^ 2 * B) (hB : 0 ≤ B) (htθ : t ≤ |θ|) :
      1 ≤ θ ^ 2 * B := by
    have : t ^ 2 ≤ θ ^ 2 := by simpa using pow_le_pow_left₀ ht htθ 2
    nlinarith
  rcases le_total t₁ |θ| with h₁ | h₁ <;> rcases le_total t₂ |θ| with h₂ | h₂
  · exact norm_mul_le_of_decay hg hh hδ₀ hδ hB₁ hB₂ (hu₂ h₁) (hv₂ h₂)
  · exact norm_mul_le_of_decay_of_le_exp hg hh hδ₀ (by linarith) (by linarith)
      (hsq ht₁ htB₁ (by linarith) h₁) (hu₂ h₁) (hv₁ h₂)
  · rw [mul_comm u, mul_comm g, add_comm B₁]
    exact norm_mul_le_of_decay_of_le_exp hh hg hδ₀ (by linarith) (by linarith)
      (hsq ht₂ htB₂ (by linarith) h₂) (hv₂ h₂) (hu₁ h₁)
  · -- Inside both arcs, `|θ|` is one of the two angles.
    rcases min_le_iff.1 hθ with h | h
    · exact norm_mul_le_of_decay_of_le_exp hg hh hδ₀ (by linarith) (by linarith)
        (hsq ht₁ htB₁ (by linarith) h) (hu₂ h) (hv₁ h₂)
    · rw [mul_comm u, mul_comm g, add_comm B₁]
      exact norm_mul_le_of_decay_of_le_exp hh hg hδ₀ (by linarith) (by linarith)
        (hsq ht₂ htB₂ (by linarith) h) (hv₂ h) (hu₁ h₁)

end Circle

namespace IsHaymanAdmissible

variable {G H : ℂ → ℂ} {R₀ R₁ : ℝ} {ρ : ℝ≥0∞}

/-- An admissible function is analytic and nonzero at the real points of `(R₀, ρ)`. -/
private theorem analyticAt_and_ne_zero (hG : IsHaymanAdmissible G R₀ ρ) {r : ℝ} (hr : R₀ < r)
    (hrρ : ENNReal.ofReal r < ρ) : AnalyticAt ℂ G r ∧ G r ≠ 0 :=
  ⟨DifferentiableOn.analyticAt hG.differentiableOn (isOpen_eball.mem_nhds
      ((ofReal_mem_eball_zero_iff (hG.nonneg.trans hr.le)).2 hrρ)),
    fun h ↦ by simpa [h] using (hG.pos r hr hrρ).2⟩

/-- The common interval `(max R₀ R₁, ρ)` of two admissible functions is nonempty. -/
private theorem ofReal_max_lt (hG : IsHaymanAdmissible G R₀ ρ) (hH : IsHaymanAdmissible H R₁ ρ) :
    ENNReal.ofReal (max R₀ R₁) < ρ := by
  rw [ENNReal.ofReal_max]
  exact max_lt hG.lt_radius hH.lt_radius

/-- As `r → ρ⁻`, `r` eventually lies in the common interval of two admissible functions. -/
private theorem eventually_max_lt (hG : IsHaymanAdmissible G R₀ ρ)
    (hH : IsHaymanAdmissible H R₁ ρ) :
    ∀ᶠ r in leftNhdsRadius ρ, max R₀ R₁ < r ∧ ENNReal.ofReal r < ρ :=
  eventually_lt_and_ofReal_lt_leftNhdsRadius (hG.ofReal_max_lt hH)

/-- On the common interval of two admissible functions, Hayman's `a` and `b` of their product are
the sums of theirs. -/
private theorem haymanA_mul_and_haymanB_mul (hG : IsHaymanAdmissible G R₀ ρ)
    (hH : IsHaymanAdmissible H R₁ ρ) {r : ℝ} (hr : max R₀ R₁ < r) (hrρ : ENNReal.ofReal r < ρ) :
    haymanA (fun z ↦ G z * H z) r = haymanA G r + haymanA H r ∧
      haymanB (fun z ↦ G z * H z) r = haymanB G r + haymanB H r := by
  obtain ⟨hGa, hG₀⟩ := hG.analyticAt_and_ne_zero (le_max_left _ _ |>.trans_lt hr) hrρ
  obtain ⟨hHa, hH₀⟩ := hH.analyticAt_and_ne_zero (le_max_right _ _ |>.trans_lt hr) hrρ
  exact ⟨haymanA_mul hGa.differentiableAt hHa.differentiableAt hG₀ hH₀,
    haymanB_mul hGa hHa hG₀ hH₀⟩

/-- On the common interval of two admissible functions, their product is real, equal to the
product of their real parts. -/
private theorem mul_eq_ofReal (hG : IsHaymanAdmissible G R₀ ρ) (hH : IsHaymanAdmissible H R₁ ρ)
    {r : ℝ} (hr : max R₀ R₁ < r) (hrρ : ENNReal.ofReal r < ρ) :
    G r * H r = (((G r).re * (H r).re : ℝ) : ℂ) := by
  rw [ofReal_mul, hG.re_eq_self (le_max_left _ _ |>.trans_lt hr) hrρ,
    hH.re_eq_self (le_max_right _ _ |>.trans_lt hr) hrρ]

/-- The locality condition of an admissible function, with the real amplitude `(G r).re` in place
of `G r`. -/
private theorem locality_re (hG : IsHaymanAdmissible G R₀ ρ) {θ₀ : ℝ → ℝ} {ε : ℝ}
    (hloc : ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, |θ| ≤ θ₀ r →
      ‖G (r * exp (θ * I)) - G r * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ ≤
        ε * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2))) :
    ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, |θ| ≤ θ₀ r →
      ‖G (r * exp (θ * I)) - ((G r).re : ℂ) * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ ≤
        ε * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2)) := by
  filter_upwards [hloc, hG.eventually_lt] with r hl hr
  rwa [hG.re_eq_self hr.1 hr.2]

/-- **Locality of the product**, on the smaller of the two arcs. -/
private theorem eventually_locality_mul (hG : IsHaymanAdmissible G R₀ ρ)
    (hH : IsHaymanAdmissible H R₁ ρ) {θG θH : ℝ → ℝ}
    (hlocG : ∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, |θ| ≤ θG r →
      ‖G (r * exp (θ * I)) - G r * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ ≤
        ε * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2)))
    (hlocH : ∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, |θ| ≤ θH r →
      ‖H (r * exp (θ * I)) - H r * exp (θ * haymanA H r * I - θ ^ 2 * haymanB H r / 2)‖ ≤
        ε * (H r).re * Real.exp (-(θ ^ 2 * haymanB H r / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, |θ| ≤ min (θG r) (θH r) →
      ‖G (r * exp (θ * I)) * H (r * exp (θ * I)) - G r * H r *
          exp (θ * haymanA (fun z ↦ G z * H z) r * I -
            θ ^ 2 * haymanB (fun z ↦ G z * H z) r / 2)‖ ≤
        ε * (G r * H r).re * Real.exp (-(θ ^ 2 * haymanB (fun z ↦ G z * H z) r / 2)) := by
  set δ := min 1 (ε / 3)
  have hδ₀ : 0 < δ := by positivity
  filter_upwards [hG.locality_re (hlocG δ hδ₀), hH.locality_re (hlocH δ hδ₀),
    hG.eventually_max_lt hH] with r hl₁ hl₂ hr θ hθ
  obtain ⟨hA, hB⟩ := haymanA_mul_and_haymanB_mul hG hH hr.1 hr.2
  have hg := (hG.pos r (le_max_left _ _ |>.trans_lt hr.1) hr.2).2.le
  have hh := (hH.pos r (le_max_right _ _ |>.trans_lt hr.1) hr.2).2.le
  have hprod := norm_mul_sub_gaussian_le hg hh hδ₀.le (min_le_left _ _)
    (hl₁ θ (hθ.trans (min_le_left _ _))) (hl₂ θ (hθ.trans (min_le_right _ _)))
  rw [hA, hB, hG.mul_eq_ofReal hH hr.1 hr.2, ofReal_re]
  refine hprod.trans ?_
  gcongr
  linarith [min_le_right 1 (ε / 3)]

/-- **Decay of the product**, off the smaller of the two arcs. -/
private theorem eventually_decay_mul (hG : IsHaymanAdmissible G R₀ ρ)
    (hH : IsHaymanAdmissible H R₁ ρ) {θG θH : ℝ → ℝ}
    (hθG : ∀ r : ℝ, R₀ < r → ENNReal.ofReal r < ρ → 0 < θG r)
    (hθH : ∀ r : ℝ, R₁ < r → ENNReal.ofReal r < ρ → 0 < θH r)
    (hlocG : ∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, |θ| ≤ θG r →
      ‖G (r * exp (θ * I)) - G r * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ ≤
        ε * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2)))
    (hlocH : ∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, |θ| ≤ θH r →
      ‖H (r * exp (θ * I)) - H r * exp (θ * haymanA H r * I - θ ^ 2 * haymanB H r / 2)‖ ≤
        ε * (H r).re * Real.exp (-(θ ^ 2 * haymanB H r / 2)))
    (hdecG : ∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, θG r ≤ |θ| → |θ| ≤ π →
      ‖G (r * exp (θ * I))‖ ≤ ε * (G r).re / √(haymanB G r))
    (hdecH : ∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, θH r ≤ |θ| → |θ| ≤ π →
      ‖H (r * exp (θ * I))‖ ≤ ε * (H r).re / √(haymanB H r))
    (htG : Tendsto (fun r ↦ θG r ^ 2 * haymanB G r) (leftNhdsRadius ρ) atTop)
    (htH : Tendsto (fun r ↦ θH r ^ 2 * haymanB H r) (leftNhdsRadius ρ) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, min (θG r) (θH r) ≤ |θ| → |θ| ≤ π →
      ‖G (r * exp (θ * I)) * H (r * exp (θ * I))‖ ≤
        ε * (G r * H r).re / √(haymanB (fun z ↦ G z * H z) r) := by
  set δ := min 1 (ε / 4)
  have hδ₀ : 0 < δ := by positivity
  filter_upwards [hG.locality_re (hlocG 1 one_pos), hH.locality_re (hlocH 1 one_pos),
    hdecG δ hδ₀, hdecH δ hδ₀, hG.eventually_max_lt hH,
    hG.tendsto_b.eventually_ge_atTop 1, hH.tendsto_b.eventually_ge_atTop 1,
    htG.eventually_ge_atTop 1, htH.eventually_ge_atTop 1] with
    r hl₁ hl₂ hd₁ hd₂ hr hb₁ hb₂ ht₁ ht₂ θ hθ hθπ
  have hr₀ : R₀ < r := le_max_left _ _ |>.trans_lt hr.1
  have hr₁ : R₁ < r := le_max_right _ _ |>.trans_lt hr.1
  have hg := (hG.pos r hr₀ hr.2).2.le
  have hh := (hH.pos r hr₁ hr.2).2.le
  rw [(haymanA_mul_and_haymanB_mul hG hH hr.1 hr.2).2, hG.mul_eq_ofReal hH hr.1 hr.2, ofReal_re]
  refine (norm_mul_le_of_min_le_abs hg hh hδ₀.le (min_le_left _ _) hb₁ hb₂ (hθG r hr₀ hr.2).le
    (hθH r hr₁ hr.2).le ht₁ ht₂ hθ
    (fun h ↦ norm_le_two_mul_exp_of_norm_sub_le hg le_rfl (hl₁ θ h)) (fun h ↦ hd₁ θ h hθπ)
    (fun h ↦ norm_le_two_mul_exp_of_norm_sub_le hh le_rfl (hl₂ θ h)) (fun h ↦ hd₂ θ h hθπ)).trans ?_
  gcongr
  linarith [min_le_right 1 (ε / 4)]

/-- **Products of admissible functions are admissible.** If `G` and `H` are Hayman-admissible on
the same disc of radius `ρ`, real and positive on `(R₀, ρ)` and `(R₁, ρ)`, then `G H` is
Hayman-admissible on that disc, real and positive on `(max R₀ R₁, ρ)` (Flajolet–Sedgewick,
Theorem VIII.5 (i)). -/
theorem mul (hG : IsHaymanAdmissible G R₀ ρ) (hH : IsHaymanAdmissible H R₁ ρ) :
    IsHaymanAdmissible (fun z ↦ G z * H z) (max R₀ R₁) ρ := by
  obtain ⟨θG, hθG, hlocG, hdecG, htG⟩ := hG.exists_tendsto_sq_mul_haymanB
  obtain ⟨θH, hθH, hlocH, hdecH, htH⟩ := hH.exists_tendsto_sq_mul_haymanB
  refine ⟨hG.differentiableOn.mul hH.differentiableOn, hG.nonneg.trans (le_max_left _ _),
    hG.ofReal_max_lt hH, fun r hr hrρ ↦ ?_, ?_, fun r ↦ min (θG r) (θH r), fun r hr hrρ ↦ ?_,
    fun ε hε ↦ hG.eventually_locality_mul hH hlocG hlocH hε,
    fun ε hε ↦ hG.eventually_decay_mul hH (fun r hr hrρ ↦ (hθG r hr hrρ).1)
      (fun r hr hrρ ↦ (hθH r hr hrρ).1) hlocG hlocH hdecG hdecH htG htH hε⟩
  · rw [hG.mul_eq_ofReal hH hr hrρ, ofReal_re, ofReal_im]
    exact ⟨rfl, mul_pos (hG.pos r (le_max_left _ _ |>.trans_lt hr) hrρ).2
      (hH.pos r (le_max_right _ _ |>.trans_lt hr) hrρ).2⟩
  · exact (hG.tendsto_b.atTop_add_atTop hH.tendsto_b).congr'
      ((hG.eventually_max_lt hH).mono fun r hr ↦
        (haymanA_mul_and_haymanB_mul hG hH hr.1 hr.2).2.symm)
  · obtain ⟨h₁, h₂⟩ := hθG r (le_max_left _ _ |>.trans_lt hr) hrρ
    exact ⟨lt_min h₁ (hθH r (le_max_right _ _ |>.trans_lt hr) hrρ).1,
      (min_le_left _ _).trans_lt h₂⟩

end IsHaymanAdmissible

end TauCeti
