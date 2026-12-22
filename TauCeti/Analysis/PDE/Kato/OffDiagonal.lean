/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

/-!
# Davies–Gaffney off-diagonal estimates for complex divergence-form operators

Foundational Davies–Gaffney decay rate, AM-GM cross-term bounds, and pointwise weighted
coercivity estimates for complex divergence-form operators with decay rate `c = √λ / (4 Λ)`
(`TauCeti.PDE.daviesGaffneyRate`). Companion exponential-weight gradient identities live in
`TauCeti.Analysis.Calculus.Gradient.Exp`.

## References

* P. Auscher et al., *The solution of the Kato square root problem for second order elliptic
  operators on `ℝⁿ`*, Ann. of Math. 156 (2002), 633–654, §2.
* E. B. Davies, *Uniformly elliptic operators with measurable coefficients*, J. Funct. Anal. 132
  (1995), 141–169.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti.PDE

/-- The explicit Davies–Gaffney exponential decay rate `c = √λ / (4 Λ)`.
Marked `@[expose]` so downstream Davies–Gaffney energy and off-diagonal estimates can unfold
the closed-form ratio `Real.sqrt lam / (4 * Lam)` directly. -/
@[expose] def daviesGaffneyRate (lam Lam : ℝ) : ℝ := Real.sqrt lam / (4 * Lam)

/-- Positivity of the Davies–Gaffney decay rate `c = √λ / (4 Λ)`. -/
theorem daviesGaffneyRate_pos {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) :
    0 < daviesGaffneyRate lam Lam := by
  unfold daviesGaffneyRate
  positivity

/-- AM-GM bound for the Davies–Gaffney cross term with `α = daviesGaffneyRate lam Lam / t`:
`2 α Λ t² a b ≤ (λ / 4) t² a² + (1 / 4) b²`. -/
theorem two_mul_daviesGaffneyRate_div_le {lam Lam t a b : ℝ} (hlam : 0 ≤ lam) :
    2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b ≤
      (lam / 4) * t ^ 2 * a ^ 2 + (1 / 4) * b ^ 2 := by
  by_cases h0 : Lam = 0 ∨ t = 0
  · rcases h0 with rfl | rfl <;>
      simp only [daviesGaffneyRate, mul_zero, div_zero, zero_mul] <;> positivity
  · push Not at h0
    have hmul : 2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b =
        (Real.sqrt lam / 2) * t * a * b := by
      simp only [daviesGaffneyRate]; field_simp [h0.1, h0.2]; ring
    have h1 : ((Real.sqrt lam / 2) * t * a) ^ 2 = (lam / 4) * t ^ 2 * a ^ 2 := by
      calc ((Real.sqrt lam / 2) * t * a) ^ 2
          = (Real.sqrt lam ^ 2 / 4) * t ^ 2 * a ^ 2 := by ring
        _ = (lam / 4) * t ^ 2 * a ^ 2 := by rw [Real.sq_sqrt hlam]
    have hsq : 0 ≤ ((Real.sqrt lam / 2) * t * a - (1 / 2) * b) ^ 2 := by positivity
    rw [hmul]; nlinarith [hsq, h1]

-- nolint: placement
/-- Pointwise weighted coercivity lower bound for a vector `w` satisfying accretivity
`lam * ‖gu‖ ^ 2 ≤ Re ⟪w, gu⟫_ℂ` and boundedness `‖⟪w, ζ⟫_ℂ‖ ≤ Lam * ‖gu‖ * ‖ζ‖` against the
weighted test vector `(ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)`. -/
theorem sub_le_re_inner_smul_add_ofRealCLM {ι : Type*} [Fintype ι] {lam Lam ψ α : ℝ}
    (hψ : 0 ≤ ψ) (hα : 0 ≤ α) {w gu : EuclideanSpace ℂ ι}
    (hacc : lam * ‖gu‖ ^ 2 ≤ (⟪w, gu⟫_ℂ).re)
    (hbdd : ∀ ζ : EuclideanSpace ℂ ι, ‖⟪w, ζ⟫_ℂ‖ ≤ Lam * ‖gu‖ * ‖ζ‖)
    {g : EuclideanSpace ℝ ι} (hg : ‖g‖ ≤ 1) (ux : ℂ) :
    lam * ψ * ‖gu‖ ^ 2 - 2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ ≤
      (⟪w, (ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ).re := by
  by_cases hgu : gu = 0
  · subst hgu
    have h0 : ⟪w, ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ = 0 :=
      norm_le_zero_iff.mp (by simpa using hbdd (ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)))
    rw [smul_zero, zero_add, h0]
    simp
  have hLam : 0 ≤ Lam := by
    nlinarith [hbdd gu, norm_nonneg (⟪w, gu⟫_ℂ), sq_pos_of_pos (norm_pos_iff.mpr hgu)]
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have hmain := mul_le_mul_of_nonneg_left hacc hψ
  have hnorm_vec : ‖ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)‖ ≤ 2 * α * ψ * ‖ux‖ := by
    rw [norm_smul, EuclideanSpace.norm_ofRealCLM, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact (by gcongr : ‖ux‖ * (2 * α * ψ * ‖g‖) ≤ ‖ux‖ * (2 * α * ψ * 1)).trans_eq (by ring)
  have hle : ‖⟪w, ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ‖ ≤
      2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ :=
    (hbdd _).trans <| (by gcongr : Lam * ‖gu‖ * _ ≤ Lam * ‖gu‖ * (2 * α * ψ * ‖ux‖)).trans_eq
      (by ring)
  linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hle)).1]

end TauCeti.PDE
