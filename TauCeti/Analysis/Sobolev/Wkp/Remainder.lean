/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.AveragedTaylor
import TauCeti.Analysis.Sobolev.PolynomialApproximation.Remainder
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# The order-zero Sobolev estimate for the averaged Taylor remainder

On a bounded open subset of a positive-dimensional Euclidean space, star-convex about every point
of a ball, the error of the averaged Taylor polynomial in the value seminorm is bounded by a
diameter power times the top-order derivative seminorm. For finite exponents, Meyers–Serrin
density extends the classical bound to every Sobolev class.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), Lemma 4.3.8 (order-zero estimate).
-/

public section

noncomputable section

namespace TauCeti.Wkp

open _root_.MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal Nat

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {m : ℕ} {x₀ : EuclideanSpace ℝ ι} {ρ γ : ℝ}

/-- The order-zero estimate for the averaged Taylor polynomial of degree `m` of a Sobolev class
admitting a `C^(m+1)` representative. For positive dimension `n`, a bounded domain
star-convex about every point of a ball of radius `ρ > 0` with diameter at most `γ ρ`, and
`1 ≤ p ≤ ∞`, the value norm of the error is bounded by `(4γ)^n / (m+1)!` times the
diameter to the power `m+1` times the top seminorm. -/
theorem norm_value_sub_averagedTaylorPolynomialL_ballBump_le_of_contDiffOn
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ)
    (u : Wkp μ Ω p (m + 1)) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiffOn ℝ (m + 1) f Ω) (hu : (value (m + 1) u : EuclideanSpace ℝ ι → ℝ)
      =ᵐ[μ.restrict Ω] f) :
    ‖value (m + 1) (u - averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
      ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u)‖ ≤
      (4 * γ) ^ Fintype.card ι / ((m + 1)! : ℝ) * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1) *
        ‖iteratedGradient m u‖ := by
  have hv := value_sub_ae (m + 1) u
    (averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
      ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u)
  have hQ := value_averagedTaylorPolynomialL_ae hb (m + 1) m ((ballBump x₀ hρ).normed μ)
    ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u
  have hmem := memLp_iteratedFDeriv_of_contDiffOn (m + 1) u hf hu (m + 1) le_rfl
  have hgrad := congrArg ENNReal.ofReal
    (norm_iteratedGradient_eq_lpNorm_of_contDiffOn m u hf hu).symm
  rw [lpNorm, ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, ofReal_norm, Lp.eNorm_def] at hgrad
  have h := eLpNorm_sub_averagedTaylorPolynomialLp_ballBump_le Ω.isOpen hb hf hρ hstar hdiam hu
  have hva := (hv.trans (hu.sub hQ)).mono fun x hx ↦ by
    simpa only [Pi.sub_apply] using hx
  rw [← eLpNorm_congr_ae hva, hgrad] at h
  simp only [← Lp.eNorm_def, ← ofReal_norm] at h
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left (diam_nonneg.trans hdiam) hρ
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

/-- The order-zero estimate for the averaged Taylor polynomial of degree `m`, for every
`u ∈ W^{m+1,p}(Ω)` with `1 ≤ p < ∞`. For positive dimension `n`, a bounded domain
star-convex about every point of a ball of radius `ρ > 0` with diameter at most `γ ρ`,
the value norm of the error is bounded by `(4γ)^n / (m+1)!` times the diameter to the
power `m+1` times the top seminorm. -/
theorem norm_value_sub_averagedTaylorPolynomialL_ballBump_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) (hp : p ≠ ⊤)
    (u : Wkp μ Ω p (m + 1)) :
    ‖value (m + 1) (u - averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
      ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u)‖ ≤
      (4 * γ) ^ Fintype.card ι / ((m + 1)! : ℝ) * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1) *
        ‖iteratedGradient m u‖ := by
  let Q := averagedTaylorPolynomialL (μ := μ) (p := p) hb (m + 1) m
    ((ballBump x₀ hρ).normed μ) ((ballBump x₀ hρ).contDiff_normed)
    ((ballBump x₀ hρ).hasCompactSupport_normed)
  let C : ℝ := (4 * γ) ^ Fintype.card ι / ((m + 1)! : ℝ) *
    diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1)
  have hclosed : IsClosed {v : Wkp μ Ω p (m + 1) |
      ‖value (m + 1) (v - Q v)‖ ≤ C * ‖iteratedGradient m v‖} := by
    apply isClosed_le
    · convert (continuous_seminorm (mu := μ) (Omega := Ω) (p := p) (Nat.zero_le (m + 1))).comp
          (continuous_id.sub Q.continuous) using 1
      ext v
      simp only [Function.comp_apply, Pi.sub_apply, id_eq]
      exact (seminorm_zero_apply _ _ _).symm
    · have ht := continuous_seminorm (mu := μ) (Omega := Ω) (p := p) (le_refl (m + 1))
      convert (continuous_const (y := C)).mul ht using 1
      ext v
      simp only [Pi.mul_apply]
      rw [seminorm_succ_self_apply]
  have hd := dense_contDiffOn_representatives (mu := μ) (Omega := Ω) hp (m + 1)
  refine hclosed.closure_subset_iff.mpr ?_ (hd u)
  rintro v ⟨f, hf, hv⟩
  exact norm_value_sub_averagedTaylorPolynomialL_ballBump_le_of_contDiffOn hb hρ hstar hdiam v
    (hf.of_le (by simp)) hv

end TauCeti.Wkp
