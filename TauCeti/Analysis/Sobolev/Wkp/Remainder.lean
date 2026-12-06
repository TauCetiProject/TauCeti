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
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop

/-!
# The order-zero Sobolev estimate for the averaged Taylor remainder

On a bounded open subset of a positive-dimensional Euclidean space, star-convex about every point
of a ball, the error of the averaged Taylor polynomial in the value seminorm is bounded by a
diameter power times the top-order derivative seminorm, for every exponent `1 ≤ p ≤ ∞`. For
finite exponents, Meyers–Serrin density extends the classical bound to every Sobolev class. At
`p = ∞`, where smooth functions are not dense, the bound follows from the finite exponents `r`
in the limit `r → ∞`, since lowering the exponent on the bounded domain costs a factor
`μ(Ω)^{1/r}`, which tends to `1`.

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
  rw [ofReal_lpNorm hmem, ofReal_norm, Lp.eNorm_def] at hgrad
  have h := eLpNorm_sub_averagedTaylorPolynomialLp_ballBump_le Ω.isOpen hb hf hρ hstar hdiam hu
  have hva := (hv.trans (hu.sub hQ)).mono fun x hx ↦ by
    simpa only [Pi.sub_apply] using hx
  rw [← eLpNorm_congr_ae hva, hgrad] at h
  simp only [← Lp.eNorm_def, ← ofReal_norm] at h
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left (diam_nonneg.trans hdiam) hρ
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

/-- The order-zero estimate for finite exponents, from the classical case by Meyers–Serrin
density. -/
private theorem norm_value_sub_averagedTaylorPolynomialL_ballBump_le_of_ne_top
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


/-- **The order-zero estimate for the averaged Taylor remainder** (Brenner–Scott, Lemma 4.3.8,
case of order zero). For the averaged Taylor polynomial of degree `m` and every
`u ∈ W^{m+1,p}(Ω)` with `1 ≤ p ≤ ∞`: in positive dimension `n`, on a bounded domain star-convex
about every point of a ball of radius `ρ > 0` with diameter at most `γ ρ`, the value norm of the
error is bounded by `(4γ)^n / (m+1)!` times the diameter to the power `m+1` times the top
seminorm. -/
theorem norm_value_sub_averagedTaylorPolynomialL_ballBump_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hdiam : diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ) (u : Wkp μ Ω p (m + 1)) :
    ‖value (m + 1) (u - averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
      ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u)‖ ≤
      (4 * γ) ^ Fintype.card ι / ((m + 1)! : ℝ) * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1) *
        ‖iteratedGradient m u‖ := by
  rcases ne_or_eq p ⊤ with hp | rfl
  · exact norm_value_sub_averagedTaylorPolynomialL_ballBump_le_of_ne_top hb hρ hstar hdiam hp u
  -- At `p = ∞`, apply the finite-exponent estimate to the image of `u` in `W^{m+1,r}(Ω)` for
  -- every finite `r ≥ 1`, and let `r → ∞`: lowering the exponent costs a factor `μ(Ω)^{1/r}`.
  have : IsFiniteMeasure (μ.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  set w := u - averagedTaylorPolynomialL hb (m + 1) m ((ballBump x₀ hρ).normed μ)
    ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed) u
  set C : ℝ := (4 * γ) ^ Fintype.card ι / ((m + 1)! : ℝ) *
    diam (Ω : Set (EuclideanSpace ℝ ι)) ^ (m + 1)
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left (diam_nonneg.trans hdiam) hρ
  have hC : 0 ≤ C := by positivity
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) <|
    eLpNorm_exponent_top_le_of_eventually_le (a := μ Ω) hb.measure_lt_top.ne ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  have : Fact (1 ≤ (r : ℝ≥0∞)) := ⟨by exact_mod_cast hr⟩
  have hr' : (r : ℝ≥0∞) ≤ ∞ := le_top
  have key := norm_value_sub_averagedTaylorPolynomialL_ballBump_le_of_ne_top hb hρ hstar hdiam
    ENNReal.coe_ne_top (ofExponentLEL hr' (m + 1) u)
  rw [← ofExponentLEL_averagedTaylorPolynomialL, ← map_sub, iteratedGradient_ofExponentLEL] at key
  have hlow : ‖Lp.ofExponentLEL ℝ _ hr' (iteratedGradient m u)‖ ≤
      (μ Ω ^ (1 / (r : ℝ))).toReal * ‖iteratedGradient m u‖ := by
    simpa using Lp.norm_ofExponentLEL_apply_le (𝕜 := ℝ) hr' (iteratedGradient m u)
  have hA : μ Ω ^ (1 / (r : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hb.measure_lt_top.ne
  rw [← eLpNorm_congr_ae (value_ofExponentLEL_ae hr' (m + 1) w), ← Lp.eNorm_def, ← ofReal_norm,
    ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (key.trans ((mul_le_mul_of_nonneg_left hlow hC).trans_eq (by ring)))

end TauCeti.Wkp
