/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import TauCeti.Analysis.Sobolev.PolynomialApproximation.AveragedTaylor
import TauCeti.Analysis.Convex.Star
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Potential estimates for Taylor remainders

On an open set, integrating the Taylor remainder over a set of centres visible from a fixed
evaluation point is bounded by the Riesz potential of the highest derivative. The order of
the potential is the order of the derivative, not the order of the Taylor polynomial.
This gives an estimate for the error of the averaged Taylor polynomial in positive Euclidean
dimension `n`. For a bounded open domain `Ω` star-convex about each point in the topological
support of a compactly supported `C^m` cutoff of integral one and absolute bound `M`, the `Lᵖ`
error for a `C^(m+1)` representative is bounded by
`M μ(ball 0 1) (diam Ω)^(n+m+1) / (m+1)!` times the `Lᵖ` norm of the top derivative.
For the normalized ball bump of radius `ρ > 0`, if `Ω` is star-convex about each point of
that ball and `diam Ω ≤ γ ρ`, the coefficient is bounded by
`(4γ)^n (diam Ω)^(m+1) / (m+1)!`. Both estimates cover `1 ≤ p ≤ ∞`.

## Main declarations

* `TauCeti.sub_setIntegral_smul_taylorPolynomial_eq_setIntegral_smul_sub`: the error of averaging
  Taylor polynomials against a weight of integral one is the average of the Taylor remainders.
* `TauCeti.eNorm_sub_averagedTaylorPolynomialLp_le_rieszPotential`: pointwise domination of the
  averaged Taylor remainder by a Riesz potential.
* `TauCeti.eLpNorm_sub_averagedTaylorPolynomialLp_le`: the `Lᵖ` error bound for a general cutoff.
* `TauCeti.eLpNorm_sub_averagedTaylorPolynomialLp_ballBump_le`: the diameter estimate for the
  normalized ball bump.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), Proposition 4.2.8 and Lemma 4.3.8.
-/

public section

noncomputable section

open MeasureTheory Set Metric Module
open scoped ENNReal Nat

namespace TauCeti

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω S : Set E} {u : E → F} {x : E} {D : ℝ}

/-- On an open domain where `u` is `C^(m+1)`, the integral of the Taylor remainder over
a measurable set of centres whose segments to `x` lie in the domain and whose distance from
`x` is at most `D` is bounded by `D^n / (n m!)` times the Riesz potential of order `m+1` of
the highest derivative, where `n` is the positive dimension of the ambient space. -/
theorem setLIntegral_eNorm_sub_taylorPolynomial_le [Nontrivial E] {m : ℕ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ (m + 1) u Ω)
    (hS : MeasurableSet S) (hseg : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω)
    (hD : S ⊆ closedBall x D) :
    ∫⁻ y in S, ‖u x - taylorPolynomial m u y x‖ₑ ∂μ ≤
      ENNReal.ofReal ((m ! : ℝ)⁻¹ * (D ^ finrank ℝ E / finrank ℝ E)) *
        rieszPotential (μ.restrict Ω) (m + 1) (iteratedFDeriv ℝ (m + 1) u) x := by
  classical
  let g : E → ℝ≥0∞ := Ω.indicator fun w =>
    ‖iteratedFDeriv ℝ (m + 1) u w‖ₑ * ‖x - w‖ₑ ^ m
  have hg : Measurable g := by
    dsimp only [g]
    rw [← piecewise_eq_indicator]
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hΩ.measurableSet
    have hc := ContinuousOn.continuousOn_iteratedFDeriv hu hΩ le_rfl
    refine (ENNReal.continuous_ofReal.comp_continuousOn
      (hc.norm.mul
        (((continuous_const (y := x)).sub continuous_id).norm.pow m).continuousOn)).congr ?_
    intro w _
    simp [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
  have hpoint : ∀ y ∈ S, ‖u x - taylorPolynomial m u y x‖ₑ ≤
      ENNReal.ofReal (m ! : ℝ)⁻¹ *
        ((∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • (y - x))) * ‖x - y‖ₑ) := by
    intro y hy
    refine (eNorm_sub_taylorPolynomial_le_lintegral
      (fun t ht ↦ hu.contDiffAt (hΩ.mem_nhds (hseg y hy t ht)))).trans ?_
    refine mul_le_mul_right (mul_le_mul_left ?_ _) _
    exact setLIntegral_mono' measurableSet_Ioc fun t ht ↦ by
      simp only [g, indicator_of_mem (hseg y hy t ⟨ht.1.le, ht.2⟩), le_refl]
  have hkernel : ∫⁻ w, g w * ‖x - w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ =
      rieszPotential (μ.restrict Ω) (m + 1) (iteratedFDeriv ℝ (m + 1) u) x := by
    rw [rieszPotential_def, ← lintegral_indicator hΩ.measurableSet]
    refine lintegral_congr_ae ((μ.ae_ne x).mono fun w hw ↦ ?_)
    by_cases hwΩ : w ∈ Ω
    · simp only [g, indicator_of_mem hwΩ]
      rw [mul_assoc, mul_comm ‖iteratedFDeriv ℝ (m + 1) u w‖ₑ,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _
          (by simpa [sub_eq_zero, eq_comm] using hw) eNorm_ne_top]
      congr 2
      ring
    · simp [g, hwΩ]
  calc
    _ ≤ ENNReal.ofReal (m ! : ℝ)⁻¹ *
        ∫⁻ y in S, (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • (y - x))) * ‖x - y‖ₑ ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' hS hpoint
    _ ≤ ENNReal.ofReal (m ! : ℝ)⁻¹ *
        ∫⁻ y in closedBall x D, (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • (y - x))) * ‖x - y‖ₑ ∂μ := by
      gcongr
    _ ≤ ENNReal.ofReal (m ! : ℝ)⁻¹ * (ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
        ∫⁻ w, g w * ‖x - w‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ) := by
      gcongr
      exact setLIntegral_closedBall_lintegral_segment_le hg x D
    _ = _ := by rw [hkernel, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **The averaged Taylor error is the average of the Taylor remainders.** For a compact set `S`
of centres inside an open domain where `u` is `C^m`, and a weight `ψ` continuous on `S` with
`∫ y in S, ψ y ∂μ = 1`, the error at `x` of averaging the degree-`m` Taylor polynomials against
`ψ` is the `ψ`-weighted average of the Taylor remainders. -/
theorem sub_setIntegral_smul_taylorPolynomial_eq_setIntegral_smul_sub [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts μ] {m : ℕ} {ψ : E → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ m u Ω) (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (hψ : ContinuousOn ψ S) (hψ1 : ∫ y in S, ψ y ∂μ = 1) :
    u x - ∫ y in S, ψ y • taylorPolynomial m u y x ∂μ =
      ∫ y in S, ψ y • (u x - taylorPolynomial m u y x) ∂μ := by
  have hi : IntegrableOn (fun y ↦ ψ y • taylorPolynomial m u y x) S μ :=
    (hψ.smul ((continuousOn_taylorPolynomial_center hΩ hu x).mono hSΩ)).integrableOn_compact hS
  have hc : IntegrableOn (fun y ↦ ψ y • u x) S μ :=
    (hψ.smul (continuousOn_const (c := u x))).integrableOn_compact hS
  simp_rw [smul_sub]
  rw [integral_sub hc hi, integral_smul_const, hψ1, one_smul]

/-- For a compact set of centres contained in an open domain, with every segment to the
evaluation point `x` lying in the domain and of length at most `D`, averaging the degree-`m`
Taylor polynomial of a `C^(m+1)` function against a continuous weight of integral one bounded
in absolute value by `M` gives an error bounded by `M D^n / (n m!)` times the order-`(m+1)` Riesz
potential of the top derivative. The ambient dimension `n` is positive. -/
theorem eNorm_sub_integral_smul_taylorPolynomial_le [Nontrivial E] {m : ℕ} {ψ : E → ℝ} {M : ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ (m + 1) u Ω)
    (hS : IsCompact S)
    (hseg : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω)
    (hD : S ⊆ closedBall x D) (hψ : ContinuousOn ψ S)
    (hψ1 : (∫ y in S, ψ y ∂μ) = 1) (hM : ∀ y ∈ S, ‖ψ y‖ ≤ M) :
    ‖u x - (∫ y in S, ψ y • taylorPolynomial m u y x ∂μ)‖ₑ ≤
      ENNReal.ofReal M * ENNReal.ofReal ((m ! : ℝ)⁻¹ * (D ^ finrank ℝ E / finrank ℝ E)) *
        rieszPotential (μ.restrict Ω) (m + 1) (iteratedFDeriv ℝ (m + 1) u) x := by
  have hSΩ : S ⊆ Ω := fun y hy ↦ by simpa using hseg y hy 1 (by simp)
  rw [sub_setIntegral_smul_taylorPolynomial_eq_setIntegral_smul_sub hΩ
    (hu.of_le (by exact_mod_cast m.le_succ)) hS hSΩ hψ hψ1]
  calc
    _ ≤ ∫⁻ y in S, ‖ψ y • (u x - taylorPolynomial m u y x)‖ₑ ∂μ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y in S, ENNReal.ofReal M * ‖u x - taylorPolynomial m u y x‖ₑ ∂μ := by
      refine setLIntegral_mono' hS.measurableSet fun y hy ↦ ?_
      rw [eNorm_smul]
      exact mul_le_mul_left (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hM y hy)) _
    _ = ENNReal.ofReal M * ∫⁻ y in S, ‖u x - taylorPolynomial m u y x‖ₑ ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      exact setLIntegral_eNorm_sub_taylorPolynomial_le hΩ hu hS.measurableSet hseg hD

end Normed

section Euclidean

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Set (EuclideanSpace ℝ ι)} {u ψ : EuclideanSpace ℝ ι → ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} {M : ℝ}

/-- The error of the degree-`m` averaged Taylor polynomial of an `Lᵖ` class admitting a
`C^(m+1)` representative on a bounded open domain, star-convex about each point in the topological
support of
a compactly supported `C^m` cutoff of integral one and absolute bound `M`, is pointwise bounded
by the order-`(m+1)` Riesz potential of the top derivative times `M (diam Ω)^n / (n m!)`.
The Euclidean dimension `n` is positive. -/
theorem eNorm_sub_averagedTaylorPolynomialLp_le_rieszPotential
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : ContDiffOn ℝ (m + 1) u Ω)
    (hψ : ContDiff ℝ m ψ) (hc : HasCompactSupport ψ)
    (hstar : ∀ y ∈ tsupport ψ, StarConvex ℝ y Ω)
    (hψ1 : (∫ y, ψ y ∂μ) = 1) (hM : ∀ y ∈ tsupport ψ, ‖ψ y‖ ≤ M)
    {f : Lp ℝ p (μ.restrict Ω)} (hf : (f : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] u)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    ‖u x - (averagedTaylorPolynomialLp (μ.restrict Ω) p m ψ hψ hc f :
      EuclideanSpace ℝ ι → ℝ) x‖ₑ ≤
      ENNReal.ofReal M *
        ENNReal.ofReal ((m ! : ℝ)⁻¹ * (diam Ω ^ Fintype.card ι / Fintype.card ι)) *
        rieszPotential (μ.restrict Ω) (m + 1) (iteratedFDeriv ℝ (m + 1) u) x := by
  have hne : Ω.Nonempty := ⟨x, hx⟩
  have hsΩ : tsupport ψ ⊆ Ω := fun y hy ↦ (hstar y hy).mem hne
  rw [averagedTaylorPolynomialLp_restrict_eq_integral_taylorPolynomial p hψ hc hsΩ
    (fun y hy ↦ (hu.of_le (by exact_mod_cast m.le_succ)).contDiffAt (hΩ.mem_nhds (hsΩ hy))) hf]
  simp_rw [mul_comm _ (ψ _), ← smul_eq_mul (ψ _)]
  have hψS : (∫ y in tsupport ψ, ψ y ∂μ) = 1 := setIntegral_tsupport.trans hψ1
  have hseg : ∀ y ∈ tsupport ψ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun y hy t ht ↦
    (hstar y hy).add_smul_center_sub_mem hx ht.1 ht.2
  have hD : tsupport ψ ⊆ closedBall x (diam Ω) := fun y hy ↦
    mem_closedBall.mpr (dist_le_diam_of_mem hb (hsΩ hy) hx)
  have hi : (∫ y in tsupport ψ, ψ y • taylorPolynomial m u y x ∂μ) =
      ∫ y, ψ y • taylorPolynomial m u y x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport hy]
  simpa only [hi, finrank_euclideanSpace] using
    (eNorm_sub_integral_smul_taylorPolynomial_le (μ := μ) hΩ hu hc hseg hD
      hψ.continuous.continuousOn hψS hM :
      ‖u x - (∫ y in tsupport ψ, ψ y • taylorPolynomial m u y x ∂μ)‖ₑ ≤ _)

/-- The `Lᵖ` error of the averaged Taylor polynomial of degree `m` for a class admitting a
`C^(m+1)` representative on a bounded open domain, star-convex about each point of the topological
support
of a compactly supported `C^m` cutoff of integral one and absolute bound `M`.
For positive dimension `n` and `1 ≤ p ≤ ∞`, the error is at most
`M μ(ball 0 1) (diam Ω)^(n+m+1) / (m+1)!` times the `Lᵖ` norm of the top derivative. -/
theorem eLpNorm_sub_averagedTaylorPolynomialLp_le
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : ContDiffOn ℝ (m + 1) u Ω)
    (hψ : ContDiff ℝ m ψ) (hc : HasCompactSupport ψ)
    (hstar : ∀ y ∈ tsupport ψ, StarConvex ℝ y Ω)
    (hψ1 : (∫ y, ψ y ∂μ) = 1) (hM : ∀ y ∈ tsupport ψ, ‖ψ y‖ ≤ M)
    {f : Lp ℝ p (μ.restrict Ω)} (hf : (f : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] u) :
    eLpNorm (fun x ↦ u x - (averagedTaylorPolynomialLp (μ.restrict Ω) p m ψ hψ hc f :
      EuclideanSpace ℝ ι → ℝ) x) p (μ.restrict Ω) ≤
      ENNReal.ofReal M *
        ENNReal.ofReal (μ.real (ball 0 1) / ((m + 1)! : ℝ) * diam Ω ^ (Fintype.card ι + m + 1)) *
        eLpNorm (iteratedFDeriv ℝ (m + 1) u) p (μ.restrict Ω) := by
  let Q := averagedTaylorPolynomialLp (μ.restrict Ω) p m ψ hψ hc f
  let C := ENNReal.ofReal M *
    ENNReal.ofReal ((m ! : ℝ)⁻¹ * (diam Ω ^ Fintype.card ι / Fintype.card ι))
  have hQu : AEStronglyMeasurable (fun x ↦ u x - (Q : EuclideanSpace ℝ ι → ℝ) x) (μ.restrict Ω) :=
    ((Lp.aestronglyMeasurable f).congr hf).sub
      (contDiff_of_mem_polynomialsDegLE (n := 0) Q.property).continuous.aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂μ.restrict Ω, ‖u x - (Q : EuclideanSpace ℝ ι → ℝ) x‖ₑ ≤
      C * rieszPotential (μ.restrict Ω) (m + 1) (iteratedFDeriv ℝ (m + 1) u) x :=
    (ae_restrict_mem hΩ.measurableSet).mono fun x hx ↦
      eNorm_sub_averagedTaylorPolynomialLp_le_rieszPotential hΩ hb hu hψ hc hstar hψ1 hM hf hx
  have hp : 1 ≤ p := Fact.out
  calc
    _ ≤ eLpNorm (fun x ↦ C * rieszPotential (μ.restrict Ω) (m + 1)
        (iteratedFDeriv ℝ (m + 1) u) x) p (μ.restrict Ω) :=
      eLpNorm_mono_eNorm_ae hQu (by simpa using hpoint)
    _ = C * eLpNorm (rieszPotential (μ.restrict Ω) (m + 1) (iteratedFDeriv ℝ (m + 1) u))
        p (μ.restrict Ω) :=
      eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hp)
    _ ≤ C * (ENNReal.ofReal ((Fintype.card ι : ℝ) * μ.real (ball 0 1) / (m + 1) *
        diam Ω ^ (m + 1 : ℝ)) * eLpNorm (iteratedFDeriv ℝ (m + 1) u) p (μ.restrict Ω)) := by
      gcongr
      simpa only [finrank_euclideanSpace] using
        eLpNorm_rieszPotential_restrict_le (μ := μ) hb (α := (m : ℝ) + 1) (by positivity) hp
          (iteratedFDeriv ℝ (m + 1) u)
    _ = _ := by
      dsimp only [C]
      rw [← mul_assoc, mul_assoc (ENNReal.ofReal M), ← ENNReal.ofReal_mul (by positivity)]
      congr 3
      rw [← Nat.cast_succ, Real.rpow_natCast, Nat.factorial_succ]
      push_cast
      simp only [pow_add, pow_succ]
      have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp

/-- **Diameter estimate for the smooth averaged Taylor remainder.** On a bounded open domain
star-convex about every point of a ball of radius `ρ > 0`, with diameter at most `γ ρ`,
the `Lᵖ` error of averaging the degree-`m` Taylor polynomial using the normalized ball bump is
bounded by `(4γ)^n / (m+1)!` times the `(m+1)`st power of the diameter and the `Lᵖ` norm of the
top derivative. Here the representative is `C^(m+1)` on the domain, `n > 0`, and
`1 ≤ p ≤ ∞`. -/
theorem eLpNorm_sub_averagedTaylorPolynomialLp_ballBump_le
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : ContDiffOn ℝ (m + 1) u Ω)
    {x₀ : EuclideanSpace ℝ ι} {ρ γ : ℝ} (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω) (hdiam : diam Ω ≤ γ * ρ)
    {f : Lp ℝ p (μ.restrict Ω)} (hf : (f : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] u) :
    eLpNorm (fun x ↦ u x - (averagedTaylorPolynomialLp (μ.restrict Ω) p m
      ((ballBump x₀ hρ).normed μ) ((ballBump x₀ hρ).contDiff_normed)
      ((ballBump x₀ hρ).hasCompactSupport_normed) f : EuclideanSpace ℝ ι → ℝ) x)
      p (μ.restrict Ω) ≤
      ENNReal.ofReal ((4 * γ) ^ Fintype.card ι / ((m + 1)! : ℝ) * diam Ω ^ (m + 1)) *
        eLpNorm (iteratedFDeriv ℝ (m + 1) u) p (μ.restrict Ω) := by
  let M : ℝ := (4 ^ Fintype.card ι / μ.real (ball 0 1)) * (ρ ^ Fintype.card ι)⁻¹
  have hM : ∀ y, ‖(ballBump x₀ hρ).normed μ y‖ ≤ M := by
    intro y
    simpa only [M, finrank_euclideanSpace, Real.rpow_neg hρ.le, Real.rpow_natCast] using
      norm_normed_ballBump_le μ x₀ hρ y
  refine (eLpNorm_sub_averagedTaylorPolynomialLp_le hΩ hb hu
    ((ballBump x₀ hρ).contDiff_normed) ((ballBump x₀ hρ).hasCompactSupport_normed)
    (fun y hy ↦ hstar y (tsupport_normed_ballBump_subset_ball μ x₀ hρ hy))
    ((ballBump x₀ hρ).integral_normed) (fun y _ ↦ hM y) hf).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ M)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hρpow : ρ ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hρ.ne'
  have hball := (measureReal_ball_pos μ (0 : EuclideanSpace ℝ ι) one_pos).ne'
  have heq : M * (μ.real (ball 0 1) / ((m + 1)! : ℝ) * diam Ω ^ (Fintype.card ι + m + 1)) =
      (4 * (diam Ω / ρ)) ^ Fintype.card ι / ((m + 1)! : ℝ) * diam Ω ^ (m + 1) := by
    dsimp only [M]
    simp only [mul_pow, div_pow, pow_add, pow_succ]
    field_simp
  rw [heq]
  have hγ : diam Ω / ρ ≤ γ := (div_le_iff₀ hρ).mpr hdiam
  gcongr

end Euclidean

end TauCeti
