/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
public import TauCeti.Analysis.PDE.Regularity.HigherIntegrability
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Comparison with a frozen problem for coefficients of small mean oscillation

Let `u ∈ H¹(Ω)` be a weak solution of the divergence-form equation

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in an open set `Ω ⊆ ℝ^{n+1}`,

that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test function `φ`, with a measurable coefficient
matrix `a`, neither symmetric nor continuous in general, uniformly elliptic with constants
`0 < λ ≤ Λ ≤ K λ` on a ball `B_R = B(x₀, R) ⊆ Ω`. Let `A` be a constant matrix, uniformly elliptic
with the same constants, and write `θ(x) = ‖a(x) - A‖` for the deviation of `a` from `A`, in the
operator norm of the attached bilinear forms `TauCeti.PDE.matrixBilinearForm`. This file proves
that `u` is close in energy to a solution of the frozen problem: there is `w ∈ H¹(B_{R/2})` with
`-∂ᵢ(Aⁱʲ ∂ⱼw) = 0` weakly in `B_{R/2}` and

`⨍_{B_{R/2}} ‖∇u - ∇w‖² ≤ C ((⨍_{B_{R/2}} θ / λ)^γ ⨍_{B_R} ‖∇u‖² + λ⁻² ⨍_{B_R} ‖G - c‖²)`

for every constant vector `c` with `G - c ∈ L²(B_R)`, where `γ > 0` and `C` depend only on the
dimension and on `K`
(`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_setAverage_norm_gradient_sub_sq_le`). The
estimate is invariant under dilations, and the coefficients enter only through their mean
deviation `⨍_{B_{R/2}} θ` from `A`; for `A` the average of `a` over `B_{R/2}` this is the mean
oscillation of `a` there. So if `⨍_{B_{R/2}} θ ≤ δ λ`, `⨍_{B_R} ‖∇u‖² ≤ 1` and
`λ⁻² ⨍_{B_R} ‖G - c‖² ≤ δ²`, then `⨍_{B_{R/2}} ‖∇u - ∇w‖² ≤ C (δ^γ + δ²)`. This is the
approximation step of the method of Caffarelli and Peral and of Byun and Wang for `W^{1,p}`
estimates with coefficients of small mean oscillation, in which the solution is compared with a
solution of an equation with constant coefficients.

Unlike Krylov's mean oscillation estimate
(`setAverage_ball_norm_gradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le`, in the
`TauCeti.PDE` namespace), no integrability of `∇u` beyond `L²` is assumed. The gain comes from
Meyers' theorem for an intermediate solution of the homogeneous equation.

## The argument

* **Removing the datum.** On `B_R` let `h` solve `-∂ᵢ(aⁱʲ ∂ⱼh) = 0` with the boundary values of
  `u`. Then `∫_{B_R} ‖∇u - ∇h‖² ≤ λ⁻² ∫_{B_R} ‖G - c‖²`
  (`UniformlyEllipticOn.exists_forall_energyFormH1_eq_zero_setIntegral_norm_gradient_sub_sq_le`,
  in the `TauCeti.PDE` namespace).
* **Higher integrability.** Meyers' theorem for the homogeneous equation
  (`TauCeti.PDE.exists_setLAverage_enorm_gradient_rpow_le_divergence`) gives `ε > 0` with
  `⨍_{B_{R/2}} ‖∇h‖^{2+ε} ≤ C (⨍_{B_R} ‖∇h‖²)^{(2+ε)/2}`.
* **Freezing the coefficients.** On `B_{R/2}` let `w` solve `-∂ᵢ(Aⁱʲ ∂ⱼw) = 0` with the boundary
  values of `h`. Then `∫_{B_{R/2}} ‖∇h - ∇w‖² ≤ (2 / λ²) ∫_{B_{R/2}} θ² ‖∇h‖²`
  (`TauCeti.PDE.UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le`), and Hölder's
  inequality with the exponents `q = (2 + ε)/2` and `q'`, together with `0 ≤ θ ≤ 2Λ`, bounds the
  average of `θ² ‖∇h‖²` by `(2Λ)^{2 - 1/q'} (⨍ θ)^{1/q'} (⨍ ‖∇h‖^{2+ε})^{1/q}`
  (`TauCeti.setAverage_rpow_mul_norm_rpow_le_of_ae_le`). This is where `γ = 1/q'` comes from.
* **Assembly.** The triangle inequality joins the two comparisons, and
  `⨍_{B_R} ‖∇h‖² ≤ 2 ⨍_{B_R} ‖∇u‖² + 2 ⨍_{B_R} ‖∇u - ∇h‖²`.

## Up to the boundary

Let now `Ω` have finite measure, let its complement have density at least `κ > 0` at its points up
to a scale `r₀`, `κ |B(z, r)| ≤ |B(z, r) \ Ω|` for `z ∉ Ω` and `0 < r ≤ r₀` (as for Lipschitz and
Reifenberg-flat domains), let `a` and `A` be uniformly elliptic on `Ω`, and let `u ∈ H¹₀(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`. For every ball `B_R = B(x₀, R)` with `R ≤ r₀`, centred
anywhere, there is a solution `w` of the frozen problem `-∂ᵢ(Aⁱʲ ∂ⱼw) = 0` on `Ω ∩ B_{R/2}`,
vanishing on `∂Ω ∩ B_{R/2}`, with

`⨍_{B_{R/2}} ‖1_Ω ∇u - 1_{Ω ∩ B_{R/2}} ∇w‖²`
`  ≤ C ((⨍_{B_{R/2}} 1_Ω θ / λ)^γ ⨍_{B_R} ‖1_Ω ∇u‖² + λ⁻² ⨍_{B_R} ‖1_Ω G‖²)`,

where `1_Ω ∇u` is the gradient of the zero extension of `u`, and `γ > 0` and `C` depend only on the
dimension, on `K` and on `κ`
(`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_setAverage_norm_indicator_gradient_sub_sq_le`).
It is the approximation step at boundary balls in the method of Byun and Wang for `W^{1,p}`
estimates on Reifenberg-flat domains.

The interior argument needs higher integrability of a solution without datum on `B_R`. At the
boundary this comes from Meyers' estimate up to the boundary
(`TauCeti.PDE.exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence`), which is stated for
solutions in `H¹₀(Ω)` of an equation on all of `Ω`. So the datum is removed globally rather than on
`B_R`: `u = u₁ + u₂`, where `u₁ ∈ H¹₀(Ω)` solves the equation with the datum `1_{B_R} G`, with
`⨍_{B_R} ‖1_Ω ∇u₁‖² ≤ λ⁻² ⨍_{B_R} ‖1_Ω G‖²`, and `u₂ ∈ H¹₀(Ω)` solves it with a datum vanishing on
`B_R`, so that Meyers' estimate bounds `u₂` on `B_{R/2}` by its energy on `B_R`. The coefficients of
`u₂` are then frozen on `Ω ∩ B_{R/2}` exactly as in the interior, with the deviation `1_Ω θ` and the
gradient `1_Ω ∇u₂` in Hölder's inequality.

## References

* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310.
* N. G. Meyers, *An Lᵖ-estimate for the gradient of solutions of second order elliptic divergence
  equations*, Ann. Scuola Norm. Sup. Pisa **17** (1963), 189–206.
-/

public section

open InnerProductSpace MeasureTheory Metric Module TopologicalSpace
open scoped Distributions Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- A Meyers-type bound `⨍⁻_s ‖g‖ₑ^{2+ε} ≤ C (⨍⁻_t ‖g‖ₑ²)^{(2+ε)/2}` in lower averages, for
`g ∈ L^{2+ε}(s)` and `g ∈ L²(t)`, is the same bound in Bochner averages. -/
private theorem setAverage_norm_rpow_le_of_setLAverage_le {X F : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup F] {s t : Set X} {g : X → F} {ε : ℝ} {C : ℝ≥0}
    (hε : 0 < ε) (hs : MemLp g (ENNReal.ofReal (2 + ε)) (μ.restrict s))
    (ht : MemLp g 2 (μ.restrict t))
    (h : ⨍⁻ x in s, ‖g x‖ₑ ^ (2 + ε) ∂μ ≤ C * (⨍⁻ x in t, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((2 + ε) / 2)) :
    ⨍ x in s, ‖g x‖ ^ (2 + ε) ∂μ ≤ C * (⨍ x in t, ‖g x‖ ^ 2 ∂μ) ^ ((2 + ε) / 2) := by
  have hε2 : 0 < 2 + ε := by linarith
  have hint : IntegrableOn (fun x => ‖g x‖ ^ (2 + ε)) s μ := by
    have h' := hs.integrable_norm_rpow (by simpa using hε2) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hε2.le] at h'
  have hint2 : IntegrableOn (fun x => ‖g x‖ ^ (2 : ℝ)) t μ := by
    have h' := ht.integrable_norm_pow two_ne_zero
    simp only [← Real.rpow_two] at h'
    exact h'
  have hl := ofReal_setAverage_norm_rpow hε2.le hint
  have hr := ofReal_setAverage_norm_rpow zero_le_two hint2
  simp only [Real.rpow_two] at hr
  have hA0 : 0 ≤ ⨍ x in t, ‖g x‖ ^ 2 ∂μ := average_nonneg fun x => by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_rpow_of_nonneg hA0 (by positivity), hl, hr, ENNReal.ofReal_coe_nnreal]
  exact h

/-- **Meyers' estimate for the homogeneous equation, in Bochner averages.** For a bound `K` on the
ellipticity ratio there are `ε > 0` and `C ≥ 0` such that every solution `h ∈ H¹(B_R)` of
`-∂ᵢ(aⁱʲ ∂ⱼh) = 0`, for `a` measurable and uniformly elliptic on `B_R = B(x₀, R)` with constants
`λ ≤ Λ ≤ K λ`, has `∇h ∈ L^{2+ε}(B_{R/2})` with
`⨍_{B_{R/2}} ‖∇h‖^{2+ε} ≤ C (⨍_{B_R} ‖∇h‖²)^{(2+ε)/2}`. -/
private theorem exists_memLp_and_setAverage_norm_gradient_rpow_le (K : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
        {h : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2},
      UniformlyEllipticOn (ball x₀ R) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (ball x₀ R)) →
      (∀ v : W1p0 volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        energyFormH1 a 0 0 h (v : W1p volume _ 2) = 0) →
      MemLp (W1p.gradient h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
          (ENNReal.ofReal (2 + ε)) (volume.restrict (ball x₀ (R / 2))) ∧
        ⨍ x in ball x₀ (R / 2), ‖W1p.gradient h x‖ ^ (2 + ε) ≤
          C * (⨍ x in ball x₀ R, ‖W1p.gradient h x‖ ^ 2) ^ ((2 + ε) / 2) := by
  obtain ⟨A₀, hM⟩ := exists_setLAverage_enorm_gradient_rpow_le_divergence
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
  obtain ⟨A₁, hL⟩ := exists_memLp_gradient_ball_divergence
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
  have hd : 0 < finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := Module.finrank_pos
  -- Both forms of Meyers' theorem apply below the smaller of their two gains.
  set ε := min (meyersGain (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (A₀ * (1 + K ^ 2)))
    (meyersGain (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (A₁ * (1 + K ^ 2)))
  have hε : 0 < ε := lt_min (meyersGain_pos hd (neg_one_lt_zero.trans_le (by positivity)))
    (meyersGain_pos hd (neg_one_lt_zero.trans_le (by positivity)))
  obtain ⟨C, hC⟩ := hM K ε hε (min_le_left _ _)
  refine ⟨ε, hε, C, C.coe_nonneg, fun {a lam Lam x₀ R h} ha hK ham hh => ?_⟩
  have hε2 : 0 < 2 + ε := by linarith
  -- `h` solves the equation with the divergence datum `0`.
  have heq : ∀ v : W1p0 volume (⟨ball x₀ R, isOpen_ball⟩ : Opens _) 2,
      energyFormH1 a 0 0 h (v : W1p volume _ 2) =
        -∫ x in (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
          ⟪(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x,
            W1p.gradient (v : W1p volume
              (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) x⟫_ℝ :=
      fun v => by
    simp [hh v]
  have hmem := hL K ε hε (min_le_right _ _) ha hK ham MemLp.zero heq subset_rfl MemLp.zero
  refine ⟨hmem, ?_⟩
  have hbound := hC ha hK ham MemLp.zero heq subset_rfl
  simp only [Pi.zero_apply, eNorm_zero, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hε2,
    laverage_zero, add_zero] at hbound
  exact setAverage_norm_rpow_le_of_setLAverage_le hε hmem (Lp.memLp _) hbound

/-- The power of the coefficient bound left by Hölder's inequality in the comparison: if
`0 ≤ L ≤ 2 K λ` with `2 K ≥ 1` and `s > 1`, then
`(L^{2s - 1} Θ)^{1/s} ≤ (2K)² λ² (Θ / λ)^{1/s}`. -/
private theorem rpow_mul_rpow_le_sq_mul_sq_mul {L Θ lam K s : ℝ} (hΘ : 0 ≤ Θ) (hlam : 0 < lam)
    (hK : 1 ≤ 2 * K) (hL0 : 0 ≤ L) (hL : L ≤ 2 * K * lam) (hs : 1 < s) :
    (L ^ (2 * s - 1) * Θ) ^ s⁻¹ ≤ (2 * K) ^ 2 * lam ^ 2 * (Θ / lam) ^ s⁻¹ := by
  have hM : 0 < 2 * K * lam := by positivity
  have hexp : 0 ≤ 2 * s - 1 := by linarith
  calc (L ^ (2 * s - 1) * Θ) ^ s⁻¹ ≤ ((2 * K * lam) ^ (2 * s - 1) * Θ) ^ s⁻¹ := by gcongr
    _ = (2 * K * lam) ^ (2 : ℝ) * (Θ / (2 * K * lam)) ^ s⁻¹ := by
        have he : (2 * s - 1) * s⁻¹ = 2 - s⁻¹ := by field_simp
        rw [Real.mul_rpow (by positivity) hΘ, ← Real.rpow_mul hM.le, he, Real.rpow_sub hM,
          Real.div_rpow hΘ hM.le]
        ring
    _ ≤ (2 * K * lam) ^ (2 : ℝ) * (Θ / lam) ^ s⁻¹ := by
        gcongr
        nlinarith
    _ = (2 * K) ^ 2 * lam ^ 2 * (Θ / lam) ^ s⁻¹ := by
        rw [Real.rpow_two, mul_pow]

/-- **Hölder's inequality with a Meyers-type bound.** Let `0 ≤ θ ≤ 2Λ` almost everywhere on `s`,
with `0 < λ ≤ Λ ≤ K λ`, and let `g ∈ L^{2+ε}(s)` satisfy
`⨍_s ‖g‖^{2+ε} ≤ C (⨍_t ‖g‖²)^{(2+ε)/2}`. With `q = (2 + ε)/2` and `q'` its conjugate exponent,
`⨍_s θ² ‖g‖² ≤ (2K)² λ² ((⨍_s θ) / λ)^{1/q'} C^{1/q} ⨍_t ‖g‖²`. -/
private theorem setAverage_sq_mul_norm_sq_le_of_setAverage_rpow_le {X F : Type*}
    [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] {s t : Set X} {θ : X → ℝ}
    {g : X → F} {ε C lam Lam K : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hlam : 0 < lam)
    (hlL : lam ≤ Lam) (hK : Lam ≤ K * lam) (hθm : AEStronglyMeasurable θ (μ.restrict s))
    (hθ : ∀ᵐ x ∂μ.restrict s, 0 ≤ θ x ∧ θ x ≤ 2 * Lam)
    (hg : MemLp g (ENNReal.ofReal (2 + ε)) (μ.restrict s))
    (hgt : ⨍ x in s, ‖g x‖ ^ (2 + ε) ∂μ ≤ C * (⨍ x in t, ‖g x‖ ^ 2 ∂μ) ^ ((2 + ε) / 2)) :
    ⨍ x in s, θ x ^ 2 * ‖g x‖ ^ 2 ∂μ ≤
      (2 * K) ^ 2 * lam ^ 2 * ((⨍ x in s, θ x ∂μ) / lam) ^ ((2 + ε) / 2).conjExponent⁻¹ *
        (C ^ ((2 + ε) / 2)⁻¹ * ⨍ x in t, ‖g x‖ ^ 2 ∂μ) := by
  set q : ℝ := (2 + ε) / 2 with hq_def
  have hq : q.HolderConjugate q.conjExponent :=
    Real.HolderConjugate.conjExponent (by rw [hq_def]; linarith)
  have h2q : 2 * q = 2 + ε := by rw [hq_def]; ring
  have hHol := setAverage_rpow_mul_norm_rpow_le_of_ae_le (γ := 2) one_le_two hq hθm hθ
    (by rwa [h2q])
  simp only [Real.rpow_two, h2q] at hHol
  have hH0 : 0 ≤ ⨍ x in t, ‖g x‖ ^ 2 ∂μ := average_nonneg fun x => by positivity
  have hΘ0 : 0 ≤ ⨍ x in s, θ x ∂μ := average_nonneg_of_ae (hθ.mono fun x hx => hx.1)
  have hK1 : 1 ≤ K := (le_mul_iff_one_le_left hlam).1 (hlL.trans hK)
  -- Meyers' bound, raised to the power `1/q`.
  have hgq : (⨍ x in s, ‖g x‖ ^ (2 + ε) ∂μ) ^ q⁻¹ ≤ C ^ q⁻¹ * ⨍ x in t, ‖g x‖ ^ 2 ∂μ := by
    refine (Real.rpow_le_rpow (average_nonneg fun x => by positivity) hgt
      (inv_nonneg.2 hq.pos.le)).trans_eq ?_
    rw [Real.mul_rpow hC (Real.rpow_nonneg hH0 _), Real.rpow_rpow_inv hH0 hq.pos.ne']
  exact hHol.trans (mul_le_mul (rpow_mul_rpow_le_sq_mul_sq_mul hΘ0 hlam (by linarith)
    (by linarith) (by linarith) hq.symm.lt) hgq (Real.rpow_nonneg (average_nonneg fun x => by
      positivity) _) (mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hΘ0 hlam.le) _)))

/-- The deviation `θ = ‖a - A‖` of `a` from a constant matrix `A`, on a measurable set `s` inside
a set `U` where both are uniformly elliptic with constants `λ ≤ Λ`: it is at most `2Λ` on `s`,
lies between `0` and `2Λ` almost everywhere on `s`, and is a.e.-strongly measurable there when `a`
is a.e.-strongly measurable on `U`. -/
private theorem norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    {U s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (ha : UniformlyEllipticOn U a lam Lam)
    (hA : UniformlyEllipticOn U (fun _ => A) lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict U)) (hs : MeasurableSet s) (hsU : s ⊆ U) :
    (∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam) ∧
      (∀ᵐ x ∂volume.restrict s, 0 ≤ ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ∧
        ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam) ∧
      AEStronglyMeasurable (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖)
        (volume.restrict s) := by
  have hθK : ∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam :=
    fun x hx => hA.norm_matrixBilinearForm_sub_le_two_mul (hsU hx)
      (ha.opNorm_matrixBilinearForm_le (hsU hx))
  exact ⟨hθK, (ae_restrict_mem hs).mono fun x hx =>
    ⟨norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A), hθK x hx⟩,
    aestronglyMeasurable_norm_matrixBilinearForm_sub
      (ham.mono_measure (Measure.restrict_mono hsU le_rfl)) A⟩

/-- The deviation `θ = ‖a - A‖` extended by zero off a measurable set `U` where `a` and the
constant matrix `A` are uniformly elliptic with constants `λ ≤ Λ`: `1_U θ` lies between `0` and
`2Λ` everywhere, and it is a.e.-strongly measurable when `a` is a.e.-strongly measurable on `U`. -/
private theorem indicator_norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (ha : UniformlyEllipticOn U a lam Lam)
    (hA : UniformlyEllipticOn U (fun _ => A) lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict U)) (hU : MeasurableSet U) :
    (∀ x, 0 ≤ U.indicator (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x ∧
        U.indicator (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x ≤ 2 * Lam) ∧
      AEStronglyMeasurable
        (U.indicator fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) volume := by
  obtain ⟨hθA, -, hθm⟩ :=
    norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable ha hA ham hU le_rfl
  refine ⟨fun x => ?_, (aestronglyMeasurable_indicator_iff hU).2 hθm⟩
  by_cases hx : x ∈ U
  · simp only [Set.indicator_of_mem hx]
    exact ⟨norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A), hθA x hx⟩
  · simp [Set.indicator_of_notMem hx, ha.upper_nonneg]

/-- **The frozen comparison for the homogeneous equation.** For a bound `K` on the ellipticity
ratio there are `0 < γ ≤ 1` and `C ≥ 0` such that the following holds. Let `a` be measurable and
uniformly elliptic on `B_R = B(x₀, R)` with constants `λ ≤ Λ ≤ K λ`, let `A` be a constant matrix,
uniformly elliptic there with the same constants, and let `h ∈ H¹(B_R)` solve
`-∂ᵢ(aⁱʲ ∂ⱼh) = 0`. Then there is `w ∈ H¹(B_{R/2})` solving `-∂ᵢ(Aⁱʲ ∂ⱼw) = 0` with
`⨍_{B_{R/2}} ‖∇h - ∇w‖² ≤ C ((⨍_{B_{R/2}} ‖a - A‖) / λ)^γ ⨍_{B_R} ‖∇h‖²`; the proof takes for `w`
the solution with the boundary values of `h`. -/
private theorem exists_setAverage_norm_gradient_sub_sq_le_of_forall_energyFormH1_eq_zero (K : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
        {h : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2},
      UniformlyEllipticOn (ball x₀ R) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (ball x₀ R)) →
      UniformlyEllipticOn (ball x₀ R) (fun _ => A) lam Lam → 0 < R →
      (∀ v : W1p0 volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        energyFormH1 a 0 0 h (v : W1p volume _ 2) = 0) →
      ∃ w : W1p volume
          (⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        (∀ v : W1p0 volume
            (⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
          energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0) ∧
        ⨍ x in ball x₀ (R / 2), ‖W1p.gradient h x - W1p.gradient w x‖ ^ 2 ≤
          C * (((⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) /
            lam) ^ γ * ⨍ x in ball x₀ R, ‖W1p.gradient h x‖ ^ 2) := by
  obtain ⟨ε, hε, CM, hCM, hM⟩ := exists_memLp_and_setAverage_norm_gradient_rpow_le (n := n) K
  have hq : ((2 + ε) / 2).HolderConjugate ((2 + ε) / 2).conjExponent :=
    Real.HolderConjugate.conjExponent (by linarith)
  refine ⟨((2 + ε) / 2).conjExponent⁻¹, inv_pos.2 hq.symm.pos,
    inv_le_one_of_one_le₀ hq.symm.lt.le, 2 * (2 * K) ^ 2 * CM ^ ((2 + ε) / 2)⁻¹, by positivity,
    fun {a A lam Lam x₀ R h} ha hK ham hA hR hh0 => ?_⟩
  have hsub2 : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hB2 : (⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      ⟨ball x₀ R, isOpen_ball⟩ := hsub2
  have hmono2 := Measure.restrict_mono (μ := volume) hsub2 le_rfl
  obtain ⟨hmem, hmey⟩ := hM ha hK ham hh0
  -- `w` is the replacement of `h` on `B_{R/2}` for the frozen operator.
  obtain ⟨w, hhw, hw0⟩ :=
    (hA.mono_set hsub2).exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_zero
      (Omega := ⟨ball x₀ (R / 2), isOpen_ball⟩) aestronglyMeasurable_const subset_rfl
      (W1p.restrictL hB2 h)
  refine ⟨w, hw0, ?_⟩
  -- On `B_{R/2}`, the deviation `θ = ‖a - A‖` lies between `0` and `2Λ`.
  obtain ⟨hθK, hθ, hθm⟩ :=
    norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable ha hA ham measurableSet_ball
      hsub2
  -- The comparison between `h` and `w`, weighted by `θ²`.
  have hcomp := UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le
    (Omega := ⟨ball x₀ R, isOpen_ball⟩) (B := ⟨ball x₀ (R / 2), isOpen_ball⟩) (hA.mono_set hsub2)
    hB2 (ham.mono_measure hmono2) hθK (G := 0)
    (fun φ => by simpa using hh0 ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩) (c := 0)
    (by simp only [Pi.zero_apply, sub_zero]; exact MemLp.zero) hhw hw0
  simp only [Opens.coe_mk, Pi.zero_apply, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero, add_zero] at hcomp
  have key := setAverage_sq_mul_norm_sq_le_of_setAverage_rpow_le hε hCM ha.pos ha.le hK hθm hθ
    hmem hmey
  calc ⨍ x in ball x₀ (R / 2), ‖W1p.gradient h x - W1p.gradient w x‖ ^ 2
      ≤ 2 / lam ^ 2 * ⨍ x in ball x₀ (R / 2),
          ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 * ‖W1p.gradient h x‖ ^ 2 := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left hcomp (inv_nonneg.2 measureReal_nonneg)
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by
        have := ha.pos
        field_simp

/-- The factor `((⨍_{B(x₀, r)} θ) / λ)^γ` of the comparisons is at most `2K` when
`0 ≤ θ ≤ 2Λ` almost everywhere on `B(x₀, r)`, `r > 0`, with `0 < λ ≤ Λ ≤ K λ` and `0 ≤ γ ≤ 1`:
then `2Λ ≤ 2Kλ` and `2K ≥ 1`. -/
private theorem rpow_setAverage_div_le_two_mul {θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {lam Lam K γ r : ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hlam : 0 < lam) (hlL : lam ≤ Lam)
    (hK : Lam ≤ K * lam) (hr : 0 < r) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hθm : AEStronglyMeasurable θ (volume.restrict (ball x₀ r)))
    (hθ : ∀ᵐ x ∂volume.restrict (ball x₀ r), 0 ≤ θ x ∧ θ x ≤ 2 * Lam) :
    0 ≤ ((⨍ x in ball x₀ r, θ x) / lam) ^ γ ∧ ((⨍ x in ball x₀ r, θ x) / lam) ^ γ ≤ 2 * K := by
  have hK1 : 1 ≤ K := (le_mul_iff_one_le_left hlam).1 (hlL.trans hK)
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hΘ0 : 0 ≤ ⨍ x in ball x₀ r, θ x := average_nonneg_of_ae (hθ.mono fun x hx => hx.1)
  have hΘ : (⨍ x in ball x₀ r, θ x) ≤ 2 * Lam :=
    (average_mono_ae (Integrable.of_bound hθm (2 * Lam) (hθ.mono fun x hx => by
      rw [Real.norm_of_nonneg hx.1]; exact hx.2)) (integrable_const _)
      (hθ.mono fun x hx => hx.2)).trans_eq
      (setAverage_const (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne _)
  refine ⟨Real.rpow_nonneg (div_nonneg hΘ0 hlam.le) _, ?_⟩
  calc _ ≤ (2 * K) ^ γ := Real.rpow_le_rpow (div_nonneg hΘ0 hlam.le)
        ((div_le_iff₀ hlam).2 (by linarith)) hγ0
    _ ≤ (2 * K) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1
    _ = 2 * K := Real.rpow_one _

/-- **Removing the datum, in averages.** Let `a` be measurable and uniformly elliptic on
`B_R = B(x₀, R) ⊆ Ω`, and let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly on `Ω`. For `c` with
`G - c ∈ L²(B_R)`, there is `h ∈ H¹(B_R)` solving `-∂ᵢ(aⁱʲ ∂ⱼh) = 0` (in the proof, the solution
with the boundary values of `u`) with `⨍_{B_R} ‖∇u - ∇h‖² ≤ λ⁻² ⨍_{B_R} ‖G - c‖²`, and hence
`⨍_{B_R} ‖∇h‖² ≤ 2 (⨍_{B_R} ‖∇u‖² + λ⁻² ⨍_{B_R} ‖G - c‖²)`. -/
private theorem exists_forall_energyFormH1_eq_zero_setAverage_norm_gradient_sub_sq_le_div
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {u : W1p volume Omega 2} {x₀ c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (ha : UniformlyEllipticOn (ball x₀ R) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    (hball : ball x₀ R ⊆ Omega) (hGc : MemLp (fun x => G x - c) 2 (volume.restrict (ball x₀ R))) :
    ∃ h : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      (∀ v : W1p0 volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        energyFormH1 a 0 0 h (v : W1p volume _ 2) = 0) ∧
      ⨍ x in ball x₀ R, ‖W1p.gradient u x - W1p.gradient h x‖ ^ 2 ≤
        (⨍ x in ball x₀ R, ‖G x - c‖ ^ 2) / lam ^ 2 ∧
      ⨍ x in ball x₀ R, ‖W1p.gradient h x‖ ^ 2 ≤
        2 * ((⨍ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2) +
          (⨍ x in ball x₀ R, ‖G x - c‖ ^ 2) / lam ^ 2) := by
  obtain ⟨h, hh0, hE⟩ :=
    ha.exists_forall_energyFormH1_eq_zero_setIntegral_norm_gradient_sub_sq_le ham hu hball hGc
  have huR : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → _) 2
      (volume.restrict (ball x₀ R)) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hE' : ⨍ x in ball x₀ R, ‖W1p.gradient u x - W1p.gradient h x‖ ^ 2 ≤
      (⨍ x in ball x₀ R, ‖G x - c‖ ^ 2) / lam ^ 2 := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hE (inv_nonneg.2 measureReal_nonneg)
  refine ⟨h, hh0, hE', (setAverage_le_mul_add_of_ae_le (huR.integrable_norm_pow two_ne_zero)
    ((huR.sub (Lp.memLp (W1p.gradient h))).integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun x => by positivity) (ae_of_all _ fun x => ?_)).trans
      (by gcongr; exact hE')⟩
  -- Pointwise, `‖∇h‖ ≤ ‖∇u‖ + ‖∇u - ∇h‖`.
  have h1 := norm_sub_le (W1p.gradient u x) (W1p.gradient u x - W1p.gradient h x)
  rw [sub_sub_cancel] at h1
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans add_sq_le

/-- The bookkeeping of the constants in the comparison: if `C₁, T, U, G ≥ 0` and `T ≤ 2K`, then
`2 (N G + C₁ T · 2 (U + G)) ≤ (2N + 4 C₁ (1 + 2K)) (T U + G)` for `N ≥ 0`. -/
private theorem two_mul_add_le_mul_add {N C₁ T U G K : ℝ} (hN : 0 ≤ N) (hC₁ : 0 ≤ C₁)
    (hT0 : 0 ≤ T) (hT : T ≤ 2 * K) (hU : 0 ≤ U) (hG : 0 ≤ G) :
    2 * (N * G + C₁ * (T * (2 * (U + G)))) ≤ (2 * N + 4 * C₁ * (1 + 2 * K)) * (T * U + G) := by
  have e : (2 * N + 4 * C₁ * (1 + 2 * K)) * (T * U + G) -
      2 * (N * G + C₁ * (T * (2 * (U + G)))) =
        (2 * N + 8 * K * C₁) * (T * U) + 4 * C₁ * (1 + 2 * K - T) * G := by
    ring
  refine sub_nonneg.1 (e ▸ add_nonneg (mul_nonneg (by nlinarith) (mul_nonneg hT0 hU))
    (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hG))

/-- **Comparison with a frozen problem for coefficients of small mean oscillation.** For a bound
`K` on the ellipticity ratio there are an exponent `γ > 0` and a constant `C`, depending only on
`n` and `K`, with the following property. Let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly on
an open set `Ω ⊆ ℝ^{n+1}`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test function `φ`.
Let `B_R = B(x₀, R) ⊆ Ω`, let `a` be measurable and uniformly elliptic on `B_R` with constants
`0 < λ ≤ Λ ≤ K λ`, and let `A` be a constant matrix, uniformly elliptic on `B_R` with the same
constants. Then for every constant vector `c` with `G - c ∈ L²(B_R)` there is `w ∈ H¹(B_{R/2})`
solving `-∂ᵢ(Aⁱʲ ∂ⱼw) = 0` weakly on `B_{R/2}` with

`⨍_{B_{R/2}} ‖∇u - ∇w‖² ≤ C ((⨍_{B_{R/2}} θ / λ)^γ ⨍_{B_R} ‖∇u‖² + λ⁻² ⨍_{B_R} ‖G - c‖²)`,

where `θ(x) = ‖a(x) - A‖` in the operator norm of the attached bilinear forms. -/
theorem exists_forall_energyFormH1_eq_zero_setAverage_norm_gradient_sub_sq_le (K : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ,
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p volume Omega 2} {x₀ c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
      UniformlyEllipticOn (ball x₀ R) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (ball x₀ R)) →
      UniformlyEllipticOn (ball x₀ R) (fun _ => A) lam Lam →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
      ball x₀ R ⊆ Omega → MemLp (fun x => G x - c) 2 (volume.restrict (ball x₀ R)) →
      ∃ w : W1p volume
          (⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        (∀ v : W1p0 volume
            (⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
          energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0) ∧
        ⨍ x in ball x₀ (R / 2), ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 ≤
          C * (((⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) /
                lam) ^ γ * (⨍ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2) +
            (⨍ x in ball x₀ R, ‖G x - c‖ ^ 2) / lam ^ 2) := by
  obtain ⟨γ, hγ0, hγ1, C₁, hC₁, hF⟩ :=
    exists_setAverage_norm_gradient_sub_sq_le_of_forall_energyFormH1_eq_zero (n := n) K
  refine ⟨γ, hγ0, 2 * 2 ^ (n + 1) + 4 * C₁ * (1 + 2 * K), ?_⟩
  intro Omega a A lam Lam G u x₀ c R ha hK ham hA hu hball hGc
  have hlam : 0 < lam := ha.pos
  rcases le_or_gt R 0 with hR | hR
  · -- For `R ≤ 0` both balls are empty and every average vanishes.
    refine ⟨0, fun v => energyFormH1_zero_left _ _ _ _, ?_⟩
    simp only [ball_eq_empty.2 hR, ball_eq_empty.2 (by linarith : R / 2 ≤ 0),
      Measure.restrict_empty, average_zero_measure, zero_div, Real.zero_rpow hγ0.ne', add_zero,
      mul_zero, le_refl]
  have hsub2 : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  -- Remove the datum, then freeze the coefficients.
  obtain ⟨h, hh0, hF3, hF8⟩ :=
    exists_forall_energyFormH1_eq_zero_setAverage_norm_gradient_sub_sq_le_div ha ham hu hball hGc
  obtain ⟨w, hw0, hhw⟩ := hF ha hK ham hA hR hh0
  refine ⟨w, hw0, ?_⟩
  have huh : IntegrableOn (fun x => ‖W1p.gradient u x - W1p.gradient h x‖ ^ 2) (ball x₀ R) :=
    (((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)).sub
      (Lp.memLp (W1p.gradient h))).integrable_norm_pow two_ne_zero
  obtain ⟨-, hθ, hθm⟩ :=
    norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable ha hA ham measurableSet_ball
      hsub2
  obtain ⟨hT0, hT⟩ := rpow_setAverage_div_le_two_mul ha.pos ha.le hK (half_pos hR) hγ0.le hγ1 hθm hθ
  -- The triangle inequality between `u`, `h` and `w` on `B_{R/2}`.
  have hF1 := setAverage_le_mul_add_of_ae_le (huh.mono_set hsub2)
    ((((Lp.memLp (W1p.gradient h)).mono_measure (Measure.restrict_mono hsub2 le_rfl)).sub
      (Lp.memLp (W1p.gradient w))).integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun x => by positivity) (ae_of_all _ fun x => (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub (W1p.gradient u x) (W1p.gradient h x)
        (W1p.gradient w x)) 2).trans add_sq_le) (k := 2)
  set T := ((⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) /
    lam) ^ γ
  set U := ⨍ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2
  set Gv := (⨍ x in ball x₀ R, ‖G x - c‖ ^ 2) / lam ^ 2
  calc _ ≤ 2 * (2 ^ (n + 1) * Gv + C₁ * (T * (2 * (U + Gv)))) := by
        refine hF1.trans ?_
        gcongr
        · have h2 := volume.setAverage_ball_le_div_pow_mul_setAverage_ball
            (.of_forall fun x => by positivity) (half_pos hR).le hsub2 huh
          rw [show R / (R / 2) = 2 by field_simp, finrank_euclideanSpace_fin] at h2
          exact h2.trans (by gcongr)
        · exact hhw.trans (by gcongr)
    _ ≤ _ := two_mul_add_le_mul_add (by positivity) hC₁ hT0 hT
        (average_nonneg fun x => by positivity)
        (div_nonneg (average_nonneg fun x => by positivity) (by positivity))

/-! ### At the boundary -/

/-- **Meyers' estimate up to the boundary for a solution without datum in a ball, in Bochner
averages.** For a bound `K` on the ellipticity ratio and an exterior density `κ > 0` there are
`ε > 0` and `C ≥ 0` with the following property. Let `u ∈ H¹₀(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` on `Ω`, with `a` measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ K λ`, let the complement of `Ω` have density at least `κ` at its points up to the scale
`r₀ ≥ R`, and let `F` vanish on `B_R = B(x₀, R)`. Then `1_Ω ∇u ∈ L^{2+ε}(B_{R/2})` with
`⨍_{B_{R/2}} ‖1_Ω ∇u‖^{2+ε} ≤ C (⨍_{B_R} ‖1_Ω ∇u‖²)^{(2+ε)/2}`. -/
private theorem exists_memLp_and_setAverage_norm_indicator_gradient_rpow_le (K : ℝ) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      MemLp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ r, 0 < r → r ≤ r₀ →
        κ * volume.real (ball z r) ≤
          volume.real (ball z r \ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      R ≤ r₀ → (∀ x ∈ ball x₀ R, F x = 0) →
      MemLp ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient (u : W1p volume Omega 2)))
          (ENNReal.ofReal (2 + ε)) (volume.restrict (ball x₀ (R / 2))) ∧
        ⨍ x in ball x₀ (R / 2), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ (2 + ε) ≤
          C * (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2) ^ ((2 + ε) / 2) := by
  obtain ⟨A₀, hM⟩ := exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
  have hd : 0 < finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := Module.finrank_pos
  set ε := meyersGain (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (A₀ * (1 + K ^ 2) * (1 + κ⁻¹))
  have hε : 0 < ε := meyersGain_pos hd (neg_one_lt_zero.trans_le (by positivity))
  obtain ⟨C, hC⟩ := hM K hκ ε hε le_rfl
  refine ⟨ε, hε, C, C.coe_nonneg, fun {Omega a lam Lam F u r₀ x₀ R} ha hK ham hF hu hdens hR
    hF0 => ?_⟩
  have hε2 : 0 < 2 + ε := by linarith
  set g := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
    (W1p.gradient (u : W1p volume Omega 2) : EuclideanSpace ℝ (Fin (n + 1)) → _)
  have hbound := hC (x₀ := x₀) ha hK ham hF hu hdens hR
  -- The datum vanishes on `B_R`, so Meyers' bound has no datum term.
  have hzero : ⨍⁻ x in ball x₀ R, (‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator F x‖ₑ /
      ENNReal.ofReal lam) ^ (2 + ε) = 0 := by
    rw [setLAverage_eq, ENNReal.div_eq_zero_iff]
    refine Or.inl ((setLIntegral_congr_fun measurableSet_ball fun x hx => ?_).trans lintegral_zero)
    simp [hF0 x hx, hε2]
  rw [hzero, add_zero] at hbound
  have hg2 : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp _)
  have hint2 : IntegrableOn (fun x => ‖g x‖ ^ (2 : ℝ)) (ball x₀ R) := by
    have h' := (hg2.restrict (ball x₀ R)).integrable_norm_pow two_ne_zero
    simp only [← Real.rpow_two] at h'
    exact h'
  -- The right-hand side is finite, so `g` is `(2 + ε)`-integrable on `B_{R/2}`.
  have hfin : ⨍⁻ x in ball x₀ (R / 2), ‖g x‖ₑ ^ (2 + ε) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)) hbound
    rw [← ofReal_setAverage_norm_rpow zero_le_two hint2]
    exact ENNReal.ofReal_ne_top
  have hmem : MemLp g (ENNReal.ofReal (2 + ε)) (volume.restrict (ball x₀ (R / 2))) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hε2)
      ENNReal.ofReal_ne_top (hg2.restrict _).aestronglyMeasurable, ENNReal.toReal_ofReal hε2.le]
    rw [setLAverage_eq] at hfin
    refine lt_top_iff_ne_top.2 fun htop => hfin ?_
    rw [htop, ENNReal.top_div_of_ne_top measure_ball_lt_top.ne]
  exact ⟨hmem, setAverage_norm_rpow_le_of_setLAverage_le hε hmem (hg2.restrict _) hbound⟩

/-- **The energy of the solution for a datum localized to a ball.** Let `a` be measurable and
uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ`, and let `u ∈ H¹₀(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div (1_{B_R} G)` weakly in `Ω`, for `B_R = B(x₀, R)`. Then
`⨍_{B_R} ‖1_Ω ∇u‖² ≤ λ⁻² ⨍_{B_R} ‖1_Ω G‖²`. -/
private theorem setAverage_norm_indicator_gradient_sq_le_of_indicator_ball
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, ⟪(ball x₀ R).indicator G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) :
    ⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2 ≤
      (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G x‖ ^ 2) /
        lam ^ 2 := by
  have hlam := ha.pos
  have hOm : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Omega.isOpen.measurableSet
  have hH : MemLp ((ball x₀ R).indicator G) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    hG.indicator measurableSet_ball.nullMeasurableSet
  -- The energy estimate `λ ‖∇u‖ ≤ ‖1_{B_R} G‖` in `L²(Ω)`.
  have hest := ha.mul_norm_gradient_sub_le ham (u := (u : W1p volume Omega 2)) (w := 0)
    (by simp) (fun v => energyFormH1_zero_left _ _ _ _) (G := hH.toLp _) fun v => by
      rw [hu v, L2.inner_def]
      exact integral_congr_ae (hH.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [sub_zero] at hest
  have hsq : lam ^ 2 * ∫ x in Omega, ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 ≤
      ∫ x in Omega, ‖(ball x₀ R).indicator G x‖ ^ 2 := by
    rw [Lp.integral_norm_sq_eq_norm_sq, ← hH.norm_toLp_sq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hest 2
  -- Both sides are integrals over `Ω ∩ B_R`, up to the inclusion `Ω ∩ B_R ⊆ Ω` on the left.
  have h1 : ∫ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2 ≤
        ∫ x in Omega, ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 := by
    rw [setIntegral_norm_indicator_pow hOm _ two_ne_zero]
    exact setIntegral_mono_set ((Lp.memLp _).integrable_norm_pow two_ne_zero)
      (.of_forall fun x => by positivity) (.of_forall Set.inter_subset_right)
  have h2 : ∫ x in Omega, ‖(ball x₀ R).indicator G x‖ ^ 2 =
      ∫ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G x‖ ^ 2 := by
    rw [setIntegral_norm_indicator_pow measurableSet_ball _ two_ne_zero,
      setIntegral_norm_indicator_pow hOm _ two_ne_zero, Set.inter_comm]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
  rw [le_div_iff₀ (by positivity), ← h2]
  nlinarith

/-- **The assembly of the comparison up to the boundary.** Let `B_R = B(x₀, R)` with
`R > 0`, and let `f, f₁, f₂, f_w` be fields with `f₂ = f - f₁` almost
everywhere on `Ω`, where `1_Ω f`, `1_Ω f₁` and `1_{Ω ∩ B_{R/2}} (f₂ - f_w)` are square integrable.
If `⨍_{B_R} ‖1_Ω f₁‖² ≤ G` and
`⨍_{B_{R/2}} ‖1_{Ω ∩ B_{R/2}} (f₂ - f_w)‖² ≤ C₁ T ⨍_{B_R} ‖1_Ω f₂‖²` with `C₁ ≥ 0` and
`0 ≤ T ≤ 2K`, then, with `U = ⨍_{B_R} ‖1_Ω f‖²`,
`⨍_{B_{R/2}} ‖1_Ω f - 1_{Ω ∩ B_{R/2}} f_w‖² ≤ (2 · 2^{n+1} + 4 C₁ (1 + 2K)) (T U + G)`. -/
private theorem setAverage_norm_indicator_sub_indicator_sq_le
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {R C₁ T K Gv : ℝ} (hR : 0 < R) (hT0 : 0 ≤ T)
    (hT : T ≤ 2 * K) (hC₁ : 0 ≤ C₁)
    {f f₁ f₂ fw : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf₂ : ∀ᵐ x, x ∈ S → f₂ x = f x - f₁ x) (hf : MemLp (S.indicator f) 2 volume)
    (hf₁ : MemLp (S.indicator f₁) 2 volume)
    (hfw : MemLp ((S ∩ ball x₀ (R / 2)).indicator fun x => f₂ x - fw x) 2 volume)
    (hE₁ : ⨍ x in ball x₀ R, ‖S.indicator f₁ x‖ ^ 2 ≤ Gv)
    (hE₂ : ⨍ x in ball x₀ (R / 2), ‖(S ∩ ball x₀ (R / 2)).indicator (fun x => f₂ x - fw x) x‖ ^ 2 ≤
      C₁ * (T * ⨍ x in ball x₀ R, ‖S.indicator f₂ x‖ ^ 2)) :
    ⨍ x in ball x₀ (R / 2), ‖S.indicator f x - (S ∩ ball x₀ (R / 2)).indicator fw x‖ ^ 2 ≤
      (2 * 2 ^ (n + 1) + 4 * C₁ * (1 + 2 * K)) *
        (T * (⨍ x in ball x₀ R, ‖S.indicator f x‖ ^ 2) + Gv) := by
  have hint : ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))},
      MemLp g 2 volume → ∀ s, IntegrableOn (fun x => ‖g x‖ ^ 2) s := fun hg s =>
    (hg.restrict s).integrable_norm_pow two_ne_zero
  have hGv : 0 ≤ Gv := (average_nonneg fun x => by positivity).trans hE₁
  -- `⨍_{B_R} ‖1_S f₂‖² ≤ 2 (U + G)`.
  have hg₂ : ⨍ x in ball x₀ R, ‖S.indicator f₂ x‖ ^ 2 ≤
      2 * ((⨍ x in ball x₀ R, ‖S.indicator f x‖ ^ 2) + Gv) := by
    refine (setAverage_le_mul_add_of_ae_le (hint hf _) (hint hf₁ _)
      (.of_forall fun x => by positivity) ?_).trans (by gcongr)
    filter_upwards [ae_restrict_of_ae hf₂] with x hx
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS, hx hxS]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
    · simp [hxS]
  -- `⨍_{B_{R/2}} ‖1_S f₁‖² ≤ 2^{n+1} G`.
  have hg₁ : ⨍ x in ball x₀ (R / 2), ‖S.indicator f₁ x‖ ^ 2 ≤ 2 ^ (n + 1) * Gv := by
    have h2 := volume.setAverage_ball_le_div_pow_mul_setAverage_ball
      (.of_forall fun x => by positivity) (half_pos hR).le (ball_subset_ball (by linarith))
      (hint hf₁ (ball x₀ R))
    rw [show R / (R / 2) = 2 by field_simp, finrank_euclideanSpace_fin] at h2
    exact h2.trans (by gcongr)
  -- On `B_{R/2}`, `1_S f - 1_{S ∩ B_{R/2}} f_w = 1_S f₁ + 1_{S ∩ B_{R/2}} (f₂ - f_w)`.
  have hsplit := setAverage_le_mul_add_of_ae_le (k := 2) (hint hf₁ (ball x₀ (R / 2)))
    (hint hfw (ball x₀ (R / 2)))
    (f := fun x => ‖S.indicator f x - (S ∩ ball x₀ (R / 2)).indicator fw x‖ ^ 2)
    (.of_forall fun x => by positivity) (by
      filter_upwards [ae_restrict_of_ae hf₂, ae_restrict_mem measurableSet_ball] with x hx hxB
      by_cases hxS : x ∈ S
      · have hxD : x ∈ S ∩ ball x₀ (R / 2) := ⟨hxS, hxB⟩
        simp only [Set.indicator_of_mem hxS, Set.indicator_of_mem hxD, hx hxS]
        rw [show f x - fw x = f₁ x + (f x - f₁ x - fw x) by abel]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
      · have hxD : x ∉ S ∩ ball x₀ (R / 2) := fun h => hxS h.1
        simp [hxS, hxD])
  calc _ ≤ 2 * (2 ^ (n + 1) * Gv + C₁ * (T * (2 * ((⨍ x in ball x₀ R, ‖S.indicator f x‖ ^ 2) +
        Gv)))) := hsplit.trans (by gcongr; exact hE₂.trans (by gcongr))
    _ ≤ _ := two_mul_add_le_mul_add (by positivity) hC₁ hT0 hT
        (average_nonneg fun x => by positivity) hGv

/-- **Splitting off the datum near a ball.** Let `Ω` have finite measure, let `a` be measurable
and uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ`, and let `u ∈ H¹₀(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`. For every ball `B_R = B(x₀, R)` there is `u₁ ∈ H¹₀(Ω)`
(in the proof, the solution for the datum `1_{B_R} G`) with
`⨍_{B_R} ‖1_Ω ∇u₁‖² ≤ λ⁻² ⨍_{B_R} ‖1_Ω G‖²`, such that `u - u₁` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(u - u₁)) = ∂ᵢFⁱ` for `F = 1_{B_R} G - G`, a datum vanishing on `B_R`. -/
private theorem exists_setAverage_le_and_forall_energyFormH1_sub_eq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) :
    ∃ u₁ : W1p0 volume Omega 2,
      ⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient (u₁ : W1p volume Omega 2)) x‖ ^ 2 ≤
        (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G x‖ ^ 2) /
          lam ^ 2 ∧
      ∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)
            (v : W1p volume Omega 2) =
          -∫ x in Omega, ⟪(ball x₀ R).indicator G x - G x,
            W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ := by
  have hcoeff := memLp_energyIntegrand_zero_zero_of_norm_le ha.upper_nonneg ham
    fun x hx => ha.opNorm_matrixBilinearForm_le hx
  have hGB : MemLp ((ball x₀ R).indicator G) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    hG.indicator measurableSet_ball.nullMeasurableSet
  obtain ⟨u₁, hu₁⟩ := ha.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top ham hfin hGB.neg
  have hu₁' : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u₁ : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, ⟪(ball x₀ R).indicator G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ :=
    fun v => by simp [hu₁ v, inner_neg_left, integral_neg]
  refine ⟨u₁, setAverage_norm_indicator_gradient_sq_le_of_indicator_ball ha ham hG hu₁',
    fun v => ?_⟩
  have hi : ∀ H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      MemLp H 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      Integrable (fun x => ⟪H x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := fun H hH =>
    hH.integrable_inner_of_holderConjugate (Lp.memLp _)
  rw [Submodule.coe_sub, energyFormH1_sub_left hcoeff, hu v, hu₁' v, ← integral_sub (hi _ hG)
    (hi _ hGB), ← integral_neg]
  exact integral_congr_ae (.of_forall fun x => by simp [inner_sub_left])

/-- **The frozen comparison on `Ω ∩ B_{R/2}`.** Let `a` be measurable and uniformly elliptic on
`Ω` with constants `0 < λ ≤ Λ`, let `A` be a constant matrix, uniformly elliptic on `Ω` with the
same constants, and let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` weakly in `Ω`, with `F` vanishing
on `B_R = B(x₀, R)`, `R > 0`. Then there is a solution `w` of the frozen problem
`-∂ᵢ(Aⁱʲ ∂ⱼw) = 0` on `D = Ω ∩ B_{R/2}` with the boundary values of `u` (in the proof, the
replacement of `u` on `D`), and `∫_D ‖∇u - ∇w‖² ≤ (2 / λ²) ∫_D θ² ‖∇u‖²` for `θ = ‖a - A‖`. -/
private theorem exists_forall_energyFormH1_eq_zero_setIntegral_inter_ball_norm_gradient_sub_sq_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hA : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : MemLp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R) (hF0 : ∀ x ∈ ball x₀ R, F x = 0) :
    ∃ w : W1p volume (Omega ⊓ ⟨ball x₀ (R / 2), isOpen_ball⟩) 2,
      (∀ v : W1p0 volume (Omega ⊓ ⟨ball x₀ (R / 2), isOpen_ball⟩) 2,
        energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0) ∧
      W1p.restrictL inf_le_left (u : W1p volume Omega 2) - w ∈ w1p0Submodule volume _ 2 ∧
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ ball x₀ (R / 2),
          ‖W1p.gradient (u : W1p volume Omega 2) x - W1p.gradient w x‖ ^ 2 ≤
        2 / lam ^ 2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ ball x₀ (R / 2),
          ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
            ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 := by
  set D : Opens (EuclideanSpace ℝ (Fin (n + 1))) := Omega ⊓ ⟨ball x₀ (R / 2), isOpen_ball⟩
  have hDΩ : D ≤ Omega := inf_le_left
  have hAD : UniformlyEllipticOn (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam :=
    hA.mono_set Set.inter_subset_left
  obtain ⟨w, hw_sub, hw0⟩ := hAD.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_zero
    (Omega := D) aestronglyMeasurable_const Set.inter_subset_right
    (W1p.restrictL hDΩ (u : W1p volume Omega 2))
  refine ⟨w, hw0, hw_sub, ?_⟩
  have hcomp := UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le hAD hDΩ
    (ham.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))
    (fun x hx => hA.norm_matrixBilinearForm_sub_le_two_mul hx.1
      (ha.opNorm_matrixBilinearForm_le hx.1)) (u := (u : W1p volume Omega 2)) (G := -F)
    (fun φ => by
      rw [hu ⟨W1p.ofTestFunctionₗ volume Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩,
        ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae 2 φ] with x hx
      simp only [W1p.gradient_ofTestFunctionₗ, hx, Pi.neg_apply, inner_neg_left]) (c := 0)
    ((hF.neg.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)).sub
      MemLp.zero) hw_sub hw0
  -- `F` vanishes on `D ⊆ B_R`, so the comparison has no datum term.
  have hFD : ∫ x in D, ‖(-F) x - 0‖ ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      simp [hF0 x (ball_subset_ball (by linarith) hx.2)]
  rwa [hFD, add_zero] at hcomp

/-- **Freezing the coefficients up to the boundary.** Let `a` be measurable and uniformly elliptic
on `Ω` with constants `0 < λ ≤ Λ ≤ K λ`, let `A` be a constant matrix, uniformly elliptic on `Ω`
with the same constants, and let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` weakly in `Ω`, with `F`
vanishing on `B_R = B(x₀, R)`, `R > 0`. Suppose that Meyers' bound
`⨍_{B_{R/2}} ‖1_Ω ∇u‖^{2+ε} ≤ C (⨍_{B_R} ‖1_Ω ∇u‖²)^{(2+ε)/2}` holds. Then there is a solution `w`
of the frozen problem `-∂ᵢ(Aⁱʲ ∂ⱼw) = 0` on `D = Ω ∩ B_{R/2}` with the boundary values of `u`, and
with `q = (2+ε)/2` and `θ = ‖a - A‖`,

`⨍_{B_{R/2}} ‖1_D (∇u - ∇w)‖² ≤ 2 (2K)² C^{1/q} ((⨍_{B_{R/2}} 1_Ω θ) / λ)^{1/q'} ⨍_{B_R} ‖1_Ω ∇u‖²`.
-/
private theorem exists_forall_energyFormH1_eq_zero_setAverage_norm_indicator_sub_sq_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam K : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (hK : Lam ≤ K * lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hA : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : MemLp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R) (hF0 : ∀ x ∈ ball x₀ R, F x = 0)
    {ε C : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hmem : MemLp ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)))
      (ENNReal.ofReal (2 + ε)) (volume.restrict (ball x₀ (R / 2))))
    (hmey : ⨍ x in ball x₀ (R / 2), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ (2 + ε) ≤
      C * (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2) ^ ((2 + ε) / 2)) :
    ∃ w : W1p volume (Omega ⊓ ⟨ball x₀ (R / 2), isOpen_ball⟩) 2,
      (∀ v : W1p0 volume (Omega ⊓ ⟨ball x₀ (R / 2), isOpen_ball⟩) 2,
        energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0) ∧
      W1p.restrictL inf_le_left (u : W1p volume Omega 2) - w ∈ w1p0Submodule volume _ 2 ∧
      ⨍ x in ball x₀ (R / 2),
        ‖((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ ball x₀ (R / 2)).indicator
          (fun y => W1p.gradient (u : W1p volume Omega 2) y - W1p.gradient w y) x‖ ^ 2 ≤
        2 * (2 * K) ^ 2 * C ^ ((2 + ε) / 2)⁻¹ *
          (((⨍ x in ball x₀ (R / 2), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
              (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x) / lam) ^
            ((2 + ε) / 2).conjExponent⁻¹ *
          ⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2) := by
  have hOm : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Omega.isOpen.measurableSet
  obtain ⟨w, hw0, hw_sub, hcomp⟩ :=
    exists_forall_energyFormH1_eq_zero_setIntegral_inter_ball_norm_gradient_sub_sq_le ha ham hA hF
      hu hR hF0
  refine ⟨w, hw0, hw_sub, ?_⟩
  -- Hölder's inequality with Meyers' bound, for `1_Ω θ` and `1_Ω ∇u` on `B_{R/2}`.
  set θ' := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
    (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖)
  set g := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
    (W1p.gradient (u : W1p volume Omega 2) : EuclideanSpace ℝ (Fin (n + 1)) → _)
  obtain ⟨hθ', hθm⟩ :=
    indicator_norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable ha hA ham hOm
  have key := setAverage_sq_mul_norm_sq_le_of_setAverage_rpow_le hε hC ha.pos ha.le hK
    hθm.restrict (.of_forall hθ') hmem hmey
  -- The two sides of the comparison as integrals over `B_{R/2}`.
  have hid : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ ball x₀ (R / 2),
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
        ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 =
      ∫ x in ball x₀ (R / 2), θ' x ^ 2 * ‖g x‖ ^ 2 := by
    rw [Set.inter_comm, ← setIntegral_indicator hOm]
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    by_cases hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) <;> simp [θ', g, hx]
  have e : ∫ x in ball x₀ (R / 2),
      ‖((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ ball x₀ (R / 2)).indicator
        (fun y => W1p.gradient (u : W1p volume Omega 2) y - W1p.gradient w y) x‖ ^ 2 =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ ball x₀ (R / 2),
        ‖W1p.gradient (u : W1p volume Omega 2) x - W1p.gradient w x‖ ^ 2 := by
    rw [setIntegral_norm_indicator_pow (hOm.inter measurableSet_ball) _ two_ne_zero,
      Set.inter_eq_right.2 Set.inter_subset_right]
  calc _ ≤ 2 / lam ^ 2 * ⨍ x in ball x₀ (R / 2), θ' x ^ 2 * ‖g x‖ ^ 2 := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, e, mul_left_comm, ← hid]
        exact mul_le_mul_of_nonneg_left hcomp (inv_nonneg.2 measureReal_nonneg)
    _ ≤ 2 / lam ^ 2 * ((2 * K) ^ 2 * lam ^ 2 *
          ((⨍ x in ball x₀ (R / 2), θ' x) / lam) ^ ((2 + ε) / 2).conjExponent⁻¹ *
        (C ^ ((2 + ε) / 2)⁻¹ * ⨍ x in ball x₀ R, ‖g x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left key (by have := ha.pos; positivity)
    _ = _ := by
        have := ha.pos
        field_simp

/-- **Comparison with a frozen problem up to the boundary.** For a bound `K` on the ellipticity
ratio and an exterior density `κ > 0` there are an exponent `γ > 0` and a constant `C`, depending
only on `n`, `K` and `κ`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite
measure, and let its complement have density at least `κ` at its points up to the scale `r₀`:
`κ |B(z, r)| ≤ |B(z, r) \ Ω|` for `z ∉ Ω` and `0 < r ≤ r₀`. Let `a` be measurable and uniformly
elliptic on `Ω` with constants `0 < λ ≤ Λ ≤ K λ`, let `A` be a constant matrix, uniformly elliptic
on `Ω` with the same constants, and let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`
for `G ∈ L²(Ω; ℝ^{n+1})`, that is `∫_Ω ⟨a ∇u, ∇v⟩ = ∫_Ω ⟨G, ∇v⟩` for every `v ∈ H¹₀(Ω)`. Then for
every ball `B_R = B(x₀, R)` with `R ≤ r₀`, centred anywhere, there is `w ∈ H¹(Ω ∩ B_{R/2})`
solving the frozen problem `-∂ᵢ(Aⁱʲ ∂ⱼw) = 0` weakly in `Ω ∩ B_{R/2}`, vanishing on
`∂Ω ∩ B_{R/2}` in the sense that it differs from the restriction of an element of `H¹₀(Ω)` by an
element of `H¹₀(Ω ∩ B_{R/2})`, with

`⨍_{B_{R/2}} ‖1_Ω ∇u - 1_{Ω ∩ B_{R/2}} ∇w‖²`
`  ≤ C ((⨍_{B_{R/2}} 1_Ω θ / λ)^γ ⨍_{B_R} ‖1_Ω ∇u‖² + λ⁻² ⨍_{B_R} ‖1_Ω G‖²)`,

where `θ(x) = ‖a(x) - A‖` in the operator norm of the attached bilinear forms. -/
theorem exists_forall_energyFormH1_eq_zero_setAverage_norm_indicator_gradient_sub_sq_le (K : ℝ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ,
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {r₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ r, 0 < r → r ≤ r₀ →
        κ * volume.real (ball z r) ≤
          volume.real (ball z r \ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      R ≤ r₀ →
      ∃ w : W1p volume (Omega ⊓ ⟨ball x₀ (R / 2), isOpen_ball⟩) 2,
        (∀ v : W1p0 volume (Omega ⊓ ⟨ball x₀ (R / 2), isOpen_ball⟩) 2,
          energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0) ∧
        (∃ z : W1p0 volume Omega 2,
          W1p.restrictL inf_le_left (z : W1p volume Omega 2) - w ∈ w1p0Submodule volume _ 2) ∧
        ⨍ x in ball x₀ (R / 2), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) x -
          ((Omega ⊓ ⟨ball x₀ (R / 2), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
            Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (W1p.gradient w) x‖ ^ 2 ≤
          C * (((⨍ x in ball x₀ (R / 2), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
                (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x) / lam) ^ γ *
              (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
                (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2) +
            (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G x‖ ^ 2) /
              lam ^ 2) := by
  obtain ⟨ε, hε, CM, hCM, hM⟩ :=
    exists_memLp_and_setAverage_norm_indicator_gradient_rpow_le (n := n) K hκ
  have hq : ((2 + ε) / 2).HolderConjugate ((2 + ε) / 2).conjExponent :=
    Real.HolderConjugate.conjExponent (by linarith)
  set γ := ((2 + ε) / 2).conjExponent⁻¹
  have hγ0 : 0 < γ := inv_pos.2 hq.symm.pos
  have hγ1 : γ ≤ 1 := inv_le_one_of_one_le₀ hq.symm.lt.le
  set C₁ := 2 * (2 * K) ^ 2 * CM ^ ((2 + ε) / 2)⁻¹
  refine ⟨γ, hγ0, 2 * 2 ^ (n + 1) + 4 * C₁ * (1 + 2 * K), ?_⟩
  intro Omega a A lam Lam G u r₀ x₀ R ha hK ham hA hfin hG hu hdens hR
  have hOm : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Omega.isOpen.measurableSet
  rcases le_or_gt R 0 with hR0 | hR0
  · -- For `R ≤ 0` both balls are empty and every average vanishes.
    refine ⟨0, fun v => energyFormH1_zero_left _ _ _ _, ⟨0, by simp⟩, ?_⟩
    simp only [ball_eq_empty.2 hR0, ball_eq_empty.2 (by linarith : R / 2 ≤ 0),
      Measure.restrict_empty, average_zero_measure, zero_div, Real.zero_rpow hγ0.ne',
      add_zero, mul_zero, le_refl]
  -- Split `u = u₁ + u₂`, where `u₁` carries the part `1_{B_R} G` of the datum and the datum of
  -- `u₂` vanishes on `B_R`; Meyers' estimate up to the boundary applies to `u₂` on `B_R`.
  obtain ⟨u₁, hE₁, hu₂⟩ :=
    exists_setAverage_le_and_forall_energyFormH1_sub_eq ha ham hfin hG hu x₀ R
  have hF0 : ∀ x ∈ ball x₀ R, (ball x₀ R).indicator G x - G x = 0 := fun x hx => by simp [hx]
  obtain ⟨hmem, hmey⟩ :=
    hM ha hK ham ((hG.indicator measurableSet_ball.nullMeasurableSet).sub hG) hu₂ hdens hR hF0
  -- Freeze the coefficients of `u₂` on `Ω ∩ B_{R/2}`.
  obtain ⟨w, hw0, hw_sub, hh₂⟩ :=
    exists_forall_energyFormH1_eq_zero_setAverage_norm_indicator_sub_sq_le ha hK ham hA
      ((hG.indicator measurableSet_ball.nullMeasurableSet).sub hG) hu₂ hR0 hF0 hε hCM hmem hmey
  refine ⟨w, hw0, ⟨u - u₁, hw_sub⟩, ?_⟩
  obtain ⟨hθ, hθm⟩ :=
    indicator_norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable ha hA ham hOm
  obtain ⟨hT0, hT⟩ := rpow_setAverage_div_le_two_mul ha.pos ha.le hK (half_pos hR0) hγ0.le hγ1
    hθm.restrict (.of_forall hθ)
  have hmemΩ : ∀ v : W1p volume Omega 2, MemLp
      ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient v : EuclideanSpace ℝ (Fin (n + 1)) → _)) 2 volume := fun v =>
    (memLp_indicator_iff_restrict hOm.nullMeasurableSet).2 (Lp.memLp _)
  exact setAverage_norm_indicator_sub_indicator_sq_le hR0 hT0 hT (by positivity)
    ((ae_restrict_iff' hOm).1 (W1p.gradient_sub_ae (u : W1p volume Omega 2) u₁))
    (hmemΩ u) (hmemΩ u₁)
    ((memLp_indicator_iff_restrict (hOm.inter measurableSet_ball).nullMeasurableSet).2
      (((Lp.memLp _).mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)).sub
        (Lp.memLp _))) hE₁ hh₂

end PDE

end TauCeti
