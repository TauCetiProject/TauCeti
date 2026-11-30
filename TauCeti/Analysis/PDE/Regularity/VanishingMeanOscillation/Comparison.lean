/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
public import TauCeti.Analysis.PDE.Regularity.HigherIntegrability
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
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

/-- The average of a nonnegative function over `B(x₀, R / 2)` is at most `2^{n+1}` times its
average over `B(x₀, R)` in `ℝ^{n+1}`. -/
private theorem setAverage_ball_half_le {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f (ball x₀ R)) :
    ⨍ x in ball x₀ (R / 2), f x ≤ 2 ^ (n + 1) * ⨍ x in ball x₀ R, f x := by
  have hsub : ∫ x in ball x₀ (R / 2), f x ≤ ∫ x in ball x₀ R, f x :=
    setIntegral_mono_set hf (ae_of_all _ hf0)
      (ae_of_all _ (ball_subset_ball (by linarith)))
  simp only [setAverage_eq, smul_eq_mul, Measure.addHaar_real_ball_of_pos _ _ (half_pos hR),
    Measure.addHaar_real_ball_of_pos _ _ hR, finrank_euclideanSpace_fin]
  rw [div_pow, mul_inv, mul_inv, inv_div, div_eq_mul_inv, mul_assoc (2 ^ (n + 1) : ℝ),
    mul_assoc (2 ^ (n + 1) : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by positivity)) (by positivity)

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
    setLAverage_eq, lintegral_zero, add_zero] at hbound
  -- Pass from lower averages to Bochner averages.
  have hint : IntegrableOn (fun x => ‖W1p.gradient h x‖ ^ (2 + ε)) (ball x₀ (R / 2)) := by
    have h' := hmem.integrable_norm_rpow (by simpa using hε2) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hε2.le] at h'
  have hint2 : IntegrableOn (fun x => ‖W1p.gradient h x‖ ^ (2 : ℝ)) (ball x₀ R) := by
    have h' := (Lp.memLp (W1p.gradient h)).integrable_norm_pow two_ne_zero
    simp only [← Real.rpow_two] at h'
    exact h'
  have hl := ofReal_setAverage_norm_rpow hε2.le hint
  have hr := ofReal_setAverage_norm_rpow zero_le_two hint2
  rw [setLAverage_eq] at hl hr
  simp only [Real.rpow_two] at hr
  have hA0 : 0 ≤ ⨍ x in ball x₀ R, ‖W1p.gradient h x‖ ^ 2 := average_nonneg fun x => by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_rpow_of_nonneg hA0 (by positivity), hl, hr, ENNReal.ofReal_coe_nnreal]
  exact hbound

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

/-- **The frozen comparison for the homogeneous equation.** For a bound `K` on the ellipticity
ratio there are `0 < γ ≤ 1` and `C ≥ 0` such that the following holds. Let `a` be measurable and
uniformly elliptic on `B_R = B(x₀, R)` with constants `λ ≤ Λ ≤ K λ`, let `A` be a constant matrix,
uniformly elliptic there with the same constants, and let `h ∈ H¹(B_R)` solve
`-∂ᵢ(aⁱʲ ∂ⱼh) = 0`. Then the solution `w ∈ H¹(B_{R/2})` of `-∂ᵢ(Aⁱʲ ∂ⱼw) = 0` with the boundary
values of `h` has
`⨍_{B_{R/2}} ‖∇h - ∇w‖² ≤ C ((⨍_{B_{R/2}} ‖a - A‖) / λ)^γ ⨍_{B_R} ‖∇h‖²`. -/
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
  have hθK : ∀ x ∈ ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam :=
    fun x hx => (norm_sub_le (matrixBilinearForm (a x)) (matrixBilinearForm A)).trans
      (by linarith [ha.opNorm_matrixBilinearForm_le (hsub2 hx),
        hA.opNorm_matrixBilinearForm_le (hsub2 hx)])
  have hθ : ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
      0 ≤ ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ∧
        ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx =>
      ⟨norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A), hθK x hx⟩
  -- The comparison between `h` and `w`, weighted by `θ²`.
  have hcomp := UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le
    (Omega := ⟨ball x₀ R, isOpen_ball⟩) (B := ⟨ball x₀ (R / 2), isOpen_ball⟩) (hA.mono_set hsub2)
    hB2 (ham.mono_measure hmono2) hθK (G := 0)
    (fun φ => by simpa using hh0 ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩) (c := 0)
    (by simp only [Pi.zero_apply, sub_zero]; exact MemLp.zero) hhw hw0
  simp only [Opens.coe_mk, Pi.zero_apply, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero, add_zero] at hcomp
  have key := setAverage_sq_mul_norm_sq_le_of_setAverage_rpow_le hε hCM ha.pos ha.le hK
    (aestronglyMeasurable_norm_matrixBilinearForm_sub (ham.mono_measure hmono2) A) hθ hmem hmey
  calc ⨍ x in ball x₀ (R / 2), ‖W1p.gradient h x - W1p.gradient w x‖ ^ 2
      ≤ 2 / lam ^ 2 * ⨍ x in ball x₀ (R / 2),
          ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 * ‖W1p.gradient h x‖ ^ 2 := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left hcomp (inv_nonneg.2 measureReal_nonneg)
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by
        have := ha.pos
        field_simp

/-- The factor `((⨍_{B_{R/2}} ‖a - A‖) / λ)^γ` of the comparison is at most `2K` when `a` and `A`
are uniformly elliptic on `B_R` with constants `λ ≤ Λ ≤ K λ` and `0 ≤ γ ≤ 1`: the deviation
`‖a - A‖` is at most `2Λ ≤ 2Kλ`, and `2K ≥ 1`. -/
private theorem rpow_setAverage_norm_matrixBilinearForm_sub_div_le
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam K γ R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (ha : UniformlyEllipticOn (ball x₀ R) a lam Lam)
    (hK : Lam ≤ K * lam) (ham : AEStronglyMeasurable a (volume.restrict (ball x₀ R)))
    (hA : UniformlyEllipticOn (ball x₀ R) (fun _ => A) lam Lam) (hR : 0 < R) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    0 ≤ ((⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) / lam) ^ γ ∧
      ((⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) / lam) ^ γ ≤
        2 * K := by
  have hlam := ha.pos
  have hK1 : 1 ≤ K := (le_mul_iff_one_le_left hlam).1 (ha.le.trans hK)
  have hsub2 : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have : IsFiniteMeasure (volume.restrict (ball x₀ (R / 2))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hθ : ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
      ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * Lam :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx =>
      (norm_sub_le (matrixBilinearForm (a x)) (matrixBilinearForm A)).trans
        (by linarith [ha.opNorm_matrixBilinearForm_le (hsub2 hx),
          hA.opNorm_matrixBilinearForm_le (hsub2 hx)])
  have hθm := aestronglyMeasurable_norm_matrixBilinearForm_sub
    (ham.mono_measure (Measure.restrict_mono hsub2 le_rfl)) A
  have hΘ0 : 0 ≤ ⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ :=
    average_nonneg fun x => norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)
  have hΘ : (⨍ x in ball x₀ (R / 2), ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) ≤
      2 * Lam :=
    (average_mono_ae (Integrable.of_bound hθm (2 * Lam) (hθ.mono fun x hx => by
      rwa [Real.norm_of_nonneg
        (norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A))])) (integrable_const _)
      hθ).trans_eq
      (setAverage_const (measure_ball_pos volume x₀ (by linarith)).ne' measure_ball_lt_top.ne _)
  refine ⟨Real.rpow_nonneg (div_nonneg hΘ0 hlam.le) _, ?_⟩
  calc _ ≤ (2 * K) ^ γ := Real.rpow_le_rpow (div_nonneg hΘ0 hlam.le)
        ((div_le_iff₀ hlam).2 (by linarith)) hγ0
    _ ≤ (2 * K) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1
    _ = 2 * K := Real.rpow_one _

/-- **Removing the datum, in averages.** Let `a` be measurable and uniformly elliptic on
`B_R = B(x₀, R) ⊆ Ω`, and let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly on `Ω`. For `c` with
`G - c ∈ L²(B_R)`, the solution `h ∈ H¹(B_R)` of `-∂ᵢ(aⁱʲ ∂ⱼh) = 0` with the boundary values of `u`
has `⨍_{B_R} ‖∇u - ∇h‖² ≤ λ⁻² ⨍_{B_R} ‖G - c‖²`, and hence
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
  obtain ⟨hT0, hT⟩ :=
    rpow_setAverage_norm_matrixBilinearForm_sub_div_le ha hK ham hA hR hγ0.le hγ1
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
        · exact (setAverage_ball_half_le hR (fun x => by positivity) huh).trans (by gcongr)
        · exact hhw.trans (by gcongr)
    _ ≤ _ := two_mul_add_le_mul_add (by positivity) hC₁ hT0 hT
        (average_nonneg fun x => by positivity)
        (div_nonneg (average_nonneg fun x => by positivity) (by positivity))

end PDE

end TauCeti
