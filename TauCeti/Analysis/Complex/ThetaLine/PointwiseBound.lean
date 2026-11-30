/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Gaussian.MeanValue
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Pointwise bounds for Gaussian-weighted theta functions

Let `f` be an entire function on `ℂ^g` whose Gaussian squared modulus `‖f u‖² e^{-‖u‖²}` is
periodic under a full lattice `Λ`, and write `gaussianThetaMass Λ f` for the integral of that
modulus over a fundamental domain of `Λ` (the unnormalized integral over the quotient
`ℂ^g / Λ`). If every nonzero vector of `Λ` has squared norm at least `πh`, then

* `TauCeti.norm_sq_mul_exp_neg_le_mul_gaussianThetaMass` bounds the Gaussian squared modulus at
  every point by `(4e (1 + g/h))^g` times the mass, and
* `TauCeti.norm_sum_mul_le_of_periodic_gaussian` bounds a finite linear combination
  `∑ αᵢ fᵢ(z)` of such functions, with lattices of the same spacing, by
  `e^{‖z‖²/2} ∑ ‖αᵢ‖ (4e (1 + g/h))^{g/2} √(mass of fᵢ)`.

The mass can be computed over any fundamental domain (`TauCeti.gaussianThetaMass_eq_setIntegral`)
or on the quotient (`TauCeti.gaussianThetaMass_eq_integral`).

## References

The proof combines the Gaussian-weighted sub-mean inequality
`TauCeti.norm_sq_mul_exp_neg_mul_measureReal_ball_le`, which rests on the ball sub-mean inequality
`TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg`, with the comparison of integrals over a
set with disjoint translates and over a fundamental domain,
`MeasureTheory.IsAddFundamentalDomain.setLIntegral_le_of_pairwise_aedisjoint`, Mathlib's
fundamental parallelepiped `ZLattice.isAddFundamentalDomain`, and the even-dimensional ball volume
`TauCeti.volume_real_ball_of_finrank_eq_two_mul`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti

/-- Translation by vectors of a lattice `Λ` preserves volume. Mathlib provides this for the
additive subgroup `Λ.toAddSubgroup`; the translation action of the submodule `Λ` is the same
action, since both act through the coercion to `EuclideanSpace ℂ (Fin g)`. -/
private instance vaddInvariantMeasure_volume {g : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g))) :
    VAddInvariantMeasure Λ (EuclideanSpace ℂ (Fin g)) volume :=
  inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup (EuclideanSpace ℂ (Fin g)) volume)

/-- `ℂ^g` has real dimension `2 * g`. -/
private theorem finrank_real_euclideanSpace_complex (g : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin g)) = 2 * g := by
  rw [finrank_real_of_complex]
  simp

/-- The Gaussian mass of a theta function on the quotient by `Λ`, computed by integrating its
Gaussian squared modulus over a fundamental parallelepiped for ambient Euclidean volume. For a
periodic Gaussian squared modulus this is the unnormalized quotient integral. -/
noncomputable def gaussianThetaMass {g : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (f : EuclideanSpace ℂ (Fin g) → ℂ) : ℝ :=
  ∫ u in ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ),
    ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)

/-- `gaussianThetaMass Λ f` is the integral of the Gaussian squared modulus of `f` over the
fundamental parallelepiped of the chosen basis of `Λ`. -/
theorem gaussianThetaMass_def {g : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (f : EuclideanSpace ℂ (Fin g) → ℂ) :
    gaussianThetaMass Λ f =
      ∫ u in ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ),
        ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2) := by
  rw [gaussianThetaMass]

/-- The Gaussian mass is nonnegative. -/
theorem gaussianThetaMass_nonneg {g : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (f : EuclideanSpace ℂ (Fin g) → ℂ) :
    0 ≤ gaussianThetaMass Λ f :=
  integral_nonneg fun _ ↦ by positivity

/-- For a lattice-periodic Gaussian squared modulus, the Gaussian mass is its integral over any
fundamental domain of `Λ`. -/
theorem gaussianThetaMass_eq_setIntegral {g : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {f : EuclideanSpace ℂ (Fin g) → ℂ}
    (hper : ∀ γ : Λ, Function.Periodic (fun u ↦ ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) ↑γ)
    {s : Set (EuclideanSpace ℂ (Fin g))} (hs : IsAddFundamentalDomain Λ s volume) :
    gaussianThetaMass Λ f = ∫ u in s, ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2) := by
  refine (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ Λ) volume).setIntegral_eq hs
    fun γ u ↦ ?_
  simp only [Submodule.vadd_def, vadd_eq_add]
  rw [add_comm _ u]
  exact hper γ u

/-- For any quotient measure induced by Euclidean volume, integrating the descended Gaussian
squared modulus gives the Gaussian mass. This fixes the normalization of the mass. -/
theorem gaussianThetaMass_eq_integral {g : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {f : EuclideanSpace ℂ (Fin g) → ℂ}
    (hf : Measurable fun u ↦ ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2))
    (ν : Measure (Quotient (AddAction.orbitRel Λ (EuclideanSpace ℂ (Fin g)))))
    [AddQuotientMeasureEqMeasurePreimage (G := Λ) (α := EuclideanSpace ℂ (Fin g)) volume ν]
    {w : Quotient (AddAction.orbitRel Λ (EuclideanSpace ℂ (Fin g))) → ℝ}
    (hw : ∀ u, w (Quotient.mk _ u) = ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) :
    gaussianThetaMass Λ f = ∫ z, w z ∂ν := by
  have hmeas : Measurable w := by
    apply measurable_from_quotient.mpr
    simpa only [Function.comp_def, Quotient.mk''_eq_mk, hw] using hf
  have hfd := ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ Λ) volume
  rw [hfd.addProjection_respects_measure ν,
    integral_map_of_stronglyMeasurable measurable_quotient_mk'' hmeas.stronglyMeasurable]
  simp only [gaussianThetaMass, hw]

/-- Balls of radius `r` about the `Λ`-translates of `z` are disjoint when every nonzero vector
of `Λ` has norm at least `2r`, so the integral of a nonnegative periodic weight over the ball
is at most its integral over a fundamental domain. -/
private theorem setIntegral_ball_le_of_periodic {g : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g))} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {s : Set (EuclideanSpace ℂ (Fin g))} (hs : IsAddFundamentalDomain Λ s volume)
    {z : EuclideanSpace ℂ (Fin g)} {r : ℝ} {w : EuclideanSpace ℂ (Fin g) → ℝ}
    (hper : ∀ γ : Λ, Function.Periodic w ↑γ) (hw : ∀ u, 0 ≤ w u)
    (hball : IntegrableOn w (ball z r)) (hsw : IntegrableOn w s)
    (hsep : ∀ γ : Λ, γ ≠ 0 → 2 * r ≤ ‖(γ : EuclideanSpace ℂ (Fin g))‖) :
    (∫ u in ball z r, w u) ≤ ∫ u in s, w u := by
  have htrans (γ : Λ) : γ +ᵥ ball z r = ball ((γ : EuclideanSpace ℂ (Fin g)) + z) r :=
    Metric.vadd_ball (γ : EuclideanSpace ℂ (Fin g)) z r
  have hd : Pairwise fun γ μ : Λ ↦ AEDisjoint volume (γ +ᵥ ball z r) (μ +ᵥ ball z r) := by
    intro γ μ hne
    refine Disjoint.aedisjoint ?_
    rw [htrans, htrans]
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← Submodule.coe_sub, ← two_mul]
    exact hsep (γ - μ) (sub_ne_zero.mpr hne)
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hw)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hball (.of_forall hw),
    ofReal_integral_eq_lintegral_ofReal hsw (.of_forall hw)]
  refine hs.setLIntegral_le_of_pairwise_aedisjoint measurableSet_ball.nullMeasurableSet hd
    fun γ u ↦ ?_
  simp only [Submodule.vadd_def, vadd_eq_add]
  rw [add_comm _ u, hper γ u]

/-- For the radius `r` with `r ^ 2 = min (max 1 g) (h / 4)`, the ratio of the sub-mean
exponential factor to the ball volume is at most `(4e (1 + g/h))^g`. -/
private theorem exp_div_volume_real_ball_le {g : ℕ} (z : EuclideanSpace ℂ (Fin g)) {h r : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hr_sq : r ^ 2 = min (max 1 (g : ℝ)) (h / 4)) :
    Real.exp (g : ℝ) / volume.real (ball z r) ≤ (4 * Real.exp 1 * (1 + (g : ℝ) / h)) ^ g := by
  have hratio : (g : ℝ) / (Real.pi * r ^ 2) ≤ 4 * (1 + (g : ℝ) / h) := calc
    _ ≤ (g : ℝ) / r ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg g) (by positivity)
      (le_mul_of_one_le_left (sq_nonneg r) (by linarith [Real.two_le_pi]))
    _ ≤ _ := by
      rw [hr_sq, min_def]
      split
      · have hle : (g : ℝ) / max 1 (g : ℝ) ≤ 1 :=
          (div_le_one (zero_lt_one.trans_le (le_max_left _ _))).2 (le_max_right _ _)
        linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) g) hh.le]
      · rw [div_div_eq_mul_div]
        calc
          _ = 4 * ((g : ℝ) / h) := by ring
          _ ≤ _ := by linarith
  rw [volume_real_ball_of_finrank_eq_two_mul (finrank_real_euclideanSpace_complex g) z hr,
    div_div_eq_mul_div]
  calc
    _ ≤ Real.exp (g : ℝ) * (g : ℝ) ^ g / (Real.pi * r ^ 2) ^ g := by
      gcongr
      exact_mod_cast Nat.factorial_le_pow g
    _ = (Real.exp 1 * ((g : ℝ) / (Real.pi * r ^ 2))) ^ g := by
      simp only [mul_pow, div_pow, ← Real.exp_natCast_mul, mul_one, mul_div_assoc]
    _ ≤ _ := by
      rw [mul_comm (4 : ℝ), mul_assoc]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le) _

/-- A theta function's Gaussian squared modulus is bounded by its Gaussian mass on the lattice
quotient times `(4e (1 + g/h))^g`, where every nonzero vector of `Λ` has squared norm at least
`πh`. See `gaussianThetaMass_eq_integral` for the normalization of the mass. -/
theorem norm_sq_mul_exp_neg_le_mul_gaussianThetaMass {g : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {f : EuclideanSpace ℂ (Fin g) → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ γ : Λ, Function.Periodic (fun u ↦ ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) ↑γ)
    {h : ℝ} (hh : 0 < h)
    (hΛ : ∀ γ : Λ, γ ≠ 0 → Real.pi * h ≤ ‖(γ : EuclideanSpace ℂ (Fin g))‖ ^ 2)
    (z : EuclideanSpace ℂ (Fin g)) :
    ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤
      (4 * Real.exp 1 * (1 + (g : ℝ) / h)) ^ g * gaussianThetaMass Λ f := by
  let r := Real.sqrt (min (max 1 (g : ℝ)) (h / 4))
  have hr₀ : 0 < min (max 1 (g : ℝ)) (h / 4) :=
    lt_min (zero_lt_one.trans_le (le_max_left _ _)) (by positivity)
  have hr : 0 < r := Real.sqrt_pos.2 hr₀
  have hr_sq : r ^ 2 = min (max 1 (g : ℝ)) (h / 4) := Real.sq_sqrt hr₀.le
  have hsep (γ : Λ) (hγ : γ ≠ 0) : 2 * r ≤ ‖(γ : EuclideanSpace ℂ (Fin g))‖ := by
    have hr₁ : (2 * r) ^ 2 ≤ h := by
      rw [mul_pow, hr_sq]
      linarith [min_le_right (max 1 (g : ℝ)) (h / 4)]
    have hhπ : h ≤ Real.pi * h := le_mul_of_one_le_left hh.le (by linarith [Real.two_le_pi])
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (hr₁.trans (hhπ.trans (hΛ γ hγ)))
  have hA : ∀ u ∈ ball z r, ‖u - z‖ ^ 2 ≤ (g : ℝ) := by
    intro u hu
    by_cases hg : g = 0
    · subst g
      simp [Subsingleton.elim u z]
    · have hg₁ : 1 ≤ (g : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
      have hu' : ‖u - z‖ ≤ r := (mem_ball_iff_norm.mp hu).le
      refine ((sq_le_sq₀ (norm_nonneg _) hr.le).mpr hu').trans ?_
      rw [hr_sq, max_eq_right hg₁]
      exact min_le_left _ _
  let w (u : EuclideanSpace ℂ (Fin g)) := ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)
  have hw : ∀ u, 0 ≤ w u := fun u ↦ by positivity
  have hfcont := hf.continuous
  have hwc : Continuous w := by fun_prop
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ
  have hball : IntegrableOn w (ball z r) :=
    (hwc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hfund : IntegrableOn w (ZSpan.fundamentalDomain b) :=
    (hwc.continuousOn.integrableOn_compact b.parallelepiped.isCompact).mono_set
      (ZSpan.fundamentalDomain_subset_parallelepiped b)
  have hmean : w z * volume.real (ball z r) ≤ Real.exp (g : ℝ) * gaussianThetaMass Λ f :=
    (norm_sq_mul_exp_neg_mul_measureReal_ball_le hf z hA).trans (mul_le_mul_of_nonneg_left
      (setIntegral_ball_le_of_periodic (ZLattice.isAddFundamentalDomain
        (Module.Free.chooseBasis ℤ Λ) volume) hper hw hball hfund hsep) (Real.exp_pos _).le)
  have hvol_pos : 0 < volume.real (ball z r) := by
    rw [volume_real_ball_of_finrank_eq_two_mul (finrank_real_euclideanSpace_complex g) z hr]
    positivity
  calc w z ≤ (Real.exp (g : ℝ) / volume.real (ball z r)) * gaussianThetaMass Λ f := by
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ hvol_pos).mpr hmean
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_div_volume_real_ball_le z hh hr hr_sq)
        (gaussianThetaMass_nonneg Λ f)

/-- The unsquared form of `norm_sq_mul_exp_neg_le_mul_gaussianThetaMass`:
`‖f z‖ ≤ (4e (1 + g/h))^{g/2} √(mass) e^{‖z‖²/2}`. -/
theorem norm_le_mul_sqrt_gaussianThetaMass_mul_exp {g : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {f : EuclideanSpace ℂ (Fin g) → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ γ : Λ, Function.Periodic (fun u ↦ ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) ↑γ)
    {h : ℝ} (hh : 0 < h)
    (hΛ : ∀ γ : Λ, γ ≠ 0 → Real.pi * h ≤ ‖(γ : EuclideanSpace ℂ (Fin g))‖ ^ 2)
    (z : EuclideanSpace ℂ (Fin g)) :
    ‖f z‖ ≤ (4 * Real.exp 1 * (1 + (g : ℝ) / h)) ^ ((g : ℝ) / 2) *
      Real.sqrt (gaussianThetaMass Λ f) * Real.exp (‖z‖ ^ 2 / 2) := by
  set C : ℝ := 4 * Real.exp 1 * (1 + (g : ℝ) / h)
  have hC : 0 ≤ C := by positivity
  have hsqrt_lhs : Real.sqrt (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) =
      ‖f z‖ / Real.exp (‖z‖ ^ 2 / 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), ← Real.exp_half, neg_div,
      Real.exp_neg, ← div_eq_mul_inv]
  have hsqrt_C : Real.sqrt (C ^ g) = C ^ ((g : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (g : ℝ) / 2 = (g : ℝ) * (1 / 2) by ring,
      Real.rpow_natCast_mul hC]
  have hpoint := Real.sqrt_le_sqrt
    (norm_sq_mul_exp_neg_le_mul_gaussianThetaMass Λ hf hper hh hΛ z)
  rw [hsqrt_lhs, Real.sqrt_mul (pow_nonneg hC _), hsqrt_C] at hpoint
  exact (div_le_iff₀ (Real.exp_pos _)).mp hpoint

/-- A finite linear combination of Gaussian-weighted theta functions with a common spacing bound
grows at most as `exp (‖z‖² / 2)` times the sum of the scaled Gaussian `L²` norms. -/
theorem norm_sum_mul_le_of_periodic_gaussian {ι : Type*} (s : Finset ι) {g : ℕ}
    (Λ : ι → Submodule ℤ (EuclideanSpace ℂ (Fin g)))
    [∀ i, DiscreteTopology (Λ i)] [∀ i, IsZLattice ℝ (Λ i)]
    (α : ι → ℂ) {f : ι → EuclideanSpace ℂ (Fin g) → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i))
    (hper : ∀ i ∈ s, ∀ γ : Λ i, Function.Periodic (fun u ↦ ‖f i u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) ↑γ)
    {h : ℝ} (hh : 0 < h)
    (hΛ : ∀ i ∈ s, ∀ γ : Λ i, γ ≠ 0 → Real.pi * h ≤ ‖(γ : EuclideanSpace ℂ (Fin g))‖ ^ 2)
    (z : EuclideanSpace ℂ (Fin g)) :
    ‖∑ i ∈ s, α i * f i z‖ ≤ (∑ i ∈ s, ‖α i‖ *
      ((4 * Real.exp 1 * (1 + (g : ℝ) / h)) ^ ((g : ℝ) / 2)) *
        Real.sqrt (gaussianThetaMass (Λ i) (f i))) * Real.exp (‖z‖ ^ 2 / 2) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using
    norm_le_mul_sqrt_gaussianThetaMass_mul_exp (Λ i) (hf i hi) (hper i hi) hh (hΛ i hi) z)
    (norm_nonneg _)

end TauCeti
