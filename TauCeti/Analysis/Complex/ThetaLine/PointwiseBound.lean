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
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Pointwise bounds for Gaussian-weighted theta functions

An entire function with lattice-periodic Gaussian squared modulus is controlled pointwise by
its Gaussian mass on the quotient. We apply the sub-mean inequality to a holomorphic Gaussian
tilt on a ball whose radius is at most half the shortest lattice length. The quotient map is
injective on this ball, so the ball integral is bounded by the quotient integral.

## References

* [Tau Ceti roadmap, Glued target and division inequality, §8.3](
  https://github.com/TauCetiProject/TauCetiRoadmap/blob/ce47cf02e5b6ff2cabdaf727c13d091f6015ba1a/TauCetiRoadmap/RiemannHypothesisForDirichletLFunctions/GluedTargetAndDivisionInequality/README.md#83-pointwise-bounds-for-theta-functions).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Function InnerProductSpace Laplacian Pointwise

attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti

private theorem laplacian_re_sq_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℂ 2 f x) :
    0 ≤ Δ (fun y ↦ (f y).re ^ 2) x := by
  let u : E → ℝ := fun y ↦ (f y).re
  have hu : ContDiffAt ℝ 2 u x := Complex.reCLM.contDiff.comp_contDiffAt x
    (hf.restrict_scalars ℝ)
  have hL : leviForm u x = 0 := leviForm_re_eq_zero hf
  suffices 0 ≤ Δ (fun y ↦ (f y).re ^ 2) x / 4 by
    simpa using (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp this
  rw [← sum_re_leviForm_apply_self (stdOrthonormalBasis ℂ E)]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let v := stdOrthonormalBasis ℂ E i
  -- Restate the summand with the local abbreviations `u` and `v`.
  change 0 ≤ (leviForm (fun y ↦ u y ^ 2) x v v).re
  simp only [pow_two, ← Pi.mul_def]
  rw [leviForm_mul_apply hu hu, hL]
  let a := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u x) v
  -- The zero Levi form evaluates to `0`, and `a` names the `ℂ`-extended derivative of `u` at `v`.
  change 0 ≤ (u x * 0 + u x * 0 + (4 : ℂ)⁻¹ *
    (starRingEnd ℂ a * a + starRingEnd ℂ a * a)).re
  rw [mul_comm (starRingEnd ℂ a) a, Complex.mul_conj]
  norm_cast
  simpa using mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
    (add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg a))

private theorem laplacian_norm_sq_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℂ 2 f x) :
    0 ≤ Δ (fun y ↦ ‖f y‖ ^ 2) x := by
  have him : ContDiffAt ℂ 2 (fun y ↦ -Complex.I * f y) x := contDiffAt_const.mul hf
  have hre₂ : ContDiffAt ℝ 2 (fun y ↦ (f y).re ^ 2) x :=
    (Complex.reCLM.contDiff.comp_contDiffAt x (hf.restrict_scalars ℝ)).pow _
  have him₂ : ContDiffAt ℝ 2 (fun y ↦ ((-Complex.I * f y).re) ^ 2) x :=
    (Complex.reCLM.contDiff.comp_contDiffAt x (him.restrict_scalars ℝ)).pow _
  have heq : (fun y ↦ ‖f y‖ ^ 2) =
      (fun y ↦ (f y).re ^ 2) + (fun y ↦ (-Complex.I * f y).re ^ 2) := by
    ext y
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, sq]
  rw [heq, hre₂.laplacian_add him₂]
  exact add_nonneg (laplacian_re_sq_nonneg hf) (laplacian_re_sq_nonneg him)

private theorem gaussian_mul_volume_le {g : ℕ} {f : EuclideanSpace ℂ (Fin g) → ℂ}
    (hf : Differentiable ℂ f) (z : EuclideanSpace ℂ (Fin g)) {r A : ℝ}
    (hA : ∀ u ∈ ball z r, ‖u - z‖ ^ 2 ≤ A) :
    (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) * volume.real (ball z r) ≤
      Real.exp A * ∫ u in ball z r, ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2) := by
  let G (u : EuclideanSpace ℂ (Fin g)) := f u * Complex.exp (-innerSL ℂ z u + (‖z‖ ^ 2 / 2 : ℝ))
  have hG : Differentiable ℂ G :=
    hf.mul (Complex.differentiable_exp.comp ((innerSL ℂ z).differentiable.neg.add_const _))
  have hG₂ : ContDiff ℂ 2 G := contDiff_iff_contDiffAt.mpr fun u ↦
    (hG.differentiableOn.analyticAt_of_finiteDimensional (s := univ)
      (by simp : univ ∈ nhds u)).contDiffAt
  have hGs : ContDiff ℝ 2 (fun u ↦ ‖G u‖ ^ 2) := (hG₂.restrict_scalars ℝ).norm_sq ℝ
  have htilt (u : EuclideanSpace ℂ (Fin g)) :
      ‖G u‖ ^ 2 = (‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) * Real.exp (‖u - z‖ ^ 2) := by
    rw [show ‖G u‖ = ‖f u‖ * Real.exp ((-innerSL ℂ z u + (‖z‖ ^ 2 / 2 : ℝ) : ℂ).re) by
      simp [G, Complex.norm_exp], mul_pow, ← Real.exp_natCast_mul, mul_assoc,
      ← Real.exp_add, norm_sub_sq (𝕜 := ℂ)]
    congr 2
    simp only [Nat.cast_ofNat, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      innerSL_apply_apply, RCLike.re_to_complex]
    have hinner : (⟪z, u⟫_ℂ).re = (⟪u, z⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) z u
    rw [hinner]
    ring
  have hmean := mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume) (x₀ := z) (R := r)
    hGs.contDiffOn hGs.continuous.continuousOn (fun _ _ ↦ laplacian_norm_sq_nonneg hG₂.contDiffAt)
  rw [htilt z, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Real.exp_zero, mul_one,
    mul_comm (volume.real (ball z r))] at hmean
  refine hmean.trans ?_
  rw [← integral_const_mul]
  have hfcont := hf.continuous
  refine setIntegral_mono_on
    (hGs.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
      ball_subset_closedBall) ?_ measurableSet_ball ?_
  · exact (show Continuous (fun u : EuclideanSpace ℂ (Fin g) ↦
        Real.exp A * (‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2))) by fun_prop
      ).continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
        ball_subset_closedBall
  · intro u hu
    rw [htilt, mul_comm (Real.exp A)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hA u hu)) (by positivity)

/-- The Gaussian mass of a theta function on the quotient by `Λ`, computed by integrating its
Gaussian squared modulus over a fundamental parallelepiped for ambient Euclidean volume. For a
periodic Gaussian squared modulus this is the unnormalized quotient integral. -/
noncomputable def gaussianThetaMass {g : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (f : EuclideanSpace ℂ (Fin g) → ℂ) : ℝ :=
  ∫ u in ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ),
    ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)

/-- For any quotient measure induced by Euclidean volume, integrating the descended Gaussian
squared modulus gives the Gaussian mass. This fixes the normalization of the mass. -/
theorem gaussianThetaMass_eq_integral {g : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {f : EuclideanSpace ℂ (Fin g) → ℂ} (hf : Continuous f)
    (ν : Measure (Quotient (AddAction.orbitRel Λ (EuclideanSpace ℂ (Fin g)))))
    [AddQuotientMeasureEqMeasurePreimage (G := Λ) (α := EuclideanSpace ℂ (Fin g)) volume ν]
    {w : Quotient (AddAction.orbitRel Λ (EuclideanSpace ℂ (Fin g))) → ℝ}
    (hw : ∀ u, w (Quotient.mk _ u) = ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) :
    gaussianThetaMass Λ f = ∫ z, w z ∂ν := by
  have hmeas : Measurable w := by
    apply measurable_from_quotient.mpr
    simp only [Function.comp_def, Quotient.mk''_eq_mk, hw]
    fun_prop
  have hfd := ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ Λ) volume
  rw [hfd.addProjection_respects_measure ν,
    integral_map_of_stronglyMeasurable measurable_quotient_mk'' hmeas.stronglyMeasurable]
  simp only [gaussianThetaMass, hw]

private theorem setIntegral_ball_le_of_periodic {g : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g))} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {s : Set (EuclideanSpace ℂ (Fin g))} (hs : IsAddFundamentalDomain Λ s volume)
    {z : EuclideanSpace ℂ (Fin g)} {r : ℝ} {w : EuclideanSpace ℂ (Fin g) → ℝ}
    (hper : ∀ γ : Λ, Function.Periodic w ↑γ) (hw : ∀ u, 0 ≤ w u)
    (hball : IntegrableOn w (ball z r)) (hsw : IntegrableOn w s)
    (hsep : ∀ γ : Λ, γ ≠ 0 → 2 * r ≤ ‖(γ : EuclideanSpace ℂ (Fin g))‖) :
    (∫ u in ball z r, w u) ≤ ∫ u in s, w u := by
  let : VAddInvariantMeasure Λ (EuclideanSpace ℂ (Fin g)) volume :=
    inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup (EuclideanSpace ℂ (Fin g)) volume)
  have hd : Pairwise (Disjoint on fun γ : Λ ↦ γ +ᵥ ball z r) := by
    intro γ μ hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    simp only [vadd_eq_add] at heq
    have hsub : ((γ - μ : Λ) : EuclideanSpace ℂ (Fin g)) = v - u := by
      rw [Submodule.coe_sub]
      calc
        (γ : EuclideanSpace ℂ (Fin g)) - μ = (↑γ + u) - (↑μ + u) := by abel
        _ = v - u := by rw [← heq]; abel
    have hdist : dist v u < 2 * r := by
      have := (dist_triangle_right v u z).trans_lt
        (add_lt_add (mem_ball.mp hv) (mem_ball.mp hu))
      linarith
    exact (not_lt_of_ge (hsep (γ - μ) (sub_ne_zero.mpr hne)))
      (by rwa [hsub, ← dist_eq_norm])
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hw)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hball (Filter.Eventually.of_forall hw),
    ofReal_integral_eq_lintegral_ofReal hsw (Filter.Eventually.of_forall hw)]
  set W : EuclideanSpace ℂ (Fin g) → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (w u) with hW
  have hWper (γ : Λ) (u : EuclideanSpace ℂ (Fin g)) : W (γ +ᵥ u) = W u := by
    simp only [hW, Submodule.vadd_def, vadd_eq_add]
    rw [add_comm _ u, hper γ u]
  rw [hs.setLIntegral_eq_tsum' W (ball z r)]
  simp only [hWper]
  rw [← lintegral_iUnion₀
    (fun γ : Λ ↦ (measurableSet_ball.nullMeasurableSet.vadd γ).inter hs.nullMeasurableSet)
    ((hd.mono fun _ _ h ↦ h.mono inf_le_left inf_le_left).aedisjoint)]
  exact lintegral_mono_set (iUnion_subset fun _ ↦ inter_subset_right)

/-- The real volume of a ball in `ℂ^g`, viewed as a real space of dimension `2g`. -/
private theorem volume_real_ball_complex {g : ℕ} (z : EuclideanSpace ℂ (Fin g)) {r : ℝ}
    (hr : 0 < r) : volume.real (ball z r) = (Real.pi * r ^ 2) ^ g / (g.factorial : ℝ) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin g)) = 2 * g := by
    rw [finrank_real_of_complex]
    simp
  by_cases hg : g = 0
  · subst g
    let b₀ := stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin 0))
    have hP : parallelepiped b₀ = univ :=
      Subsingleton.eq_univ_of_nonempty b₀.toBasis.parallelepiped.nonempty
    rw [Subsingleton.eq_univ_of_nonempty ⟨z, mem_ball_self hr⟩, ← hP,
      measureReal_def, OrthonormalBasis.volume_parallelepiped]
    simp
  have : Nonempty (Fin g) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hg)
  have : Nontrivial (EuclideanSpace ℂ (Fin g)) := inferInstance
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even hdim,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by positivity), hdim, pow_mul, ← mul_div_assoc, ← mul_pow, mul_comm]

/-- For the radius `r` with `r ^ 2 = min (max 1 g) (h / 4)`, the ratio of the sub-mean
exponential factor to the ball volume is at most `(4e (1 + g/h))^g`. -/
private theorem exp_div_volume_real_ball_le {g : ℕ} (z : EuclideanSpace ℂ (Fin g)) {h r : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hr_sq : r ^ 2 = min (max 1 (g : ℝ)) (h / 4)) :
    Real.exp (g : ℝ) / volume.real (ball z r) ≤ (4 * Real.exp 1 * (1 + (g : ℝ) / h)) ^ g := by
  have hπ : 1 ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 2).trans Real.two_le_pi
  have hratio : (g : ℝ) / (Real.pi * r ^ 2) ≤ 4 * (1 + (g : ℝ) / h) := calc
    _ ≤ (g : ℝ) / r ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg g) (by positivity) (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (sq_nonneg r))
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
  rw [volume_real_ball_complex z hr, div_div_eq_mul_div]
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
quotient times `(4e (1 + g/h))^g`, where every nonzero period has squared length at least
`πh`. The quotient measure has total mass equal to the lattice covolume. -/
theorem norm_sq_mul_exp_neg_le_gaussianThetaMass {g : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℂ (Fin g))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {f : EuclideanSpace ℂ (Fin g) → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ γ : Λ, Function.Periodic (fun u ↦ ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) ↑γ)
    {h : ℝ} (hh : 0 < h)
    (hΛ : ∀ γ : Λ, γ ≠ 0 → Real.pi * h ≤ ‖(γ : EuclideanSpace ℂ (Fin g))‖ ^ 2)
    (z : EuclideanSpace ℂ (Fin g)) :
    ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤
      (4 * Real.exp 1 * (1 + (g : ℝ) / h)) ^ g * gaussianThetaMass Λ f := by
  let r := Real.sqrt (min (max 1 (g : ℝ)) (h / 4))
  have hr : 0 < r := Real.sqrt_pos.2 (lt_min (zero_lt_one.trans_le (le_max_left _ _))
    (by positivity))
  have hr_sq : r ^ 2 = min (max 1 (g : ℝ)) (h / 4) :=
    Real.sq_sqrt (le_of_lt (lt_min (zero_lt_one.trans_le (le_max_left _ _)) (by positivity)))
  have hπ : 1 ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 2).trans Real.two_le_pi
  have hsep (γ : Λ) (hγ : γ ≠ 0) : 2 * r ≤ ‖(γ : EuclideanSpace ℂ (Fin g))‖ := by
    have hr₁ : (2 * r) ^ 2 ≤ h := by
      rw [mul_pow, hr_sq]
      linarith [min_le_right (max 1 (g : ℝ)) (h / 4)]
    have hhπ : h ≤ Real.pi * h := by simpa using mul_le_mul_of_nonneg_right hπ hh.le
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (hr₁.trans (hhπ.trans (hΛ γ hγ)))
  have hA : ∀ u ∈ ball z r, ‖u - z‖ ^ 2 ≤ (g : ℝ) := by
    intro u hu
    by_cases hg : g = 0
    · subst g
      rw [Subsingleton.elim u z, sub_self]
      simp
    · have hg₁ : 1 ≤ (g : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
      have hu' : ‖u - z‖ ≤ r := (mem_ball_iff_norm.mp hu).le
      refine ((sq_le_sq₀ (norm_nonneg _) hr.le).mpr hu').trans ?_
      rw [hr_sq, max_eq_right hg₁]
      exact min_le_left _ _
  let w (u : EuclideanSpace ℂ (Fin g)) := ‖f u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)
  have hw : ∀ u, 0 ≤ w u := fun u ↦ by dsimp [w]; positivity
  have hfcont := hf.continuous
  have hwc : Continuous w := by dsimp [w]; fun_prop
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ
  have hball : IntegrableOn w (ball z r) :=
    (hwc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hfund : IntegrableOn w (ZSpan.fundamentalDomain b) :=
    (hwc.continuousOn.integrableOn_compact b.parallelepiped.isCompact).mono_set
      (ZSpan.fundamentalDomain_subset_parallelepiped b)
  have hmass : 0 ≤ gaussianThetaMass Λ f := integral_nonneg hw
  have hmean : w z * volume.real (ball z r) ≤ Real.exp (g : ℝ) * gaussianThetaMass Λ f :=
    (gaussian_mul_volume_le hf z hA).trans (mul_le_mul_of_nonneg_left
      (setIntegral_ball_le_of_periodic (ZLattice.isAddFundamentalDomain
        (Module.Free.chooseBasis ℤ Λ) volume) hper hw hball hfund hsep) (Real.exp_pos _).le)
  have hvol_pos : 0 < volume.real (ball z r) := by
    rw [volume_real_ball_complex z hr]; positivity
  -- `w` abbreviates the Gaussian squared modulus on the left-hand side.
  change w z ≤ _
  calc
    _ ≤ (Real.exp (g : ℝ) / volume.real (ball z r)) * gaussianThetaMass Λ f := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hvol_pos).mpr hmean
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_div_volume_real_ball_le z hh hr hr_sq) hmass

/-- A finite linear combination of Gaussian-weighted theta functions with a common spacing bound
grows at most as `exp (‖z‖² / 2)` times the sum of the scaled Gaussian `L²` norms. -/
theorem norm_sum_theta_le {ι : Type*} (s : Finset ι) {g : ℕ}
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
  have hpoint := Real.sqrt_le_sqrt
    (norm_sq_mul_exp_neg_le_gaussianThetaMass (Λ i) (hf i hi) (hper i hi) hh (hΛ i hi) z)
  set C : ℝ := 4 * Real.exp 1 * (1 + (g : ℝ) / h) with hC_def
  have hC : 0 ≤ C := by rw [hC_def]; positivity
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), ← Real.exp_half,
    neg_div, Real.exp_neg, ← div_eq_mul_inv, Real.sqrt_mul (pow_nonneg hC _)] at hpoint
  have hpow : √(C ^ g) = C ^ ((g : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (g : ℝ) / 2 = (g : ℝ) * (1 / 2) by ring,
      Real.rpow_natCast_mul hC]
  rw [hpow] at hpoint
  rw [norm_mul]
  simpa only [C, mul_assoc] using
    mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.exp_pos _)).mp hpoint) (norm_nonneg (α i))

end TauCeti
