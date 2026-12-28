/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.Gradient.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Calculus.Gradient.Energy
import TauCeti.Analysis.Calculus.Variational.SecondVariation
import TauCeti.Analysis.Distribution.AELeOfIntegral.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Hadamard's necessary condition

At each point of an open set where a `C¹` map minimizes a `C²` gradient energy against
smooth compactly supported variations, the integrand's Hessian is nonnegative on
rank-one matrices (`IsOpen.hadamard_legendreHadamard`). The measure can be Lebesgue
measure or any measure finite on compact sets and positive on nonempty open sets.

We take the second variation on the support of each test map, assuming finite measure there
(`TauCeti.PDE.integral_fderiv_fderiv_classicalGradMatrix_nonneg`). For any continuous
field of bilinear forms, nonnegativity on test gradients after integration implies
rank-one nonnegativity throughout the open set (`IsOpen.legendreHadamard_of_integral_nonneg`).
Testing with both sine and cosine of the same linear phase cancels the mixed terms.
The coefficient of the squared frequency is then the pairing with a squared cutoff,
to which `TauCeti.nonneg_of_forall_integral_sq_smul_nonneg` applies.

## References

* J. Hadamard, *Sur une question de calcul des variations*, Bull. Soc. Math. France 30 (1902).
* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, 2012, Chapter 3.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace TauCeti.PDE

variable {ι κ : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ ι)}
  {u φ : EuclideanSpace ℝ ι → κ → ℝ}

variable [Fintype κ] {μ : Measure (EuclideanSpace ℝ ι)}

/-- If a field minimizes the integral of a `C²` function against smooth compactly supported
gradient perturbations in `Ω`, the second variation is nonnegative in each such direction
provided its support has finite measure and the field is continuous there. -/
theorem integral_fderiv_fderiv_classicalGradMatrix_nonneg
    {F : (κ × ι → ℝ) → ℝ} {U : EuclideanSpace ℝ ι → κ × ι → ℝ}
    (hmin : ∀ φ : EuclideanSpace ℝ ι → κ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      ∫ y in tsupport φ, F (U y) ∂μ ≤ ∫ y in tsupport φ, F (U y + classicalGradMatrix φ y) ∂μ)
    (hF : ContDiff ℝ 2 F) (hU : ContinuousOn U (tsupport φ))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)
    (hμ : μ (tsupport φ) < ⊤) :
    0 ≤ ∫ y, fderiv ℝ (fderiv ℝ F) (U y)
      (classicalGradMatrix φ y) (classicalGradMatrix φ y) ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ)
    (fun y hy ↦ by simp [classicalGradMatrix_eq_zero_of_notMem_tsupport hy])]
  refine IsLocalMin.setIntegral_fderiv_fderiv_self_nonneg ?_ hF hU
    (hφ.continuous_classicalGradMatrix (by simp)).continuousOn hc.isCompact
    (isClosed_tsupport φ).measurableSet hμ
  refine IsMinOn.isLocalMin (isMinOn_univ_iff.mpr fun t ↦ ?_) Filter.univ_mem
  by_cases ht : t = 0
  · subst t
    exact le_rfl
  have he : tsupport (t • φ) = tsupport φ := by
    rw [tsupport, Function.support_const_smul_of_ne_zero t φ ht, tsupport]
  have h := hmin (t • φ) (hφ.const_smul t)
    (hc.mono (Function.support_const_smul_subset t φ)) (he.subset.trans hs)
  simpa only [he, classicalGradMatrix_const_smul, zero_smul, add_zero] using h

variable [IsFiniteMeasureOnCompacts μ]
  {A : EuclideanSpace ℝ ι → (κ × ι → ℝ) →L[ℝ] (κ × ι → ℝ) →L[ℝ] ℝ}

/-- Let the measure be finite on compact sets and positive on nonempty open sets.
If a field of bilinear forms is continuous on an open set `Ω` and has nonnegative integral
on gradients of smooth, compactly supported test maps in `Ω`, it is nonnegative on
rank-one matrices at every point of `Ω`. -/
theorem _root_.IsOpen.legendreHadamard_of_integral_nonneg [μ.IsOpenPosMeasure] (hΩ : IsOpen Ω)
    (hA : ContinuousOn A Ω)
    (h : ∀ φ : EuclideanSpace ℝ ι → κ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      0 ≤ ∫ y, A y (classicalGradMatrix φ y) (classicalGradMatrix φ y) ∂μ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) (ζ : κ → ℝ) (η : ι → ℝ) :
    0 ≤ A x (fun q ↦ ζ q.1 * η q.2) (fun q ↦ ζ q.1 * η q.2) := by
  let R := fun q : κ × ι ↦ ζ q.1 * η q.2
  have hR : ContinuousOn (fun y ↦ A y R R) Ω :=
    (hA.clm_apply continuousOn_const).clm_apply continuousOn_const
  refine nonneg_of_forall_integral_sq_smul_nonneg (μ := μ) hΩ hR ?_ hx
  intro ψ hψ hc hs
  let φ := ψ • (fun _ : EuclideanSpace ℝ ι ↦ ζ)
  let Q := fun f y ↦ A y (classicalGradMatrix f y) (classicalGradMatrix f y)
  let W := fun y ↦ ψ y ^ 2 • A y R R
  have hφ : ContDiff ℝ ∞ φ := hψ.smul contDiff_const
  have hsφ : tsupport φ ⊆ Ω := by
    simpa only [φ, Pi.smul_def'] using
      (tsupport_smul_subset_left ψ (fun _ ↦ ζ)).trans hs
  have hi {f : EuclideanSpace ℝ ι → κ → ℝ} (hf : ContDiff ℝ ∞ f)
      (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ω) : Integrable (Q f) μ := by
    have hG := hf.continuous_classicalGradMatrix (by simp)
    exact hG.integrable_clm_apply_of_continuousOn hfc.classicalGradMatrix
      (tsupport_classicalGradMatrix_subset.trans hfs) (hA.clm_apply hG.continuousOn)
  by_contra! hn
  have hw : Integrable W μ := Integrable.of_integral_ne_zero hn.ne
  have htest (g : EuclideanSpace ℝ ι → ℝ) (hg : ContDiff ℝ ∞ g) :
      Integrable (Q (g • φ)) μ ∧ 0 ≤ ∫ y, Q (g • φ) y ∂μ := by
    have hsub : tsupport (g • φ) ⊆ Ω := by
      simpa only [Pi.smul_def'] using (tsupport_smul_subset_right g φ).trans hsφ
    have hcomp : HasCompactSupport (g • φ) := hc.smul_right.smul_left
    exact ⟨hi (hg.smul hφ) hcomp hsub, h _ (hg.smul hφ) hcomp hsub⟩
  -- Summing the two tests gives a quadratic polynomial in the frequency.
  have hpoly (t : ℝ) : 0 ≤ (∫ y, Q φ y ∂μ) + t ^ 2 * ∫ y, W y ∂μ := by
    let L := t • innerSL ℝ (WithLp.toLp 2 η)
    have hL (i) : L (EuclideanSpace.basisFun ι ℝ i) = t * η i := by
      simp [L, EuclideanSpace.inner_basisFun_real]
    obtain ⟨hintSin, hsin⟩ := htest _ L.contDiff.sin
    obtain ⟨hintCos, hcos⟩ := htest _ L.contDiff.cos
    rw [← integral_const_mul, ← integral_add (hi hφ hc.smul_right hsφ) (hw.const_mul _)]
    refine (add_nonneg hsin hcos).trans_eq ?_
    rw [← integral_add hintSin hintCos]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hr : (fun q : κ × ι ↦ φ y q.1 * L (EuclideanSpace.basisFun ι ℝ q.2)) =
        t • ψ y • R := by
      ext
      simp only [φ, R, hL, Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
      ring
    have he := (A y).classicalGradMatrix_sin_smul_add_cos_smul_self
      (hφ.differentiable (by simp) y) L
    rw [hr] at he
    simp only [Q, W, map_smul, smul_apply, smul_eq_mul] at he ⊢
    linear_combination he
  exact hn.not_ge (nonneg_of_forall_quadratic_nonneg
    (a := ∫ y, W y ∂μ) (b := 0) (c := ∫ y, Q φ y ∂μ) fun t ↦ by linear_combination hpoly t)

/-- **Hadamard's necessary condition.** Let the measure be finite on compact sets and
positive on nonempty open sets. If a `C¹` map `u` on an open set `Ω` minimizes the integral of
a `C²` function `F` of its gradient against smooth compactly supported variations in `Ω`,
then for every `x ∈ Ω` the Hessian of `F` at `∇u(x)` is nonnegative on all rank-one
directions. It suffices to compare energies on the topological support of each variation. -/
theorem _root_.IsOpen.hadamard_legendreHadamard [μ.IsOpenPosMeasure] (hΩ : IsOpen Ω)
    {F : (κ × ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (hu : ContDiffOn ℝ 1 u Ω)
    (hmin : ∀ φ : EuclideanSpace ℝ ι → κ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      ∫ y in tsupport φ, F (classicalGradMatrix u y) ∂μ ≤
        ∫ y in tsupport φ, F (classicalGradMatrix u y + classicalGradMatrix φ y) ∂μ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) (ζ : κ → ℝ) (η : ι → ℝ) :
    0 ≤ iteratedFDeriv ℝ 2 F (classicalGradMatrix u x)
      ![fun q ↦ ζ q.1 * η q.2, fun q ↦ ζ q.1 * η q.2] := by
  have hg := hu.continuousOn_classicalGradMatrix_of_isOpen hΩ le_rfl
  have hA := ((hF.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).comp_continuousOn hg
  simp only [Function.comp_def] at hA
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine hΩ.legendreHadamard_of_integral_nonneg (μ := μ) hA ?_ hx ζ η
  exact fun _ hφ hc hs ↦
    integral_fderiv_fderiv_classicalGradMatrix_nonneg hmin hF (hg.mono hs) hφ hc hs
      hc.isCompact.measure_lt_top

end TauCeti.PDE
