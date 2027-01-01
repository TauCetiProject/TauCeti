/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.OrderedSimplex.Contraction
public import TauCeti.Dynamics.OrderedSimplex.Transfer.Basic

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# The Ionescu-Tulcea–Marinescu inequality for the simplex transfer operator

For `Re s > 1`, the iterates of the transfer operator `L_s` preserve continuously differentiable
functions on the ordered simplex `Δ`. They satisfy the two-norm inequality
`‖D (L_s^m f) w‖ ≤ C ‖s‖ L_{Re s}^m ‖f‖ w + D ρ^m L_{Re s}^m ‖Df‖ w`,
with `0 < ρ < 1` and constants independent of `s`, `m`, `f` and `w`. This inequality is the input
for the spectral analysis of the transfer operators on `C¹(Δ; ℂ)`.

## Main results

* `TauCeti.contDiffOn_transferOp_iterate`: for `Re s > 1`, every iterate of the transfer operator
  preserves continuously differentiable functions on the ordered simplex.
* `TauCeti.hasFDerivWithinAt_transferOp_iterate`, `TauCeti.fderivWithin_transferOp_iterate`:
  the derivative of an iterate on the simplex is the sum of the derivatives of its word terms.
* `TauCeti.norm_fderivWithin_transferOp_iterate_le`: for `Re s > 1`, the derivative of `L_s^m f`
  satisfies the two-norm inequality with explicit constants.
* `TauCeti.exists_norm_fderivWithin_transferOp_iterate_le`: for `Re s > 1`, the iterates preserve
  `C¹` functions and satisfy the Ionescu-Tulcea–Marinescu inequality.

## References

* A. Gamburd, M. Magee, R. Ronan, *An asymptotic formula for integer points on Markoff–Hurwitz
  varieties*, Ann. of Math. 190 (2019), Lemma 46.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {d : ℕ}

/-- Formula for the within-derivative of a word term `exp (-s T_u) f ∘ F_u` at a point of the
ordered simplex when `f` is differentiable on the simplex. -/
private noncomputable def wordTermDeriv (u : List (ℕ × Fin d)) (s : ℂ)
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℂ :=
  Complex.exp (-s * wordDelay u x) •
      ((fderivWithin ℝ f (orderedSimplex d) (wordMap u x)).comp
        (fderivWithin ℝ (wordMap u) (orderedSimplex d) x)) +
    f (wordMap u x) •
      (Complex.exp (-s * wordDelay u x) •
        ((-s) • Complex.ofRealCLM.comp
          (fderivWithin ℝ (wordDelay u) (orderedSimplex d) x)))

private theorem hasFDerivWithinAt_exp_wordDelay_mul (u : List (ℕ × Fin d)) (s : ℂ)
    {f : (Fin d → ℝ) → ℂ} (hf : DifferentiableOn ℝ f (orderedSimplex d)) {x : Fin d → ℝ}
    (hx : x ∈ orderedSimplex d) :
    HasFDerivWithinAt (fun y => Complex.exp (-s * wordDelay u y) * f (wordMap u y))
      (wordTermDeriv u s f x) (orderedSimplex d) x := by
  have hux := wordMap_mem_orderedSimplex u hx
  have hT := ((contDiffOn_wordDelay u 1).differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hF := ((contDiffOn_wordMap u 1).differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hc : HasFDerivWithinAt (fun y => (wordDelay u y : ℂ))
      (Complex.ofRealCLM.comp (fderivWithin ℝ (wordDelay u) (orderedSimplex d) x))
      (orderedSimplex d) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt x hT).congr'
      (fun y _ => (Complex.ofRealCLM_apply (wordDelay u y)).symm) hx
  unfold wordTermDeriv
  exact (hc.const_mul (-s)).cexp.mul ((hf _ hux).hasFDerivWithinAt.comp x hF (mapsTo_wordMap u))

private theorem norm_wordTermDeriv_le (u : List (ℕ × Fin d)) (s : ℂ)
    (f : (Fin d → ℝ) → ℂ) {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) :
    ‖wordTermDeriv u s f x‖ ≤
      Real.exp (-s.re * wordDelay u x) *
        (wordDelayDerivBound d *
            ‖s‖ * ‖f (wordMap u x)‖ +
          (8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ u.length *
            ‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)‖) := by
  set C : ℝ := wordDelayDerivBound d
  have h₁ :
      ‖(fderivWithin ℝ f (orderedSimplex d) (wordMap u x)).comp
        (fderivWithin ℝ (wordMap u) (orderedSimplex d) x)‖ ≤
      ‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)‖ *
        ((8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ u.length) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hw := norm_fderivWithin_wordMap_le u hx
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have h₂ :
      ‖Complex.ofRealCLM.comp (fderivWithin ℝ (wordDelay u) (orderedSimplex d) x)‖ ≤ C := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact norm_fderivWithin_wordDelay_le u hx
  unfold wordTermDeriv
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, norm_neg, Complex.norm_exp_mul_ofReal, Complex.neg_re]
  calc
    _ ≤ Real.exp (-s.re * wordDelay u x) *
          (‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)‖ *
            ((8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ u.length)) +
        ‖f (wordMap u x)‖ * (Real.exp (-s.re * wordDelay u x) * (‖s‖ * C)) := by
      gcongr
    _ = _ := by ring

private theorem continuousOn_wordTermDeriv (u : List (ℕ × Fin d)) (s : ℂ)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) :
    ContinuousOn (wordTermDeriv u s f) (orderedSimplex d) := by
  have hu := uniqueDiffOn_orderedSimplex d
  have hF := (contDiffOn_wordMap u 1).continuousOn
  have hT := (contDiffOn_wordDelay u 1).continuousOn
  have he : ContinuousOn (fun x => Complex.exp (-s * wordDelay u x)) (orderedSimplex d) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hT))
  have h₁ := ((hf.continuousOn_fderivWithin hu le_rfl).comp hF (mapsTo_wordMap u)).clm_comp
    ((contDiffOn_wordMap u 1).continuousOn_fderivWithin hu le_rfl)
  have h₂ : ContinuousOn (fun x => (-s) • Complex.ofRealCLM.comp
      (fderivWithin ℝ (wordDelay u) (orderedSimplex d) x)) (orderedSimplex d) :=
    (continuousOn_const.clm_comp
      ((contDiffOn_wordDelay u 1).continuousOn_fderivWithin hu le_rfl)).const_smul (-s)
  unfold wordTermDeriv
  exact (he.smul h₁).add ((hf.continuousOn.comp hF (mapsTo_wordMap u)).smul (he.smul h₂))

private theorem hasFDerivWithinAt_tsum_exp_wordDelay_mul {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ) :
    (∀ w ∈ orderedSimplex d,
      HasFDerivWithinAt
        (fun y => ∑' u : Fin m → ℕ × Fin d,
          Complex.exp (-s * wordDelay (List.ofFn u) y) * f (wordMap (List.ofFn u) y))
        (∑' u : Fin m → ℕ × Fin d, wordTermDeriv (List.ofFn u) s f w)
        (orderedSimplex d) w) ∧
      ContinuousOn (fun w => ∑' u : Fin m → ℕ × Fin d, wordTermDeriv (List.ofFn u) s f w)
        (orderedSimplex d) := by
  have hu := uniqueDiffOn_orderedSimplex d
  obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨K₁, hK₁⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn
    (hf.continuousOn_fderivWithin hu le_rfl)
  set C : ℝ := wordDelayDerivBound d
  have hC : 0 ≤ C := wordDelayDerivBound_nonneg d
  set B : (Fin m → ℕ × Fin d) → ℝ := fun u =>
    ∏ i : Fin m, ((((u i).1 : ℝ) + 3) / 2) ^ (-s.re)
  set M : ℝ := C * ‖s‖ * max K₀ 0 +
    (8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ m * max K₁ 0
  have hU : Summable fun u => B u * M :=
    (Summable.prod_pi_of_nonneg (ι := Fin m) (κ := fun _ => ℕ × Fin d)
      (fun _ => summable_add_three_div_two_rpow (d := d) hs)
      (fun _ _ => by positivity)).mul_right M
  have hbound : ∀ u, ∀ x ∈ orderedSimplex d,
      ‖wordTermDeriv (List.ofFn u) s f x‖ ≤ B u * M := by
    intro u x hx
    have hux := wordMap_mem_orderedSimplex (List.ofFn u) hx
    have he : Real.exp (-s.re * wordDelay (List.ofFn u) x) ≤ B u := by
      simpa [B, List.map_ofFn, List.prod_ofFn, Function.comp_def] using
        exp_neg_mul_wordDelay_le_prod (σ := s.re) (by linarith) (List.ofFn u) hx
    refine (norm_wordTermDeriv_le (List.ofFn u) s f hx).trans ?_
    rw [List.length_ofFn]
    refine mul_le_mul he ?_ ?_ (Finset.prod_nonneg fun _ _ => by positivity)
    · exact add_le_add
        (mul_le_mul_of_nonneg_left ((hK₀ _ hux).trans (le_max_left _ _)) (by positivity))
        (mul_le_mul_of_nonneg_left ((hK₁ _ hux).trans (le_max_left _ _))
          (by have := (contractionRatio_pos d).le; positivity))
    · exact add_nonneg (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))
        (mul_nonneg (by have := (contractionRatio_pos d).le; positivity) (norm_nonneg _))
  refine ⟨fun w hw => ?_, continuousOn_tsum
    (fun u => continuousOn_wordTermDeriv (List.ofFn u) s hf) hU hbound⟩
  refine (convex_orderedSimplex d).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
    (l := (atTop : Filter (Finset (Fin m → ℕ × Fin d))))
    (f := fun t y => ∑ u ∈ t,
      Complex.exp (-s * wordDelay (List.ofFn u) y) * f (wordMap (List.ofFn u) y))
    (f' := fun t y => ∑ u ∈ t, wordTermDeriv (List.ofFn u) s f y)
    (tendstoUniformlyOn_tsum hU hbound).tendstoLocallyUniformlyOn ?_ ?_ hw
  · intro t y hy
    exact HasFDerivWithinAt.fun_sum fun u _ =>
      hasFDerivWithinAt_exp_wordDelay_mul (List.ofFn u) s (hf.differentiableOn one_ne_zero) hy
  · intro y hy
    exact (summable_norm_exp_wordDelay_mul hs hK₀ m hy).of_norm.hasSum

private theorem hasFDerivWithinAt_transferOp_iterate_aux {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ) :
    (∀ w ∈ orderedSimplex d, HasFDerivWithinAt ((transferOp d s)^[m] f)
      (∑' u : Fin m → ℕ × Fin d, wordTermDeriv (List.ofFn u) s f w) (orderedSimplex d) w) ∧
      ContinuousOn (fun w => ∑' u : Fin m → ℕ × Fin d, wordTermDeriv (List.ofFn u) s f w)
        (orderedSimplex d) := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨hder, hcont⟩ := hasFDerivWithinAt_tsum_exp_wordDelay_mul hs hf m
  have heq : EqOn ((transferOp d s)^[m] f)
      (fun y => ∑' u : Fin m → ℕ × Fin d,
        Complex.exp (-s * wordDelay (List.ofFn u) y) * f (wordMap (List.ofFn u) y))
      (orderedSimplex d) :=
    fun y hy => transferOp_iterate_apply hs hK₀ m hy
  exact ⟨fun w hw => (hder w hw).congr' heq hw, hcont⟩

/-- The sum of the within-derivatives of the word terms is a derivative within the ordered
simplex of an iterate of the transfer operator. Outside the simplex this holds because the
simplex is closed. -/
theorem hasFDerivWithinAt_transferOp_iterate {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ)
    (w : Fin d → ℝ) :
    HasFDerivWithinAt ((transferOp d s)^[m] f)
      (∑' u : Fin m → ℕ × Fin d,
        fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w)
      (orderedSimplex d) w := by
  by_cases hw : w ∈ orderedSimplex d
  · have hterm (u : Fin m → ℕ × Fin d) :
        fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w =
          wordTermDeriv (List.ofFn u) s f w :=
      (hasFDerivWithinAt_exp_wordDelay_mul (List.ofFn u) s
        (hf.differentiableOn one_ne_zero) hw).fderivWithin (uniqueDiffOn_orderedSimplex d w hw)
    rw [tsum_congr hterm]
    exact (hasFDerivWithinAt_transferOp_iterate_aux hs hf m).1 w hw
  · exact .of_notMem_closure (by simpa only [(isCompact_orderedSimplex d).isClosed.closure_eq]
      using hw)

/-- The derivative within the ordered simplex of an iterate of the transfer operator is the
sum of the within-derivatives of its word terms. Outside the simplex all these derivatives
are zero. -/
theorem fderivWithin_transferOp_iterate {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ)
    (w : Fin d → ℝ) :
    fderivWithin ℝ ((transferOp d s)^[m] f) (orderedSimplex d) w =
      ∑' u : Fin m → ℕ × Fin d,
        fderivWithin ℝ (fun y => Complex.exp (-s * wordDelay (List.ofFn u) y) *
          f (wordMap (List.ofFn u) y)) (orderedSimplex d) w := by
  by_cases hw : w ∈ orderedSimplex d
  · exact (hasFDerivWithinAt_transferOp_iterate hs hf m w).fderivWithin
      (uniqueDiffOn_orderedSimplex d w hw)
  · have hnot : w ∉ closure (orderedSimplex d) := by
      simpa only [(isCompact_orderedSimplex d).isClosed.closure_eq] using hw
    have hacc : ¬ AccPt w (𝓟 (orderedSimplex d)) := fun h => hnot h.clusterPt.mem_closure
    simp only [fderivWithin_zero_of_not_accPt hacc, tsum_zero]

/-- For `1 < Re s`, every iterate of the transfer operator preserves continuously differentiable
functions on the ordered simplex. -/
theorem contDiffOn_transferOp_iterate {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ) :
    ContDiffOn ℝ 1 ((transferOp d s)^[m] f) (orderedSimplex d) := by
  obtain ⟨hder, hcont⟩ := hasFDerivWithinAt_transferOp_iterate_aux hs hf m
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_orderedSimplex d)]
  refine ⟨fun w hw => (hder w hw).differentiableWithinAt, fun h => ?_, ?_⟩
  · exact absurd h (by simp)
  · rw [contDiffOn_zero]
    exact hcont.congr fun w hw => (hder w hw).fderivWithin
      (uniqueDiffOn_orderedSimplex d w hw)

/-- For `1 < Re s`, on the ordered simplex, the derivative of an iterate of the transfer operator
satisfies the two-norm inequality with explicit constants. -/
theorem norm_fderivWithin_transferOp_iterate_le {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ)
    {w : Fin d → ℝ} (hw : w ∈ orderedSimplex d) :
    ‖fderivWithin ℝ ((transferOp d s)^[m] f) (orderedSimplex d) w‖ ≤
      wordDelayDerivBound d * ‖s‖ *
          ((transferOp d (s.re : ℂ))^[m] (fun y => (‖f y‖ : ℂ)) w).re +
        (8 * ((d : ℝ) + 1) ^ 2) * contractionRatio d ^ m *
          ((transferOp d (s.re : ℂ))^[m]
            (fun y => (‖fderivWithin ℝ f (orderedSimplex d) y‖ : ℂ)) w).re := by
  set D : ℝ := (8 * ((d : ℝ) + 1) ^ 2)
  set ρ : ℝ := contractionRatio d
  set C : ℝ := wordDelayDerivBound d
  obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨K₁, hK₁⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn
    (hf.continuousOn_fderivWithin (uniqueDiffOn_orderedSimplex d) le_rfl)
  set e : (Fin m → ℕ × Fin d) → ℝ := fun u =>
    Real.exp (-s.re * wordDelay (List.ofFn u) w)
  have hs_norm {g : (Fin d → ℝ) → ℂ} {K : ℝ} (hK : ∀ y ∈ orderedSimplex d, ‖g y‖ ≤ K) :
      Summable fun u : Fin m → ℕ × Fin d => e u * ‖g (wordMap (List.ofFn u) w)‖ := by
    refine (summable_norm_exp_wordDelay_mul hs hK m hw).congr ?_
    intro u
    rw [norm_mul, Complex.norm_exp_mul_ofReal, Complex.neg_re]
  have hs₀ := hs_norm hK₀
  have hs₁ : Summable fun u : Fin m → ℕ × Fin d =>
      e u * ‖fderivWithin ℝ f (orderedSimplex d) (wordMap (List.ofFn u) w)‖ := by
    simpa only [Complex.norm_real, norm_norm] using
      hs_norm (g := fun y => (‖fderivWithin ℝ f (orderedSimplex d) y‖ : ℂ))
        (fun y hy => by simpa only [Complex.norm_real, norm_norm] using hK₁ y hy)
  have hr₀ := transferOp_iterate_ofReal (h := fun y => ‖f y‖) hs
    (fun y hy => by simpa using hK₀ y hy) m hw
  have hr₁ := transferOp_iterate_ofReal (h := fun y =>
    ‖fderivWithin ℝ f (orderedSimplex d) y‖) hs
    (fun y hy => by simpa using hK₁ y hy) m hw
  rw [hr₀, hr₁, Complex.ofReal_re, Complex.ofReal_re]
  have hle : ∀ u : Fin m → ℕ × Fin d,
      ‖wordTermDeriv (List.ofFn u) s f w‖ ≤
        C * ‖s‖ * (e u * ‖f (wordMap (List.ofFn u) w)‖) +
          D * ρ ^ m *
            (e u * ‖fderivWithin ℝ f (orderedSimplex d) (wordMap (List.ofFn u) w)‖) := by
    intro u
    have h := norm_wordTermDeriv_le (List.ofFn u) s f hw
    rw [List.length_ofFn] at h
    refine h.trans_eq ?_
    dsimp [e, C, D, ρ]
    ring
  rw [((hasFDerivWithinAt_transferOp_iterate_aux hs hf m).1 w hw).fderivWithin
    (uniqueDiffOn_orderedSimplex d w hw)]
  exact tsum_of_norm_bounded
    ((hs₀.hasSum.mul_left (C * ‖s‖)).add (hs₁.hasSum.mul_left (D * ρ ^ m))) hle

/-- **The Ionescu-Tulcea–Marinescu inequality.** For `Re s > 1`, the iterates of the transfer
operator preserve continuously differentiable functions on the ordered simplex. Their derivatives
satisfy a two-norm
inequality, and their values are dominated by the operator at the real part of the parameter,
with constants independent of the parameter, the iterate, the function and the point. -/
theorem exists_norm_fderivWithin_transferOp_iterate_le (d : ℕ) :
    ∃ C D ρ : ℝ, 0 ≤ C ∧ 1 ≤ D ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ s : ℂ, 1 < s.re → ∀ f : (Fin d → ℝ) → ℂ,
        ContDiffOn ℝ 1 f (orderedSimplex d) → ∀ m : ℕ,
          ContDiffOn ℝ 1 ((transferOp d s)^[m] f) (orderedSimplex d) ∧
          ∀ w ∈ orderedSimplex d,
            ‖(transferOp d s)^[m] f w‖ ≤
              ((transferOp d (s.re : ℂ))^[m] (fun y => (‖f y‖ : ℂ)) w).re ∧
            ‖fderivWithin ℝ ((transferOp d s)^[m] f) (orderedSimplex d) w‖ ≤
              C * ‖s‖ *
                ((transferOp d (s.re : ℂ))^[m] (fun y => (‖f y‖ : ℂ)) w).re +
              D * ρ ^ m *
                ((transferOp d (s.re : ℂ))^[m]
                  (fun y => (‖fderivWithin ℝ f (orderedSimplex d) y‖ : ℂ)) w).re := by
  set D : ℝ := (8 * ((d : ℝ) + 1) ^ 2)
  set ρ : ℝ := contractionRatio d
  set C : ℝ := wordDelayDerivBound d
  have hD : 1 ≤ D := by
    have : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤
        d)])
    dsimp [D]
    linarith
  have hρ0 : 0 < ρ := contractionRatio_pos d
  have hρ1 : ρ < 1 := contractionRatio_lt_one d
  have hC : 0 ≤ C := wordDelayDerivBound_nonneg d
  refine ⟨C, D, ρ, hC, hD, hρ0, hρ1, fun s hs f hf m => ?_⟩
  obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨contDiffOn_transferOp_iterate hs hf m, fun w hw =>
    ⟨norm_transferOp_iterate_le hs hK₀ m hw, norm_fderivWithin_transferOp_iterate_le hs hf m hw⟩⟩

end TauCeti
