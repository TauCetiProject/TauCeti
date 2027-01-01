/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.OrderedSimplex.Transfer

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
public import TauCeti.Dynamics.OrderedSimplex.Contraction

/-!
# The Ionescu-Tulcea–Marinescu inequality for the simplex transfer operator

The iterates of the transfer operator `L_s` preserve continuously differentiable functions on the
ordered simplex `Δ`. For `Re s > 1` they satisfy the two-norm inequality
`‖D (L_s^m f) w‖ ≤ C ‖s‖ L_{Re s}^m ‖f‖ w + D ρ^m L_{Re s}^m ‖Df‖ w`,
with `0 < ρ < 1` and constants independent of `s`, `m`, `f` and `w`. This inequality is the input
for the spectral analysis of the transfer operators on `C¹(Δ; ℂ)`.

## Main results

* `TauCeti.norm_fderivWithin_wordDelay_le`: the derivatives of the delays of all words are
  uniformly bounded on the ordered simplex.
* `TauCeti.exists_norm_fderivWithin_transferOp_iterate_le`: the iterates preserve `C¹` functions
  and satisfy the Ionescu-Tulcea–Marinescu inequality.

## References

* A. Gamburd, M. Magee, R. Ronan, *An asymptotic formula for integer points on Markoff–Hurwitz
  varieties*, Ann. of Math. 190 (2019), Lemma 46.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {d : ℕ}

/-- The derivative of the term `exp (-s T_u) f ∘ F_u` of a word. -/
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
    (Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt x hT).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (Complex.ofRealCLM_apply _).symm) (by simp)
  exact (hc.const_mul (-s)).cexp.mul ((hf _ hux).hasFDerivWithinAt.comp x hF (mapsTo_wordMap u))

private theorem norm_exp_neg_mul_wordDelay (u : List (ℕ × Fin d)) (s : ℂ) (x : Fin d → ℝ) :
    ‖Complex.exp (-s * wordDelay u x)‖ = Real.exp (-s.re * wordDelay u x) := by
  simp [Complex.norm_exp]

private theorem norm_wordTermDeriv_le (u : List (ℕ × Fin d)) (s : ℂ)
    (f : (Fin d → ℝ) → ℂ) {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) :
    ‖wordTermDeriv u s f x‖ ≤
      Real.exp (-s.re * wordDelay u x) *
        (2 * (8 * ((d : ℝ) + 1) ^ 2) / (1 - ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41))) *
            ‖s‖ * ‖f (wordMap u x)‖ +
          (8 * ((d : ℝ) + 1) ^ 2) * ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41)) ^ u.length *
            ‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)‖) := by
  set C : ℝ := 2 * (8 * ((d : ℝ) + 1) ^ 2) / (1 - ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41)))
  have hC : 0 ≤ C := (norm_nonneg _).trans (norm_fderivWithin_wordDelay_le u hx)
  rw [← norm_exp_neg_mul_wordDelay u s x]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set e := Complex.exp (-s * wordDelay u x)
  have happ : wordTermDeriv u s f x v =
      e * fderivWithin ℝ f (orderedSimplex d) (wordMap u x)
          (fderivWithin ℝ (wordMap u) (orderedSimplex d) x v) +
        f (wordMap u x) *
          (e * ((-s) * (fderivWithin ℝ (wordDelay u) (orderedSimplex d) x v : ℂ))) := by
    simp [wordTermDeriv, e, smul_eq_mul]
  have h₁ :
      ‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)
        (fderivWithin ℝ (wordMap u) (orderedSimplex d) x v)‖ ≤
      ‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)‖ *
        (((8 * ((d : ℝ) + 1) ^ 2) * ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41)) ^ u.length) * ‖v‖)
            := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderivWithin_wordMap_le u hx) (norm_nonneg _))
  have h₂ : ‖fderivWithin ℝ (wordDelay u) (orderedSimplex d) x v‖ ≤ C * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderivWithin_wordDelay_le u hx) (norm_nonneg _))
  rw [happ]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_neg, Complex.norm_real]
  calc
    _ ≤ ‖e‖ * (‖fderivWithin ℝ f (orderedSimplex d) (wordMap u x)‖ *
          (((8 * ((d : ℝ) + 1) ^ 2) * ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41)) ^ u.length) *
              ‖v‖)) +
        ‖f (wordMap u x)‖ * (‖e‖ * (‖s‖ * (C * ‖v‖))) := by gcongr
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
  set C : ℝ := 2 * (8 * ((d : ℝ) + 1) ^ 2) / (1 - ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41)))
  have _hC : 0 ≤ C := by
    apply div_nonneg (by positivity)
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  set B : (Fin m → ℕ × Fin d) → ℝ := fun u =>
    ∏ i : Fin m, ((((u i).1 : ℝ) + 3) / 2) ^ (-s.re)
  set M : ℝ := C * ‖s‖ * max K₀ 0 +
    (8 * ((d : ℝ) + 1) ^ 2) * ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41)) ^ m * max K₁ 0
  have hU : Summable fun u => B u * M :=
    (summable_prod_add_three_div_two_rpow hs m).mul_right M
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
        (mul_le_mul_of_nonneg_left ((hK₁ _ hux).trans (le_max_left _ _)) (by positivity))
    · have hρ : ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hC : 0 ≤ C := div_nonneg (by positivity) (sub_pos.2 hρ).le
      exact add_nonneg (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))
        (mul_nonneg (by positivity) (norm_nonneg _))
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

/-- The common bounds and the explicit derivative of an iterate of the transfer operator. -/
private theorem transferOp_iterate_derivative {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ) :
    ContDiffOn ℝ 1 ((transferOp d s)^[m] f) (orderedSimplex d) ∧
      ∀ w ∈ orderedSimplex d,
        fderivWithin ℝ ((transferOp d s)^[m] f) (orderedSimplex d) w =
          ∑' u : Fin m → ℕ × Fin d, wordTermDeriv (List.ofFn u) s f w := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨hder, hcont⟩ := hasFDerivWithinAt_tsum_exp_wordDelay_mul hs hf m
  have heq : EqOn ((transferOp d s)^[m] f)
      (fun y => ∑' u : Fin m → ℕ × Fin d,
        Complex.exp (-s * wordDelay (List.ofFn u) y) * f (wordMap (List.ofFn u) y))
      (orderedSimplex d) :=
    fun y hy => transferOp_iterate_apply hs hK₀ m hy
  have hG : ∀ w ∈ orderedSimplex d,
      HasFDerivWithinAt ((transferOp d s)^[m] f)
        (∑' u : Fin m → ℕ × Fin d, wordTermDeriv (List.ofFn u) s f w)
        (orderedSimplex d) w :=
    fun w hw => (hder w hw).congr' heq hw
  have hfd : ∀ w ∈ orderedSimplex d,
      fderivWithin ℝ ((transferOp d s)^[m] f) (orderedSimplex d) w =
        ∑' u : Fin m → ℕ × Fin d, wordTermDeriv (List.ofFn u) s f w :=
    fun w hw => (hG w hw).fderivWithin (uniqueDiffOn_orderedSimplex d w hw)
  refine ⟨?_, hfd⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_orderedSimplex d)]
  refine ⟨fun w hw => (hG w hw).differentiableWithinAt, fun h => ?_, ?_⟩
  · exact absurd h (by simp)
  · rw [contDiffOn_zero]
    exact hcont.congr fun w hw => hfd w hw

/-- The derivative of an iterate of the transfer operator satisfies the two-norm inequality with
explicit constants. -/
theorem norm_fderivWithin_transferOp_iterate_le {s : ℂ} (hs : 1 < s.re)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiffOn ℝ 1 f (orderedSimplex d)) (m : ℕ)
    {w : Fin d → ℝ} (hw : w ∈ orderedSimplex d) :
    ‖fderivWithin ℝ ((transferOp d s)^[m] f) (orderedSimplex d) w‖ ≤
      2 * (8 * ((d : ℝ) + 1) ^ 2) / (1 - ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41))) * ‖s‖ *
          ((transferOp d (s.re : ℂ))^[m] (fun y => (‖f y‖ : ℂ)) w).re +
        (8 * ((d : ℝ) + 1) ^ 2) * ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41)) ^ m *
          ((transferOp d (s.re : ℂ))^[m]
            (fun y => (‖fderivWithin ℝ f (orderedSimplex d) y‖ : ℂ)) w).re := by
  set D : ℝ := (8 * ((d : ℝ) + 1) ^ 2)
  set ρ : ℝ := ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41))
  set C : ℝ := 2 * D / (1 - ρ)
  obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨K₁, hK₁⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn
    (hf.continuousOn_fderivWithin (uniqueDiffOn_orderedSimplex d) le_rfl)
  set e : (Fin m → ℕ × Fin d) → ℝ := fun u =>
    Real.exp (-s.re * wordDelay (List.ofFn u) w)
  have hn₀ : ∀ u : Fin m → ℕ × Fin d,
      ‖Complex.exp (-s * wordDelay (List.ofFn u) w) * f (wordMap (List.ofFn u) w)‖ =
        e u * ‖f (wordMap (List.ofFn u) w)‖ := by
    intro u
    rw [norm_mul, norm_exp_neg_mul_wordDelay]
  have hn₁ : ∀ u : Fin m → ℕ × Fin d,
      ‖Complex.exp (-s * wordDelay (List.ofFn u) w) *
        (‖fderivWithin ℝ f (orderedSimplex d) (wordMap (List.ofFn u) w)‖ : ℂ)‖ =
        e u * ‖fderivWithin ℝ f (orderedSimplex d) (wordMap (List.ofFn u) w)‖ := by
    intro u
    rw [norm_mul, norm_exp_neg_mul_wordDelay, Complex.norm_real, norm_norm]
  have hs₀ : Summable fun u : Fin m → ℕ × Fin d => e u * ‖f (wordMap (List.ofFn u) w)‖ :=
    (summable_norm_exp_wordDelay_mul hs hK₀ m hw).congr hn₀
  have hs₁ : Summable fun u : Fin m → ℕ × Fin d =>
      e u * ‖fderivWithin ℝ f (orderedSimplex d) (wordMap (List.ofFn u) w)‖ :=
    (summable_norm_exp_wordDelay_mul (f := fun y =>
      (‖fderivWithin ℝ f (orderedSimplex d) y‖ : ℂ)) (C := K₁) hs
        (fun y hy => by simpa using hK₁ y hy) m hw).congr hn₁
  have hr₀ := transferOp_iterate_ofReal_re (h := fun y => ‖f y‖) hs
    (fun y hy => by simpa using hK₀ y hy) m hw
  have hr₁ := transferOp_iterate_ofReal_re (h := fun y =>
    ‖fderivWithin ℝ f (orderedSimplex d) y‖) hs
    (fun y hy => by simpa using hK₁ y hy) m hw
  rw [hr₀, hr₁]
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
  have hsum := (hs₀.mul_left (C * ‖s‖)).add (hs₁.mul_left (D * ρ ^ m))
  have hsn : Summable fun u : Fin m → ℕ × Fin d => ‖wordTermDeriv (List.ofFn u) s f w‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  rw [(transferOp_iterate_derivative hs hf m).2 w hw]
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hle hsum).trans_eq ?_)
  rw [(hs₀.mul_left (C * ‖s‖)).tsum_add (hs₁.mul_left (D * ρ ^ m)), tsum_mul_left,
    tsum_mul_left]

/-- **The Ionescu-Tulcea–Marinescu inequality.** The iterates of the transfer operator preserve
continuously differentiable functions on the ordered simplex. Their derivatives satisfy a two-norm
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
  set ρ : ℝ := ((40 * (d : ℝ) + 39) / (40 * (d : ℝ) + 41))
  set C : ℝ := 2 * D / (1 - ρ)
  have hD : 1 ≤ D := by
    have : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤
        d)])
    dsimp [D]
    linarith
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    rw [div_lt_one (by positivity)]
    linarith
  have hC : 0 ≤ C := div_nonneg (by dsimp [D]; positivity) (sub_pos.2 hρ1).le
  refine ⟨C, D, ρ, hC, hD, hρ0, hρ1, fun s hs f hf m => ?_⟩
  obtain ⟨K₀, hK₀⟩ := (isCompact_orderedSimplex d).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨(transferOp_iterate_derivative hs hf m).1, fun w hw =>
    ⟨norm_transferOp_iterate_le hs hK₀ m hw, norm_fderivWithin_transferOp_iterate_le hs hf m hw⟩⟩

end TauCeti
