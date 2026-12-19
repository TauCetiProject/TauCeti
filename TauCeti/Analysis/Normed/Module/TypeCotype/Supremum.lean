/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Probability.Distributions.Steinhaus.Moment

/-!
# Sharp cotype estimates for finite supremum-norm spaces

For a scalar space with `N ≥ 1` coordinates and the supremum norm, the optimal
cotype `q` multiplier at every finite random moment `s ≥ 2` is `N ^ (1 / q)`
when `2 ≤ q < ∞`. The coordinate unit vectors attain the bound. The finite-tuple
characterization describes every admissible multiplier without introducing
another definition of an optimal constant.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 59–62.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [RCLike 𝕜]
  {q : ℝ≥0∞} (hq : 2 ≤ q) (hqtop : q ≠ ∞) {s : ℝ} (hs : 2 ≤ s)

include hq hqtop hs in
/-- The sharp upper cotype bound for a finite scalar supremum-norm space, using
real signs at any finite moment at least two. -/
theorem norm_toLp_pi_le_card_rpow_mul_rademacherMoment (x : ι → κ → 𝕜) :
    ‖WithLp.toLp q x‖ ≤
      (Fintype.card κ : ℝ) ^ (1 / q.toReal) * rademacherMoment s x := by
  have : Fact (1 ≤ q) := ⟨le_trans (by norm_num) hq⟩
  refine PiLp.norm_toLp_pi_le_card_rpow_mul hqtop x (rademacherMoment_nonneg _ _) ?_
  intro j
  calc
    ‖WithLp.toLp q (fun i ↦ x i j)‖ ≤ ‖WithLp.toLp 2 (fun i ↦ x i j)‖ :=
      PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp 2 (fun i ↦ x i j)) (by norm_num) hq
    _ = rademacherMoment 2 (fun i ↦ x i j) := by
      rw [rademacherMoment_two, rademacherSecondMoment_eq_norm_toLp_two 𝕜]
    _ ≤ rademacherMoment s (fun i ↦ x i j) :=
      rademacherMoment_mono_exponent (by norm_num) hs _
    _ ≤ rademacherMoment s x := by
      simpa using rademacherMoment_map_le (M := 1) (by linarith : 0 < s)
        (Pi.evalAddMonoidHom (fun _ : κ ↦ 𝕜) j) (fun y ↦ by
          simpa using norm_le_pi_norm y j) x

include hq hqtop hs in
/-- The sharp upper cotype bound for a finite complex supremum-norm space,
using independent uniform phases at any finite moment at least two. -/
theorem norm_toLp_pi_le_card_rpow_mul_steinhausMoment {n : ℕ} (x : Fin n → κ → ℂ) :
    ‖WithLp.toLp q x‖ ≤
      (Fintype.card κ : ℝ) ^ (1 / q.toReal) * steinhausMoment s x := by
  have : Fact (1 ≤ q) := ⟨le_trans (by norm_num) hq⟩
  let S (ω : Fin n → AddCircle (1 : ℝ)) := ∑ i, AddCircle.fourier 1 (ω i) • x i
  have hS : MemLp S (ENNReal.ofReal s) volume :=
    MemLp.of_bound (by fun_prop) (∑ i, ‖x i‖) <| .of_forall fun ω ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        simp [norm_smul, AddCircle.fourier_apply, Circle.norm_coe])
  refine PiLp.norm_toLp_pi_le_card_rpow_mul hqtop x (steinhausMoment_nonneg _) ?_
  intro j
  have heq := (independentPhases_addCircle (ι := Fin n)).eLpNorm_sum_smul_two_eq
    (fun i ↦ x i j)
  have heq' : eLpNorm (fun ω ↦ S ω j) 2 volume =
      ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ x i j)‖ := by
    simpa [S, Finset.sum_apply, AddCircle.fourier_one, PiLp.norm_eq_of_L2] using heq
  have hcol : eLpNorm (fun ω ↦ S ω j) 2 volume ≤ eLpNorm S (ENNReal.ofReal s) volume :=
    (eLpNorm_mono (by fun_prop) (fun ω ↦ norm_le_pi_norm (S ω) j)).trans
      (eLpNorm_le_eLpNorm_of_exponent_le (by
        simpa using ENNReal.ofReal_le_ofReal hs))
  calc
    ‖WithLp.toLp q (fun i ↦ x i j)‖ ≤ ‖WithLp.toLp 2 (fun i ↦ x i j)‖ :=
      PiLp.norm_toLp_ofLp_le_of_le (WithLp.toLp 2 (fun i ↦ x i j)) (by norm_num) hq
    _ = (eLpNorm (fun ω ↦ S ω j) 2 volume).toReal := by
      rw [heq', ENNReal.toReal_ofReal (norm_nonneg _)]
    _ ≤ steinhausMoment s x := by
      rw [steinhausMoment_def]
      exact ENNReal.toReal_mono hS.eLpNorm_ne_top hcol

variable [DecidableEq κ] [Nonempty κ]

/-- Randomizing all coordinate unit vectors in a nonempty finite scalar
supremum-norm space has Rademacher moment one at every real moment. -/
@[simp]
theorem rademacherMoment_pi_single_one (s : ℝ) :
    rademacherMoment s (fun i : κ ↦ Pi.single i (1 : 𝕜)) = 1 := by
  have hn (ε : κ → ℤˣ) : ‖∑ i, ε i • (Pi.single i (1 : 𝕜) : κ → 𝕜)‖ = 1 := by
    have heq : (∑ i, ε i • (Pi.single i (1 : 𝕜) : κ → 𝕜)) =
        fun i ↦ ε i • (1 : 𝕜) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [heq, ← PiLp.norm_toLp (fun i ↦ ε i • (1 : 𝕜))]
    calc
      _ = ‖WithLp.toLp ∞ (fun _ : κ ↦ (1 : ℝ))‖ :=
        PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp
      _ = 1 := by simp
  simp [rademacherMoment_def, hn]

omit [DecidableEq κ] in
include hq hqtop hs in
/-- The coordinate unit vectors characterize the sharp cotype multiplier
for finite scalar supremum-norm spaces and real signs. -/
theorem forall_norm_toLp_pi_le_mul_rademacherMoment_iff {C : ℝ} :
    (∀ (n : ℕ) (x : Fin n → κ → 𝕜),
      ‖WithLp.toLp q x‖ ≤ C * rademacherMoment s x) ↔
      (Fintype.card κ : ℝ) ^ (1 / q.toReal) ≤ C := by
  classical
  have : Fact (1 ≤ q) := ⟨le_trans (by norm_num) hq⟩
  constructor
  · intro h
    have h' := h (Fintype.card κ)
      ((fun i : κ ↦ Pi.single i (1 : 𝕜)) ∘ (Fintype.equivFin κ).symm)
    rw [rademacherMoment_comp_equiv, rademacherMoment_pi_single_one,
      mul_one, PiLp.norm_toLp_comp_equiv] at h'
    have heq : ‖WithLp.toLp q (fun i : κ ↦ (Pi.single i (1 : 𝕜) : κ → 𝕜))‖ =
        (Fintype.card κ : ℝ) ^ (1 / q.toReal) := by
      calc
        _ = ‖WithLp.toLp q (fun _ : κ ↦ (1 : ℝ))‖ :=
          PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp [Pi.norm_single]
        _ = _ := by
          simpa [Function.const_def, ENNReal.toReal_div] using
            PiLp.norm_toLp_const (ι := κ) hqtop (1 : ℝ)
    rwa [heq] at h'
  · intro h n x
    exact (norm_toLp_pi_le_card_rpow_mul_rademacherMoment hq hqtop hs x).trans
      (mul_le_mul_of_nonneg_right h (rademacherMoment_nonneg _ _))

/-- Randomizing the coordinate unit vectors in a nonempty finite complex
supremum-norm space, enumerated by `Fintype.equivFin`, has Steinhaus moment one
at every positive moment. -/
@[simp]
theorem steinhausMoment_pi_single_one {s : ℝ} (hs : 0 < s) :
    steinhausMoment s (fun i : Fin (Fintype.card κ) ↦
      (Pi.single ((Fintype.equivFin κ).symm i) (1 : ℂ) : κ → ℂ)) = 1 := by
  have hn (ω : Fin (Fintype.card κ) → AddCircle (1 : ℝ)) :
      ‖∑ i, AddCircle.fourier 1 (ω i) •
        (Pi.single ((Fintype.equivFin κ).symm i) (1 : ℂ) : κ → ℂ)‖ = 1 := by
    rw [← (Fintype.equivFin κ).sum_comp, ← PiLp.norm_toLp]
    calc
      _ = ‖WithLp.toLp ∞ (fun _ : κ ↦ (1 : ℝ))‖ :=
        PiLp.norm_eq_of_forall_norm_eq fun i ↦ by
          simp [Finset.sum_apply, Pi.single_apply, AddCircle.fourier_apply]
      _ = 1 := by simp
  rw [steinhausMoment_def]
  have heq : eLpNorm (fun ω : Fin (Fintype.card κ) → AddCircle (1 : ℝ) ↦
        ∑ i, AddCircle.fourier 1 (ω i) •
          (Pi.single ((Fintype.equivFin κ).symm i) (1 : ℂ) : κ → ℂ))
        (ENNReal.ofReal s) volume =
      eLpNorm (fun _ : Fin (Fintype.card κ) → AddCircle (1 : ℝ) ↦ (1 : ℝ))
        (ENNReal.ofReal s) volume :=
    eLpNorm_congr_norm_ae (by
      exact (by fun_prop : Continuous (fun ω : Fin (Fintype.card κ) → AddCircle (1 : ℝ) ↦
        ∑ i, AddCircle.fourier 1 (ω i) •
          (Pi.single ((Fintype.equivFin κ).symm i) (1 : ℂ) : κ → ℂ))).aestronglyMeasurable)
      aestronglyMeasurable_const <|
      .of_forall fun ω ↦ by simpa using hn ω
  rw [heq, eLpNorm_const' _ (by simpa using hs) ENNReal.ofReal_ne_top]
  simp

omit [DecidableEq κ] in
include hq hqtop hs in
/-- The coordinate unit vectors characterize the sharp cotype multiplier
for finite complex supremum-norm spaces and independent uniform phases. -/
theorem forall_norm_toLp_pi_le_mul_steinhausMoment_iff {C : ℝ} :
    (∀ (n : ℕ) (x : Fin n → κ → ℂ),
      ‖WithLp.toLp q x‖ ≤ C * steinhausMoment s x) ↔
      (Fintype.card κ : ℝ) ^ (1 / q.toReal) ≤ C := by
  classical
  have : Fact (1 ≤ q) := ⟨le_trans (by norm_num) hq⟩
  constructor
  · intro h
    have h' := h (Fintype.card κ)
      (fun i ↦ Pi.single ((Fintype.equivFin κ).symm i) (1 : ℂ))
    rw [steinhausMoment_pi_single_one (by linarith), mul_one] at h'
    have heq : ‖WithLp.toLp q (fun i : Fin (Fintype.card κ) ↦
        (Pi.single ((Fintype.equivFin κ).symm i) (1 : ℂ) : κ → ℂ))‖ =
        (Fintype.card κ : ℝ) ^ (1 / q.toReal) := by
      calc
        _ = ‖WithLp.toLp q (fun _ : Fin (Fintype.card κ) ↦ (1 : ℝ))‖ :=
          PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp [Pi.norm_single]
        _ = _ := by
          simpa [Function.const_def, ENNReal.toReal_div] using
            PiLp.norm_toLp_const (ι := Fin (Fintype.card κ)) hqtop (1 : ℝ)
    rwa [heq] at h'
  · intro h n x
    exact (norm_toLp_pi_le_card_rpow_mul_steinhausMoment hq hqtop hs x).trans
      (mul_le_mul_of_nonneg_right h (steinhausMoment_nonneg _))

end TauCeti
