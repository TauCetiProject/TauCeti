/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
public import TauCeti.Analysis.MeanInequalities.LogSum

/-!
# Baum's auxiliary function

For the observed record `y`, write `p_M(x,y)` for the real joint density under the source
model `M`. Baum's function is `Q(M,N) = ∑ₓ p_M(x,y) · log p_N(x,y)` over hidden paths
`x : Fin (n + 1) → S`, with candidate model `N`. Since `Real.log 0 = 0`, losing a path
can spuriously improve this sum. If every source-positive path stays positive under the
candidate, an improvement of the auxiliary function does not decrease the forward likelihood.

## References

* L. E. Baum, T. Petrie, G. Soules and N. Weiss, *A maximization technique occurring in the
  statistical analysis of probabilistic functions of Markov chains*, Ann. Math. Statist.
  41 (1970), 164–171.
* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition* (1989), equations (41)–(42).
* R. van Handel, *Hidden Markov Models* (2008), Lemma 6.10. Here the one-sided condition
  `KeepsPaths` replaces mutual absolute continuity, so the candidate may add paths.
-/

public section
noncomputable section
open Finset
open scoped ENNReal
namespace TauCeti.HMM

variable {S Y : Type*} [Fintype S] [MeasurableSpace Y] (M N : HMM S Y)

private abbrev pathMass (M : HMM S Y) (y : ℕ → Y) (n : ℕ) (x : Fin (n + 1) → S) :=
  (M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n).toReal

/-- Baum's auxiliary function, weighted by joint path densities at the source model. -/
def auxiliary (y : ℕ → Y) (n : ℕ) : ℝ :=
  ∑ x : Fin (n + 1) → S, (M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n).toReal *
    Real.log (N.jointDensity (fun i ↦ x (Fin.clamp i n)) y n).toReal

theorem auxiliary_def (y : ℕ → Y) (n : ℕ) :
    M.auxiliary N y n = ∑ x : Fin (n + 1) → S,
      (M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n).toReal *
        Real.log (N.jointDensity (fun i ↦ x (Fin.clamp i n)) y n).toReal := (rfl)

/-- Every path given positive weight by the source model also has positive candidate weight. -/
def KeepsPaths (y : ℕ → Y) (n : ℕ) : Prop :=
  ∀ x : Fin (n + 1) → S, M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n ≠ 0 →
    N.jointDensity (fun i ↦ x (Fin.clamp i n)) y n ≠ 0

omit [Fintype S] in
theorem keepsPaths_iff (y : ℕ → Y) (n : ℕ) :
    M.KeepsPaths N y n ↔ ∀ x : Fin (n + 1) → S,
      M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n ≠ 0 →
        N.jointDensity (fun i ↦ x (Fin.clamp i n)) y n ≠ 0 := Iff.rfl

omit [Fintype S] in
@[simp] theorem keepsPaths_refl (y : ℕ → Y) (n : ℕ) : M.KeepsPaths M y n :=
  fun _ hx ↦ hx

omit [Fintype S] in
/-- A path absent from the candidate must also be absent from the original model. -/
theorem KeepsPaths.jointDensity_eq_zero {M N : HMM S Y} {y : ℕ → Y} {n : ℕ}
    (h : M.KeepsPaths N y n) (x : Fin (n + 1) → S)
    (hx : N.jointDensity (fun i ↦ x (Fin.clamp i n)) y n = 0) :
    M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n = 0 := by
  by_contra hm
  exact h x hm hx

omit [Fintype S] in
/-- Retaining every positive path preserves nonzero likelihood. -/
theorem KeepsPaths.likelihood_ne_zero {M N : HMM S Y} {y : ℕ → Y} {n : ℕ}
    (h : M.KeepsPaths N y n) (hM : M.likelihood y n ≠ 0) : N.likelihood y n ≠ 0 := by
  intro hn
  rw [N.likelihood_eq_tsum, tsum_eq_zero_iff] at hn
  apply hM
  rw [M.likelihood_eq_tsum, tsum_eq_zero_iff]
  exact fun x ↦ h.jointDensity_eq_zero x (hn x)

/-- Baum's inequality for finite hidden state spaces and arbitrary observation spaces. -/
theorem auxiliary_sub_le (y : ℕ → Y) (n : ℕ) (h : M.KeepsPaths N y n) :
    M.auxiliary N y n - M.auxiliary M y n ≤ (M.likelihood y n).toReal *
      (Real.log (N.likelihood y n).toReal - Real.log (M.likelihood y n).toReal) := by
  classical
  let a := pathMass M y n
  let b := pathMass N y n
  have ha (x) : 0 ≤ a x := ENNReal.toReal_nonneg
  have hb (x) : 0 ≤ b x := ENNReal.toReal_nonneg
  have hzero (x) (hx : b x = 0) : a x = 0 := by
    have hbx : N.jointDensity (fun i ↦ x (Fin.clamp i n)) y n = 0 := by
      simpa [b, pathMass, ENNReal.toReal_eq_zero_iff] using hx
    simp [a, pathMass, h.jointDensity_eq_zero x hbx]
  have hs := TauCeti.sum_mul_log_div_le_of_nonneg (s := univ)
    (fun x _ ↦ ha x) (fun x _ ↦ hb x) (fun x _ ↦ hzero x)
  rw [M.toReal_likelihood_eq_sum, N.toReal_likelihood_eq_sum, auxiliary_def, auxiliary_def]
  by_cases hz : ∀ x, a x = 0
  · simp only [a, pathMass] at hz
    simp [hz]
  obtain ⟨j, hj⟩ := not_forall.mp hz
  have hA := sum_pos' (fun x (_ : x ∈ univ) ↦ ha x) ⟨j, mem_univ _, (ha j).lt_of_ne' hj⟩
  have hB := sum_pos' (fun x (_ : x ∈ univ) ↦ hb x)
    ⟨j, mem_univ _, (hb j).lt_of_ne' (mt (hzero j) hj)⟩
  have hterms (x) : a x * Real.log (a x / b x) =
      a x * Real.log (a x) - a x * Real.log (b x) := by
    by_cases hx : a x = 0
    · simp [hx]
    rw [Real.log_div hx (mt (hzero x) hx), mul_sub]
  simp_rw [hterms] at hs
  rw [sum_sub_distrib, Real.log_div hA.ne' hB.ne'] at hs
  simp only [a, b, pathMass] at hs
  linarith only [hs]

/-- If every source-positive path stays positive under the candidate, an improvement of the
auxiliary function does not decrease the forward likelihood. -/
theorem likelihood_le_of_auxiliary_le (y : ℕ → Y) (n : ℕ) (h : M.KeepsPaths N y n)
    (haux : M.auxiliary M y n ≤ M.auxiliary N y n) :
    M.likelihood y n ≤ N.likelihood y n := by
  by_cases hz : M.likelihood y n = 0
  · simp [hz]
  have hA := ENNReal.toReal_pos hz (M.likelihood_ne_top y n)
  have hn := h.likelihood_ne_zero hz
  have hB := ENNReal.toReal_pos hn (N.likelihood_ne_top y n)
  have hg := M.auxiliary_sub_le N y n h
  have hd := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr haux).trans hg) hA
  exact (ENNReal.toReal_le_toReal (M.likelihood_ne_top y n) (N.likelihood_ne_top y n)).mp
    ((Real.log_le_log_iff hA hB).mp (sub_nonneg.mp hd))

end TauCeti.HMM
