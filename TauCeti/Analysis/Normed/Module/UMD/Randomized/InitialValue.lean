/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Cube
public import TauCeti.Probability.Martingale.PaleyWalsh.InitialValue

/-!
# Randomized cube bounds including the initial value

Each one-sided randomized Paley–Walsh bound applies, with the same constant, when the
initial value is independently randomized together with the differences. Conversely these
tests recover the zero-start bound. The two directions are treated separately; neither
requires the other randomized bound or a deterministic UMD bound.

This permits symmetrization of finite paths with nonzero mean, as used in estimates for
the Rademacher projection and in geometric obstructions to randomized UMD bounds.
All extended exponents, including zero and infinity, are covered. In a real seminormed
space (`[NormedSpace ℝ F]`) with `1 ≤ p`, the upper bound also allows suppression of the
randomized initial term while retaining the original terminal value in the denominator.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2–4.3, pp. 281–286, 306–311.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E : Type*} [SeminormedAddCommGroup E] {upper : Bool} {p : ℝ≥0∞} {C : ℝ≥0}

/-- Either one-sided randomized cube bound also holds when the initial value is
independently randomized along with all differences, with exactly the same constant. -/
theorem CubeRandomBound.with_initial_value (h : CubeRandomBound E upper p C)
    (n : ℕ) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) :
    let D := eLpNorm (paleyWalshCube x v n) p (uniformOn Set.univ)
    let R := rademacherELpNorm
      (Fin.cons (fun _ : Fin n → Bool ↦ x)
        (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i)) p
      (uniformOn Set.univ)
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have ht := cubeRandomBound_iff.mp h (n + 1) (paleyWalshSymmetrizedAmplitudes x v)
  dsimp only at ht ⊢
  have hsum : (fun ω ↦ ∑ i : Fin (n + 1),
      paleyWalshIncrement (finiteWordBits (n + 1))
        (paleyWalshSymmetrizedAmplitudes x v) i ω) =
      paleyWalshCube 0 (paleyWalshSymmetrizedAmplitudes x v) (n + 1) := by
    simpa using (paleyWalshCube_zero_smul_eq_sum (S := ℤˣ) (n + 1)
      (paleyWalshSymmetrizedAmplitudes x v) (fun _ ↦ 1)).symm
  rwa [hsum, eLpNorm_paleyWalshCube_symmetrized,
    rademacherELpNorm_paleyWalsh_symmetrized] at ht

/-- Tests randomizing the initial value characterize each one-sided randomized cube
bound separately. The initial value may be any vector, rather than only zero. -/
theorem cubeRandomBound_iff_with_initial_value : CubeRandomBound E upper p C ↔
    ∀ (n : ℕ) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E),
      let D := eLpNorm (paleyWalshCube x v n) p (uniformOn Set.univ)
      let R := rademacherELpNorm
        (Fin.cons (fun _ : Fin n → Bool ↦ x)
          (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i)) p
        (uniformOn Set.univ)
      (if upper then R else D) ≤ C * (if upper then D else R) := by
  refine ⟨fun h ↦ h.with_initial_value, fun h ↦ cubeRandomBound_iff.mpr ?_⟩
  intro n v
  have ht := h n 0 v
  have hsum : paleyWalshCube 0 v n =
      (fun ω ↦ ∑ i : Fin n, paleyWalshIncrement (finiteWordBits n) v i ω) := by
    simpa using paleyWalshCube_zero_smul_eq_sum (S := ℤˣ) n v (fun _ ↦ 1)
  simpa only [← Pi.zero_def, hsum, rademacherELpNorm_fin_cons_zero] using ht

/-- In a real seminormed space (`[NormedSpace ℝ F]`) with `1 ≤ p`, the upper randomized
bound controls randomization of the differences by the terminal norm of a path with arbitrary
initial value. Suppressing the initial term costs no factor. -/
theorem CubeRandomBound.rademacherELpNorm_le_with_initial_value
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (h : CubeRandomBound F true p C) (hp : 1 ≤ p)
    (n : ℕ) (x : F) (v : (k : ℕ) → (Fin k → Bool) → F) :
    rademacherELpNorm
        (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i) p
        (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshCube x v n) p (uniformOn Set.univ) :=
  (rademacherELpNorm_le_fin_cons p (uniformOn Set.univ) _ (fun _ ↦ x) hp).trans
    (h.with_initial_value n x v)

end TauCeti.UMD
