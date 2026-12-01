/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.Kernel.Reachability
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The fundamental matrix of a finite Markov chain

For a kernel `κ` on a finite state space with transition matrix `P` and a measure `π` with
stationary matrix `Π` (every row equal to `π`), the fundamental matrix is
`Z = (1 - P + Π)⁻¹ - Π`. For an irreducible chain with stationary law `π` it inverts `1 - P` on
the functions of `π`-mean zero, which makes it the matrix through which the solutions of the
Poisson equation `g - P g = f - E_π f` and the asymptotic variance of the chain are expressed.
Aldous and Fill introduce it as the (Cesàro) sum of the series `Σ_t (P ^ t - Π)`; this file
develops its algebraic identities.

The matrix `1 - P + Π` is invertible as soon as `κ` is Markov and irreducible and `π` is a nonzero
finite measure; stationarity of `π` is not needed for this. Indeed, if `(1 - P + Π) v = 0`, then
`v - P v` is the constant `-E_π v`, which is nonnegative at a maximum of `v` and nonpositive at a
minimum, hence zero; so `v` is harmonic (`P v = v`), therefore constant by the maximum principle
for irreducible chains (`transitionMatrix_mulVec_eq_self_iff`), and its `π`-mean vanishes.

When `π` is moreover a stationary probability, `Z` kills the constants (its rows sum to `0`),
`π Z = 0`, and `(1 - P) Z = Z (1 - P) = 1 - Π`. These identities use only that `P` is
row-stochastic, that `π` is a stationary probability and that `1 - P + Π` is invertible, and are
stated under exactly these hypotheses. Where `1 - P + Π` is singular, Mathlib's inverse is `0` and
`Z = -Π` (`fundamentalMatrix_of_not_isUnit`).

## Main declarations

* `ProbabilityTheory.Kernel.transitionMatrix_mulVec_eq_self_iff`: the functions fixed by the
  transition matrix of an irreducible Markov kernel are the constants.
* `ProbabilityTheory.Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix`: `1 - P + Π`
  is invertible for an irreducible Markov kernel and a nonzero finite measure.
* `ProbabilityTheory.Kernel.fundamentalMatrix`: the fundamental matrix `Z = (1 - P + Π)⁻¹ - Π`.
* `ProbabilityTheory.Kernel.one_sub_transitionMatrix_mul_fundamentalMatrix` and
  `ProbabilityTheory.Kernel.fundamentalMatrix_mul_one_sub_transitionMatrix`:
  `(1 - P) Z = Z (1 - P) = 1 - Π`.
* `ProbabilityTheory.Kernel.fundamentalMatrix_mulVec_const` and
  `ProbabilityTheory.Kernel.vecMul_fundamentalMatrix`: `Z` has row sums `0` and `π Z = 0`.

## References

* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, Chapter IV,
  where `(1 - P + Π)⁻¹` is introduced.
* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 2,
  Section 2.2.2, (2.6) and (2.7), for the normalization `Z = (1 - P + Π)⁻¹ - Π` with row sums `0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-! ### Harmonic functions of an irreducible chain -/

section Harmonic

variable {κ : Kernel S S} [IsMarkovKernel κ]

/-- One step of a Markov kernel does not raise a function above an upper bound. -/
private theorem transitionMatrix_mulVec_apply_le {v : S → ℝ} {m : ℝ} (hm : ∀ y, v y ≤ m)
    (x : S) : (κ.transitionMatrix *ᵥ v) x ≤ m := by
  calc (κ.transitionMatrix *ᵥ v) x = ∑ y, κ.transitionMatrix x y * v y := by
        simp only [Matrix.mulVec, dotProduct]
    _ ≤ ∑ y, κ.transitionMatrix x y * m :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hm y) (transitionMatrix_nonneg _ _ _)
    _ = m := by rw [← Finset.sum_mul, sum_transitionMatrix_apply, one_mul]

/-- One step of a Markov kernel does not lower a function below a lower bound. -/
private theorem le_transitionMatrix_mulVec_apply {v : S → ℝ} {m : ℝ} (hm : ∀ y, m ≤ v y)
    (x : S) : m ≤ (κ.transitionMatrix *ᵥ v) x := by
  have h := transitionMatrix_mulVec_apply_le (κ := κ) (v := -v) (m := -m)
    (fun y => neg_le_neg (hm y)) x
  rwa [Matrix.mulVec_neg, Pi.neg_apply, neg_le_neg_iff] at h

/-- If one step of a Markov kernel leaves a function unchanged at a point where it is maximal,
then the function takes the same value at every state charged from that point. -/
private theorem apply_eq_of_mulVec_apply_eq {η : Kernel S S} [IsMarkovKernel η] {v : S → ℝ}
    {x y : S} (hx : (η.transitionMatrix *ᵥ v) x = v x) (hmax : ∀ z, v z ≤ v x)
    (hy : 0 < η x {y}) : v y = v x := by
  have hsum : ∑ z, η.transitionMatrix x z * (v x - v z) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_transitionMatrix_apply,
      one_mul]
    rw [sub_eq_zero, ← hx]
    simp only [Matrix.mulVec, dotProduct]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg (transitionMatrix_nonneg _ _ _) (sub_nonneg.mpr (hmax z))).mp hsum y
    (Finset.mem_univ y)
  have hpos : 0 < η.transitionMatrix x y := by
    rw [transitionMatrix_apply]
    exact ENNReal.toReal_pos hy.ne' (measure_ne_top _ _)
  linarith [(mul_eq_zero.mp hzero).resolve_left hpos.ne']

variable [IsIrreducible Measure.count κ]

/-- **Maximum principle.** The functions fixed by the transition matrix of an irreducible Markov
kernel on a finite state space are exactly the constants. -/
theorem transitionMatrix_mulVec_eq_self_iff {v : S → ℝ} :
    κ.transitionMatrix *ᵥ v = v ↔ ∃ c : ℝ, v = fun _ => c := by
  classical
  constructor
  · intro hv
    rcases isEmpty_or_nonempty S with hS | hS
    · exact ⟨0, Subsingleton.elim _ _⟩
    -- A harmonic function is harmonic for every power of the chain.
    have hpow (n : ℕ) : (κ ^ n).transitionMatrix *ᵥ v = v := by
      rw [transitionMatrix_pow]
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]
    -- Its maximum propagates to every state, all of which are reachable.
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max v
    refine ⟨v x₀, funext fun y => ?_⟩
    obtain ⟨n, hn⟩ := exists_pos_pow_apply_singleton (κ := κ) x₀ y
    exact apply_eq_of_mulVec_apply_eq (congrFun (hpow n) x₀) hx₀ hn
  · rintro ⟨c, rfl⟩
    funext x
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul]

/-- For an irreducible Markov kernel and a nonzero finite measure `π`, the matrix `1 - P + Π`
is invertible. Stationarity of `π` is not needed. -/
theorem isUnit_one_sub_transitionMatrix_add_stationaryMatrix (π : Measure S) [IsFiniteMeasure π]
    [NeZero π] [DecidableEq S] :
    IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  rcases isEmpty_or_nonempty S with hS | hS
  · exact fun _ _ _ => Subsingleton.elim _ _
  intro v w hvw
  set u := v - w with hu_def
  have hu : (1 - κ.transitionMatrix + π.stationaryMatrix) *ᵥ u = 0 := by
    rw [hu_def, Matrix.mulVec_sub, hvw, sub_self]
  -- One step of the chain raises `u` by the constant `a = E_π u`.
  set a := ∫ y, u y ∂π with ha_def
  have hstep (x : S) : (κ.transitionMatrix *ᵥ u) x = u x + a := by
    have h := congrFun hu x
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Measure.stationaryMatrix_mulVec, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h
    linarith
  -- Comparing a maximum and a minimum of `u` shows `a = 0`, so `u` is harmonic.
  have ha : a = 0 := by
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max u
    obtain ⟨x₁, hx₁⟩ := Finite.exists_min u
    have h₀ := transitionMatrix_mulVec_apply_le (κ := κ) hx₀ x₀
    have h₁ := le_transitionMatrix_mulVec_apply (κ := κ) hx₁ x₁
    rw [hstep] at h₀ h₁
    linarith
  obtain ⟨c, hc⟩ := transitionMatrix_mulVec_eq_self_iff.mp
    (funext fun x => by rw [hstep, ha, add_zero])
  -- A constant with `π`-mean zero vanishes.
  have hc0 : c = 0 := by
    have hmass : π.real Set.univ ≠ 0 :=
      (ENNReal.toReal_pos (NeZero.ne' (π Set.univ)).symm (measure_ne_top _ _)).ne'
    rw [ha_def, hc, integral_const, smul_eq_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left hmass
  rw [hc0, ← Pi.zero_def] at hc
  exact sub_eq_zero.mp hc

end Harmonic

/-! ### The fundamental matrix -/

variable [DecidableEq S]

/-- The fundamental matrix `Z = (1 - P + Π)⁻¹ - Π` of a kernel `κ` with transition matrix `P`
and a measure `π` with stationary matrix `Π`. For an irreducible Markov kernel with stationary law
`π` it has row sums `0` and inverts `1 - P` on the functions of `π`-mean zero. Where `1 - P + Π` is
singular, the inverse is `0` and `Z = -Π`. -/
def fundamentalMatrix (κ : Kernel S S) (π : Measure S) : Matrix S S ℝ :=
  (1 - κ.transitionMatrix + π.stationaryMatrix)⁻¹ - π.stationaryMatrix

omit [MeasurableSingletonClass S] in
/-- The fundamental matrix is `(1 - P + Π)⁻¹ - Π`. -/
theorem fundamentalMatrix_def (κ : Kernel S S) (π : Measure S) :
    κ.fundamentalMatrix π =
      (1 - κ.transitionMatrix + π.stationaryMatrix)⁻¹ - π.stationaryMatrix :=
  (rfl)

omit [MeasurableSingletonClass S] in
/-- Where `1 - P + Π` is singular, the fundamental matrix is the junk value `-Π`. -/
theorem fundamentalMatrix_of_not_isUnit {κ : Kernel S S} {π : Measure S}
    (h : ¬IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    κ.fundamentalMatrix π = -π.stationaryMatrix := by
  rw [fundamentalMatrix_def, Matrix.nonsing_inv_apply_not_isUnit _
    (by rwa [← Matrix.isUnit_iff_isUnit_det]), zero_sub]

section Identities

variable {κ : Kernel S S} {π : Measure S} [IsProbabilityMeasure π]

/-- `(1 - P + Π) Π = Π` for a Markov kernel and a probability measure. -/
private theorem one_sub_add_mul_stationaryMatrix [IsMarkovKernel κ] :
    (1 - κ.transitionMatrix + π.stationaryMatrix) * π.stationaryMatrix = π.stationaryMatrix := by
  rw [add_mul, sub_mul, one_mul, transitionMatrix_mul_stationaryMatrix,
    Measure.stationaryMatrix_mul_stationaryMatrix, probReal_univ, one_smul, sub_self, zero_add]

/-- `Π (1 - P + Π) = Π` for a finite kernel and an invariant probability measure. -/
private theorem stationaryMatrix_mul_one_sub_add [IsFiniteKernel κ] (hπ : κ.Invariant π) :
    π.stationaryMatrix * (1 - κ.transitionMatrix + π.stationaryMatrix) = π.stationaryMatrix := by
  rw [mul_add, mul_sub, mul_one, hπ.stationaryMatrix_mul_transitionMatrix,
    Measure.stationaryMatrix_mul_stationaryMatrix, probReal_univ, one_smul, sub_self, zero_add]

/-- The fundamental matrix annihilates the stationary matrix from the right: `Z Π = 0`. -/
theorem fundamentalMatrix_mul_stationaryMatrix [IsMarkovKernel κ]
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    κ.fundamentalMatrix π * π.stationaryMatrix = 0 := by
  have h := Matrix.nonsing_inv_mul_cancel_left _ π.stationaryMatrix
    ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  rw [one_sub_add_mul_stationaryMatrix] at h
  rw [fundamentalMatrix_def, sub_mul, h, Measure.stationaryMatrix_mul_stationaryMatrix,
    probReal_univ, one_smul, sub_self]

/-- For an invariant probability measure, the fundamental matrix annihilates the stationary
matrix from the left: `Π Z = 0`. -/
theorem stationaryMatrix_mul_fundamentalMatrix [IsFiniteKernel κ] (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    π.stationaryMatrix * κ.fundamentalMatrix π = 0 := by
  have h := Matrix.mul_nonsing_inv_cancel_right _ π.stationaryMatrix
    ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  rw [stationaryMatrix_mul_one_sub_add hπ] at h
  rw [fundamentalMatrix_def, mul_sub, h, Measure.stationaryMatrix_mul_stationaryMatrix,
    probReal_univ, one_smul, sub_self]

/-- The fundamental matrix kills the constant functions; equivalently, its rows sum to `0`. -/
theorem fundamentalMatrix_mulVec_const [IsMarkovKernel κ]
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (c : ℝ) :
    κ.fundamentalMatrix π *ᵥ (fun _ => c) = 0 := by
  have hc : π.stationaryMatrix *ᵥ (fun _ => c) = fun _ => c := by
    simp [Measure.stationaryMatrix_mulVec]
  rw [← hc, Matrix.mulVec_mulVec, fundamentalMatrix_mul_stationaryMatrix hA, Matrix.zero_mulVec]

/-- For an invariant probability measure `π`, the row vector of `π` is annihilated by the
fundamental matrix: `π Z = 0`. -/
theorem vecMul_fundamentalMatrix [IsFiniteKernel κ] (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (fun x => π.real {x}) ᵥ* κ.fundamentalMatrix π = 0 := by
  have hmass : (fun x => π.real {x}) ᵥ* π.stationaryMatrix = fun x => π.real {x} := by
    rw [Measure.vecMul_stationaryMatrix, sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ, one_smul]
  rw [← hmass, Matrix.vecMul_vecMul, stationaryMatrix_mul_fundamentalMatrix hπ hA,
    Matrix.vecMul_zero]

/-- For a Markov kernel with a stationary probability `π` such that `1 - P + Π` is invertible,
the fundamental matrix inverts `1 - P` up to `Π` from the right: `(1 - P) Z = 1 - Π`. -/
theorem one_sub_transitionMatrix_mul_fundamentalMatrix [IsMarkovKernel κ] (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (1 - κ.transitionMatrix) * κ.fundamentalMatrix π = 1 - π.stationaryMatrix := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hstatA := Matrix.mul_nonsing_inv_cancel_right _ π.stationaryMatrix hdet
  rw [stationaryMatrix_mul_one_sub_add hπ] at hstatA
  have hP : 1 - κ.transitionMatrix =
      (1 - κ.transitionMatrix + π.stationaryMatrix) - π.stationaryMatrix := by abel
  rw [hP, fundamentalMatrix_def, sub_mul, mul_sub, mul_sub, Matrix.mul_nonsing_inv _ hdet,
    one_sub_add_mul_stationaryMatrix, hstatA, Measure.stationaryMatrix_mul_stationaryMatrix,
    probReal_univ, one_smul]
  abel

/-- For a Markov kernel with a stationary probability `π` such that `1 - P + Π` is invertible,
the fundamental matrix inverts `1 - P` up to `Π` from the left: `Z (1 - P) = 1 - Π`. -/
theorem fundamentalMatrix_mul_one_sub_transitionMatrix [IsMarkovKernel κ] (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    κ.fundamentalMatrix π * (1 - κ.transitionMatrix) = 1 - π.stationaryMatrix := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hAstat := Matrix.nonsing_inv_mul_cancel_left _ π.stationaryMatrix hdet
  rw [one_sub_add_mul_stationaryMatrix] at hAstat
  have hP : 1 - κ.transitionMatrix =
      (1 - κ.transitionMatrix + π.stationaryMatrix) - π.stationaryMatrix := by abel
  rw [hP, fundamentalMatrix_def, sub_mul, mul_sub, mul_sub, Matrix.nonsing_inv_mul _ hdet, hAstat,
    stationaryMatrix_mul_one_sub_add hπ, Measure.stationaryMatrix_mul_stationaryMatrix,
    probReal_univ, one_smul]
  abel

end Identities

end ProbabilityTheory.Kernel
