/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.Kernel.Reachability
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOne
import TauCeti.LinearAlgebra.Matrix.DetailedBalance

/-!
# The fundamental matrix of a finite Markov chain

For a kernel `κ` on a finite state space with transition matrix `P` and a measure `π` with
stationary matrix `Π` (every row equal to `π`), the fundamental matrix is
`Z = (1 - P + Π)⁻¹ - Π`. For an irreducible chain with stationary law `π` it inverts `1 - P` on
the functions of `π`-mean zero, which makes it the matrix through which the solutions of the
Poisson equation `g - P g = f - E_π f` and the asymptotic variance of the chain are expressed.
Aldous and Fill introduce it as the (Cesàro) sum of the series `Σ_t (P ^ t - Π)`; this file
develops its algebraic identities and solves the Poisson equation with it.

The matrix `1 - P + Π` is invertible as soon as `κ` is Markov and irreducible and `π` is a nonzero
finite measure; stationarity of `π` is not needed for this. Indeed, if `(1 - P + Π) v = 0`, then
`v - P v` is the constant `-E_π v`, which is nonnegative at a maximum of `v` and nonpositive at a
minimum, hence zero; so `v` is harmonic (`P v = v`), therefore constant by the maximum principle
for irreducible chains (`transitionMatrix_mulVec_eq_self_iff`), and its `π`-mean vanishes.

For a Markov kernel and any probability measure `π`, the characteristic polynomials satisfy
Brauer's identity `(X - 1) χ_{P - Π} = X χ_P`: since `P` fixes the constant function `1` and `Π`
is the rank-one matrix `1 mᵀ`, where `m` is the mass vector of `π`, this is a case of the rank-one
identity `Matrix.charpoly_add_vecMulVec_of_mulVec_eq_smul`. It locates the spectrum of `P - Π` and
hence of `1 - P + Π = 1 - (P - Π)`.

If `1 - P + Π` is invertible and `π` is an invariant probability, then `π Z = 0` even for
a non-Markov kernel. If the kernel is Markov, `Z` also kills the constants (its rows sum to
`0`) and `(1 - P) Z = Z (1 - P) = 1 - Π`. Where `1 - P + Π` is singular, Mathlib's inverse
is `0` and `Z = -Π` (`fundamentalMatrix_of_not_isUnit`).

Under the same hypotheses, the equation `g - P g = h` is solvable exactly when `E_π h = 0`, and the
solutions of the Poisson equation `g - P g = f - E_π f` are exactly the functions `Z f + c` with
`c` constant: `Z f` is a solution because `(1 - P) Z = 1 - Π`, and the difference of two
solutions is fixed by `P`, hence constant because `Z (1 - P) = 1 - Π`. The lazy chain, with
transition matrix `(1 + P) / 2`, has fundamental matrix `2 Z`.

If `κ` is reversible with respect to `π`, then `Z` satisfies detailed balance,
`π(x) Z x y = π(y) Z y x`: the matrices `P`, `Π` and `1` do, hence so do `1 - P + Π`, its inverse
and `Z`.

## Main declarations

* `ProbabilityTheory.Kernel.transitionMatrix_mulVec_eq_self_iff`: the functions fixed by the
  transition matrix of an irreducible Markov kernel are the constants.
* `ProbabilityTheory.Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix`: `1 - P + Π`
  is invertible for an irreducible Markov kernel and a nonzero finite measure.
* `ProbabilityTheory.Kernel.charpoly_transitionMatrix_sub_stationaryMatrix`: Brauer's identity
  `(X - 1) χ_{P - Π} = X χ_P` for a Markov kernel and a probability measure `π`.
* `ProbabilityTheory.Kernel.Invariant.smul_stationaryMatrix_mul_inv` and
  `ProbabilityTheory.Kernel.Invariant.stationaryMatrix_mul_inv`: left multiplication of
  `(1 - P + Π)⁻¹` by `Π` gives `Π` after scaling by the total mass of the invariant measure,
  or without scaling for an invariant probability measure.
* `ProbabilityTheory.Kernel.fundamentalMatrix`: the fundamental matrix `Z = (1 - P + Π)⁻¹ - Π`.
* `ProbabilityTheory.Kernel.one_sub_transitionMatrix_mul_fundamentalMatrix` and
  `ProbabilityTheory.Kernel.fundamentalMatrix_mul_one_sub_transitionMatrix`:
  `(1 - P) Z = Z (1 - P) = 1 - Π`.
* `ProbabilityTheory.Kernel.fundamentalMatrix_mulVec_const` and
  `ProbabilityTheory.Kernel.vecMul_fundamentalMatrix`: `Z` has row sums `0` and `π Z = 0`.
* `ProbabilityTheory.Kernel.sub_transitionMatrix_mulVec_eq_iff`: the solutions of the Poisson
  equation `g - P g = f - E_π f` are the functions `Z f + c`. Its solvability criterion,
  `ProbabilityTheory.Kernel.exists_sub_transitionMatrix_mulVec_eq_iff`, is in
  `TauCeti.Probability.MarkovChain.PoissonEquation.Basic`.
* `ProbabilityTheory.Kernel.fundamentalMatrix_lazyKernel`: the lazy chain has fundamental
  matrix `2 Z`.
* `ProbabilityTheory.Kernel.IsReversible.measureReal_mul_fundamentalMatrix`: detailed balance
  `π(x) Z x y = π(y) Z y x` for a reversible chain.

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
    exact apply_eq_of_transitionMatrix_mulVec_apply_eq_of_forall_le (congrFun (hpow n) x₀) hx₀ hn
  · rintro ⟨c, rfl⟩
    exact transitionMatrix_mulVec_const κ c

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
    have h₀ := transitionMatrix_mulVec_apply_le_of_forall_le (κ := κ) hx₀ x₀
    have h₁ := le_transitionMatrix_mulVec_apply_of_forall_le (κ := κ) hx₁ x₁
    rw [hstep] at h₀ h₁
    linarith
  obtain ⟨c, hc⟩ := transitionMatrix_mulVec_eq_self_iff.mp
    (funext fun x => by rw [hstep, ha, add_zero])
  -- A constant with `π`-mean zero vanishes.
  have hc0 : c = 0 := by
    rw [ha_def, hc, integral_const, smul_eq_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left measureReal_univ_ne_zero
  rw [hc0, ← Pi.zero_def] at hc
  exact sub_eq_zero.mp hc

end Harmonic

/-! ### Brauer's identity -/

section Brauer

variable [DecidableEq S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
  [IsProbabilityMeasure π]

open Polynomial in
/-- **Brauer's identity** `(X - 1) χ_{P - Π} = X χ_P` for a Markov kernel and a probability
measure `π`, invariant or not. The stationary matrix `Π` is the rank-one matrix `1 mᵀ` built on
the eigenvector `1` of `P`, where `m` is the mass vector of `π`, so subtracting it moves the
eigenvalue `1` of that eigenvector to `1 - π(S) = 0` and leaves the other characteristic roots of
`P` in place. -/
theorem charpoly_transitionMatrix_sub_stationaryMatrix :
    (X - 1) * (κ.transitionMatrix - π.stationaryMatrix).charpoly =
      X * κ.transitionMatrix.charpoly := by
  have hu : κ.transitionMatrix *ᵥ (fun _ ↦ 1) = (1 : ℝ) • fun _ ↦ 1 := by
    rw [transitionMatrix_mulVec_const, one_smul]
  have hrank : κ.transitionMatrix - π.stationaryMatrix =
      κ.transitionMatrix + Matrix.vecMulVec (fun _ ↦ 1) fun y ↦ -π.real {y} := by
    ext x y
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
  have hdot : ((fun y ↦ -π.real {y}) ⬝ᵥ fun _ ↦ (1 : ℝ)) = -1 := by
    simp [dotProduct]
  have h := Matrix.charpoly_add_vecMulVec_of_mulVec_eq_smul hu fun y ↦ -π.real {y}
  rwa [hdot, add_neg_cancel, C_0, sub_zero, C_1, ← hrank] at h

end Brauer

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

/-- Where `1 - P + Π` is singular, the fundamental matrix sends every function `f` to the constant
function `-E_π f`. -/
theorem fundamentalMatrix_mulVec_of_not_isUnit {κ : Kernel S S} {π : Measure S}
    [IsFiniteMeasure π] (h : ¬IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → ℝ) :
    κ.fundamentalMatrix π *ᵥ f = fun _ => -∫ x, f x ∂π := by
  ext x
  simp [fundamentalMatrix_of_not_isUnit h, Matrix.neg_mulVec]

section Identities

/-- For a finite invariant measure `π` with `1 - P + Π` invertible, multiplying its inverse on
the left by `Π` and scaling by the total mass of `π` gives `Π`. -/
theorem Invariant.smul_stationaryMatrix_mul_inv
    {κ : Kernel S S} {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    π.real Set.univ • (π.stationaryMatrix * (1 - κ.transitionMatrix + π.stationaryMatrix)⁻¹) =
      π.stationaryMatrix := by
  rw [← Matrix.smul_mul, ← Measure.stationaryMatrix_mul_stationaryMatrix,
    ← hπ.stationaryMatrix_mul_one_sub_transitionMatrix_add_stationaryMatrix]
  exact Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)

/-- For an invariant probability measure, `Π (1 - P + Π)⁻¹ = Π` whenever `1 - P + Π`
is invertible. -/
theorem Invariant.stationaryMatrix_mul_inv
    {κ : Kernel S S} {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    π.stationaryMatrix * (1 - κ.transitionMatrix + π.stationaryMatrix)⁻¹ =
      π.stationaryMatrix := by
  simpa only [probReal_univ, one_smul] using hπ.smul_stationaryMatrix_mul_inv hA

variable {κ : Kernel S S} {π : Measure S} [IsProbabilityMeasure π]

/-- `(1 - P + Π) Π = Π` for a Markov kernel and a probability measure. -/
private theorem one_sub_add_mul_stationaryMatrix [IsMarkovKernel κ] :
    (1 - κ.transitionMatrix + π.stationaryMatrix) * π.stationaryMatrix = π.stationaryMatrix := by
  rw [add_mul, sub_mul, one_mul, transitionMatrix_mul_stationaryMatrix,
    Measure.stationaryMatrix_mul_self, sub_self, zero_add]

/-- The fundamental matrix annihilates the stationary matrix from the right: `Z Π = 0`. -/
theorem fundamentalMatrix_mul_stationaryMatrix [IsMarkovKernel κ]
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    κ.fundamentalMatrix π * π.stationaryMatrix = 0 := by
  have h := Matrix.nonsing_inv_mul_cancel_left _ π.stationaryMatrix
    ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  rw [one_sub_add_mul_stationaryMatrix] at h
  rw [fundamentalMatrix_def, sub_mul, h, Measure.stationaryMatrix_mul_self, sub_self]

/-- For an invariant probability measure, the fundamental matrix annihilates the stationary
matrix from the left: `Π Z = 0`. -/
theorem stationaryMatrix_mul_fundamentalMatrix (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    π.stationaryMatrix * κ.fundamentalMatrix π = 0 := by
  rw [fundamentalMatrix_def, mul_sub, hπ.stationaryMatrix_mul_inv hA,
    Measure.stationaryMatrix_mul_self, sub_self]

/-- The fundamental matrix kills the constant functions; equivalently, its rows sum to `0`. -/
theorem fundamentalMatrix_mulVec_const [IsMarkovKernel κ]
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (c : ℝ) :
    κ.fundamentalMatrix π *ᵥ (fun _ => c) = 0 := by
  have hc : π.stationaryMatrix *ᵥ (fun _ => c) = fun _ => c := by
    simp
  rw [← hc, Matrix.mulVec_mulVec, fundamentalMatrix_mul_stationaryMatrix hA, Matrix.zero_mulVec]

/-- For an invariant probability measure `π`, the row vector of `π` is annihilated by the
fundamental matrix: `π Z = 0`. -/
theorem vecMul_fundamentalMatrix (hπ : κ.Invariant π)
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
  have hP : 1 - κ.transitionMatrix =
      (1 - κ.transitionMatrix + π.stationaryMatrix) - π.stationaryMatrix := by abel
  rw [hP, fundamentalMatrix_def, sub_mul, mul_sub, mul_sub, Matrix.mul_nonsing_inv _ hdet,
    one_sub_add_mul_stationaryMatrix, hπ.stationaryMatrix_mul_inv hA,
    Measure.stationaryMatrix_mul_self]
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
    hπ.stationaryMatrix_mul_one_sub_transitionMatrix_add_stationaryMatrix,
    Measure.stationaryMatrix_mul_self]
  abel

end Identities

/-- **Detailed balance of the fundamental matrix.** If `κ` is reversible with respect to `π`, then
`π(x) Z x y = π(y) Z y x` for all states. Neither the kernel nor the measure needs to be finite,
and `1 - P + Π` need not be invertible. -/
theorem IsReversible.measureReal_mul_fundamentalMatrix {κ : Kernel S S} {π : Measure S}
    (h : κ.IsReversible π) (x y : S) :
    π.real {x} * κ.fundamentalMatrix π x y = π.real {y} * κ.fundamentalMatrix π y x := by
  have hP := Matrix.hasDetailedBalance_iff.mpr h.measureReal_mul_transitionMatrix
  have hS : π.stationaryMatrix.HasDetailedBalance fun x => π.real {x} :=
    Matrix.hasDetailedBalance_iff.mpr fun x y => by
      simp only [Measure.stationaryMatrix_apply, mul_comm]
  rw [fundamentalMatrix_def]
  exact Matrix.hasDetailedBalance_iff.mp
    ((((Matrix.hasDetailedBalance_one _).sub hP).add hS).inv.sub hS) x y

/-! ### The Poisson equation -/

section Poisson

variable {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

omit [IsMarkovKernel κ] in
/-- For a stationary probability `π` such that `1 - P + Π` is invertible, the function `Z f` has
`π`-mean zero. -/
theorem integral_fundamentalMatrix_mulVec (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → ℝ) :
    ∫ x, (κ.fundamentalMatrix π *ᵥ f) x ∂π = 0 := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  have h := congrFun (Measure.stationaryMatrix_mulVec π (κ.fundamentalMatrix π *ᵥ f)) x
  rwa [Matrix.mulVec_mulVec, stationaryMatrix_mul_fundamentalMatrix hπ hA, Matrix.zero_mulVec,
    Pi.zero_apply, eq_comm] at h

/-- The fundamental matrix does not see constants: `Z (f - c) = Z f`. -/
theorem fundamentalMatrix_mulVec_sub_const
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → ℝ) (c : ℝ) :
    κ.fundamentalMatrix π *ᵥ (fun x => f x - c) = κ.fundamentalMatrix π *ᵥ f := by
  rw [← Pi.sub_def f fun _ => c, Matrix.mulVec_sub, fundamentalMatrix_mulVec_const hA, sub_zero]

/-- `Z f` solves the Poisson equation: `Z f - P (Z f) = f - E_π f`, for a stationary
probability `π` such that `1 - P + Π` is invertible. -/
theorem fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → ℝ) :
    κ.fundamentalMatrix π *ᵥ f - κ.transitionMatrix *ᵥ (κ.fundamentalMatrix π *ᵥ f) =
      f - fun _ => ∫ x, f x ∂π := by
  have h := congrArg (· *ᵥ f) (one_sub_transitionMatrix_mul_fundamentalMatrix hπ hA)
  simpa only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Measure.stationaryMatrix_mulVec] using h

/-- **The Poisson equation.** For a stationary probability `π` such that `1 - P + Π` is
invertible (for instance for an irreducible kernel,
`isUnit_one_sub_transitionMatrix_add_stationaryMatrix`), the solutions `g` of
`g - P g = f - E_π f` are exactly the functions `Z f + c` with `c` constant. -/
theorem sub_transitionMatrix_mulVec_eq_iff (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) {f g : S → ℝ} :
    g - κ.transitionMatrix *ᵥ g = f - (fun _ => ∫ x, f x ∂π) ↔
      ∃ c : ℝ, g = κ.fundamentalMatrix π *ᵥ f + fun _ => c := by
  constructor
  · intro hg
    -- The difference `w = g - Z f` solves the homogeneous equation `w - P w = 0`, and
    -- `Z (1 - P) = 1 - Π` turns this into `w = E_π w`.
    set w := g - κ.fundamentalMatrix π *ᵥ f with hw_def
    have hw : w - κ.transitionMatrix *ᵥ w = 0 := by
      have : w - κ.transitionMatrix *ᵥ w = (g - κ.transitionMatrix *ᵥ g) -
          (κ.fundamentalMatrix π *ᵥ f -
            κ.transitionMatrix *ᵥ (κ.fundamentalMatrix π *ᵥ f)) := by
        rw [hw_def, Matrix.mulVec_sub]
        abel
      rw [this, hg, fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA, sub_self]
    have hZ := congrArg (· *ᵥ w) (fundamentalMatrix_mul_one_sub_transitionMatrix hπ hA)
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hw,
      Matrix.mulVec_zero, Measure.stationaryMatrix_mulVec] at hZ
    refine ⟨∫ x, w x ∂π, ?_⟩
    rw [← sub_eq_zero.mp hZ.symm, hw_def]
    abel
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_add, transitionMatrix_mulVec_const, add_sub_add_right_eq_sub,
      fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA]

end Poisson

/-! ### The lazy chain -/

section Lazy

variable {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- `2 Z + Π` is a right inverse of `1 - P_L + Π` for the lazy chain, whose transition matrix is
`P_L = (1 + P) / 2`. -/
private theorem one_sub_transitionMatrix_lazyKernel_add_mul (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (1 - (lazyKernel κ).transitionMatrix + π.stationaryMatrix) *
      ((2 : ℝ) • κ.fundamentalMatrix π + π.stationaryMatrix) = 1 := by
  have hL : 1 - (lazyKernel κ).transitionMatrix + π.stationaryMatrix =
      (2⁻¹ : ℝ) • (1 - κ.transitionMatrix) + π.stationaryMatrix := by
    rw [transitionMatrix_lazyKernel]
    module
  have hP : (1 - κ.transitionMatrix) * π.stationaryMatrix = 0 := by
    rw [sub_mul, one_mul, transitionMatrix_mul_stationaryMatrix, sub_self]
  rw [hL]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hP,
    one_sub_transitionMatrix_mul_fundamentalMatrix hπ hA,
    stationaryMatrix_mul_fundamentalMatrix hπ hA, Measure.stationaryMatrix_mul_self]
  module

/-- If `1 - P + Π` is invertible for a stationary probability `π`, then so is the corresponding
matrix of the lazy chain. -/
theorem isUnit_one_sub_transitionMatrix_lazyKernel_add_stationaryMatrix (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    IsUnit (1 - (lazyKernel κ).transitionMatrix + π.stationaryMatrix) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (one_sub_transitionMatrix_lazyKernel_add_mul hπ hA))

/-- The lazy chain has fundamental matrix `2 Z`, for a stationary probability `π` such that
`1 - P + Π` is invertible. -/
theorem fundamentalMatrix_lazyKernel (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (lazyKernel κ).fundamentalMatrix π = (2 : ℝ) • κ.fundamentalMatrix π := by
  rw [fundamentalMatrix_def,
    Matrix.inv_eq_right_inv (one_sub_transitionMatrix_lazyKernel_add_mul hπ hA),
    add_sub_cancel_right]

end Lazy

end ProbabilityTheory.Kernel
