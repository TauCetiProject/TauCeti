/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Probability.MarkovChain.FundamentalMatrix
public import TauCeti.Probability.MarkovChain.Lumpability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Complex.NormSq
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Probability.Kernel.Matrix.Spectral

/-!
# Kemeny's constant and the eigenvalues of the transition matrix

Let `κ` be a Markov kernel on a finite state space with transition matrix `P`, and let `π` be a
probability measure with stationary matrix `Π`. The trace of the fundamental matrix
`Z = (1 - P + Π)⁻¹ - Π` is *Kemeny's constant*: for an irreducible chain and its stationary law it
is the mean time `∑ y, π(y) E_x τ_y` to hit a target drawn from `π`, whatever the starting state
`x` (`ProbabilityTheory.Kernel.sum_mul_meanHittingTime_eq_trace`).

This file expresses that trace through the spectrum of `P`. Brauer's identity
`(X - 1) χ_{P - Π} = X χ_P`, proved in `TauCeti.Probability.Kernel.Matrix.Spectral`
(`ProbabilityTheory.Kernel.charpoly_transitionMatrix_sub_stationaryMatrix`), says that the
characteristic roots of `P - Π` are `0` and the characteristic roots of `P` with one copy of `1`
removed (`ProbabilityTheory.Kernel.aroots_charpoly_transitionMatrix_sub_stationaryMatrix`). Since
`1 - P + Π = 1 - (P - Π)`, the matrix `1 - P + Π` is invertible exactly when `1` is a simple root
of `χ_P`, whatever the probability `π`
(`ProbabilityTheory.Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff`); this is the
case for an irreducible chain.
The characteristic roots of `(1 - P + Π)⁻¹` are then `1` and the numbers `(1 - λ)⁻¹`, so

  `trace Z = ∑ (1 - λ)⁻¹`,

the sum running over the complex characteristic roots `λ` of `P`, counted with multiplicity, with
one copy of `1` removed. No reversibility or aperiodicity is needed, and the trace does not depend
on `π`.

Every characteristic root `λ` of `P` has `‖λ‖ ≤ 1`, and for `λ ≠ 1` this is equivalent to
`re (1 - λ)⁻¹ ≥ 1 / 2`, with `re (1 - λ)⁻¹ = 1 / 2` exactly when `‖λ‖ = 1`
(`Complex.one_half_le_re_inv_one_sub_iff`, `Complex.re_inv_one_sub_eq_one_half_iff`). For a
chain on `n` states with `1 - P + Π` invertible, in particular an irreducible one, the `n - 1`
roots in the sum all differ from `1`, so taking real parts gives Hunter's lower bound
`(n - 1) / 2 ≤ trace Z`, with equality exactly when every characteristic root of `P` lies on the
unit circle. This happens exactly when the chain moves
deterministically along a permutation of the states
(`ProbabilityTheory.Kernel.forall_mem_aroots_charpoly_transitionMatrix_norm_eq_one_iff`).

If the chain lumps along a map onto `m` blocks, the characteristic polynomial of the lumped chain
divides `χ_P` (`ProbabilityTheory.Kernel.IsLumping.charpoly_dvd`). The eigenvalue formula for the
lumped chain then sums over all but `n - m` of the roots `λ`, and each root left out contributes at
least `1 / 2` to `trace Z`. So lumping lowers Kemeny's constant by at least `(n - m) / 2`; for
`m = 1` this is Hunter's bound.

## Main declarations

* `ProbabilityTheory.Kernel.rootMultiplicity_one_charpoly_transitionMatrix`: for an irreducible
  chain, `1` is a simple root of `χ_P`; equivalently
  (`ProbabilityTheory.Kernel.count_one_aroots_charpoly_transitionMatrix`, and
  `ProbabilityTheory.Kernel.count_one_aroots_charpoly_transitionMatrix_of_isUnit` when
  `1 - P + Π` is invertible), `1` appears exactly once among its complex roots.
* `ProbabilityTheory.Kernel.trace_fundamentalMatrix_eq_sum_roots_of_isUnit` and
  `ProbabilityTheory.Kernel.trace_fundamentalMatrix_eq_sum_roots`: the eigenvalue formula
  `trace Z = ∑ (1 - λ)⁻¹` for Kemeny's constant.
* `ProbabilityTheory.Kernel.card_sub_one_div_two_le_trace_fundamentalMatrix_of_isUnit` and
  `ProbabilityTheory.Kernel.card_sub_one_div_two_le_trace_fundamentalMatrix`: Hunter's lower bound
  `(n - 1) / 2 ≤ trace Z` on `n` states, when `1 - P + Π` is invertible and for an irreducible
  chain.
* `ProbabilityTheory.Kernel.trace_fundamentalMatrix_eq_card_sub_one_div_two_iff_of_isUnit` and
  `ProbabilityTheory.Kernel.trace_fundamentalMatrix_eq_card_sub_one_div_two_iff`: equality holds
  exactly for a chain that moves deterministically along a permutation of the states.
* `ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_add_le_of_isUnit` and
  `ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_add_le`: lumping a chain on `n`
  states along a map onto `m` blocks lowers Kemeny's constant by at least `(n - m) / 2`.

## References

* J. J. Hunter, *The role of Kemeny's constant in properties of Markov chains*, Comm. Statist.
  Theory Methods 43 (2014), 1309–1321 (arXiv:1208.4716), equation (9), where the formula is
  written for `trace (1 - P + Π)⁻¹ = 1 + trace Z` and attributed to Levene and Loizou, to Hunter
  (2006) and to Doyle; pp. 5–6 for the lower bound, in the form `trace (1 - P + Π)⁻¹ ≥ (n + 1) / 2`,
  and p. 9 for a periodic chain of period `n` attaining it.
* D. Bini, J. J. Hunter, G. Latouche, B. Meini and P. Taylor, *Why is Kemeny's constant a
  constant?*, arXiv:1711.03313v2, Remark 4.2, where the bound is stated for the mean time
  `∑ y, π(y) E_x τ_y` to hit a target drawn from `π`.
* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, Chapter IV.
-/

public section

noncomputable section

open MeasureTheory Polynomial

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- **The eigenvalue `1` is simple.** For an irreducible Markov kernel on a nonempty finite state
space, `1` is a root of multiplicity exactly `1` of the characteristic polynomial of the transition
matrix. The chain may be periodic. -/
theorem rootMultiplicity_one_charpoly_transitionMatrix [IsIrreducible Measure.count κ]
    [Nonempty S] :
    rootMultiplicity 1 κ.transitionMatrix.charpoly = 1 :=
  (isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff
    (π := Measure.dirac (Classical.arbitrary S))).1
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix _)

/-- If `1 - P + Π` is invertible, then `1` appears exactly once among the complex characteristic
roots of the transition matrix, counted with multiplicity. -/
theorem count_one_aroots_charpoly_transitionMatrix_of_isUnit
    (h : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (κ.transitionMatrix.charpoly.aroots ℂ).count 1 = 1 := by
  rw [aroots_def, count_roots, ← map_one (algebraMap ℝ ℂ),
    ← eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective,
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff (π := π)).1 h]

/-- For an irreducible Markov kernel on a nonempty finite state space, `1` appears exactly once
among the complex characteristic roots of the transition matrix, counted with multiplicity. -/
theorem count_one_aroots_charpoly_transitionMatrix [IsIrreducible Measure.count κ] [Nonempty S] :
    (κ.transitionMatrix.charpoly.aroots ℂ).count 1 = 1 :=
  count_one_aroots_charpoly_transitionMatrix_of_isUnit
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix (Measure.dirac (Classical.arbitrary S)))

/-- **The eigenvalue formula for Kemeny's constant.** If `1 - P + Π` is invertible, the trace of
the fundamental matrix `Z = (1 - P + Π)⁻¹ - Π` is `∑ (1 - λ)⁻¹`, the sum running over the complex
characteristic roots `λ` of `P`, counted with multiplicity, with one copy of `1` removed. -/
theorem trace_fundamentalMatrix_eq_sum_roots_of_isUnit
    (h : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    ((κ.fundamentalMatrix π).trace : ℂ) =
      (((κ.transitionMatrix.charpoly.aroots ℂ).erase 1).map fun z ↦ (1 - z)⁻¹).sum := by
  set M := 1 - κ.transitionMatrix + π.stationaryMatrix with hM
  set B := κ.transitionMatrix - π.stationaryMatrix with hB
  -- Over `ℂ`, `1 - P + Π = 1 - (P - Π)`, so its characteristic roots are the `1 - μ` for the
  -- characteristic roots `μ` of `P - Π`.
  have hMroots : M.charpoly.aroots ℂ = (B.charpoly.aroots ℂ).map (1 - ·) := by
    have hMB : aeval (Matrix.toLinAlgEquiv' B) (1 - X : ℝ[X]) = Matrix.toLinAlgEquiv' M := by
      rw [map_sub, map_one, aeval_X, ← map_one Matrix.toLinAlgEquiv', ← map_sub, hM, hB, sub_add]
    have h := LinearMap.aroots_charpoly_aeval (S := ℂ) (Matrix.toLinAlgEquiv' B)
      (IsAlgClosed.splits _) (1 - X)
    have hlin (A : Matrix S S ℝ) : Matrix.toLinAlgEquiv' A = A.mulVecLin :=
      LinearMap.ext fun _ ↦ Matrix.toLinAlgEquiv'_apply A _
    rw [hMB, hlin, hlin, Matrix.charpoly_mulVecLin, Matrix.charpoly_mulVecLin] at h
    simpa using h
  -- The characteristic roots of `(1 - P + Π)⁻¹` are the inverses of those of `1 - P + Π`.
  have htr : (M⁻¹.trace : ℂ) = ((M.charpoly.aroots ℂ).map (·⁻¹)).sum := by
    have hinv := Matrix.GeneralLinearGroup.aroots_charpoly_inv (Ω := ℂ) h.unit
    rw [Matrix.coe_units_inv, h.unit_spec] at hinv
    rw [← hinv, ← Matrix.roots_charpoly_map_eq_aroots, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [Matrix.trace]
  have hPi : π.stationaryMatrix.trace = 1 := by
    simp [Matrix.trace, Measure.stationaryMatrix_apply]
  rw [fundamentalMatrix_def, ← hM, Matrix.trace_sub, hPi, Complex.ofReal_sub, htr, hMroots,
    aroots_charpoly_transitionMatrix_sub_stationaryMatrix]
  simp [Multiset.map_map]

/-- **The eigenvalue formula for Kemeny's constant.** For an irreducible Markov kernel and any
probability measure `π`, invariant or not, the trace of the fundamental matrix
`Z = (1 - P + Π)⁻¹ - Π` is `∑ (1 - λ)⁻¹`, the sum running over the complex characteristic roots
`λ` of `P`, counted with multiplicity, with one copy of the simple root `1` removed. The chain may
be periodic and need not be reversible. -/
theorem trace_fundamentalMatrix_eq_sum_roots [IsIrreducible Measure.count κ] :
    ((κ.fundamentalMatrix π).trace : ℂ) =
      (((κ.transitionMatrix.charpoly.aroots ℂ).erase 1).map fun z ↦ (1 - z)⁻¹).sum :=
  trace_fundamentalMatrix_eq_sum_roots_of_isUnit
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)

/-- The real form of the eigenvalue formula, with the facts on the roots behind Hunter's bound:
if `1 - P + Π` is invertible, Kemeny's constant is the sum of `re (1 - λ)⁻¹` over the
characteristic roots `λ` of `P` with one copy of `1` removed, there are `n - 1` of these, and none
of them is `1`. -/
private theorem trace_fundamentalMatrix_eq_sum_re_of_isUnit
    (h : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (κ.fundamentalMatrix π).trace =
        (((κ.transitionMatrix.charpoly.aroots ℂ).erase 1).map fun z ↦ ((1 - z)⁻¹).re).sum ∧
      (((κ.transitionMatrix.charpoly.aroots ℂ).erase 1).card : ℝ) = Fintype.card S - 1 ∧
      1 ∉ (κ.transitionMatrix.charpoly.aroots ℂ).erase 1 := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  have hcount := count_one_aroots_charpoly_transitionMatrix_of_isUnit h
  have hmem : (1 : ℂ) ∈ κ.transitionMatrix.charpoly.aroots ℂ :=
    Multiset.count_pos.1 (by rw [hcount]; exact one_pos)
  refine ⟨?_, ?_, ?_⟩
  · have hre := congrArg Complex.re (trace_fundamentalMatrix_eq_sum_roots_of_isUnit h)
    rw [Complex.ofReal_re] at hre
    rw [hre]
    exact (map_multiset_sum Complex.reAddGroupHom _).trans (by simp [Multiset.map_map])
  · rw [Multiset.card_erase_of_mem hmem, Nat.pred_eq_sub_one,
      ← Matrix.roots_charpoly_map_eq_aroots, Matrix.card_roots_charpoly_of_isAlgClosed,
      Nat.cast_pred Fintype.card_pos]
  · rw [← Multiset.count_eq_zero, Multiset.count_erase_self, hcount]

/-- Every characteristic root `λ ≠ 1` of the transition matrix contributes at least `1 / 2` to the
eigenvalue formula for Kemeny's constant, since `‖λ‖ ≤ 1`. -/
private theorem card_div_two_le_sum_re_inv_one_sub {R : Multiset ℂ}
    (hR : ∀ z ∈ R, z ∈ κ.transitionMatrix.charpoly.aroots ℂ) (h1 : 1 ∉ R) :
    (R.card : ℝ) / 2 ≤ (R.map fun z ↦ ((1 - z)⁻¹).re).sum := by
  have h := (R.map fun z ↦ ((1 - z)⁻¹).re).card_nsmul_le_sum (a := 1 / 2)
    (Multiset.forall_mem_map_iff.2 fun z hz ↦
      (Complex.one_half_le_re_inv_one_sub_iff (ne_of_mem_of_not_mem hz h1)).2
        (norm_le_one_of_mem_aroots_charpoly_transitionMatrix (hR z hz)))
  rwa [Multiset.card_map, nsmul_eq_mul, mul_one_div] at h

/-- **Hunter's lower bound for Kemeny's constant.** If `1 - P + Π` is invertible for a Markov
kernel on `n` states and a probability measure `π`, invariant or not, the trace of the fundamental
matrix is at least `(n - 1) / 2`. -/
theorem card_sub_one_div_two_le_trace_fundamentalMatrix_of_isUnit
    (h : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    ((Fintype.card S : ℝ) - 1) / 2 ≤ (κ.fundamentalMatrix π).trace := by
  obtain ⟨htr, hcard, hone⟩ := trace_fundamentalMatrix_eq_sum_re_of_isUnit h
  rw [htr, ← hcard]
  exact card_div_two_le_sum_re_inv_one_sub (fun _ ↦ Multiset.mem_of_mem_erase) hone

/-- **Hunter's lower bound for Kemeny's constant.** For an irreducible Markov kernel on `n` states
and any probability measure `π`, invariant or not, the trace of the fundamental matrix is at least
`(n - 1) / 2`. The chain may be periodic and need not be reversible. -/
theorem card_sub_one_div_two_le_trace_fundamentalMatrix [IsIrreducible Measure.count κ] :
    ((Fintype.card S : ℝ) - 1) / 2 ≤ (κ.fundamentalMatrix π).trace :=
  card_sub_one_div_two_le_trace_fundamentalMatrix_of_isUnit
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)

/-- **Equality in Hunter's bound.** If `1 - P + Π` is invertible for a Markov kernel on `n` states
and a probability measure `π`, the trace of the fundamental matrix equals `(n - 1) / 2` exactly
when the chain moves deterministically along a permutation `σ` of the states. -/
theorem trace_fundamentalMatrix_eq_card_sub_one_div_two_iff_of_isUnit
    (h : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (κ.fundamentalMatrix π).trace = ((Fintype.card S : ℝ) - 1) / 2 ↔
      ∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1 := by
  obtain ⟨htr, hcard, hone⟩ := trace_fundamentalMatrix_eq_sum_re_of_isUnit h
  set E := (κ.transitionMatrix.charpoly.aroots ℂ).erase 1
  have hne (z) (hz : z ∈ E) : z ≠ 1 := ne_of_mem_of_not_mem hz hone
  have hle (z) (hz : z ∈ E) : ‖z‖ ≤ 1 :=
    norm_le_one_of_mem_aroots_charpoly_transitionMatrix (Multiset.mem_of_mem_erase hz)
  have hhalf : ((Fintype.card S : ℝ) - 1) / 2 = (E.map fun _ ↦ (1 / 2 : ℝ)).sum := by
    rw [← hcard, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, div_eq_mul_one_div]
  -- Equality holds exactly when every term `re (1 - λ)⁻¹` is `1 / 2`, that is, when every
  -- characteristic root of `P` lies on the unit circle.
  rw [← forall_mem_aroots_charpoly_transitionMatrix_norm_eq_one_iff, htr, hhalf]
  refine ⟨fun h z hz ↦ ?_, fun h ↦ congrArg Multiset.sum (Multiset.map_congr rfl fun z hz ↦
    (Complex.re_inv_one_sub_eq_one_half_iff (hne z hz)).2 (h z (Multiset.mem_of_mem_erase hz)))⟩
  by_cases hz1 : z = 1
  · simp [hz1]
  have hzE : z ∈ E := (Multiset.mem_erase_of_ne hz1).2 hz
  -- A root `z ≠ 1` inside the open unit disc would make its term exceed `1 / 2`.
  by_contra hnorm
  refine h.not_gt (Multiset.sum_lt_sum (fun w hw ↦
    (Complex.one_half_le_re_inv_one_sub_iff (hne w hw)).2 (hle w hw)) ⟨z, hzE, ?_⟩)
  exact lt_of_le_of_ne ((Complex.one_half_le_re_inv_one_sub_iff hz1).2 (hle z hzE))
    fun h' ↦ hnorm ((Complex.re_inv_one_sub_eq_one_half_iff hz1).1 h'.symm)

/-- **Equality in Hunter's bound.** For an irreducible Markov kernel on `n` states and any
probability measure `π`, the trace of the fundamental matrix equals `(n - 1) / 2` exactly when the
chain moves deterministically along a permutation `σ` of the states. -/
theorem trace_fundamentalMatrix_eq_card_sub_one_div_two_iff [IsIrreducible Measure.count κ] :
    (κ.fundamentalMatrix π).trace = ((Fintype.card S : ℝ) - 1) / 2 ↔
      ∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1 :=
  trace_fundamentalMatrix_eq_card_sub_one_div_two_iff_of_isUnit
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)

/-! ### Lumping -/

section Lumping

variable {T : Type*} [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]
  {f : S → T} {κ' : Kernel T T}

/-- If `1 - P + Π` is invertible for a chain that lumps along a surjective map, it is invertible for
the lumped chain, for every probability measure on the blocks. -/
theorem IsLumping.isUnit_one_sub_transitionMatrix_add_stationaryMatrix (hl : κ.IsLumping f κ')
    (hf : Function.Surjective f) (h : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix))
    (ν : Measure T) [IsProbabilityMeasure ν] :
    IsUnit (1 - κ'.transitionMatrix + ν.stationaryMatrix) := by
  have : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have := hl.isMarkovKernel (measurable_of_finite f) hf
  rw [isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff] at h ⊢
  refine le_antisymm (h ▸ rootMultiplicity_le_rootMultiplicity_of_dvd
    κ.transitionMatrix.charpoly_monic.ne_zero (hl.charpoly_dvd hf) 1) ?_
  exact (rootMultiplicity_pos κ'.transitionMatrix.charpoly_monic.ne_zero).2
    κ'.isRoot_one_charpoly_transitionMatrix

/-- **Lumping lowers Kemeny's constant.** Let a Markov kernel on `n` states with `1 - P + Π`
invertible lump along a map onto `m` blocks. Then the trace of the fundamental matrix of the lumped
chain is smaller than that of the original chain by at least `(n - m) / 2`. The two probability
measures need not be invariant or related. -/
theorem IsLumping.trace_fundamentalMatrix_add_le_of_isUnit (hl : κ.IsLumping f κ')
    (hf : Function.Surjective f) (h : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix))
    (ν : Measure T) [IsProbabilityMeasure ν] :
    (κ'.fundamentalMatrix ν).trace + ((Fintype.card S : ℝ) - Fintype.card T) / 2 ≤
      (κ.fundamentalMatrix π).trace := by
  have := hl.isMarkovKernel (measurable_of_finite f) hf
  have h' := hl.isUnit_one_sub_transitionMatrix_add_stationaryMatrix hf h ν
  obtain ⟨htr, hcard, hone⟩ := trace_fundamentalMatrix_eq_sum_re_of_isUnit h
  obtain ⟨htr', hcard', -⟩ := trace_fundamentalMatrix_eq_sum_re_of_isUnit h'
  -- The characteristic roots of `P` are those of the lumped chain and a remainder `R`.
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.1 <| Multiset.erase_le_erase 1 <|
    roots.le_of_dvd (map_ne_zero κ.transitionMatrix.charpoly_monic.ne_zero)
      (map_dvd (algebraMap ℝ ℂ) (hl.charpoly_dvd hf))
  simp only [← aroots_def] at hR
  have hRcard : (Fintype.card S : ℝ) - Fintype.card T = R.card := by
    have := congrArg (fun s ↦ (Multiset.card s : ℝ)) hR
    simp only [Multiset.card_add, Nat.cast_add, hcard, hcard'] at this
    linarith
  rw [htr, htr', hR, Multiset.map_add, Multiset.sum_add, hRcard]
  have hmem {z : ℂ} (hz : z ∈ R) : z ∈ (κ.transitionMatrix.charpoly.aroots ℂ).erase 1 :=
    hR ▸ Multiset.mem_add.2 (Or.inr hz)
  exact add_le_add_right (card_div_two_le_sum_re_inv_one_sub
    (fun z hz ↦ Multiset.mem_of_mem_erase (hmem hz)) fun h1 ↦ hone (hmem h1)) _

/-- **Lumping lowers Kemeny's constant.** Let an irreducible Markov kernel on `n` states lump along
a map `f` onto `m` blocks, and let `π` be a probability measure, invariant or not. Then the trace of
the fundamental matrix of the lumped chain is smaller than that of the original chain by at least
`(n - m) / 2`. The chain may be periodic and need not be reversible. -/
theorem IsLumping.trace_fundamentalMatrix_add_le [IsIrreducible Measure.count κ]
    (hl : κ.IsLumping f κ') (hf : Function.Surjective f) (π : Measure S) [IsProbabilityMeasure π] :
    (κ'.fundamentalMatrix (π.map f)).trace + ((Fintype.card S : ℝ) - Fintype.card T) / 2 ≤
      (κ.fundamentalMatrix π).trace :=
  have := (Measure.isProbabilityMeasure_map_iff (μ := π)
    (measurable_of_finite f).aemeasurable).2 ‹_›
  hl.trace_fundamentalMatrix_add_le_of_isUnit hf
    (Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix π) (π.map f)

end Lumping

end ProbabilityTheory.Kernel
