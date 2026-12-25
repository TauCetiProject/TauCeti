/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.KemenyConstant.Basic
public import TauCeti.Probability.MarkovChain.Lumpability
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.Probability.Kernel.Matrix.Spectral

/-!
# Lumping lowers Kemeny's constant

Let a Markov kernel `κ` on `n` states lump along a surjective map `f` onto a kernel `κ'` on `m`
blocks (`ProbabilityTheory.Kernel.IsLumping`), and let `P` and `P'` be their transition matrices.
This file compares the traces of the fundamental matrices `Z = (1 - P + Π)⁻¹ - Π` of the two
chains, that is, their Kemeny constants.

The characteristic polynomial of `P'` divides that of `P`, so the complex characteristic roots of
`P` are those of `P'` together with `n - m` further ones. When `1` is a simple root for `P`, as it
is for an irreducible chain, it is the simple root `1` of `P'`, and the eigenvalue formula
`trace Z = ∑ (1 - λ)⁻¹` for the two chains gives

  `trace Z(κ) - trace Z(κ') = ∑ (1 - λ)⁻¹`,

the sum running over the `n - m` further roots. These lie in the closed unit disc and differ from
`1`, so each term has real part at least `1 / 2`, and

  `trace Z(κ') + (n - m) / 2 ≤ trace Z(κ)`.

So lumping lowers Kemeny's constant, and it leaves it unchanged only when `f` is injective, that
is, when it merely renames the states. For `m = 1` the bound is Hunter's lower bound
`(n - 1) / 2 ≤ trace Z(κ)`. No reversibility or aperiodicity is needed.

For either chain, the trace of `Z` does not depend on the probability measure used to build `Π`. So
the results hold for an arbitrary probability `π` on the states and an arbitrary probability `π'` on
the blocks; the image law `π.map f` is one choice of `π'`.

## Main declarations

* `ProbabilityTheory.Kernel.IsLumping.isUnit_one_sub_transitionMatrix_add_stationaryMatrix`:
  if `1 - P + Π` is invertible, so is the corresponding matrix of the lumped chain.
* `ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_sub_eq_sum_roots`: the difference of
  the two Kemeny constants as a sum over the characteristic roots of `P` lost by lumping.
* `ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_add_le`: **lumping lowers Kemeny's
  constant** by at least `(n - m) / 2`.
* `ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_le` and
  `ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_eq_iff`: Kemeny's constant does not
  increase under lumping, and it is unchanged exactly when `f` is injective.

The forms with suffix `_of_isUnit` replace irreducibility by the invertibility of `1 - P + Π`.

## References

* J. J. Hunter, *The role of Kemeny's constant in properties of Markov chains*, Comm. Statist.
  Theory Methods 43 (2014), 1309–1321 (arXiv:1208.4716), equation (9) for the eigenvalue formula
  and pp. 5–6 for the lower bound.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017,
  Lemma 12.9, for the eigenvalues of a lumped chain.
-/

public section

open MeasureTheory Polynomial

namespace ProbabilityTheory.Kernel

variable {S T : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]
  {κ : Kernel S S} [IsMarkovKernel κ] {f : S → T} {κ' : Kernel T T}
  {π : Measure S} [IsProbabilityMeasure π] {π' : Measure T} [IsProbabilityMeasure π']

/-- If a Markov kernel lumps along a surjective map and `1 - P + Π` is invertible, then the
corresponding matrix of the lumped chain is invertible, for any probability measure on the
blocks. -/
theorem IsLumping.isUnit_one_sub_transitionMatrix_add_stationaryMatrix (h : κ.IsLumping f κ')
    (hsurj : Function.Surjective f)
    (hu : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    IsUnit (1 - κ'.transitionMatrix + π'.stationaryMatrix) := by
  have := h.isMarkovKernel .of_discrete hsurj
  have : Nonempty T := nonempty_of_isProbabilityMeasure π'
  rw [isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff] at hu ⊢
  -- `1` is a root of the characteristic polynomial of `P'`: evaluate Brauer's identity at `1`.
  have hroot : κ'.transitionMatrix.charpoly.IsRoot 1 := by
    simpa [eq_comm] using
      congrArg (eval 1) (charpoly_transitionMatrix_sub_stationaryMatrix (κ := κ') (π := π'))
  refine le_antisymm (hu ▸ ?_)
    ((rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).2 hroot)
  exact rootMultiplicity_le_rootMultiplicity_of_dvd (Matrix.charpoly_monic _).ne_zero
    (h.charpoly_dvd hsurj) 1

/-- The complex characteristic roots of `P` other than one copy of `1` are those of the lumped
matrix `P'` other than one copy of `1`, together with the roots lost by lumping, and `1` is not
among the latter. -/
private theorem IsLumping.erase_one_aroots_charpoly_eq_add (h : κ.IsLumping f κ')
    (hsurj : Function.Surjective f)
    (hu : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (κ.transitionMatrix.charpoly.aroots ℂ).erase 1 =
        (κ'.transitionMatrix.charpoly.aroots ℂ).erase 1 +
          (κ.transitionMatrix.charpoly.aroots ℂ - κ'.transitionMatrix.charpoly.aroots ℂ) ∧
      1 ∉ κ.transitionMatrix.charpoly.aroots ℂ - κ'.transitionMatrix.charpoly.aroots ℂ := by
  have := h.isMarkovKernel .of_discrete hsurj
  have hcount := count_one_aroots_charpoly_transitionMatrix_of_isUnit hu
  have hcount' := count_one_aroots_charpoly_transitionMatrix_of_isUnit
    (h.isUnit_one_sub_transitionMatrix_add_stationaryMatrix (π' := π.map f) hsurj hu)
  constructor
  · rw [← Multiset.erase_add_left_pos _ (Multiset.count_pos.1 (hcount' ▸ one_pos)),
      add_tsub_cancel_of_le (h.aroots_charpoly_le hsurj ℂ)]
  · rw [← Multiset.count_eq_zero, Multiset.count_sub, hcount, hcount']

omit [MeasurableSingletonClass T] in
/-- Lumping `n` states onto `m` blocks loses `n - m` complex characteristic roots. -/
private theorem IsLumping.card_aroots_charpoly_sub (h : κ.IsLumping f κ')
    (hsurj : Function.Surjective f) :
    (κ.transitionMatrix.charpoly.aroots ℂ - κ'.transitionMatrix.charpoly.aroots ℂ).card =
      Fintype.card S - Fintype.card T := by
  rw [Multiset.card_sub (h.aroots_charpoly_le hsurj ℂ), ← Matrix.roots_charpoly_map_eq_aroots,
    ← Matrix.roots_charpoly_map_eq_aroots, Matrix.card_roots_charpoly_of_isAlgClosed,
    Matrix.card_roots_charpoly_of_isAlgClosed]

/-- **The change of Kemeny's constant under lumping.** If a Markov kernel `κ` lumps along a
surjective map onto `κ'` and `1 - P + Π` is invertible, then the trace of the fundamental matrix of
`κ` exceeds that of `κ'` by `∑ (1 - λ)⁻¹`, the sum running over the complex characteristic roots
`λ` of `P` that remain, counted with multiplicity, after removing those of `P'`. -/
theorem IsLumping.trace_fundamentalMatrix_sub_eq_sum_roots_of_isUnit (h : κ.IsLumping f κ')
    (hsurj : Function.Surjective f)
    (hu : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    ((κ.fundamentalMatrix π).trace : ℂ) - (κ'.fundamentalMatrix π').trace =
      ((κ.transitionMatrix.charpoly.aroots ℂ - κ'.transitionMatrix.charpoly.aroots ℂ).map
        fun z ↦ (1 - z)⁻¹).sum := by
  have := h.isMarkovKernel .of_discrete hsurj
  rw [trace_fundamentalMatrix_eq_sum_roots_of_isUnit hu,
    trace_fundamentalMatrix_eq_sum_roots_of_isUnit
      (h.isUnit_one_sub_transitionMatrix_add_stationaryMatrix hsurj hu),
    (h.erase_one_aroots_charpoly_eq_add hsurj hu).1, Multiset.map_add, Multiset.sum_add,
    add_sub_cancel_left]

/-- **The change of Kemeny's constant under lumping.** If an irreducible Markov kernel `κ` lumps
along a surjective map onto `κ'`, then the trace of the fundamental matrix of `κ` exceeds that of
`κ'` by `∑ (1 - λ)⁻¹`, the sum running over the complex characteristic roots `λ` of `P` that remain,
counted with multiplicity, after removing those of `P'`. -/
theorem IsLumping.trace_fundamentalMatrix_sub_eq_sum_roots [IsIrreducible Measure.count κ]
    (h : κ.IsLumping f κ') (hsurj : Function.Surjective f) :
    ((κ.fundamentalMatrix π).trace : ℂ) - (κ'.fundamentalMatrix π').trace =
      ((κ.transitionMatrix.charpoly.aroots ℂ - κ'.transitionMatrix.charpoly.aroots ℂ).map
        fun z ↦ (1 - z)⁻¹).sum :=
  h.trace_fundamentalMatrix_sub_eq_sum_roots_of_isUnit hsurj
    (Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)

/-- **Lumping lowers Kemeny's constant.** If a Markov kernel `κ` on `n` states lumps along a
surjective map onto a kernel `κ'` on `m` blocks and `1 - P + Π` is invertible, then the trace of the
fundamental matrix of `κ'` is smaller than that of `κ` by at least `(n - m) / 2`. -/
theorem IsLumping.trace_fundamentalMatrix_add_le_of_isUnit (h : κ.IsLumping f κ')
    (hsurj : Function.Surjective f)
    (hu : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (κ'.fundamentalMatrix π').trace + ((Fintype.card S : ℝ) - Fintype.card T) / 2 ≤
      (κ.fundamentalMatrix π).trace := by
  have hre := congrArg Complex.re
    (h.trace_fundamentalMatrix_sub_eq_sum_roots_of_isUnit (π' := π') hsurj hu)
  rw [← Complex.ofReal_sub, Complex.ofReal_re, ← Complex.coe_reAddGroupHom, map_multiset_sum,
    Multiset.map_map, Complex.coe_reAddGroupHom, Function.comp_def] at hre
  have hbound := Complex.card_div_two_le_sum_re_inv_one_sub
    (h.erase_one_aroots_charpoly_eq_add hsurj hu).2 fun z hz ↦
      norm_le_one_of_mem_aroots_charpoly_transitionMatrix (Multiset.mem_of_le tsub_le_self hz)
  rw [h.card_aroots_charpoly_sub hsurj, Nat.cast_sub (Fintype.card_le_of_surjective f hsurj)]
    at hbound
  exact le_sub_iff_add_le'.1 (hbound.trans_eq hre.symm)

/-- **Lumping lowers Kemeny's constant.** If an irreducible Markov kernel `κ` on `n` states lumps
along a surjective map onto a kernel `κ'` on `m` blocks, then the trace of the fundamental matrix of
`κ'` is smaller than that of `κ` by at least `(n - m) / 2`. The chain may be periodic and need not
be reversible, and the two probability measures are arbitrary. -/
theorem IsLumping.trace_fundamentalMatrix_add_le [IsIrreducible Measure.count κ]
    (h : κ.IsLumping f κ') (hsurj : Function.Surjective f) :
    (κ'.fundamentalMatrix π').trace + ((Fintype.card S : ℝ) - Fintype.card T) / 2 ≤
      (κ.fundamentalMatrix π).trace :=
  h.trace_fundamentalMatrix_add_le_of_isUnit hsurj
    (Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)

/-- Kemeny's constant does not increase when a chain for which `1 - P + Π` is invertible is lumped
along a surjective map. -/
theorem IsLumping.trace_fundamentalMatrix_le_of_isUnit (h : κ.IsLumping f κ')
    (hsurj : Function.Surjective f)
    (hu : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (κ'.fundamentalMatrix π').trace ≤ (κ.fundamentalMatrix π).trace := by
  have hle := h.trace_fundamentalMatrix_add_le_of_isUnit (π' := π') hsurj hu
  have hcard : (Fintype.card T : ℝ) ≤ Fintype.card S :=
    Nat.cast_le.2 (Fintype.card_le_of_surjective f hsurj)
  linarith

/-- Kemeny's constant does not increase when an irreducible chain is lumped along a surjective
map. -/
theorem IsLumping.trace_fundamentalMatrix_le [IsIrreducible Measure.count κ]
    (h : κ.IsLumping f κ') (hsurj : Function.Surjective f) :
    (κ'.fundamentalMatrix π').trace ≤ (κ.fundamentalMatrix π).trace :=
  h.trace_fundamentalMatrix_le_of_isUnit hsurj
    (Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)

/-- Lumping a chain for which `1 - P + Π` is invertible along a surjective map `f` leaves Kemeny's
constant unchanged exactly when `f` is injective, so that it only renames the states. -/
theorem IsLumping.trace_fundamentalMatrix_eq_iff_of_isUnit (h : κ.IsLumping f κ')
    (hsurj : Function.Surjective f)
    (hu : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) :
    (κ'.fundamentalMatrix π').trace = (κ.fundamentalMatrix π).trace ↔ Function.Injective f := by
  constructor
  · intro heq
    have hle := h.trace_fundamentalMatrix_add_le_of_isUnit (π' := π') hsurj hu
    have hcard : (Fintype.card S : ℝ) ≤ Fintype.card T := by linarith
    exact ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, le_antisymm
      (Nat.cast_le.1 hcard) (Fintype.card_le_of_surjective f hsurj)⟩).1
  · intro hinj
    have hroots :
        κ.transitionMatrix.charpoly.aroots ℂ - κ'.transitionMatrix.charpoly.aroots ℂ = 0 :=
      Multiset.card_eq_zero.1 <| (h.card_aroots_charpoly_sub hsurj).trans
        (Nat.sub_eq_zero_of_le (Fintype.card_le_of_injective f hinj))
    have hsub := h.trace_fundamentalMatrix_sub_eq_sum_roots_of_isUnit (π' := π') hsurj hu
    rw [hroots, Multiset.map_zero, Multiset.sum_zero, sub_eq_zero] at hsub
    exact_mod_cast hsub.symm

/-- Lumping an irreducible chain along a surjective map `f` leaves Kemeny's constant unchanged
exactly when `f` is injective, so that it only renames the states. -/
theorem IsLumping.trace_fundamentalMatrix_eq_iff [IsIrreducible Measure.count κ]
    (h : κ.IsLumping f κ') (hsurj : Function.Surjective f) :
    (κ'.fundamentalMatrix π').trace = (κ.fundamentalMatrix π).trace ↔ Function.Injective f :=
  h.trace_fundamentalMatrix_eq_iff_of_isUnit hsurj
    (Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix π)

end ProbabilityTheory.Kernel
