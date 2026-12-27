/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.UpperLower.CompleteLattice
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.ZetaPolynomial
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic
import Mathlib.Data.SetLike.Fintype
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MaximalChains
import TauCeti.Order.UpperLower.Grade
import TauCeti.Order.UpperLower.OrderHom

/-!
# Chains of lower sets count order-preserving maps and linear extensions

Let `P` be a poset, and let `J(P)` be its lattice of lower sets, with least element `∅` and greatest
element `P`. Sending `f : P →o Fin m` to the lower sets `{x | f x < i}` for `i = 0, …, m` turns
counts of maps into counts of chains of `J(P)`:

* the order-preserving maps `P →o Fin m` are as many as the `m`-step multichains from `∅` to `P`;
* the surjective ones are as many as the chains of length `m` from `∅` to `P`;
* if `P` has `n` elements, then the linear extensions of `P` are as many as the chains of length `n`
  from `∅` to `P`, which are the maximal chains of `J(P)`.

## Main results

* `TauCeti.natCard_orderHom_fin`: the count of order-preserving maps.
* `TauCeti.natCard_surjective_orderHom_fin`: the count of surjective order-preserving maps.
* `TauCeti.natCard_linExt_eq_numChains`, `TauCeti.natCard_linExt_eq_natCard_flag`: the count of
  linear extensions, by chains of length `n` and by maximal chains.

For a natural labelling of `P`, chains of lower sets with prescribed cardinalities count the linear
extensions with prescribed descents
(`TauCeti.natCard_lowerSet_chain_eq_natCard_linearExtension`); no labelling is needed here.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.5, Propositions 3.5.1 and
  3.5.2 and the discussion of linear extensions after them.
* The statements are adapted from `numOrderPreservingMaps_eq_multichainCount`,
  `numSurjOrderPreservingMaps_eq_chainCount` and `numLinearExtensions_eq_numMaxChains_lowerSet` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Poset/LinearExtension.lean`, by Colin Defant (Apache-2.0).
-/

public section

open Function

namespace TauCeti

/-- **Order-preserving maps to a chain are counted by multichains of lower sets**: the number of
order-preserving maps `P →o Fin m` is the number of `m`-step multichains from `∅` to `P` in the
lattice of lower sets of `P`. -/
theorem natCard_orderHom_fin (P : Type*) [Preorder P] (m : ℕ) :
    Nat.card (P →o Fin m) = numMultichains m (⊥ : LowerSet P) ⊤ := by
  rw [numMultichains_def]
  exact Nat.card_congr (orderHomFinEquivMultichain P m)

/-- **Surjective order-preserving maps to a chain are counted by chains of lower sets**: the number
of surjective order-preserving maps `P →o Fin m` is the number of chains of length `m` from `∅` to
`P` in the lattice of lower sets of `P`. -/
theorem natCard_surjective_orderHom_fin (P : Type*) [Preorder P] [LocallyFiniteOrder (LowerSet P)]
    [DecidableEq (LowerSet P)] (m : ℕ) :
    Nat.card {f : P →o Fin m // Surjective f} = numChains m (⊥ : LowerSet P) ⊤ := by
  rw [numChains_eq_natCard_strictMono]
  exact Nat.card_congr <| ((orderHomFinEquivMultichain P m).subtypeEquiv fun f =>
    strictMono_orderHomFinEquivMultichain_iff.symm.trans
      (and_iff_left (orderHomFinEquivMultichain P m f).property.2).symm).trans <|
        Equiv.subtypeSubtypeEquivSubtype
          (q := fun t => StrictMono t ∧ t 0 = ⊥ ∧ t (Fin.last m) = ⊤) fun h => ⟨h.1.monotone, h.2⟩

variable {P : Type*} [PartialOrder P] {n : ℕ}

/-- **Linear extensions are counted by chains of lower sets**: the number of linear extensions of a
poset `P` with `n` elements is the number of chains of length `n` from `∅` to `P` in the lattice of
lower sets of `P`. -/
theorem natCard_linExt_eq_numChains [LocallyFiniteOrder (LowerSet P)] [DecidableEq (LowerSet P)]
    (hn : Nat.card P = n) : Nat.card (LinExt P n) = numChains n (⊥ : LowerSet P) ⊤ := by
  rw [Nat.card_congr (LinExt.equivSurjectiveOrderHom hn), natCard_surjective_orderHom_fin]

/-- The number of linear extensions of a finite poset is the number of maximal chains in its lattice
of lower sets. -/
theorem natCard_linExt_eq_natCard_flag [Finite P] (hn : Nat.card P = n) :
    Nat.card (LinExt P n) = Nat.card (Flag (LowerSet P)) := by
  classical
  let := Fintype.ofFinite (LowerSet P)
  let := Fintype.toLocallyFiniteOrder (α := LowerSet P)
  have hgrade : grade ℕ (⊤ : LowerSet P) = n := by simp [hn]
  rw [natCard_linExt_eq_numChains hn, natCard_flag_eq_numChains, hgrade]

end TauCeti
