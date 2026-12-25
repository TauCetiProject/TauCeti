/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Submodule
import TauCeti.LinearAlgebra.Submodule.Basic

/-!
# Spanning sets of a vector space over a finite field

Let `V` be a vector space of dimension `n` over a field with `q` elements. The number of nonempty
subsets of `V` that span `V` is
`∑_{k ≤ n} [n k]_q (-1) ^ (n - k) q ^ ((n - k) choose 2) (2 ^ (q ^ k) - 1)`.

A nonempty subset of `V` lies in a subspace `W` exactly when its span does, so the numbers of
nonempty subsets with span `U`, summed over the subspaces `U ≤ W`, give `2 ^ (q ^ dim W) - 1`.
Möbius inversion in the lattice of subspaces recovers the number for `U = V` as
`∑_W μ(W, V) (2 ^ (q ^ dim W) - 1)`, and `Submodule.sum_mu_top_mul_apply_finrank` evaluates this
sum by dimension.

## Main result

* `TauCeti.natCard_nonempty_span_eq_top`: the number of nonempty subsets that span `V`.

## References

* [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012, Example 3.10.3.
-/

public section

open Finset Module

namespace TauCeti

/-- **The number of spanning sets** of a vector space `V` of dimension `n` over a field with `q`
elements: the number of nonempty subsets of `V` whose span is `V` is
`∑_{k ≤ n} [n k]_q (-1) ^ (n - k) q ^ ((n - k) choose 2) (2 ^ (q ^ k) - 1)`. The empty set spans
the zero space, so requiring the subsets to be nonempty only matters for `n = 0`. -/
theorem natCard_nonempty_span_eq_top (K V : Type*) [DivisionRing K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    (Nat.card {s : Set V // s.Nonempty ∧ Submodule.span K s = ⊤} : ℤ) =
      ∑ k ∈ range (finrank K V + 1), gaussianBinomial (Nat.card K : ℤ) (finrank K V) k *
        (-1) ^ (finrank K V - k) * (Nat.card K : ℤ) ^ (finrank K V - k).choose 2 *
          (2 ^ Nat.card K ^ k - 1) := by
  classical
  let : Field K := littleWedderburn K
  have : Finite V := Module.finite_of_finite K
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (Submodule K V)
  let := Fintype.toLocallyFiniteOrder (α := Submodule K V)
  -- The nonempty subsets whose span lies in `W` are the nonempty subsets of `W`.
  have hcount (W : Submodule K V) : (2 ^ Nat.card K ^ finrank K W - 1 : ℤ) =
      ∑ U ∈ Iic W, (Nat.card {s : Set V // s.Nonempty ∧ Submodule.span K s = U} : ℤ) := by
    calc (2 ^ Nat.card K ^ finrank K W - 1 : ℤ)
        = ((𝒫 (W : Set V) \ {∅}).ncard : ℤ) := by
          have hW : (W : Set V).ncard = Nat.card K ^ finrank K W :=
            (Nat.card_coe_set_eq _).symm.trans natCard_eq_pow_finrank
          rw [Set.ncard_sdiff_singleton_of_mem (Set.empty_subset _), Set.ncard_powerset, hW]
          simp
      _ = #{s ∈ ({s | s.Nonempty} : Finset (Set V)) | Submodule.span K s ∈ Iic W} := by
          rw [Set.ncard_eq_toFinset_card']
          congr 2
          ext s
          simp [Submodule.span_le, Set.ne_empty_iff_nonempty, and_comm]
      _ = ∑ U ∈ Iic W, (Nat.card {s : Set V // s.Nonempty ∧ Submodule.span K s = U} : ℤ) := by
          rw [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
          simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
  rw [IncidenceAlgebra.moebius_inversion_bot _ _ hcount ⊤, Iic_top,
    Submodule.sum_mu_top_mul_apply_finrank fun k ↦ (2 ^ Nat.card K ^ k - 1 : ℤ)]

end TauCeti
