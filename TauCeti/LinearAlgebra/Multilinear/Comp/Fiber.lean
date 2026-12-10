/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.Comp.Basic
import TauCeti.LinearAlgebra.Multilinear.Fiber

/-!
# Bilinear pairings of composites with finite residue data

Pulling back point indicators at each step of two chains of operators gives a formula for
the pairing of the composites as a double sum over tuples in the corresponding fibers.
For transposed theta lifts this expands a first-column period into periods of fine-level
point lifts, with the product of level weights outside the sum.

This is the finite expansion in `New.Data.pairing_transposedChain_eq_sum` of
[lsernau/grh-lean, GridFirstColumns.lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/GridFirstColumns.lean
-/

public section

namespace TauCeti

open Finset Fintype

/-- Expand a bilinear pairing of two weighted composites of point lifts over the independent
reduction fibers. `A` and `B` are the fine and shallow matrix types on each edge, `p` gives the
shallow inclusion points, and `L` sends an edge datum to its transposed lift. Both columns
are numbered in the direction in which their lifts are applied. -/
theorem pairing_compUpTo_comp_single_eq_sum {K W : Type*} [CommSemiring K]
    [AddCommMonoid W] [Module K W] {M A B : Bool → ℕ → Type*}
    [∀ z i, AddCommMonoid (M z i)] [∀ z i, Module K (M z i)] [∀ z i, DecidableEq (B z i)]
    (m : ℕ) [∀ z (i : Fin m), Fintype (A z i)] [∀ z (i : Fin m), DecidableEq (A z i)]
    (L : ∀ z i, (A z i → K) →ₗ[K] M z i →ₗ[K] M z (i + 1))
    (red : ∀ z i, A z i → B z i) (p : ∀ z i, B z i) (w : Bool → ℕ → K)
    (Q : M false m →ₗ[K] M true m →ₗ[K] W) (x : ∀ z, M z 0) :
    Q (LinearMap.compUpTo (fun i ↦ L false i
        (w false i • (Pi.single (p false i) (1 : K) ∘ red false i))) m (x false))
      (LinearMap.compUpTo (fun i ↦ L true i
        (w true i • (Pi.single (p true i) (1 : K) ∘ red true i))) m (x true)) =
      ((∏ i : Fin m, w false i) * (∏ i : Fin m, w true i)) •
        ∑ a ∈ piFinset (fun i : Fin m ↦ univ.filter (fun y ↦ red false i y = p false i)),
        ∑ b ∈ piFinset (fun i : Fin m ↦ univ.filter (fun y ↦ red true i y = p true i)),
          Q (MultilinearMap.compUpTo (L false) m (fun i ↦ Pi.single (a i) (1 : K)) (x false))
            (MultilinearMap.compUpTo (L true) m (fun i ↦ Pi.single (b i) (1 : K)) (x true)) := by
  have h (z : Bool) := _root_.MultilinearMap.map_smul_comp_single_eq_sum
    (MultilinearMap.compUpTo (L z) m) (fun i : Fin m ↦ red z i) (fun i ↦ p z i) (fun i ↦ w z i)
  rw [← MultilinearMap.compUpTo_nat (L false), ← MultilinearMap.compUpTo_nat (L true)]
  simp only [h false, h true, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
  rw [← smul_sum, smul_smul, mul_comm, Finset.sum_comm]

end TauCeti
