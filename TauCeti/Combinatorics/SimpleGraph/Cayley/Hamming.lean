/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Combinatorics.SimpleGraph.Hamming
import TauCeti.InformationTheory.Hamming

/-!
# Hamming graphs and hypercubes as Cayley graphs

Over an additive group `Q`, two words of `Fin d → Q` are at Hamming distance `1` exactly when
their difference has Hamming weight `1`. So the Hamming graph `H(d, |Q|)` is the additive Cayley
graph of `Fin d → Q` with respect to the words of weight `1`. Over `ZMod 2` these words are the
standard basis vectors `Pi.single i 1`, and the coordinatewise bijection `Bool ≃ ZMod 2` gives
an isomorphism of the hypercube `Q_d` with the Cayley graph of `Fin d → ZMod 2` with respect to
the standard basis.

## Main definitions

* `TauCeti.hypercubeIsoAddCayley`: the isomorphism of the hypercube `Q_d` with the additive
  Cayley graph of `Fin d → ZMod 2` with respect to the standard basis vectors.

## Main results

* `TauCeti.hammingNorm_eq_one_iff_exists_eq_single`: the words of weight `1` are the words
  `Pi.single i a` with `a ≠ 0`.
* `TauCeti.hammingNorm_eq_one_iff_exists_eq_single_one`: over `ZMod 2`, the words of weight `1`
  are the standard basis vectors.
* `TauCeti.hammingGraph_eq_addCayley`: the Hamming graph over an additive group `Q` is the
  additive Cayley graph of the words of weight `1`.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, for Cayley graphs in general.
-/

public section

open SimpleGraph

namespace TauCeti

/-- A word has Hamming weight `1` exactly when it is `Pi.single i a` for a coordinate `i` and a
nonzero letter `a`. -/
theorem hammingNorm_eq_one_iff_exists_eq_single {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Zero A] [DecidableEq A] {x : ι → A} :
    hammingNorm x = 1 ↔ ∃ i a, a ≠ 0 ∧ x = Pi.single i a := by
  refine ⟨fun h ↦ ?_, fun ⟨i, a, ha, hx⟩ ↦ ?_⟩
  · rw [← hammingDist_zero_left, hammingDist_eq_one_iff] at h
    obtain ⟨i, hi, hx⟩ := h
    refine ⟨i, x i, hi.symm, funext fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same]
    · rw [hx, Function.update_of_ne hj, Pi.single_eq_of_ne hj, Pi.zero_apply]
  · rw [hx, hammingNorm_eq_ncard_support, Pi.support_single_of_ne ha, Set.ncard_singleton]

/-- Over `ZMod 2`, a word has Hamming weight `1` exactly when it is a standard basis vector
`Pi.single i 1`. -/
theorem hammingNorm_eq_one_iff_exists_eq_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ZMod 2} : hammingNorm x = 1 ↔ ∃ i, x = Pi.single i 1 := by
  -- The only nonzero element of `ZMod 2` is `1`.
  have h (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by revert a; decide
  simp only [hammingNorm_eq_one_iff_exists_eq_single, h, exists_eq_left]

/-- **Hamming graphs are Cayley graphs.** Over an additive group `Q`, the Hamming graph
`H(d, |Q|)` is the additive Cayley graph of `Fin d → Q` with respect to the words of Hamming
weight `1`. -/
theorem hammingGraph_eq_addCayley (d : ℕ) (Q : Type*) [AddGroup Q] [DecidableEq Q] :
    hammingGraph d Q = addCayley {x : Fin d → Q | hammingNorm x = 1} := by
  ext x y
  rw [hammingGraph_adj, addCayley_adj, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    ← hammingDist_eq_hammingNorm, ← hammingDist_eq_hammingNorm,
    hammingDist_comm y x, or_self]
  exact ⟨fun h ↦ ⟨hammingDist_ne_zero.1 (by omega), h⟩, And.right⟩

/-- **The hypercube is a Cayley graph.** The hypercube `Q_d` is isomorphic to the additive
Cayley graph of `Fin d → ZMod 2` with respect to the standard basis vectors `Pi.single i 1`.
The isomorphism sends the letter `b : Bool` to `b.toNat` in each coordinate. -/
def hypercubeIsoAddCayley (d : ℕ) :
    hypercube d ≃g addCayley (Set.range fun i : Fin d ↦ (Pi.single i 1 : Fin d → ZMod 2)) where
  toEquiv := Equiv.piCongrRight fun _ ↦
    { toFun b := (b.toNat : ZMod 2)
      invFun a := decide (a = 1)
      left_inv := by decide
      right_inv := by decide }
  map_rel_iff' {x y} := by
    have hS : Set.range (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ZMod 2)) =
        {x | hammingNorm x = 1} :=
      Set.ext fun x ↦ (hammingNorm_eq_one_iff_exists_eq_single_one.trans
        (exists_congr fun _ ↦ eq_comm)).symm
    rw [hS, ← hammingGraph_eq_addCayley, hammingGraph_adj, hammingGraph_adj]
    -- `Equiv.piCongrRight` applies the injective map `Bool → ZMod 2` in each coordinate.
    exact Iff.of_eq (congrArg (· = 1) (hammingDist_comp (x := x) (y := y)
      (fun (_ : Fin d) (b : Bool) ↦ (b.toNat : ZMod 2)) fun _ ↦ by decide))

/-- The isomorphism `hypercubeIsoAddCayley` sends the letter `b : Bool` to `b.toNat` in each
coordinate. -/
@[simp]
theorem hypercubeIsoAddCayley_apply (d : ℕ) (x : Fin d → Bool) (i : Fin d) :
    hypercubeIsoAddCayley d x i = ((x i).toNat : ZMod 2) := (rfl)

/-- The inverse of `hypercubeIsoAddCayley` sends the letter `a : ZMod 2` to `true` exactly when
`a = 1`, in each coordinate. -/
@[simp]
theorem hypercubeIsoAddCayley_symm_apply (d : ℕ) (y : Fin d → ZMod 2) (i : Fin d) :
    (hypercubeIsoAddCayley d).symm y i = decide (y i = 1) := (rfl)

end TauCeti
