/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.DongJiangIterateResidue
import Mathlib.Tactic.NormNum

/-! # Consumers of the Dong–Jiang weighted residue recovery -/

public section

open Finset VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The unreindexed Dong–Jiang sum for `(k,n,l,w) = (3,2,2,−7)`. -/
example (Y : VertexOperator R V) (v : V) :
    (∑ j ∈ range 5, ∑ i ∈ range (j + 1),
      (((-1 : ℤ) ^ (4 - j) * Ring.choose (-2 : ℤ) (4 - j)) *
        ((-1 : ℤ) ^ i * Ring.choose (5 - (j : ℤ) + i) i)) •
          zhuResidue (-7) (5 - j + i + 1) Y v) = zhuResidue (-7) 2 Y v := by
  simpa only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Int.reduceAdd] using
    zhuResidue_recover_threeIndexTerms R Y v (-7) 3 2 2 (by decide) (by decide)

/-- The minimal admissible case `l = k+n+1 = 1`. -/
example (Y : VertexOperator R V) (v : V) (w : ℤ) :
    (∑ j ∈ range 1, ∑ i ∈ range (j + 1),
      (((-1 : ℤ) ^ (0 - j) * Ring.choose (-1 : ℤ) (0 - j)) *
        ((-1 : ℤ) ^ i * Ring.choose (0 - (j : ℤ) + i) i)) •
          zhuResidue w (0 - j + i + 1) Y v) = zhuResidue w 1 Y v := by
  simpa only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Int.reduceAdd] using
    zhuResidue_recover_threeIndexTerms R Y v w 0 0 1 (by decide) (by decide)
