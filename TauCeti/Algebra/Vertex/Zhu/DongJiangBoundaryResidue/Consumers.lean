/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.DongJiangBoundaryResidue
import Mathlib.Tactic.NormNum

/-! # Consumers of the Dong–Jiang mixed-sign boundary residue -/

public section

open scoped VertexOperator
open Finset VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The signed pole starts at `−2`, while the upper truncation `p=5` exceeds `J=2`. -/
example (A : TauCeti.FormalVertexAxioms R V) (a b : V) :
    (∑ i ∈ range 6, ((-1 : ℤ) ^ i * Ring.choose (-3 + (i : ℤ)) i) •
      (∑ᶠ t : ℕ, Ring.choose (-4 : ℤ) t •
        ((A.field a)[[(t : ℤ) - (-3 + i + 1)]]) b)) =
      zhuResidue (-2) 0 (A.field a) b := by
  have hq : (-3 : ℤ) < 0 := by decide
  have hp : -(-3 : ℤ) - 1 ≤ (5 : ℤ) := by decide
  simpa only [Nat.reduceAdd, Int.reduceSub, Int.reduceNeg] using
    zhuResidue_negativePoleBoundary (A.field a) b (-4) (-3) 5 hq hp

/-- At the smallest admissible boundary `q=−1`, the unshifted residue is recovered. -/
example (Y : VertexOperator R V) (v : V) (w : ℤ) :
    (∑ i ∈ range 1, ((-1 : ℤ) ^ i * Ring.choose (-1 + (i : ℤ)) i) •
      (∑ᶠ t : ℕ, Ring.choose w t • (Y[[(t : ℤ) - (-1 + i + 1)]]) v)) =
      zhuResidue w 0 Y v := by
  simpa only [sub_neg_eq_add, add_sub_cancel_right] using
    zhuResidue_negativePoleBoundary Y v w (-1) 0 (by decide) (by decide)
