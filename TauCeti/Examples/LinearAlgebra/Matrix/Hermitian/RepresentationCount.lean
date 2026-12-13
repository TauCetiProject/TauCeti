/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.Hermitian.RepresentationCount
import Mathlib.Data.ZMod.Basic

/-!
# Rank-one representation counts over the field of three elements

With the identity involution on `ZMod 3`, the unit line has two representations in itself.
The zero form on a line has one representation in the unit line, but no embedding: its only
representation is the zero map. These examples distinguish the two counts for a degenerate source.
-/

open Matrix

example : letI : StarRing (ZMod 3) := starRingOfComm
    hermitianRepresentationCount (1 : Matrix (Fin 1) (Fin 1) (ZMod 3))
    (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) = 2 := by
  let : StarRing (ZMod 3) := starRingOfComm
  rw [hermitianRepresentationCount_def, Nat.card_eq_fintype_card]
  decide

example : letI : StarRing (ZMod 3) := starRingOfComm
    hermitianRepresentationCount (1 : Matrix (Fin 1) (Fin 1) (ZMod 3))
    (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)) = 1 := by
  let : StarRing (ZMod 3) := starRingOfComm
  rw [hermitianRepresentationCount_def, Nat.card_eq_fintype_card]
  decide

example : letI : StarRing (ZMod 3) := starRingOfComm
    hermitianEmbeddingCount (1 : Matrix (Fin 1) (Fin 1) (ZMod 3))
    (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)) = 0 := by
  let : StarRing (ZMod 3) := starRingOfComm
  rw [hermitianEmbeddingCount_def, Nat.card_eq_fintype_card]
  decide

example : letI : StarRing (ZMod 3) := starRingOfComm
    hermitianEmbeddingCount (1 : Matrix (Fin 1) (Fin 1) (ZMod 3))
    (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) = 2 := by
  let : StarRing (ZMod 3) := starRingOfComm
  rw [hermitianEmbeddingCount_eq_hermitianRepresentationCount _ _
      (by simpa using Function.injective_id),
    hermitianRepresentationCount_def, Nat.card_eq_fintype_card]
  decide
