/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Uniqueness of the real normed space structure

A normed additive group admits at most one real normed space structure. In particular,
restricting scalars from a complex normed space recovers any given real structure.
-/

public section

/-- A normed group carries at most one structure of a real normed space. -/
instance TauCeti.subsingleton_real_normedSpace (E : Type*) [NormedAddCommGroup E] :
    Subsingleton (NormedSpace ℝ E) where
  allEq i₁ i₂ := by
    have h : i₁.toModule = i₂.toModule := Module.ext' _ _ fun r x ↦
      @map_real_smul E _ i₁.toModule _ _ _ _ i₂.toModule _ _ _ (E →+ E) _ _
        (AddMonoidHom.id E) continuous_id r x
    cases i₁
    cases i₂
    congr
