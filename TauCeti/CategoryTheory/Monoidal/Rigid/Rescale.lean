/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Rescaling an exact pairing

Multiplying a coevaluation by a unit and the corresponding evaluation by its inverse
preserves the triangle identities. This gives exact pairings with prescribed
normalizations of their structure morphisms.
-/

public section

namespace CategoryTheory.ExactPairing

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] {X Y : C}

/-- Rescale the coevaluation by a scalar unit and the evaluation by its inverse. -/
@[instance_reducible]
def rescale (P : ExactPairing X Y) (c : Rˣ) : ExactPairing X Y where
  coevaluation' := (c : R) • η_ X Y
  evaluation' := (↑c⁻¹ : R) • ε_ X Y
  coevaluation_evaluation' := by simp [smul_smul]
  evaluation_coevaluation' := by simp [smul_smul]

/-- The coevaluation of the rescaled pairing. -/
@[simp] theorem rescale_coevaluation (P : ExactPairing X Y) (c : Rˣ) :
    @coevaluation C _ _ X Y (P.rescale c) = (c : R) • η_ X Y := (rfl)

/-- The evaluation of the rescaled pairing. -/
@[simp] theorem rescale_evaluation (P : ExactPairing X Y) (c : Rˣ) :
    @evaluation C _ _ X Y (P.rescale c) = (↑c⁻¹ : R) • ε_ X Y := (rfl)

end CategoryTheory.ExactPairing
