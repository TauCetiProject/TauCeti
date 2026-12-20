/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Lie.Graded
public import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Coarsening integer degrees of a Lie grading

If all negative components vanish, truncating the integer degree to a natural number
preserves the graded bracket.

## Attribution

The coarsening argument was developed for the Tau Ceti adaptation of
`Mei/Algebra/Lie/UniversalEnveloping/Coproduct.lean` and
`Mei/Algebra/Lie/UniversalEnveloping/CompletedLie.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0). It reduces the nonnegative
grading to the natural-number grading used by the Tau Ceti lemmas.
The original copyright and author credit are retained.
-/

public section

namespace TauCeti

variable {Γ R L : Type*} [AddCommMonoid Γ] [CommRing R] [LieRing L] [LieAlgebra R L]
  (ℒ : Γ → Submodule R L) (d : Γ →+ ℤ) (hneg : ∀ n, d n < 0 → ℒ n = ⊥)

variable [DecidableEq Γ] [GradedLieAlgebra ℒ]

/-- Coarsening a nonnegatively supported Lie grading along `n ↦ (d n).toNat` gives an
`ℕ`-graded Lie algebra. -/
@[instance_reducible]
noncomputable def gradedLieAlgebraCoarsen :
    GradedLieAlgebra (TauCeti.coarsenGrading ℒ fun n => (d n).toNat) where
  toDecomposition := inferInstance
  bracket_mem {i j x y} hx hy := by
    refine TauCeti.coarsenGrading_induction hx (fun a ha x hx => ?_) (by simp)
      (fun x₁ x₂ h₁ h₂ => by simpa only [add_lie] using add_mem h₁ h₂)
    refine TauCeti.coarsenGrading_induction hy (fun b hb y hy => ?_) (by simp)
      (fun y₁ y₂ h₁ h₂ => by simpa only [lie_add] using add_mem h₁ h₂)
    by_cases ha0 : d a < 0
    · have hx0 : x = 0 := by
        simpa only [hneg _ ha0, Submodule.mem_bot] using hx
      simp [hx0]
    · by_cases hb0 : d b < 0
      · have hy0 : y = 0 := by
          simpa only [hneg _ hb0, Submodule.mem_bot] using hy
        simp [hy0]
      · have hab : (d (a + b)).toNat = i + j := by
          rw [map_add, Int.toNat_add (not_lt.mp ha0) (not_lt.mp hb0), ha, hb]
        simpa only [vadd_eq_add, hab] using TauCeti.mem_coarsenGrading_of_mem
          (fun n => (d n).toNat) (SetLike.GradedBracket.bracket_mem hx hy)

end TauCeti
