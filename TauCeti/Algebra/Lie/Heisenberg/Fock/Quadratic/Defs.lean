/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic

/-!
# Finite quadratic Fock states

Finite weighted pairs of creation generators define a quadratic state over any
commutative ring, independently of reconstructed fields or contraction identities.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The finite quadratic state, without imposing a diagonal Gram presentation. -/
def finiteQuadraticState (s : Finset I) (c : I → R) (a b : I → H) :
    HeisenbergFockSpace R H :=
  ∑ i ∈ s, c i • (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
    SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))

/-- The quadratic state is the finite sum of weighted creation pairs. -/
theorem finiteQuadraticState_def (s : Finset I) (c : I → R) (a b : I → H) :
    finiteQuadraticState s c a b =
      ∑ i ∈ s, c i • (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
        SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single 0 (b i))) := by
  simp only [finiteQuadraticState]

/-- An empty family contributes the zero quadratic state. -/
@[simp] theorem finiteQuadraticState_empty (c : I → R) (a b : I → H) :
    finiteQuadraticState ∅ c a b = 0 := by
  simp only [finiteQuadraticState_def, Finset.sum_empty]

/-- A singleton family contributes precisely its weighted creation pair. -/
@[simp] theorem finiteQuadraticState_singleton (i : I) (c : I → R) (a b : I → H) :
    finiteQuadraticState {i} c a b =
      c i • (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
        SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single 0 (b i))) := by
  simp only [finiteQuadraticState_def, Finset.sum_singleton]

end TauCeti.HeisenbergFockSpace
