/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Descriptive.HJGraph

/-!
# Regression examples: generic ergodicity of `E_J`

For the pairs `J` of an even/odd choice, every pair has equal lengths, so the edges of
`orientedHJ J` lie in `E₀`. An `E₀`-invariant set is then closed under these edges, and the
generic ergodicity of `E_J` recovers that of `E₀`.
-/

open Set TauCeti

-- Generic ergodicity of `E_J` recovers generic ergodicity of `E₀`.
example {I : Set (List Bool)} {J : Set (List Bool × List Bool)} (hIJ : IsEvenOdd I J)
    {B : Set (ℕ → Bool)} (hB : BaireMeasurableSet B)
    (hinv : Quotient.mk eZero ⁻¹' (Quotient.mk eZero '' B) = B) :
    IsMeagre B ∨ B ∈ residual (ℕ → Bool) :=
  isMeagre_or_mem_residual_of_forall_orientedHJ hIJ.dense_J.exists_prefix hB fun y z h hy ↦ by
    rw [← hinv]
    exact ⟨y, hy, Quotient.sound (eZero_of_mem_orientedHJ (fun _ ↦ hIJ.dense_J.length_eq) h)⟩
