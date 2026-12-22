/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Homology.SpectralObject.ConvergingSpectralSequence
import TauCeti.Algebra.Homology.SpectralObject.Zero

/-!
# The morphism to the zero spectral object is a morphism of converging structures

For a spectral object `X` indexed by `EInt` with convergence bounds in every degree of `I`, the
morphism `toZero X : X ⟶ zero C EInt` induces, through `weaklyConvergingSpectralSequenceMap`, a
morphism from the weakly converging spectral sequence of `X` to that of the zero spectral object,
whose convergence bounds come from `hasConvergenceBounds_zero`.
-/

namespace TauCeti.Examples

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Abelian.SpectralObject

noncomputable example {C : Type*} [Category* C] [Abelian C] {I : Set ℤ}
    (X : SpectralObject C EInt) (hX : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) :
    X.weaklyConvergingSpectralSequence I hX ⟶
      (zero C EInt).weaklyConvergingSpectralSequence I
        (fun n _ ↦ ⟨0, 0, hasConvergenceBounds_zero n 0 0⟩) :=
  weaklyConvergingSpectralSequenceMap (toZero X) hX _

end TauCeti.Examples
