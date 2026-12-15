/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.Rat

/-!
# Nonnegative-rational scalars for mode-quotient proofs

This file provides the shared scalar restriction used by the mode Lie algebra proofs.
-/

public section

namespace TauCeti.FormalVertexAxioms.ModeQuotient

/-- Restrict the rational scalar action on `𝕜` along `algebraMap ℚ≥0 ℚ`.

Lean does not synthesize this `Module ℚ≥0 𝕜` from `Algebra ℚ 𝕜`: automatically
restricting scalars along every ring homomorphism would create instance diamonds. Mathlib's
noncomputable `BinomialRing` instance explicitly requests this module structure before locally
installing `HasUniqueDiv.of_module_nnrat`, so mode-quotient files opt in to this named definition
with `attribute [local instance] moduleNNRat`.
-/
@[expose, instance_reducible]
def moduleNNRat {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] : Module ℚ≥0 𝕜 :=
  Module.compHom 𝕜 (algebraMap ℚ≥0 ℚ)

end TauCeti.FormalVertexAxioms.ModeQuotient
