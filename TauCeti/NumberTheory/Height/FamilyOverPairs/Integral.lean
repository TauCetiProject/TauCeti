/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Algebraic integers at prime-adic embeddings

A complex algebraic integer belongs to the valuation subring at every prime-adic embedding.
In particular, a linear combination with algebraic integer coefficients preserves any
submodule over the local integers.
-/

public section

namespace TauCeti.PrimePadicIso

/-- An algebraic integer has norm at most one at every prime-adic embedding. -/
theorem mem_integers_of_isIntegral (ι : PrimePadicIso) {z : ℂ} (hz : IsIntegral ℤ z) :
    z ∈ ι.integers := by
  rw [mem_integers]
  exact IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
    (hz.map ι.iso.toRingHom.toIntAlgHom)

end TauCeti.PrimePadicIso
