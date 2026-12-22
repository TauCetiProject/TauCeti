/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import TauCeti.Analysis.Normed.Module.Multilinear.SecondCountable

/-!
# Second countability of spaces of continuous alternating maps

The continuous alternating maps on a finite-dimensional space over a complete field, with values in
a second countable space, form a second countable space: they embed isometrically into the
continuous multilinear maps. In particular the fibre `E [⋀^ι]→L[ℝ] F` of a bundle of differential
forms is second countable, so that suprema over forms can be taken over countable families.
-/

public section

namespace ContinuousAlternatingMap

/-- The continuous alternating maps on a finite-dimensional space over a complete field, with
values in a second countable space, form a second countable space. -/
instance secondCountableTopology {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [SecondCountableTopology F] [Finite ι] :
    SecondCountableTopology (E [⋀^ι]→L[𝕜] F) :=
  isEmbedding_toContinuousMultilinearMap.secondCountableTopology

end ContinuousAlternatingMap
