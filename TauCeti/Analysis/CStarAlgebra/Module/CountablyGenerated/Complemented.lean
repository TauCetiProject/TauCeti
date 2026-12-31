/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated

/-!
# Countable generation of complemented submodules

An orthogonally complemented submodule of a countably generated Hilbert C⋆-module is countably
generated, by the orthogonal projections of the generators
(`CStarModule.IsCountablyGenerated.of_isOrthogonallyComplemented`).

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 6.
-/

public section

open TauCeti

/-- An orthogonally complemented submodule of a countably generated Hilbert C⋆-module is countably
generated, by the projections of the generators. -/
theorem CStarModule.IsCountablyGenerated.of_isOrthogonallyComplemented {A E : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [SMul A E] [CStarModule A E] (h : CStarModule.IsCountablyGenerated A E)
    {F : CStarSubmodule A E} (hF : F.IsOrthogonallyComplemented) :
    CStarModule.IsCountablyGenerated A F :=
  h.of_denseRange hF.orthogonalProjectionOnto
    (Function.LeftInverse.surjective hF.orthogonalProjectionOnto_apply_self).denseRange
    hF.orthogonalProjectionOnto_smul_coeff
