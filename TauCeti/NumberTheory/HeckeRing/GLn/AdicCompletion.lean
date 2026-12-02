/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Compactness of integral general linear groups over adic completions

If the completed integer ring at a height-one prime is compact, its integral general linear
subgroup in the adic completion is compact. This applies in particular at finite places of
number fields.
-/

public section

open HeckeRing.GLn Matrix

namespace IsDedekindDomain.HeightOneSpectrum

/-- `GL_n(𝒪_v)` is compact in `GL_n(K_v)` if the completed integer ring `𝒪_v` is compact. -/
theorem isCompact_integralGL_adicCompletion {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
    [CompactSpace (v.adicCompletionIntegers K)] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι :
      Set (GL ι (v.adicCompletion K))) := by
  -- Supply the instance at the definitionally equal valuation subring of the completion.
  have : CompactSpace (Valued.v (R := v.adicCompletion K)).valuationSubring :=
    inferInstanceAs (CompactSpace (v.adicCompletionIntegers K))
  exact Valued.isCompact_range_generalLinearGroup_map_valuationSubring (K := v.adicCompletion K) ι

end IsDedekindDomain.HeightOneSpectrum
