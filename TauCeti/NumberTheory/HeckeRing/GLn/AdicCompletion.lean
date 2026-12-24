/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.ValuationSubring

/-!
# `GL_n` over the completion of a Dedekind domain at a finite place

Let `R` be a Dedekind domain with fraction field `K`, `v` a height one prime of `R` whose
completion `K_v` is a nonarchimedean local field (for instance any finite place of a number
field), and `𝒪_v` the integers of `K_v`. This file records that `GL_n(𝒪_v)` is a compact open
subgroup of `GL_n(K_v)`, so that it gives a Hecke triple.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.compactSpace_valuationSubring_adicCompletion`: `𝒪_v` is
  compact, in the form `(Valued.v).valuationSubring` used by the lemmas on `GL_n` over a valued
  field.
* `IsDedekindDomain.HeightOneSpectrum.isHeckeTriple_integralGL_adicCompletionIntegers`: every
  double coset of `GL_n(𝒪_v)` in `GL_n(K_v)` is a finite union of left cosets.
* `IsDedekindDomain.HeightOneSpectrum.finite_support_indicator_doubleCoset_integralGL`: the
  indicator of any double coset of `GL_ι(𝒪_v)` in `GL_ι(K_v)` is supported on finitely many left
  cosets.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R) [IsNonarchimedeanLocalField (v.adicCompletion K)]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- `𝒪_v` is compact, stated for the valuation subring `(Valued.v).valuationSubring` of `K_v` in
which the lemmas on `GL_n` over a valued field are phrased. `v.adicCompletionIntegers K` is defined
as that valuation subring, so the instance for `𝒪_v` applies by `inferInstanceAs`. -/
instance compactSpace_valuationSubring_adicCompletion :
    CompactSpace (Valued.v (R := v.adicCompletion K)).valuationSubring :=
  inferInstanceAs (CompactSpace (v.adicCompletionIntegers K))

/-- `GL_n(𝒪_v)` is a compact open subgroup of `GL_n(K_v)`, so every double coset of it is a finite
union of left cosets. -/
instance isHeckeTriple_integralGL_adicCompletionIntegers :
    IsHeckeTriple (⊤ : Submonoid (GL ι (v.adicCompletion K)))
      (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)
      (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι) :=
  HeckeRing.GLn.isHeckeTriple_integralGL (R := v.adicCompletionIntegers K)
    (K := v.adicCompletion K) ι (Valued.isOpen_valuationSubring _).isOpenEmbedding_subtypeVal

/-- The indicator of any double coset of `GL_ι(𝒪_v)` in `GL_ι(K_v)` is supported on finitely many
left cosets of `GL_ι(𝒪_v)`. -/
theorem finite_support_indicator_doubleCoset_integralGL {ι B : Type*} [Fintype ι] [DecidableEq ι]
    [Zero B] [One B] (g : GL ι (v.adicCompletion K)) :
    (Function.support fun q : GL ι (v.adicCompletion K) ⧸
        HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι ↦
      (DoubleCoset.doubleCoset g
        (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)
        (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)).indicator
        (1 : GL ι (v.adicCompletion K) → B) q.out).Finite :=
  QuotientGroup.finite_support_indicator_doubleCoset
    (HeckeRing.GLn.isOpen_integralGL ι
      (Valued.isOpen_valuationSubring _).isOpenEmbedding_subtypeVal)
    (isCompact_iff_compactSpace.2
      (HeckeRing.GLn.compactSpace_integralGL ι continuous_subtypeVal)) g

end IsDedekindDomain.HeightOneSpectrum
