/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# `GL_n` over the completion of a Dedekind domain at a finite place

Let `R` be a Dedekind domain with fraction field `K`, `v` a height one prime of `R` whose
completion `K_v` is a nonarchimedean local field (for instance any finite place of a number
field), and `𝒪_v` the integers of `K_v`. This file records that `GL_n(𝒪_v)` is a compact open
subgroup of `GL_n(K_v)`, so that it gives a Hecke triple and its double cosets are finite unions
of left cosets.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.compactSpace_valuationSubring_adicCompletion`: `𝒪_v` is
  compact, in the form `(Valued.v).valuationSubring` used by the lemmas on `GL_n` over a valued
  field.
* `IsDedekindDomain.HeightOneSpectrum.isHeckeTriple_integralGL_adicCompletionIntegers`: every
  double coset of `GL_n(𝒪_v)` in `GL_n(K_v)` is a finite union of left cosets.
* `IsDedekindDomain.HeightOneSpectrum.finite_support_indicator_doubleCoset_integralGL`: the same
  finiteness, as the finite support of the indicator of `GL_n(𝒪_v) g GL_n(𝒪_v)` on
  `GL_n(K_v) ⧸ GL_n(𝒪_v)`, the form used by `Representation.heckeOperator`.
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
  .top_of_isCompact_of_isOpen (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _)
    (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)

variable {ι} in
/-- **Double cosets of `GL_n(𝒪_v)` are finite unions of cosets**: for `g ∈ GL_n(K_v)`, the
indicator of `GL_n(𝒪_v) g GL_n(𝒪_v)` has finite support on `GL_n(K_v) ⧸ GL_n(𝒪_v)`. -/
theorem finite_support_indicator_doubleCoset_integralGL {A : Type*} [Zero A] [One A]
    (g : GL ι (v.adicCompletion K)) :
    (Function.support fun q : GL ι (v.adicCompletion K) ⧸
        HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι ↦
      (DoubleCoset.doubleCoset g
        (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι : Set _)
        (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)).indicator
          (1 : GL ι (v.adicCompletion K) → A) q.out).Finite :=
  QuotientGroup.finite_support_indicator_doubleCoset
    (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)
    (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _) g

end IsDedekindDomain.HeightOneSpectrum
