/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar.FormMeasure
import TauCeti.NumberTheory.LFunctions.Mertens.ConvergenceFactor

/-!
# The vanishing product of form masses on the finite ideles

Over a number field the local form measures on the multiplicative groups give the integral
unit box a vanishing product of masses. This holds for the net over **all** finite sets of
places by `TauCeti.LFunctions.hasProd_one_sub_inv_absNorm_zero`, the unordered version of
Mertens' product limit `TauCeti.LFunctions.tendsto_prod_one_sub_inv_absNorm_nhds_zero`.

For the convergence factors see Z. Rosengarten, *Tamagawa numbers and other invariants of
pseudo-reductive groups over global function fields*, §1, p. 2.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]
  [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)]

/-- The product over the finite places of the `|dx/x|`-masses of `𝒪_vˣ` converges to zero.
Here `dx` is normalized by giving `𝒪_v` volume one. -/
theorem hasProd_unitsFormMeasure_units_adicCompletionIntegers_zero :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K))
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units) 0 := by
  simpa only [HeightOneSpectrum.unitsFormMeasure_units_adicCompletionIntegers] using
    LFunctions.hasProd_one_sub_inv_absNorm_zero K

end TauCeti.GlobalNumberFields
