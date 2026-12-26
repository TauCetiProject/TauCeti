/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension.Transport
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.RingTheory.Ideal.PrimesOver.Transport

/-!
# Transport of local extensions of number fields

An isomorphism of number field extensions transports a place above a given finite place
to a place above its image. The canonical embedding of completions is carried to the
canonical embedding at these transported places. This applies, for instance, both to
a CM extension and to the extension of its real subfield inside its reflexive closure.
-/

public section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace RingEquiv

variable {K L K' L' : Type*}
  [Field K] [Field L] [Algebra K L]
  [Field K'] [Field L'] [Algebra K' L']
  (i : K ≃+* K') (j : L ≃+* L')
  (h : ∀ x, j (algebraMap K L x) = algebraMap K' L' (i x))
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))

include h

/-- A pair of finite places corresponds under restriction precisely when the transported
places do. -/
theorem liesOver_equivOfRingEquiv_iff :
    (equivOfRingEquiv (RingOfIntegers.mapRingEquiv j) w).asIdeal.LiesOver
      (equivOfRingEquiv (RingOfIntegers.mapRingEquiv i) v).asIdeal ↔
        w.asIdeal.LiesOver v.asIdeal := by
  rw [asIdeal_equivOfRingEquiv, asIdeal_equivOfRingEquiv]
  exact w.asIdeal.liesOver_map_ringEquiv_iff v.asIdeal _ _ (algebraMap_comp_mapRingEquiv i j h)

variable [NumberField K] [NumberField L] [NumberField K'] [NumberField L']

open scoped AdicCompletionExtension in
/-- The local embedding at the transported pair of places intertwines the isomorphisms
on completions. The lying-over condition at the image pair follows from the original one. -/
theorem adicCompletionCongr_algebraMap_of_liesOver [w.asIdeal.LiesOver v.asIdeal]
    (a : v.adicCompletion K) :
    let v' := equivOfRingEquiv (RingOfIntegers.mapRingEquiv i) v
    let w' := equivOfRingEquiv (RingOfIntegers.mapRingEquiv j) w
    have : w'.asIdeal.LiesOver v'.asIdeal :=
      (i.liesOver_equivOfRingEquiv_iff j h v w).mpr inferInstance
    adicCompletionCongr w w' j (j.valuation_equivOfRingEquiv w)
        (algebraMap (v.adicCompletion K) (w.adicCompletion L) a) =
      algebraMap (v'.adicCompletion K') (w'.adicCompletion L')
        (adicCompletionCongr v v' i (i.valuation_equivOfRingEquiv v) a) := by
  extract_lets
  rw [algebraMap_adicCompletionExtensionAlgebra, algebraMap_adicCompletionExtensionAlgebra]
  exact v.adicCompletionCongr_adicCompletionExtension i j h
    (i.valuation_equivOfRingEquiv v) (j.valuation_equivOfRingEquiv w) a

end RingEquiv
