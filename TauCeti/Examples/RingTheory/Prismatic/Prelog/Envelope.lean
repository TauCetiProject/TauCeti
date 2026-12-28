/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Prismatic.Log.Envelope

/-!
# A check for prelog prismatic envelopes

With trivial monoids, a prismatic envelope of Bhatt and Scholze is a prelog prismatic envelope.
-/

namespace TauCeti.PrelogEnvelopeChecks

universe w w'

/-- With trivial monoids, the prelog prismatic envelope of `(B, J)` is its prismatic envelope. -/
example {p : ℕ} [Fact p.Prime] {B C : Type*} [CommRing B] [DeltaRing p B] [CommRing C]
    [DeltaRing p C] [Algebra B C] {J : Ideal B} {Q : Prism p C}
    (hQ : Prism.IsEnvelope.{_, _, w} J Q) :
    PrelogPrism.IsEnvelope.{w, w'} (.id Unit) (Ideal.Quotient.mk J) 1
      (⟨DeltaLogStructure.map default (algebraMap B C) hQ.isDeltaMap.map_delta, Q⟩ :
        PrelogPrism p ((algebraMap B C : B →* C).comp (1 : Unit →* B)))
      (DeltaLogStructure.toMap default (algebraMap B C) hQ.isDeltaMap.map_delta) (.id Unit) :=
  PrelogPrism.isEnvelope_of_isExact (by rwa [Ideal.mk_ker]) Ideal.Quotient.mk_surjective
    MonoidHom.isExact_id fun _ ↦ by simp

end TauCeti.PrelogEnvelopeChecks
