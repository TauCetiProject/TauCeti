/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.Normal.TranscendentalSeparable

/-!
# Normal schemes under separable base field extension

For a field `k`, a normal `k`-scheme `X` and a separable field extension `K / k` in the sense of
`Algebra.IsTranscendentalSeparable` (not necessarily algebraic or finitely generated), the base
change `X ×_{Spec k} Spec K` is normal
(`TauCeti.AlgebraicGeometry.isNormalScheme_pullback_of_isTranscendentalSeparable`). No finiteness
or Noetherian hypothesis is made on `X` or `K / k`. This is
*isNormalScheme_pullback_of_isTranscendentalSeparable* of NashBlowups §0.6, generalizing main's
finitely generated case `TauCeti.AlgebraicGeometry.isNormalScheme_pullback_of_isSeparablyGenerated`.

## References

* The Stacks project, Lemma 33.10.6 (tag 0C3M).
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- **Base change along a separable field extension preserves normal schemes**: for a field `k`,
a normal `k`-scheme `X` and a separable field extension `K / k`
(`Algebra.IsTranscendentalSeparable`), the scheme `X ×_{Spec k} Spec K` is normal. Stacks,
Lemma 33.10.6 (0C3M). -/
theorem isNormalScheme_pullback_of_isTranscendentalSeparable {X : Scheme.{u}} {k K : Type u}
    [Field k] [Field K] [Algebra k K] [Algebra.IsTranscendentalSeparable k K]
    (f : X ⟶ Spec (.of k)) [IsNormalScheme X] :
    IsNormalScheme (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  isNormalScheme_pullback_of_forall_tensorProduct
    (fun _ _ _ hB q _ ↦
      forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isTranscendentalSeparable hB q) f

end TauCeti.AlgebraicGeometry
