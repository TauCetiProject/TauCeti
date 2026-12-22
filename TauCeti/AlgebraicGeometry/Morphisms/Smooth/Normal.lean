/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.Smooth.Normal

/-!
# Schemes smooth over a normal scheme are normal

A scheme smooth over a normal scheme is normal (Stacks, Lemma 10.163.9 (033C)): locally a smooth
morphism is an étale morphism to an affine space, and both polynomial rings and étale algebras over
a normal ring are normal (`RingHom.IsStandardSmooth.forall_isDomain_and_isIntegrallyClosed`).

## Main results

* `TauCeti.AlgebraicGeometry.IsNormalScheme.of_smooth`: a scheme smooth over a normal scheme is
  normal.
-/

public section

universe u

namespace TauCeti.AlgebraicGeometry.IsNormalScheme

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **A scheme smooth over a normal scheme is normal.** Stacks, Lemma 10.163.9 (033C). -/
@[stacks 033C "for schemes"]
theorem of_smooth (f : X ⟶ Y) [Smooth f] [IsNormalScheme Y] : IsNormalScheme X := by
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  refine ⟨⟨V, hV⟩, hx, (isNormalScheme_Spec_iff_forall_localization _).mpr ?_⟩
  exact hf.forall_isDomain_and_isIntegrallyClosed <|
    (isNormalScheme_Spec_iff_forall_localization _).mp <|
      isNormalScheme_iff_forall_affineOpens.mp ‹_› ⟨U, hU⟩

end TauCeti.AlgebraicGeometry.IsNormalScheme
