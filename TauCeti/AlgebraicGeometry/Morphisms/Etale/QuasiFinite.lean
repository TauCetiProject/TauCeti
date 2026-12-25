/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# Smooth quasi-finite morphisms are étale

A smooth morphism whose fibres are discrete is smooth of relative dimension zero, that is, étale
(`TauCeti.AlgebraicGeometry.etale_of_smooth_of_locallyQuasiFinite`). For a flat closed subscheme
that is quasi-finite over the base, such as the closure of finitely many points of the generic
fibre, smoothness over the base therefore means étaleness.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **A smooth, locally quasi-finite morphism is étale.** -/
theorem etale_of_smooth_of_locallyQuasiFinite (f : X ⟶ Y) [Smooth f] [LocallyQuasiFinite f] :
    Etale f :=
  (Etale.iff_smoothOfRelativeDimension_zero _).mpr <|
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension f).mpr
      ⟨inferInstance, inferInstance⟩

/-- An étale morphism is the same as a smooth, locally quasi-finite morphism. -/
theorem etale_iff_smooth_and_locallyQuasiFinite (f : X ⟶ Y) :
    Etale f ↔ Smooth f ∧ LocallyQuasiFinite f :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ etale_of_smooth_of_locallyQuasiFinite f⟩

end TauCeti.AlgebraicGeometry
