/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.RingTheory.Flat.IntegrallyClosed

/-!
# Descent of normality along flat morphisms

A flat morphism `f : X ⟶ Y` induces faithfully flat local homomorphisms
`𝒪_{Y, f x} ⟶ 𝒪_{X, x}` on stalks, and being an integrally closed domain descends along faithfully
flat ring homomorphisms (`TauCeti.IsIntegrallyClosed.of_faithfullyFlat`). Hence if `𝒪_{X, x}` is
an integrally closed domain, so is `𝒪_{Y, f x}`
(`AlgebraicGeometry.Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_of_flat`), and normality of
schemes descends along flat surjective morphisms
(`TauCeti.AlgebraicGeometry.IsNormalScheme.of_flat_of_surjective`). Neither scheme needs to be
locally Noetherian.

This parallels the descent of reducedness along flat morphisms
(`AlgebraicGeometry.Scheme.Hom.isReduced_stalk_of_flat`).
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- **Normality of local rings descends along flat morphisms.** If `f` is flat and the local ring
of `X` at `x` is an integrally closed domain, then so is the local ring of `Y` at `f x`: the
homomorphism of local rings is faithfully flat. -/
theorem isDomain_and_isIntegrallyClosed_stalk_of_flat (f : X ⟶ Y) [Flat f] (x : X)
    [IsDomain (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)] :
    IsDomain (Y.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (Y.presheaf.stalk (f x)) := by
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    f.faithfullyFlat_stalkMap x (Flat.stalkMap f x)
  exact ⟨IsDomain.of_faithfulSMul _ (X.presheaf.stalk x),
    TauCeti.IsIntegrallyClosed.of_faithfullyFlat _ (X.presheaf.stalk x)⟩

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.IsNormalScheme

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **Normality descends along flat surjective morphisms.** If `f : X ⟶ Y` is flat and
surjective and `X` is normal, then `Y` is normal. -/
theorem of_flat_of_surjective (f : X ⟶ Y) [Flat f] [Surjective f] [IsNormalScheme X] :
    IsNormalScheme Y :=
  isNormalScheme_iff_forall_stalk.mpr fun y ↦ by
    obtain ⟨x, rfl⟩ := f.surjective y
    exact f.isDomain_and_isIntegrallyClosed_stalk_of_flat x

end TauCeti.AlgebraicGeometry.IsNormalScheme
