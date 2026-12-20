/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Projective
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Projectivity of the flag bundle over every affine open

Let `E` be a quasi-coherent sheaf of finite type on a scheme `X`. For any list of quotient
ranks the flag bundle of `E` is Zariski-locally projective over `X`. More precisely, for
every affine open `U` of `X`, its pullback to `Spec Γ(X, U)` is projective over `Γ(X, U)`
via the first projection
(`AlgebraicGeometry.Scheme.Modules.isProjectiveOver_pullback_fromSpec_flagBundleToBase`).

The local criterion
`isProjectiveOver_pullback_fromSpec_flagBundleToBase_of_finite_exteriorPower` requires only
that the exterior powers of the sections on `U` of the prescribed degrees be finite.
The sheaf may have infinite rank elsewhere.

For a vector bundle of rank `N`, take quotient ranks `N - a i` for an increasing list
of subbundle ranks `a i ≤ N`. No trivialization over `U` is required.

## Source

Adapted from Richard Eager's `ArithmeticFlags.isProjectiveOver_flagBundle_affineOpen`
in his unpublished Grassmannians project, `arithmetic/Projective.lean`, using the chart
description in `AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleι_fromSpec`.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {n : ℕ} (q : Fin n → ℕ)
  (U : X.affineOpens)

/-- The flag bundle pulled back to an affine open is projective via the first projection
when each Plücker coordinate module of the sections on that open is finite. -/
theorem isProjectiveOver_pullback_fromSpec_flagBundleToBase_of_finite_exteriorPower
    [∀ i, Module.Finite Γ(X, U.val) (⋀[Γ(X, U.val)]^(q i) Γ(E, U.val))] :
    let _ : (Limits.pullback U.property.fromSpec (flagBundleToBase E q)).Over (Spec Γ(X, U.val)) :=
      ⟨Limits.pullback.fst _ _⟩
    (Limits.pullback U.property.fromSpec (flagBundleToBase E q)).IsProjectiveOver Γ(X, U.val) := by
  intro
  let h := isPullback_flagBundleι_fromSpec E q U
  -- The chart has the structure map of the flag scheme by `OverClass.fromOver`.
  have : h.isoPullback.inv.IsOver (Spec Γ(X, U.val)) := ⟨h.isoPullback_inv_fst⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion Γ(X, U.val) h.isoPullback.inv

/-- The pullback of the flag bundle of a quasi-coherent sheaf of finite type to an affine
open is projective over the ring of the open via the first projection. -/
instance isProjectiveOver_pullback_fromSpec_flagBundleToBase [E.IsFiniteType] :
    let _ : (Limits.pullback U.property.fromSpec (flagBundleToBase E q)).Over (Spec Γ(X, U.val)) :=
      ⟨Limits.pullback.fst _ _⟩
    (Limits.pullback U.property.fromSpec (flagBundleToBase E q)).IsProjectiveOver Γ(X, U.val) := by
  have := E.finite_sections_of_isAffineOpen U.val U.property
  exact E.isProjectiveOver_pullback_fromSpec_flagBundleToBase_of_finite_exteriorPower q U

end AlgebraicGeometry.Scheme.Modules
