/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.Depth.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.CohenMacaulay.Normal

/-!
# Depth of the local rings of a scheme on an affine chart

Let `f : Spec R ⟶ X` be an open immersion. It identifies the local ring `𝒪_{X,f(𝔭)}` with the
stalk of `Spec R` at `𝔭`, which is the localization `R_𝔭`. So depth conditions on the local rings
of `X` at points of the chart are depth conditions on localizations of `R`.

On a normal locally Noetherian scheme, every point of coheight at least two has local ring of
depth at least two (`TauCeti.AlgebraicGeometry.IsNormalScheme.two_le_depth_stalk`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.depth_stalk_eq_depth_localization`: for an open immersion
  `f : Spec R ⟶ X`, `depth 𝒪_{X,f(𝔭)} = depth R_𝔭`.
* `TauCeti.AlgebraicGeometry.IsNormalScheme.two_le_depth_stalk`: on a normal locally Noetherian
  scheme, `depth 𝒪_{X,x} ≥ 2` whenever `coheight x ≥ 2`.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `f : Spec R ⟶ X` be an open immersion. The local ring of `X` at the image of a prime `𝔭`
of `R` has the same depth as `R_𝔭`. -/
theorem depth_stalk_eq_depth_localization {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] (p : PrimeSpectrum R) :
    depth (ModuleCat.of (X.presheaf.stalk (f p)) (X.presheaf.stalk (f p))) =
      depth (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :=
  have := (IsOpenImmersion.iff_isIso_stalkMap (f := f)).mp inferInstance |>.2 p
  (asIso (f.stalkMap p) ≪≫ Spec.stalkIso R p).commRingCatIsoToRingEquiv.symm.depth_self_eq.symm

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- On a normal locally Noetherian scheme, the local ring at any point of coheight at least two
has depth at least two (Serre's condition `(S₂)` for normal schemes). -/
theorem IsNormalScheme.two_le_depth_stalk {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormalScheme X] (x : X) (hx : 2 ≤ Order.coheight x) :
    2 ≤ depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) := by
  have hdim : 2 ≤ ringKrullDim (X.presheaf.stalk x) := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.mpr hx
  exact two_le_depth_of_isIntegrallyClosed hdim

end TauCeti.AlgebraicGeometry
