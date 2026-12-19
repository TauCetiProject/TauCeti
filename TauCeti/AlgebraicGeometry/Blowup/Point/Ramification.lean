/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Ramification
public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Ramification
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# The Jacobian ideal of a point blowup

The ramification ideal of the blowup of a closed point with a `d`-dimensional regular local ring
on a locally Noetherian scheme is the `(d - 1)`-st power of the exceptional ideal. The ideal of such
a point is regular of codimension `d`
(`Scheme.IdealSheafData.isLocallyRegular_vanishingIdeal_closure_singleton`), so this is a case of
`Scheme.IdealSheafData.ramificationIdealSheaf_blowupToBase_of_isLocallyRegular`. This
computes the ideal that contributes the exceptional term `(d - 1) E` to the canonical bundle
formula on smooth varieties.
For smooth surfaces this adds the exceptional class to the pullback of the canonical class.

Adapted from [QPainleve (Apache-2.0)][QPainleve]. See also
[P. Hacking, *583C Lecture notes*, Proposition 7.2][Hacking].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Ramification.lean
[Hacking]: https://paulhacking.github.io/surfaces.pdf#page=35
-/

public section

open TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" => vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)

/-- The ramification ideal of the blowup of a closed point with a `d`-dimensional regular local
ring on a locally Noetherian scheme is the `(d - 1)`-st power of the pullback of the ideal of
the point. -/
theorem ramificationIdealSheaf_blowupToBase_vanishingIdeal_closure_singleton
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [IsLocallyNoetherian X]
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    {d : ℕ} (hdim : ringKrullDim (X.presheaf.stalk p) = d)
    [(Iₚ).blowup.Over (Spec (.of R))] [(Iₚ).blowupToBase.IsOver (Spec (.of R))] :
    ramificationIdealSheaf R (Iₚ).blowupToBase = (Iₚ).comap (Iₚ).blowupToBase ^ (d - 1) :=
  ramificationIdealSheaf_blowupToBase_of_isLocallyRegular R _
    (isLocallyRegular_vanishingIdeal_closure_singleton hp hdim)

/-- The ramification ideal of the blowup of a closed point of a smooth scheme of relative
dimension `d` over a field is the `(d - 1)`-st power of the exceptional ideal. -/
theorem ramificationIdealSheaf_blowupToBase_of_smoothOfRelativeDimension
    (k : Type u) [Field k] [X.Over (Spec (.of k))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] (hp : IsClosed ({p} : Set X))
    [(Iₚ).blowup.Over (Spec (.of k))] [(Iₚ).blowupToBase.IsOver (Spec (.of k))] :
    haveI := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    ramificationIdealSheaf k (Iₚ).blowupToBase = (Iₚ).comap (Iₚ).blowupToBase ^ (d - 1) := by
  have := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have h := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (X ↘ Spec (.of k)) d).mp inferInstance
  have := h.1
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  exact ramificationIdealSheaf_blowupToBase_vanishingIdeal_closure_singleton k hp (h.2 p hp)

/-- At a closed point of a smooth variety of dimension `d`, a smooth blowup adds
`d - 1` copies of the exceptional divisor to the pullback of the canonical class. -/
theorem mk_canonicalBundle_blowup_of_smooth (k : Type u) [Field k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    {d : ℕ} [SmoothOfRelativeDimension d (Z ↘ Spec (.of k))] {p : Z} (hp : IsClosed ({p} : Set Z))
    (I : Z.IdealSheafData)
    (hI : vanishingIdeal ⟨closure (Set.singleton p), isClosed_closure⟩ = I)
    [I.blowup.Over (Spec (.of k))] [I.blowupToBase.IsOver (Spec (.of k))]
    [SmoothOfRelativeDimension d (I.blowup ↘ Spec (.of k))] :
    LineBundleClass.mk (I.blowup.canonicalBundle k d) =
      LineBundleClass.pullback I.blowupToBase (LineBundleClass.mk (Z.canonicalBundle k d)) *
        I.blowupExceptionalClass ^ (d - 1) := by
  subst hI
  have := SmoothOfRelativeDimension.smooth d (Z ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of k))
  have hram := ramificationIdealSheaf_blowupToBase_of_smoothOfRelativeDimension (d := d) k hp
  let hE := (vanishingIdeal
    ⟨closure (Set.singleton p), isClosed_closure⟩).isEffectiveCartier_comap_blowupToBase
  have hCart : (ramificationIdealSheaf k (vanishingIdeal
      ⟨closure (Set.singleton p), isClosed_closure⟩).blowupToBase).IsEffectiveCartier :=
    hram ▸ TauCeti.isEffectiveCartier_pow hE (d - 1)
  rw [mk_canonicalBundle_eq_pullback_mul_inv_ramification k _ d hCart,
    blowupExceptionalClass_def, LineBundleClass.mk_toInvertibleSheaf_congr hCart
      (TauCeti.isEffectiveCartier_pow hE (d - 1)) hram,
    LineBundleClass.mk_toInvertibleSheaf_pow, inv_pow]

end TauCeti.AlgebraicGeometry
