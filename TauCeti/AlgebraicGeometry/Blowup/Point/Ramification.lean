/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Ramification
public import TauCeti.AlgebraicGeometry.Blowup.Picard
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Ramification
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# The Jacobian ideal of a point blowup

The ramification ideal of the blowup of a closed point with a two-dimensional regular local
ring is the exceptional ideal. The ideal of such a point is regular of codimension two
(`Scheme.IdealSheafData.isLocallyRegular_vanishingIdeal_closure_singleton`), so this is a case of
`Scheme.IdealSheafData.ramificationIdealSheaf_blowupToBase_of_isLocallyRegular`. This computes
the ideal that contributes the exceptional term to the canonical bundle formula on smooth
surfaces. For a closed point blowup with smooth source and target surfaces, the canonical
class is the pullback of the canonical class of the target plus the exceptional divisor.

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

/-- The ramification ideal of the blowup of a closed point with a two-dimensional regular
local ring is the pullback of the ideal of the point. -/
theorem ramificationIdealSheaf_blowupToBase_vanishingIdeal_closure_singleton
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [IsLocallyNoetherian X]
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    [(Iₚ).blowup.Over (Spec (.of R))] [(Iₚ).blowupToBase.IsOver (Spec (.of R))] :
    ramificationIdealSheaf R (Iₚ).blowupToBase = (Iₚ).comap (Iₚ).blowupToBase :=
  ramificationIdealSheaf_blowupToBase_of_isLocallyRegular R _
    (isLocallyRegular_vanishingIdeal_closure_singleton hp hdim)

/-- The ramification ideal of the blowup of a closed point of a smooth surface over a
field is the exceptional ideal. -/
theorem ramificationIdealSheaf_blowupToBase_of_smoothOfRelativeDimension
    (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] (hp : IsClosed ({p} : Set X))
    [(Iₚ).blowup.Over (Spec (.of k))] [(Iₚ).blowupToBase.IsOver (Spec (.of k))] :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    ramificationIdealSheaf k (Iₚ).blowupToBase = (Iₚ).comap (Iₚ).blowupToBase := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have h := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (X ↘ Spec (.of k)) 2).mp inferInstance
  have := h.1
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  exact ramificationIdealSheaf_blowupToBase_vanishingIdeal_closure_singleton k hp (h.2 p hp)

/-- The canonical class of a smooth surface gains one exceptional class at a closed point when the blowup is smooth. -/
theorem mk_canonicalBundle_blowup_of_smooth (k : Type u) [Field k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (Z ↘ Spec (.of k))] {p : Z} (hp : IsClosed ({p} : Set Z))
    (I : Z.IdealSheafData)
    (hI : vanishingIdeal ⟨closure (Set.singleton p), isClosed_closure⟩ = I)
    [I.blowup.Over (Spec (.of k))] [I.blowupToBase.IsOver (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (I.blowup ↘ Spec (.of k))] :
    LineBundleClass.mk (I.blowup.canonicalBundle k 2) =
      LineBundleClass.pullback I.blowupToBase (LineBundleClass.mk (Z.canonicalBundle k 2)) *
        I.blowupExceptionalClass := by
  subst hI
  have := SmoothOfRelativeDimension.smooth 2 (Z ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of k))
  have hram := ramificationIdealSheaf_blowupToBase_of_smoothOfRelativeDimension (p := p) k hp
  let hE := (vanishingIdeal
    ⟨closure (Set.singleton p), isClosed_closure⟩).isEffectiveCartier_comap_blowupToBase
  have hCart : (ramificationIdealSheaf k (vanishingIdeal
      ⟨closure (Set.singleton p), isClosed_closure⟩).blowupToBase).IsEffectiveCartier :=
    hram ▸ hE
  rw [mk_canonicalBundle_eq_pullback_mul_inv_ramification k _ 2 hCart,
    blowupExceptionalClass_def, LineBundleClass.mk_toInvertibleSheaf_congr hCart hE hram]

end TauCeti.AlgebraicGeometry
