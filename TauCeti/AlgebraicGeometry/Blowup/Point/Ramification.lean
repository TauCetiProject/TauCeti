/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Blowup.Ramification
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# The Jacobian ideal of a point blowup

The ramification ideal of the blowup of a closed point with a `d`-dimensional regular local ring
on a locally Noetherian scheme is the `(d - 1)`-st power of the exceptional ideal. The ideal of such
a point is regular of codimension `d`
(`Scheme.IdealSheafData.isLocallyRegular_vanishingIdeal_closure_singleton`), so this is a case of
`Scheme.IdealSheafData.ramificationIdealSheaf_blowupToBase_of_isLocallyRegular`. This
computes the ideal that contributes the exceptional term `(d - 1) E` to the canonical bundle
formula on smooth varieties. More generally, over a regular point of positive codimension,
`Scheme.IdealSheafData.stalkIdeal_ramificationIdealSheaf_of_blowupToBase_eq` gives the same
ramification formula at every point of the blowup lying over it.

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

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
  {ξ : X} [IsRegularLocalRing (X.presheaf.stalk ξ)]

/-- The ramification ideal has the same stalk as the `(c - 1)`-st power of the exceptional
ideal at every point over the regular center point `ξ` of codimension `c ≥ 1`. -/
theorem stalkIdeal_ramificationIdealSheaf_of_blowupToBase_eq
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [(vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩).blowup.Over (Spec (.of R))]
    [(vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩).blowupToBase.IsOver (Spec (.of R))]
    {c : ℕ} (hdim : ringKrullDim (X.presheaf.stalk ξ) = (c : WithBot ℕ∞))
    {z : (vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩).blowup}
    (hz : (vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩).blowupToBase z = ξ) :
    let I := vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩
    (ramificationIdealSheaf R I.blowupToBase).stalkIdeal z =
      ((I.comap I.blowupToBase) ^ (c - 1)).stalkIdeal z := by
  intro I
  have hξ : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ≠ ⊥ := by
    intro h
    have hzero : I.stalkIdeal (I.blowupToBase z) = ⊥ := by
      rw [show I.blowupToBase z = ξ from hz]
      exact (stalkIdeal_vanishingIdeal_closure_singleton_self ξ).trans h
    have hne := I.isEffectiveCartier_comap_blowupToBase.stalkIdeal_ne_bot z
    rw [stalkIdeal_comap, hzero, Ideal.map_bot] at hne
    exact hne rfl
  obtain ⟨m, hm⟩ := IsLocalRing.exists_ringKrullDim_eq_succ_of_maximalIdeal_ne_bot hξ
  obtain ⟨U, hξU, s, hof, hreg⟩ :=
    exists_affineOpen_vanishingIdeal_closure_singleton_and_isWeaklyRegular_cons_succAbove hm
  obtain ⟨_, j, _, ⟨p, rfl⟩, hchart⟩ :=
    I.exists_comap_ramificationIdealSheaf_eq_of_isWeaklyRegular R U (hz.symm ▸ hξU) s hof hreg
  have hcm : c = m + 1 := by exact_mod_cast (hdim.symm.trans hm)
  rw [hcm, Nat.add_sub_cancel]
  apply j.stalkIdeal_eq_of_stalkIdeal_comap_eq p (Flat.stalkMap _ _)
  rw [hchart, stalkIdeal_comap]

end AlgebraicGeometry.Scheme.IdealSheafData
