/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.PrincipalIdealRing

/-!
# Lifting points of discrete valuation rings along regular point towers

Let `V` be a discrete valuation ring, or more generally a local principal ideal domain, and
`s : Spec V ⟶ X` a morphism to a locally Noetherian scheme. Its *centre* is the image
`s (closedPoint V)` of the closed point. This file lifts `s` along a regular point tower `T` over
`X`, a finite sequence of blowups at closed points at which the current scheme is regular of
dimension two.

Blowing up a closed point `p`, the reduced point `p` pulls back along `s` to an effective Cartier
divisor on `Spec V` unless `s` is constant at `p`, that is, unless its centre is `p` and every
non-unit of `𝒪_{X,p}` maps to zero in `V`
(`Scheme.IdealSheafData.isEffectiveCartier_comap_vanishingIdeal_closure_singleton`).
The universal property of blowing up then lifts `s` to the blowup. A non-unit with nonzero image
in `V` at the centre of `s` maps to such a non-unit at the centre of every lift, so `s` lifts along
the whole tower (`TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower.exists_lift`). The
projection of the tower is proper, hence closed, so the centre of a lift is closed only when the
centre of `s` is; in particular a morphism with non-closed centre lifts along every regular point
tower, again with non-closed centre.

These are the bookkeeping steps for separating several divisorial valuations by one tower of point
blowups, in the proof that a proper birational morphism onto a regular surface is dominated by
blowups in closed points.

## Main results

* `TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower.exists_lift`: a morphism from
  `Spec V` lifts along a regular point tower.

## References

* [The Stacks Project, Lemma 54.5.3](https://stacks.math.columbia.edu/tag/0BBT).
* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing

universe u

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

/-- **Lifting along a regular point tower.** Let `T` be a regular point tower over a locally
Noetherian scheme `X` and `s : Spec V ⟶ X` a morphism from the spectrum of a local principal ideal
domain, for instance a discrete valuation ring. If, when the centre of `s` is a closed point, some
non-unit of the local ring there has nonzero image in `V`, then `s` lifts to the top of `T`. The
hypothesis holds when the centre of `s` is not closed, and when the generic point of `Spec V` does
not map to the centre. -/
theorem exists_lift [IsLocallyNoetherian X] (hT : IsRegularPointTower X T)
    {V : CommRingCat.{u}} [IsDomain V] [IsPrincipalIdealRing V] [IsLocalRing V] (s : Spec V ⟶ X)
    (hs : IsClosed {s (closedPoint V)} → ∃ a : X.presheaf.stalk (s (closedPoint V)),
      ¬ IsUnit a ∧ (Scheme.stalkClosedPointTo s).hom a ≠ 0) :
    ∃ t : Spec V ⟶ Y, t ≫ T.toBase = s := by
  induction hT with
  | nil => exact ⟨s, by simp⟩
  | @snoc n Y T _ p hp _ _ ih =>
    obtain ⟨t, rfl⟩ := ih
    have := T.isLocallyNoetherian
    refine ⟨(vanishingIdeal (X := Y) ⟨closure {p}, isClosed_closure⟩).blowupLift t ?_, by
      rw [toBase_snoc, ← Category.assoc, Scheme.IdealSheafData.blowupLift_blowupToBase]⟩
    refine Scheme.IdealSheafData.isEffectiveCartier_comap_vanishingIdeal_closure_singleton t hp
      fun htp ↦ ?_
    -- The centre of `t` is closed, hence so is that of `t ≫ T.toBase`, and a non-unit there with
    -- nonzero image maps to a non-unit at the centre of `t` with the same image.
    have hc : IsClosed {(t ≫ T.toBase) (closedPoint V)} := by
      have h := T.toBase.isClosedMap {t (closedPoint V)} (htp ▸ hp)
      rw [Set.image_singleton] at h
      exact h
    obtain ⟨a, ha, ha0⟩ := hs hc
    have hφ : (Scheme.stalkClosedPointTo (t ≫ T.toBase)).hom a =
        (Scheme.stalkClosedPointTo t).hom ((T.toBase.stalkMap (t (closedPoint V))).hom a) :=
      congr($(Scheme.stalkClosedPointTo_comp t T.toBase).hom a)
    exact ⟨_, fun h ↦ ha ((T.toBase.prop (t (closedPoint V))).map_nonunit a h), hφ ▸ ha0⟩

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
