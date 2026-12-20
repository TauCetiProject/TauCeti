/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.PrincipalIdealRing
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

/-!
# Lifting points of discrete valuation rings along regular point towers

Let `V` be a discrete valuation ring, or more generally a local principal ideal domain, and
`s : Spec V ⟶ X` a morphism to a locally Noetherian scheme. Its *centre* is the image
`s (closedPoint V)` of the closed point. This file lifts `s` along a regular point tower `T` over
`X`, a finite sequence of blowups at closed points at which the current scheme is regular of
dimension two, and records what is known at the centre of the lift.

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

The top of a regular point tower is regular of dimension two at every closed point lying over a
point at which the base is regular of dimension two
(`IsRegularPointTower.isRegularLocalRing_stalk_and_ringKrullDim_eq_two`): over the blown-up point
this is the regularity of the blowup of a regular surface point, and elsewhere each blowup is an
isomorphism.

These are the bookkeeping steps for separating several divisorial valuations by one tower of point
blowups, in the proof that a proper birational morphism onto a regular surface is dominated by
blowups in closed points.

## Main results

* `Scheme.IdealSheafData.isEffectiveCartier_comap_vanishingIdeal_closure_singleton`:
  a closed point pulls back to an effective Cartier divisor on `Spec V` along a morphism that is
  not constant at it.
* `TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower.exists_lift`: a morphism from
  `Spec V` lifts along a regular point tower.
* `IsRegularPointTower.isRegularLocalRing_stalk_and_ringKrullDim_eq_two`:
  closed points of the top over regular surface points of the base are regular surface points.

## References

* [The Stacks Project, Lemma 54.5.3](https://stacks.math.columbia.edu/tag/0BBT).
* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {V : CommRingCat.{u}} [IsDomain V] [IsPrincipalIdealRing V] [IsLocalRing V]
  {X : Scheme.{u}}

/-- **A closed point pulls back to an effective Cartier divisor on `Spec V`.** Let `p` be a closed
point of `X` and `s : Spec V ⟶ X` a morphism from the spectrum of a local principal ideal domain,
for instance a discrete valuation ring. If, when the centre of `s` is `p`, some non-unit of
`𝒪_{X,p}` has nonzero image in `V`, then the reduced point `p` pulls back along `s` to an
effective Cartier divisor. When the centre is not `p`, no point of `Spec V` maps to `p` and the
pullback is the unit ideal. -/
theorem isEffectiveCartier_comap_vanishingIdeal_closure_singleton (s : Spec V ⟶ X) {p : X}
    (hp : IsClosed ({p} : Set X))
    (h : s (closedPoint V) = p → ∃ a : X.presheaf.stalk (s (closedPoint V)),
      ¬ IsUnit a ∧ (Scheme.stalkClosedPointTo s).hom a ≠ 0) :
    ((vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).comap s).IsEffectiveCartier := by
  set P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
  by_cases hsp : s (closedPoint V) = p
  · obtain ⟨a, ha, ha0⟩ := h hsp
    subst hsp
    refine isEffectiveCartier_of_ideal_top_ne_bot _ fun h0 ↦ ha0 ?_
    -- The stalk of the pullback at the closed point would vanish, but it contains the image of
    -- `a`.
    have hst := ((stalkIdeal_comap P s (closedPoint V)).symm.trans
      ((P.comap s).stalkIdeal_eq_map ⟨⊤, isAffineOpen_top _⟩ (closedPoint V) trivial)).trans
        (by rw [h0, Ideal.map_bot])
    rw [stalkIdeal_vanishingIdeal_closure_singleton_self] at hst
    have hmem :=
      Ideal.mem_map_of_mem (s.stalkMap (closedPoint V)).hom ((mem_maximalIdeal a).mpr ha)
    rw [hst, Ideal.mem_bot] at hmem
    simp [Scheme.stalkClosedPointTo, hmem]
  · -- Every point of `Spec V` maps to a generalization of the centre, which is not the closed
    -- point `p`, so the pullback has empty support.
    have hP : P.comap s = ⊤ := by
      refine (support_eq_bot_iff (I := P.comap s)).mp (eq_bot_iff.mpr fun q hq ↦ hsp ?_)
      have hq' : s q ∈ (P.support : Set X) := by
        rw [support_comap] at hq
        exact hq
      rw [coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk, hp.closure_eq,
        Set.mem_singleton_iff] at hq'
      have hspec : s q ⤳ s (closedPoint V) :=
        (IsLocalRing.specializes_closedPoint (R := V) q).map s.continuous
      rw [hq'] at hspec
      exact hspec.mem_closed hp rfl
    rw [hP]
    exact isEffectiveCartier_top _

end AlgebraicGeometry.Scheme.IdealSheafData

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

/-- **Regular surface points along a regular point tower.** Let `T` be a regular point tower over a
locally Noetherian scheme `X`, and `z` a closed point of its top over a point at which `X` is
regular of dimension two. Then the top of `T` is regular of dimension two at `z`. -/
theorem isRegularLocalRing_stalk_and_ringKrullDim_eq_two [IsLocallyNoetherian X]
    (hT : IsRegularPointTower X T) {z : Y} (hz : IsClosed ({z} : Set Y))
    (hreg : IsRegularLocalRing (X.presheaf.stalk (T.toBase z)))
    (hdim : ringKrullDim (X.presheaf.stalk (T.toBase z)) = 2) :
    IsRegularLocalRing (Y.presheaf.stalk z) ∧ ringKrullDim (Y.presheaf.stalk z) = 2 := by
  suffices h : ∀ z : Y, IsClosed ({z} : Set Y) →
      IsRegularLocalRing (X.presheaf.stalk (T.toBase z)) →
        ringKrullDim (X.presheaf.stalk (T.toBase z)) = 2 →
          IsRegularLocalRing (Y.presheaf.stalk z) ∧ ringKrullDim (Y.presheaf.stalk z) = 2 from
    h z hz hreg hdim
  clear hz hreg hdim z
  induction hT with
  | nil =>
    intro z _ hreg hdim
    rw [toBase_nil] at hreg hdim
    exact ⟨hreg, hdim⟩
  | @snoc n Y T _ p hp hregp hdimp ih =>
    intro z hz hreg hdim
    rw [toBase_snoc, Scheme.Hom.comp_apply] at hreg hdim
    have := T.isLocallyNoetherian
    let P := vanishingIdeal (X := Y) ⟨closure {p}, isClosed_closure⟩
    have hz₀ : IsClosed {P.blowupToBase z} := by
      simpa only [Set.image_singleton] using P.blowupToBase.isClosedMap _ hz
    obtain ⟨hreg₀, hdim₀⟩ := ih _ hz₀ hreg hdim
    by_cases hzp : P.blowupToBase z = p
    · exact ⟨Scheme.IdealSheafData.isRegularLocalRing_stalk_blowup_vanishingIdeal_closure_singleton
        hdimp hzp,
        Scheme.IdealSheafData.ringKrullDim_stalk_blowup_vanishingIdeal_eq_two_of_isClosed hdimp hz
          hzp⟩
    -- Away from the blown-up point the blowup is an isomorphism.
    have hz' : P.blowupToBase z ∉ P.support := by
      rwa [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal,
        TopologicalSpace.Closeds.coe_mk, hp.closure_eq, Set.mem_singleton_iff]
    have hiso : P.blowupToBase z ∈ P.blowupToBase.isoLocus :=
      (P.blowupToBase.le_isoLocus_iff (U := P.support.compl)).mpr inferInstance hz'
    have := P.blowupToBase.isIso_stalkMap_of_mem_isoLocus hiso
    let e := (asIso (P.blowupToBase.stalkMap z)).commRingCatIsoToRingEquiv
    exact ⟨.of_ringEquiv e, (ringKrullDim_eq_of_ringEquiv e).symm.trans hdim₀⟩

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
