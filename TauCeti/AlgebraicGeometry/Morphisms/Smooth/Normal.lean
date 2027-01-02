/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.RingTheory.Smooth.Normal

/-!
# Schemes smooth over a normal scheme are normal

A scheme smooth over a normal scheme is normal (Stacks, Lemma 10.163.9 (033C)). The case of rings
is `RingHom.Smooth.forall_isDomain_and_isIntegrallyClosed`.

## Main results

* `TauCeti.AlgebraicGeometry.IsNormalScheme.of_smooth`: a scheme smooth over a normal scheme is
  normal.
* `AlgebraicGeometry.Scheme.Hom.isDomain_and_isIntegrallyClosed_stalk_of_mem_smoothLocus`: the
  statement at one point, for a morphism locally of finite presentation.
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
  exact hf.smooth.forall_isDomain_and_isIntegrallyClosed <|
    (isNormalScheme_Spec_iff_forall_localization _).mp <|
      isNormalScheme_iff_forall_affineOpens.mp ‹_› ⟨U, hU⟩

end TauCeti.AlgebraicGeometry.IsNormalScheme

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Limits TauCeti.AlgebraicGeometry

/-- **A scheme is normal at a point where it is smooth over a normal point.** If `f : X ⟶ Y` is
smooth at `x` and the local ring of `Y` at `f x` is an integrally closed domain, then so is the
local ring of `X` at `x`. -/
theorem isDomain_and_isIntegrallyClosed_stalk_of_mem_smoothLocus {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] {x : X} (hx : x ∈ f.smoothLocus)
    (hY : IsDomain (Y.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (Y.presheaf.stalk (f x))) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨_, _⟩ := hY
  -- the base change of the smooth locus to the local ring of `Y` at `f x` has the same local rings
  let g := f.smoothLocus.ι ≫ f
  let i := Y.fromSpecStalk (f x)
  have : Smooth g := f.smooth_smoothLocus_ι_comp
  have : IsNormalScheme (pullback g i) := .of_smooth (pullback.snd g i)
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := i) ⟨x, hx⟩
    (IsLocalRing.closedPoint _) (Y.fromSpecStalk_closedPoint).symm
  let q := pullback.fst g i ≫ f.smoothLocus.ι
  have hq : q p = x := by rw [Scheme.Hom.comp_apply, hp, Scheme.Opens.ι_apply]
  have := q.isIso_stalkMap_of_flat_of_surjectiveOnStalks p
  let e := (asIso (q.stalkMap p)).commRingCatIsoToRingEquiv
  rw [← hq]
  exact ⟨e.toMulEquiv.isDomain _, .of_equiv e.symm⟩

end AlgebraicGeometry.Scheme.Hom
