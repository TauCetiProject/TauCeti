/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Coordinate

/-!
# Density of the real points of the Deligne torus

The real points of the Deligne torus `S` are Zariski dense: a function on `S` vanishing at every
real point is zero. This is the case `ℂ / ℝ` of the density of the rational points of a Weil
restriction of `𝔾ₘ` over an infinite field. So a homomorphism from `S` to a real affine group is
determined by its effect on real points.

## Main results

* `TauCeti.DeligneTorus.ext_realPoint`, `TauCeti.DeligneTorus.eq_zero_of_forall_realPoint_eq_zero`:
  elements of `O(S)` are determined by their values at the real points.
* `TauCeti.DeligneTorus.hom_ext_realPoint`: so are homomorphisms from `S` to a real affine group.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.DeligneTorus

/-- Two elements of `O(S)` with the same value at every real point are equal. -/
theorem ext_realPoint {x y : S} (h : ∀ g : WithConv (S →ₐ[ℝ] ℝ), g.ofConv x = g.ofConv y) :
    x = y :=
  Algebra.WeilRestriction.eq_of_forall_algHom_apply_eq fun g ↦ h (toConv g)

/-- **The real points of the Deligne torus are dense**: an element of `O(S)` vanishing at every
real point is zero. -/
theorem eq_zero_of_forall_realPoint_eq_zero {x : S}
    (h : ∀ g : WithConv (S →ₐ[ℝ] ℝ), g.ofConv x = 0) : x = 0 :=
  ext_realPoint fun g ↦ by rw [h, map_zero]

/-- **A homomorphism from the Deligne torus to a real affine group is determined by its effect on
real points.** -/
theorem hom_ext_realPoint {H : _root_.CommHopfAlgCat.{0} ℝ}
    {h h' : H ⟶ _root_.CommHopfAlgCat.of ℝ S}
    (hh : ∀ s : WithConv (S →ₐ[ℝ] ℝ), BialgHom.mapDomain h.hom s = BialgHom.mapDomain h'.hom s) :
    h = h' :=
  _root_.CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦ ext_realPoint fun s ↦ by
    simpa using congrArg (fun p ↦ p.ofConv x) (hh s)

end TauCeti.DeligneTorus
