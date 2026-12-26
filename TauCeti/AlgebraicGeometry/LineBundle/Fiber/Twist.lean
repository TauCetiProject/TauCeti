/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.Composition
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Restriction of base twists to residue fibres

A line bundle pulled back from the base restricts to a trivial class on each residue fibre.
Consequently twisting by such a bundle preserves the isomorphism class of the restricted
underlying module.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

/-- Pullback of a class from the base to a residue fibre is trivial because it factors through
the spectrum of the residue field. -/
theorem LineBundleClass.pullback_fiberι_pullback {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    (N : LineBundleClass S) :
    pullback (f.fiberι s) (pullback f N) = 1 := by
  have := subsingleton_spec_of_isLocalRing (S.residueField s)
  rw [pullback_comp, f.fiber_fac s, ← pullback_comp]
  exact (congrArg _ (Subsingleton.elim _ 1)).trans (pullback_one _)

/-- Line bundles whose classes differ by a twist pulled back from the base have isomorphic
underlying modules on each residue fibre. -/
theorem InvertibleSheaf.nonempty_iso_on_fiber_of_mk_eq_mul_pullback {X S : Scheme.{u}}
    {f : X ⟶ S} {L M : InvertibleSheaf X} {N : LineBundleClass S}
    (h : LineBundleClass.mk L = LineBundleClass.mk M * LineBundleClass.pullback f N) (s : S) :
    Nonempty (((Scheme.Modules.pullback (f.fiberι s)).obj L.obj) ≅
      ((Scheme.Modules.pullback (f.fiberι s)).obj M.obj)) := by
  have hs : LineBundleClass.mk ((pullback (f.fiberι s)).obj L) =
      LineBundleClass.mk ((pullback (f.fiberι s)).obj M) := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, h,
      LineBundleClass.pullback_mul, LineBundleClass.pullback_fiberι_pullback, mul_one]
  simpa only [pullback_obj_obj] using LineBundleClass.mk_eq_mk_iff.mp hs

end TauCeti.AlgebraicGeometry
