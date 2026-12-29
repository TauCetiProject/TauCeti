/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.Algebra.Category.AlgCat.Limits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits

/-!
# The forgetful functors from commutative algebras preserve limits

The forgetful functor `CommAlgCat k ⥤ CommRingCat` is, up to natural isomorphism, the forgetful
functor from commutative rings under `k` (`TauCeti.CommAlgCat.underForgetIsoForget₂`), which
preserves limits. Hence so do the forgetful functors from commutative algebras to commutative rings
and to algebras.

## Main results

* `TauCeti.CommAlgCat.preservesLimits_forget₂CommRingCat`: the forgetful functor to commutative
  rings preserves limits.
* `TauCeti.CommAlgCat.preservesLimits_forget₂AlgCat`: the forgetful functor to algebras preserves
  limits.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.CommAlgCat

variable (k : Type u) [CommRing k]

/-- The forgetful functor from commutative `k`-algebras to commutative rings preserves limits. -/
instance preservesLimits_forget₂CommRingCat :
    PreservesLimits (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u}) :=
  preservesLimits_of_natIso (underForgetIsoForget₂ k)

/-- The forgetful functor from commutative `k`-algebras to `k`-algebras preserves limits. -/
instance preservesLimits_forget₂AlgCat :
    PreservesLimits (forget₂ (_root_.CommAlgCat.{u} k) (AlgCat.{u} k)) := by
  -- the algebra and the ring of a commutative algebra have the same underlying set by definition
  have : PreservesLimits (forget₂ (_root_.CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget (AlgCat.{u} k)) :=
    inferInstanceAs (PreservesLimits
      (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u} ⋙ forget CommRingCat.{u}))
  have : ReflectsLimits (forget (AlgCat.{u} k)) := reflectsLimits_of_reflectsIsomorphisms
  exact preservesLimits_of_reflects_of_preserves _ (forget (AlgCat.{u} k))

end TauCeti.CommAlgCat
