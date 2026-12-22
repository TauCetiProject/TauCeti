/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pullback

/-!
# Finiteness of endomorphisms of monoid objects from ample pullbacks

Let `G` be a monoid object of `Over S`, for instance a group scheme, `c` a line-bundle class on
`G` and `f : G ⟶ G` a proper endomorphism. Every endomorphism fixes the constant map `1 : G ⟶ G`
through the unit section, so `f^* (1^* c) = 1^* c`. Hence if `f^* c = a · (1^* c) ^ m` for an
ample class `a`, the twisted class `c · (1^* c) ^ (-m)` pulls back to `a`, and `f` is finite
(`AlgebraicGeometry.Scheme.Hom.isFinite_of_isAmple_pullback`). This is the common step of the
finiteness of `[n]` for classes with trivial cube class and for classes with the parallelogram
law, where `f^* c` is computed only up to a power of `1^* c`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.isFinite_of_pullback_eq_mul_pullback_one_zpow`: a
  proper endomorphism `f` with `f^* c = a · (1^* c) ^ m`, `a` ample, is finite.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {S : Scheme.{u}} {G : Over S} [MonObj G] {c : LineBundleClass G.left}

/-- **Endomorphisms with an ample pullback up to the unit section are finite.** Let `f : G ⟶ G`
be a proper endomorphism and `1 : G ⟶ G` the constant map through the unit section. If
`f^* c = a · (1^* c) ^ m` for an ample class `a` and an integer `m`, then `f` is finite: since
`f` fixes `1`, the class `c · (1^* c) ^ (-m)` pulls back to `a`. -/
theorem isFinite_of_pullback_eq_mul_pullback_one_zpow (f : G ⟶ G) [IsProper f.left]
    {a : LineBundleClass G.left} (ha : a.IsAmple) {m : ℤ}
    (h : pullback f.left c = a * pullback (1 : G ⟶ G).left c ^ m) : IsFinite f.left := by
  have hfix : pullback f.left (pullback (1 : G ⟶ G).left c) = pullback (1 : G ⟶ G).left c := by
    rw [pullback_comp, ← Over.comp_left, MonObj.comp_one]
  refine Scheme.Hom.isFinite_of_isAmple_pullback _
    (L := c * pullback (1 : G ⟶ G).left c ^ (-m)) ?_
  rw [pullback_mul, pullback_zpow, hfix, h, _root_.mul_assoc, ← zpow_add, add_neg_cancel,
    zpow_zero, _root_.mul_one]
  exact ha

end TauCeti.AlgebraicGeometry.LineBundleClass
