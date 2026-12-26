/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pullback

/-!
# Finiteness of morphisms to monoid objects from ample pullbacks

Let `G` be a monoid object of `Over S`, for instance a group scheme, `c` a line-bundle class on
`G` and `f : T ⟶ G` a proper morphism over `S`. Composing with the constant map `1 : G ⟶ G`
through the unit section gives the constant map `1 : T ⟶ G`, so `f^* (1^* c) = 1^* c`. Hence if
`f^* c = a · (1^* c) ^ m` for an ample class `a` on `T`, the twisted class `c · (1^* c) ^ (-m)`
pulls back to `a`, and `f` is finite
(`AlgebraicGeometry.Scheme.Hom.isFinite_of_isAmple_pullback`). This is the common step of the
finiteness of `[n]` for classes with trivial cube class and for classes with the parallelogram
law, where `f^* c` is computed only up to a power of `1^* c`.

## Main results

* `CategoryTheory.Over.Hom.isFinite_of_pullback_eq_mul_pullback_one_zpow`: a proper morphism
  `f : T ⟶ G` with `f^* c = a · (1^* c) ^ m`, `a` ample, is finite.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Over.Hom

universe u

variable {S : Scheme.{u}} {T G : Over S} [MonObj G] {c : LineBundleClass G.left}

/-- **Morphisms with an ample pullback up to the unit section are finite.** Let `f : T ⟶ G` be a
proper morphism over `S` to a monoid object and `1 : T ⟶ G` the constant map through the unit
section. If `f^* c = a · (1^* c) ^ m` for an ample class `a` on `T` and an integer `m`, then `f`
is finite: since `f ≫ 1 = 1`, the class `c · (1^* c) ^ (-m)` pulls back to `a`. -/
theorem isFinite_of_pullback_eq_mul_pullback_one_zpow (f : T ⟶ G) [IsProper f.left]
    {a : LineBundleClass T.left} (ha : a.IsAmple) {m : ℤ}
    (h : LineBundleClass.pullback f.left c =
      a * LineBundleClass.pullback (1 : T ⟶ G).left c ^ m) : IsFinite f.left := by
  have hfix : LineBundleClass.pullback f.left (LineBundleClass.pullback (1 : G ⟶ G).left c) =
      LineBundleClass.pullback (1 : T ⟶ G).left c := by
    rw [LineBundleClass.pullback_comp, ← Over.comp_left, MonObj.comp_one]
  refine Scheme.Hom.isFinite_of_isAmple_pullback _
    (L := c * LineBundleClass.pullback (1 : G ⟶ G).left c ^ (-m)) ?_
  rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_zpow, hfix, h, _root_.mul_assoc,
    ← zpow_add, add_neg_cancel, zpow_zero, _root_.mul_one]
  exact ha

end CategoryTheory.Over.Hom
