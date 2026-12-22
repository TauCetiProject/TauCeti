/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw
import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pullback

/-!
# Integer multiplication is finite on a proper group scheme with an ample parallelogram class

Let `G` be a group object of `Over S` and `c` a line-bundle class on `G` with the parallelogram law.
Pullback along the `n`-th power map `[n] = 𝟙 G ^ n` is `c ^ (n ^ 2) · (1^* c) ^ (1 - n ^ 2)`, where
`1 : G ⟶ G` is the constant map through the unit section
(`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pullback_zpow_point`). Since `[n]`
fixes `1`, the class `c · (1^* c) ^ (n ^ 2 - 1)` pulls back to `c ^ (n ^ 2)`, which is ample for
an ample `c` and `n ≠ 0`. A proper morphism along which some class pulls back to an ample class is
finite (`AlgebraicGeometry.Scheme.Hom.isFinite_of_isAmple_pullback`), so `[n]` is finite when the
structure morphism of `G` is proper. No condition is put on the characteristic of the base.

This is the parallelogram-law counterpart of
`TauCeti.AlgebraicGeometry.LineBundleClass.isFinite_zpow_id_left_of_isAmple`, which assumes a
trivial cube class instead.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.isFinite_zpow_id_left_of_isAmple`:
  on a proper group scheme carrying an ample class with the parallelogram law, `[n]` is finite for
  every `n ≠ 0`.

## References

* [Stacks Project, Tag 0BFG](https://stacks.math.columbia.edu/tag/0BFG): multiplication by a
  nonzero integer on an abelian variety is finite because it pulls back an ample symmetric line
  bundle `L` to `L^{n²}`.
* Adapted from the finiteness step of `New.ThetaObject.isIsogeny_smul_id` in
  `src/Lib/Shimura/HeckeTower/Model.lean` of leanprover-community/riemann-hypothesis
  (<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0),
  which uses `New.Variety.locallyQuasiFinite_of_pull_picClass`.
-/

public section

open CategoryTheory

open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw

open _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {c : LineBundleClass G.left}

/-- **Integer multiplication is finite on a proper group scheme with an ample class with the
parallelogram law.** If the structure morphism of `G` is proper and `G` carries an ample class with
the parallelogram law, then the `n`-th power map `[n] = 𝟙 G ^ n` is finite for every `n ≠ 0`. -/
theorem isFinite_zpow_id_left_of_isAmple [IsProper G.hom] (hc : ParallelogramLaw c)
    (hample : c.IsAmple) {n : ℤ} (hn : n ≠ 0) : IsFinite (𝟙 G ^ n).left := by
  -- `[n]` fixes the constant map `1`, so twisting `c` by a power of `1^* c` cancels the factor
  -- `(1^* c) ^ (1 - n ^ 2)` of `[n]^* c`.
  have hfix : pullback (𝟙 G ^ n).left (pullback (1 : G ⟶ G).left c) = pullback (1 : G ⟶ G).left c :=
    by rw [pullback_comp, ← Over.comp_left, MonObj.comp_one]
  refine Scheme.Hom.isFinite_of_isAmple_pullback _
    (L := c * pullback (1 : G ⟶ G).left c ^ (n ^ 2 - 1)) ?_
  rw [pullback_mul, pullback_zpow, hfix, hc.pullback_zpow_point (𝟙 G) n, Over.id_left, pullback_id,
    _root_.mul_assoc, ← zpow_add, show 1 - n ^ 2 + (n ^ 2 - 1) = 0 by ring, zpow_zero,
    _root_.mul_one, ← Int.natAbs_sq, ← Nat.cast_pow, zpow_natCast]
  exact hample.pow (pow_pos (Int.natAbs_pos.mpr hn) 2)

end TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw
