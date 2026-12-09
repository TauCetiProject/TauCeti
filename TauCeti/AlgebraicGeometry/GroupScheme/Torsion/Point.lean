/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The universal torsion point of a group scheme

Let `G` be a group object of `Over S`, for instance a group scheme over `S`, not necessarily
commutative, and let `n` be an integer. The scheme-theoretic `n`-torsion `G[n]` is the fibre
product of the `n`-th power map `[n] = 𝟙 ^ n` with the unit section. Its first projection, viewed
as a point of `G` over `S`, is the universal `n`-torsion point: its `n`-th power is the unit.

When `G` is commutative, `[n]` is a homomorphism and `G[n]` is the group-scheme kernel
`TauCeti.GroupScheme.torsion` of `TauCeti/AlgebraicGeometry/GroupScheme/Torsion/Basic.lean`. The
fibre product used here needs no commutativity, which matters for group objects such as
`TauCeti.AlgebraicGeometry.AbelianScheme`, whose bundled structure is a `GrpObj` only.

## Main declarations

* `TauCeti.GroupScheme.torsionPoint G n`: the inclusion of `G[n]` as a point of `G` over `S`.
* `TauCeti.GroupScheme.torsionPoint_left`: its underlying morphism of schemes is the first
  projection of the fibre product.
* `TauCeti.GroupScheme.torsionPoint_zpow`: its `n`-th power is the unit.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} (G : Over S) [GrpObj G]

/-- The inclusion of the scheme-theoretic `n`-torsion `G[n]`, the fibre product of `[n] = 𝟙 ^ n`
with the unit section, as a point of `G` over `S`. -/
noncomputable def torsionPoint (n : ℤ) :
    Over.mk (pullback.snd ((𝟙 G ^ n).left) η[G].left) ⟶ G :=
  Over.homMk (pullback.fst _ _) <| by
    have h₁ := Over.w (𝟙 G ^ n)
    have h₂ := Over.w η[G]
    simp only [Over.tensorUnit_hom] at h₂
    simp only [Over.mk_hom]
    rw [← h₁, ← Category.assoc, pullback.condition, Category.assoc, h₂]
    exact Category.comp_id _

/-- The underlying morphism of schemes of `torsionPoint G n` is the first projection of the fibre
product defining `G[n]`. -/
@[simp]
theorem torsionPoint_left (n : ℤ) :
    (torsionPoint G n).left = pullback.fst ((𝟙 G ^ n).left) η[G].left :=
  Over.homMk_left _ _

/-- The universal `n`-torsion point is `n`-torsion. -/
theorem torsionPoint_zpow (n : ℤ) : torsionPoint G n ^ n = 1 := by
  rw [← Category.comp_id (torsionPoint G n), ← GrpObj.comp_zpow, Hom.one_def]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, torsionPoint_left, Over.toUnit_left, Over.mk_hom]
  exact pullback.condition

end TauCeti.GroupScheme
