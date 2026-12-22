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
* `TauCeti.GroupScheme.torsionPointLift`, `TauCeti.GroupScheme.torsionPointLift_torsionPoint`: the
  universal property, a point `x` of `G` with `x ^ n = 1` factors through `G[n]`.
* `TauCeti.GroupScheme.torsionPoint_hom_ext`: the factorization is unique, so `torsionPoint G n`
  is a monomorphism.
* `TauCeti.GroupScheme.exists_comp_torsionPoint_iff`: a point of `G` factors through `G[n]` if
  and only if it is killed by `n`.
* `TauCeti.GroupScheme.isPullback_torsionPoint`: `G[n]` is the fibre of `[n]` over the unit
  section, as a pullback square in `Over S`.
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
@[simp]
theorem torsionPoint_zpow (n : ℤ) : torsionPoint G n ^ n = 1 := by
  rw [← Category.comp_id (torsionPoint G n), ← GrpObj.comp_zpow, Hom.one_def]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, torsionPoint_left, Over.toUnit_left, Over.mk_hom]
  exact pullback.condition

/-- Two points of `G[n]` agree if their images in `G` do. -/
theorem torsionPoint_hom_ext {n : ℤ} {Z : Over S}
    {y y' : Z ⟶ Over.mk (pullback.snd ((𝟙 G ^ n).left) η[G].left)}
    (h : y ≫ torsionPoint G n = y' ≫ torsionPoint G n) : y = y' := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simpa only [Over.comp_left, torsionPoint_left] using congrArg CommaMorphism.left h
  · have hy := Over.w y
    have hy' := Over.w y'
    simp only [Over.mk_hom] at hy hy'
    rw [hy, hy']

/-- The inclusion of `G[n]` into `G` is a monomorphism. -/
instance mono_torsionPoint (n : ℤ) : Mono (torsionPoint G n) :=
  ⟨fun _ _ h ↦ torsionPoint_hom_ext G h⟩

variable {G} {n : ℤ} {Z : Over S}

/-- The point of `G[n]` given by a point `x` of `G` killed by `n`. -/
noncomputable def torsionPointLift (x : Z ⟶ G) (hx : x ^ n = 1) :
    Z ⟶ Over.mk (pullback.snd ((𝟙 G ^ n).left) η[G].left) :=
  Over.homMk (pullback.lift x.left Z.hom <| by
    have h : x ≫ 𝟙 G ^ n = toUnit Z ≫ η[G] := by
      rw [GrpObj.comp_zpow, Category.comp_id, hx, Hom.one_def]
    simpa only [Over.comp_left, Over.toUnit_left] using congrArg CommaMorphism.left h) <| by
    simp only [Over.mk_hom]
    exact pullback.lift_snd _ _ _

/-- The point `torsionPointLift x hx` of `G[n]` maps to `x` in `G`. -/
@[reassoc (attr := simp)]
theorem torsionPointLift_torsionPoint (x : Z ⟶ G) (hx : x ^ n = 1) :
    torsionPointLift x hx ≫ torsionPoint G n = x := by
  apply Over.OverMorphism.ext
  simp only [torsionPointLift, Over.comp_left, Over.homMk_left, torsionPoint_left]
  exact pullback.lift_fst _ _ _

/-- **The points of `G[n]`.** A point of `G` factors through `G[n]` if and only if it is killed
by `n`. -/
theorem exists_comp_torsionPoint_iff (x : Z ⟶ G) :
    (∃ y, y ≫ torsionPoint G n = x) ↔ x ^ n = 1 := by
  refine ⟨?_, fun hx ↦ ⟨torsionPointLift x hx, torsionPointLift_torsionPoint x hx⟩⟩
  rintro ⟨y, rfl⟩
  rw [← GrpObj.comp_zpow, torsionPoint_zpow, comp_one]

variable (G n) in
/-- **`G[n]` is the fibre of the `n`-th power map over the unit section**, as a pullback square
in `Over S`. -/
theorem isPullback_torsionPoint :
    IsPullback (torsionPoint G n) (toUnit _) (𝟙 G ^ n) η[G] := by
  have hw : torsionPoint G n ≫ 𝟙 G ^ n = toUnit _ ≫ η[G] := by
    rw [GrpObj.comp_zpow, Category.comp_id, torsionPoint_zpow, Hom.one_def]
  have hx (s : PullbackCone (𝟙 G ^ n) η[G]) : s.fst ^ n = 1 := by
    rw [← Category.comp_id s.fst, ← GrpObj.comp_zpow, s.condition, Hom.one_def,
      toUnit_unique s.snd (toUnit _)]
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s ↦ torsionPointLift s.fst (hx s)) (fun s ↦ torsionPointLift_torsionPoint _ _)
    (fun _ ↦ toUnit_unique _ _) (fun s m h _ ↦ torsionPoint_hom_ext G
      (by rw [h, torsionPointLift_torsionPoint])))

end TauCeti.GroupScheme
