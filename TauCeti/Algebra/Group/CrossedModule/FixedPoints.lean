/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.CrossedModule.Braiding
public import TauCeti.Algebra.Group.End
public import TauCeti.GroupTheory.GroupAction.FixedPoints

/-!
# The crossed module of fixed points

Let a monoid `G` act compatibly on a crossed module `M : T → H`. The boundary and the action of
`H` on `T` are `G`-equivariant, so they restrict to the fixed points: `∂` maps `Tᴳ` into `Hᴳ`, and
`Hᴳ` acts on `Tᴳ`. This gives the **crossed module of fixed points** `Mᴳ : Tᴳ → Hᴳ`, with the
inclusion `Mᴳ → M` a morphism of crossed modules.

For a normal subgroup `N` of a group `G`, the quotient `G ⧸ N` acts on `Mᴺ` compatibly with its
structure, and the inclusion `Mᴺ → M` is equivariant along the projection `G → G ⧸ N` (by
`TauCeti.quotient_smul_fixedPoints_subgroup`). This is
the coefficient crossed module of inflation, `H^i(G ⧸ N, Tᴺ → Hᴺ) → H^i(G, T → H)`. Restriction to
a subgroup `S` of `G` uses the restricted action of `S` on `M`, which is again compatible.

A `G`-equivariant braiding of `M` restricts to a braiding of `Mᴳ`, symmetric when the original one
is; for `N` normal, the restriction to `Mᴺ` is equivariant for `G ⧸ N`.

## Main definitions

* `TauCeti.CrossedModule.fixedPoints G M`: the crossed module `Tᴳ → Hᴳ`.
* `TauCeti.CrossedModule.fixedPointsHom G M`: the inclusion `Mᴳ → M`.
* `TauCeti.CrossedModule.Braiding.fixedPoints`: the restriction of an equivariant braiding to
  `Mᴳ`.

## Main results

* `TauCeti.CrossedModule.isEquivariant_quotient_fixedPoints`: for `N` normal in `G`, the action of
  `G ⧸ N` on `Mᴺ` is compatible.
* `TauCeti.CrossedModule.isEquivariant_subgroup`: the action of a subgroup of `G` on `M` is
  compatible.

## References

* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
  §1.1–1.2.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
-/

public section

namespace TauCeti

namespace CrossedModule

variable {T H : Type*} [Group T] [Group H]

section FixedPoints

variable (G : Type*) [Monoid G] [MulDistribMulAction G T] [MulDistribMulAction G H]
  (M : CrossedModule T H) [M.IsEquivariant G]

/-- The **crossed module of fixed points** `Mᴳ : Tᴳ → Hᴳ` of a crossed module `M : T → H` with a
compatible action of `G`: the restriction of the boundary to the fixed points of `T`, with the
fixed points of `H` acting on those of `T`. -/
def fixedPoints : CrossedModule (FixedPoints.subgroup G T) (FixedPoints.subgroup G H) where
  boundary := (M.boundary.comp (FixedPoints.subgroup G T).subtype).codRestrict _ fun t ↦
    (FixedPoints.mem_subgroup G H _).mpr fun g ↦ by
      simp [← IsEquivariant.boundary_smul, (FixedPoints.mem_subgroup G T t).mp t.prop g]
  act := (M.act.comp (FixedPoints.subgroup G H).subtype).restrictMulAut _ fun h t ht ↦
    (FixedPoints.mem_subgroup G T _).mpr fun g ↦ by
      simp [(FixedPoints.mem_subgroup G H h).mp h.prop g, (FixedPoints.mem_subgroup G T t).mp ht g]
  boundary_act h t := Subtype.ext (by simp)
  act_boundary s t := Subtype.ext (by simp)

@[simp]
theorem coe_fixedPoints_boundary_apply (t : FixedPoints.subgroup G T) :
    ((fixedPoints G M).boundary t : H) = M.boundary t :=
  (rfl)

@[simp]
theorem coe_fixedPoints_act_apply (h : FixedPoints.subgroup G H) (t : FixedPoints.subgroup G T) :
    ((fixedPoints G M).act h t : T) = M.act h t :=
  MonoidHom.restrictMulAut_apply_coe _ _ _ h t

/-- The inclusion `Mᴳ → M` of the crossed module of fixed points. -/
def fixedPointsHom : (fixedPoints G M).Hom M where
  left := (FixedPoints.subgroup G T).subtype
  right := (FixedPoints.subgroup G H).subtype
  boundary_left _ := (rfl)
  left_act h t := coe_fixedPoints_act_apply G M h t

@[simp]
theorem fixedPointsHom_left : (fixedPointsHom G M).left = (FixedPoints.subgroup G T).subtype :=
  (rfl)

@[simp]
theorem fixedPointsHom_right : (fixedPointsHom G M).right = (FixedPoints.subgroup G H).subtype :=
  (rfl)

namespace Braiding

variable {M} (B : M.Braiding) [B.IsEquivariant G]

/-- The restriction of a `G`-equivariant braiding of `M` to the crossed module of fixed points
`Mᴳ`: the braiding of two fixed points is fixed. -/
def fixedPoints : (CrossedModule.fixedPoints G M).Braiding where
  toFun x y := ⟨B x y, (FixedPoints.mem_subgroup G T _).mpr fun g ↦ by
    simp [(FixedPoints.mem_subgroup G H x).mp x.prop g,
      (FixedPoints.mem_subgroup G H y).mp y.prop g]⟩
  boundary_toFun x y := Subtype.ext (by simp)
  toFun_boundary_left a y := Subtype.ext (by simp)
  toFun_boundary_right x b := Subtype.ext (by simp)
  toFun_mul_right x y z := Subtype.ext (by simp [B.apply_mul_right])
  toFun_mul_left x y z := Subtype.ext (by simp [B.apply_mul_left])

@[simp]
theorem coe_fixedPoints_apply (x y : FixedPoints.subgroup G H) :
    (B.fixedPoints G x y : T) = B x y :=
  (rfl)

/-- The restriction of a symmetric braiding to the fixed points is symmetric. -/
instance isSymmetric_fixedPoints [B.IsSymmetric] : (B.fixedPoints G).IsSymmetric where
  apply_mul_apply_swap x y := Subtype.ext (by simp)

end Braiding

end FixedPoints

section Subgroup

variable {G : Type*} [Group G] [MulDistribMulAction G T] [MulDistribMulAction G H]
  (M : CrossedModule T H) [M.IsEquivariant G] (S : Subgroup G)

/-- The action of a subgroup `S` of `G` on a crossed module with a compatible action of `G` is
compatible. -/
instance isEquivariant_subgroup : M.IsEquivariant S where
  boundary_smul s t := by simp [Subgroup.smul_def]
  smul_act s h t := by simp [Subgroup.smul_def]

/-- The restriction to a subgroup of `G` of the action on a `G`-equivariant braiding is
equivariant. -/
instance Braiding.isEquivariant_subgroup {M : CrossedModule T H} (B : M.Braiding)
    [B.IsEquivariant G] : B.IsEquivariant S where
  smul_apply s x y := by simp [Subgroup.smul_def]

end Subgroup

section Quotient

variable {G : Type*} [Group G] [MulDistribMulAction G T] [MulDistribMulAction G H]
  (M : CrossedModule T H) [M.IsEquivariant G] (N : Subgroup G) [N.Normal]

/-- For a normal subgroup `N` of `G`, the action of `G ⧸ N` on the crossed module of fixed points
`Mᴺ` is compatible with its structure. -/
instance isEquivariant_quotient_fixedPoints : (fixedPoints N M).IsEquivariant (G ⧸ N) where
  boundary_smul q t := by
    induction q using QuotientGroup.induction_on with | H g =>
    exact Subtype.ext (by simp)
  smul_act q h t := by
    induction q using QuotientGroup.induction_on with | H g =>
    exact Subtype.ext (by simp)

/-- For a normal subgroup `N` of `G`, the restriction to `Mᴺ` of a `G`-equivariant braiding is
equivariant for `G ⧸ N`. -/
instance Braiding.isEquivariant_quotient_fixedPoints {M : CrossedModule T H} [M.IsEquivariant G]
    (B : M.Braiding) [B.IsEquivariant G] : (B.fixedPoints N).IsEquivariant (G ⧸ N) where
  smul_apply q x y := by
    induction q using QuotientGroup.induction_on with | H g =>
    exact Subtype.ext (by simp)

end Quotient

end CrossedModule

end TauCeti
