/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Negative
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Points
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor

/-!
# The big cell of the loop Grassmannian

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, and let
`Gr_G = LG/L⁺G` be its loop Grassmannian. The strictly negative loops `L⁻⁻G` meet the positive loops
only in the identity, so the map `L⁻⁻G ⟶ Gr_G` sending a loop to its class is injective on points.
Its image is the **big cell**, which contains the base point. A loop `x` over `k` moves it to a
translate that contains the point `[x]`, the image of the orbit map `g ↦ g • [x]` on the conjugate
group `x L⁻⁻G x⁻¹`. If the big cell is open, as for `GL_n` and `SL_n`, then it is a neighbourhood of
the base point and its translate is a neighbourhood of `[x]`. For `x = t^λ`, where `λ` is a
cocharacter of `G`, the orbit map is then the chart of `Gr_G` around the point `t^λ`.

This file defines the big cell and its translates, as subfunctors on all commutative `k`-algebras,
and the maps onto them. It proves that these maps are injective, for every affine group `G`, and
that they are all open immersions as soon as the big cell is an open subfunctor. That the big cell
is open is proved over every commutative ring for `GL_n` in
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.GeneralLinear` and for `SL_n` in
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.SpecialLinear`. It is not open for
every affine group: for an infinite product of copies of `𝔾ₘ`, it is the locus where the degrees of
all components vanish, an infinite intersection of open subfunctors that is not open.

## Main definitions

* `TauCeti.HopfAlgebra.negativeLoopSubfunctor k H`: the subfunctor `L⁻⁻G` of the loop group.
* `TauCeti.HopfAlgebra.loopGrassmannianBigCellMap k H`: the map `L⁻⁻G ⟶ Gr_G`.
* `TauCeti.HopfAlgebra.loopGrassmannianBigCell k H`: its image, the big cell.
* `TauCeti.HopfAlgebra.conjNegativeLoopSubfunctor x`: the conjugate `x L⁻⁻G x⁻¹`.
* `TauCeti.HopfAlgebra.loopGrassmannianBigCellMapAt x`: the orbit map `x L⁻⁻G x⁻¹ ⟶ Gr_G`,
  `g ↦ g • [x]`.
* `TauCeti.HopfAlgebra.loopGrassmannianBigCellAt x`: the translate of the big cell by `x`.

## Main results

* `TauCeti.HopfAlgebra.loopGrassmannianBigCellMap_app_injective` and
  `TauCeti.HopfAlgebra.loopGrassmannianBigCellMapAt_app_injective`: the two maps are injective.
* `TauCeti.HopfAlgebra.range_loopGrassmannianBigCellMap`: the image of `L⁻⁻G ⟶ Gr_G` is the big
  cell.
* `TauCeti.HopfAlgebra.range_loopGrassmannianBigCellMapAt`: the image of the orbit map at `[x]` is
  the translate of the big cell by `x`.
* `TauCeti.HopfAlgebra.isOpenImmersion_loopGrassmannianBigCellMap_iff`: the map `L⁻⁻G ⟶ Gr_G` is an
  open immersion exactly when the big cell is open.
* `TauCeti.HopfAlgebra.isOpenImmersion_loopGrassmannianBigCellMapAt`: if the big cell is open, then
  the orbit map at `[x]` is an open immersion.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §2.3,
  Lemma 2.3.5.
* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, §4.1.7, for the chart at `t^λ`.
-/

public section

open CategoryTheory Opposite TauCeti TauCeti.HopfAlgebra TauCeti.FunctorOfPoints WithConv Coalgebra
open scoped LaurentPolynomial LaurentSeries

universe u v

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

noncomputable section

variable (k : Type u) [CommRing k] (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

/-- The strictly negative loops, as a subfunctor of the loop group. -/
def negativeLoopSubfunctor :
    Subfunctor (((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙ forget GrpCat) ⋙
      uliftFunctor.{u + 1}) where
  obj A := {g | g.down ∈ negativeLoopSubgroup k H A.unop.unop}
  map f _ hg := loopGroup_map_mem_negativeLoopSubgroup f.unop.unop hg

variable {k H} in
/-- A point of `L⁻⁻G` over `A` is a strictly negative loop over `A`. -/
@[simp]
theorem mem_negativeLoopSubfunctor_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {g : (loopGroup k H).obj A.unop.unop} :
    dsimp% ULift.up g ∈ (negativeLoopSubfunctor k H).obj A ↔
      g ∈ negativeLoopSubgroup k H A.unop.unop :=
  Iff.rfl

/-- The map `L⁻⁻G ⟶ Gr_G` sending a strictly negative loop to its class. -/
def loopGrassmannianBigCellMap :
    (negativeLoopSubfunctor k H).toFunctor ⟶ (loopGrassmannian k H).obj :=
  (negativeLoopSubfunctor k H).ι ≫ loopGrassmannianProjection k H

/-- The **big cell** of the loop Grassmannian: the classes of the strictly negative loops, that is,
the image of `L⁻⁻G ⟶ Gr_G`. -/
def loopGrassmannianBigCell : Subfunctor (loopGrassmannian k H).obj :=
  Subfunctor.range (loopGrassmannianBigCellMap k H)

/-- The image of `L⁻⁻G ⟶ Gr_G` is the big cell. -/
@[simp]
theorem range_loopGrassmannianBigCellMap :
    Subfunctor.range (loopGrassmannianBigCellMap k H) = loopGrassmannianBigCell k H :=
  (rfl)

variable {k H}

/-- The map `L⁻⁻G ⟶ Gr_G` sends a strictly negative loop to its class. -/
@[simp]
theorem loopGrassmannianBigCellMap_app {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {g : (loopGroup k H).obj A.unop.unop}
    (hg : ULift.up g ∈ (negativeLoopSubfunctor k H).obj A) :
    dsimp% (loopGrassmannianBigCellMap k H).app A ⟨ULift.up g, hg⟩ =
      (loopGrassmannianProjection k H).app A (ULift.up g) :=
  (rfl)

/-- A point of the loop Grassmannian over `A` lies in the big cell exactly when it is the class of a
strictly negative loop over `A`. No covering of `A` is needed. -/
theorem mem_loopGrassmannianBigCell_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {z : (loopGrassmannian k H).obj.obj A} :
    z ∈ (loopGrassmannianBigCell k H).obj A ↔ ∃ g : (loopGroup k H).obj A.unop.unop,
      g ∈ negativeLoopSubgroup k H A.unop.unop ∧
        (loopGrassmannianProjection k H).app A (ULift.up g) = z := by
  rw [← range_loopGrassmannianBigCellMap]
  constructor
  · rintro ⟨⟨⟨g⟩, hg⟩, rfl⟩
    exact ⟨g, mem_negativeLoopSubfunctor_iff.1 hg, (loopGrassmannianBigCellMap_app hg).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨_, mem_negativeLoopSubfunctor_iff.2 hg⟩, loopGrassmannianBigCellMap_app _⟩

/-- Strictly negative loops with the same class in the loop Grassmannian are equal. -/
theorem loopGrassmannianProjection_app_eq_iff_of_mem_negativeLoopSubgroup
    {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} {g g' : (loopGroup k H).obj A.unop.unop}
    (hg : g ∈ negativeLoopSubgroup k H A.unop.unop)
    (hg' : g' ∈ negativeLoopSubgroup k H A.unop.unop) :
    (loopGrassmannianProjection k H).app A (ULift.up g) =
      (loopGrassmannianProjection k H).app A (ULift.up g') ↔ g = g' :=
  (loopGrassmannianProjection_app_eq_iff k H A g g').trans
    (inv_mul_mem_range_positiveLoopToLoop_iff_of_mem_negativeLoopSubgroup hg hg')

/-- The map `L⁻⁻G ⟶ Gr_G` is injective on points over every commutative algebra. -/
theorem loopGrassmannianBigCellMap_app_injective (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    Function.Injective ((loopGrassmannianBigCellMap k H).app A) := by
  rintro ⟨⟨g⟩, hg⟩ ⟨⟨g'⟩, hg'⟩ h
  rw [loopGrassmannianBigCellMap_app, loopGrassmannianBigCellMap_app,
    loopGrassmannianProjection_app_eq_iff_of_mem_negativeLoopSubgroup hg hg'] at h
  exact Subtype.ext (ULift.ext h)

/-- The map `L⁻⁻G ⟶ Gr_G` is an open immersion exactly when the big cell is an open subfunctor. -/
theorem isOpenImmersion_loopGrassmannianBigCellMap_iff :
    IsOpenImmersion (loopGrassmannianBigCellMap k H) ↔
      IsOpenSubfunctor (loopGrassmannianBigCell k H) := by
  rw [← range_loopGrassmannianBigCellMap]
  exact ⟨fun h ↦ h.isOpenSubfunctor_range, fun h ↦ ⟨loopGrassmannianBigCellMap_app_injective, h⟩⟩

/-- The base point lies in the big cell. -/
@[simp]
theorem loopGrassmannianBasePoint_mem_loopGrassmannianBigCell (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    loopGrassmannianBasePoint k H A ∈ (loopGrassmannianBigCell k H).obj A :=
  mem_loopGrassmannianBigCell_iff.2 ⟨1, one_mem _, loopGrassmannianProjection_app_one k H A⟩

section Translate

-- In this section loops over `A` are points `WithConv (H →ₐ[k] A⸨X⸩)`, with the action on `Gr_G(A)`
-- from `Quotient/Points.lean`. The value of `loopGroup k H` at `A` is this group only after
-- unfolding, so facts about its elements are applied as terms, not with `rw`.

variable (x : WithConv (H →ₐ[k] k⸨X⸩))

/-- The conjugate `x L⁻⁻G x⁻¹` of the strictly negative loops by a loop `x` over `k`, as a
subfunctor of the loop group: the loops `g` over `A` such that `x⁻¹ g x` is strictly negative. -/
def conjNegativeLoopSubfunctor :
    Subfunctor (((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙ forget GrpCat) ⋙
      uliftFunctor.{u + 1}) where
  obj A := ULift.down ⁻¹' {g : WithConv (H →ₐ[k] A.unop.unop⸨X⸩) |
    (extendLoop A.unop.unop x)⁻¹ * g * extendLoop A.unop.unop x ∈
      negativeLoopSubgroup k H A.unop.unop}
  map {A B} f g hg := by
    have key (y : WithConv (H →ₐ[k] A.unop.unop⸨X⸩))
        (hy : (extendLoop A.unop.unop x)⁻¹ * y * extendLoop A.unop.unop x ∈
          negativeLoopSubgroup k H A.unop.unop) :
        (extendLoop B.unop.unop x)⁻¹ * AlgHom.mapValue (HahnSeries.mapAlgHom f.unop.unop.hom) y *
          extendLoop B.unop.unop x ∈ negativeLoopSubgroup k H B.unop.unop := by
      simpa only [Subgroup.mem_comap, map_mul, map_inv, mapValue_extendLoop] using
        negativeLoopSubgroup_le_comap_mapValue f.unop.unop.hom hy
    -- The presheaf of loops acts on an arrow by `AlgHom.mapValue`, by definition.
    exact key g.down hg

variable {x} in
/-- A loop `g` over `A` lies in `x L⁻⁻G x⁻¹` exactly when `x⁻¹ g x` is strictly negative. -/
@[simp]
theorem mem_conjNegativeLoopSubfunctor_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {g : (loopGroup k H).obj A.unop.unop} :
    dsimp% ULift.up g ∈ (conjNegativeLoopSubfunctor x).obj A ↔
      HMul.hMul (β := WithConv (H →ₐ[k] A.unop.unop⸨X⸩)) (extendLoop A.unop.unop x)⁻¹ g *
        extendLoop A.unop.unop x ∈ negativeLoopSubgroup k H A.unop.unop :=
  Iff.rfl

variable (k H) in
/-- Conjugating by the trivial loop does not change the strictly negative loops. -/
@[simp]
theorem conjNegativeLoopSubfunctor_one :
    conjNegativeLoopSubfunctor (1 : WithConv (H →ₐ[k] k⸨X⸩)) = negativeLoopSubfunctor k H := by
  ext A ⟨g : WithConv (H →ₐ[k] A.unop.unop⸨X⸩)⟩
  refine mem_conjNegativeLoopSubfunctor_iff.trans ?_
  rw [map_one, inv_one, one_mul, mul_one]
  exact mem_negativeLoopSubfunctor_iff.symm

/-- The translation by `x⁻¹` on `Gr_G` is natural in the coefficient algebra. -/
private theorem loopGrassmannian_map_inv_extendLoop_smul {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (z : LoopGrassmannianPoints k H A) :
    (loopGrassmannian k H).obj.map f.op.op ((extendLoop A x)⁻¹ • z) =
      HSMul.hSMul (β := LoopGrassmannianPoints k H B) (extendLoop B x)⁻¹
        ((loopGrassmannian k H).obj.map f.op.op z) := by
  have h := loopGrassmannianMapValue_smul f.hom (extendLoop A x)⁻¹ z
  rwa [map_inv, mapValue_extendLoop, loopGrassmannianMapValue_def,
    loopGrassmannianMapValue_def] at h

/-- The translate `x • C` of the big cell `C` by a loop `x` over `k`: the points `z` over `A` such
that `x⁻¹ • z` lies in the big cell. -/
def loopGrassmannianBigCellAt : Subfunctor (loopGrassmannian k H).obj where
  obj A := {z : LoopGrassmannianPoints k H A.unop.unop |
    (extendLoop A.unop.unop x)⁻¹ • z ∈ (loopGrassmannianBigCell k H).obj A}
  map f z hz :=
    (loopGrassmannian_map_inv_extendLoop_smul x f.unop.unop z).subst
      (motive := (· ∈ (loopGrassmannianBigCell k H).obj _)) ((loopGrassmannianBigCell k H).map f hz)

/-- The orbit map `g ↦ g • [x] = [g x]` from `x L⁻⁻G x⁻¹` to the loop Grassmannian. -/
def loopGrassmannianBigCellMapAt :
    (conjNegativeLoopSubfunctor x).toFunctor ⟶ (loopGrassmannian k H).obj where
  app A := TypeCat.ofHom fun g ↦ loopGrassmannianClass
    (HMul.hMul (α := WithConv (H →ₐ[k] A.unop.unop⸨X⸩)) g.val.down (extendLoop A.unop.unop x))
  naturality A B f := by
    ext g
    have key (y : WithConv (H →ₐ[k] A.unop.unop⸨X⸩)) :
        loopGrassmannianClass (AlgHom.mapValue (HahnSeries.mapAlgHom f.unop.unop.hom) y *
          extendLoop B.unop.unop x) =
            (loopGrassmannian k H).obj.map f.unop.unop.op.op
              (loopGrassmannianClass (y * extendLoop A.unop.unop x)) := by
      rw [loopGrassmannian_map_loopGrassmannianClass, map_mul, mapValue_extendLoop]
    -- The presheaf of loops acts on an arrow by `AlgHom.mapValue`, by definition.
    exact key g.val.down

/-- The orbit map sends `g` to the class of `g x`. -/
@[simp]
theorem loopGrassmannianBigCellMapAt_app (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    {g : (loopGroup k H).obj A.unop.unop}
    (hg : ULift.up g ∈ (conjNegativeLoopSubfunctor x).obj A) :
    dsimp% (loopGrassmannianBigCellMapAt x).app A ⟨ULift.up g, hg⟩ = loopGrassmannianClass
      (HMul.hMul (α := WithConv (H →ₐ[k] A.unop.unop⸨X⸩)) g (extendLoop A.unop.unop x)) :=
  (rfl)

variable {x}

/-- A point `z` lies in the translate of the big cell by `x` exactly when `x⁻¹ • z` lies in the big
cell. -/
@[simp]
theorem mem_loopGrassmannianBigCellAt_iff_smul {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {z : (loopGrassmannian k H).obj.obj A} :
    z ∈ (loopGrassmannianBigCellAt x).obj A ↔
      HSMul.hSMul (β := LoopGrassmannianPoints k H A.unop.unop) (extendLoop A.unop.unop x)⁻¹ z ∈
        (loopGrassmannianBigCell k H).obj A :=
  Iff.rfl

variable (k H) in
/-- The translate of the big cell by the trivial loop is the big cell. -/
@[simp]
theorem loopGrassmannianBigCellAt_one :
    loopGrassmannianBigCellAt (1 : WithConv (H →ₐ[k] k⸨X⸩)) = loopGrassmannianBigCell k H := by
  ext A z
  refine mem_loopGrassmannianBigCellAt_iff_smul.trans ?_
  rw [map_one, inv_one, one_smul]

variable (x)

/-- The point `[x]` lies in the translate of the big cell by `x`. -/
theorem constPt_loopGrassmannianClass_mem_loopGrassmannianBigCellAt (A : CommAlgCat.{u} k) :
    constPt (loopGrassmannianClass x) A ∈ (loopGrassmannianBigCellAt x).obj (op (op A)) := by
  refine mem_loopGrassmannianBigCellAt_iff_smul.2 ?_
  rw [constPt_loopGrassmannianClass, smul_loopGrassmannianClass, inv_mul_cancel,
    loopGrassmannianClass_one]
  exact loopGrassmannianBasePoint_mem_loopGrassmannianBigCell _

/-- The image of the orbit map `g ↦ g • [x]` on `x L⁻⁻G x⁻¹` is the translate of the big cell
by `x`. -/
@[simp]
theorem range_loopGrassmannianBigCellMapAt :
    Subfunctor.range (loopGrassmannianBigCellMapAt x) = loopGrassmannianBigCellAt x := by
  ext A z
  refine Iff.trans ?_ (mem_loopGrassmannianBigCellAt_iff_smul.trans
    mem_loopGrassmannianBigCell_iff).symm
  constructor
  · rintro ⟨⟨⟨g : WithConv (H →ₐ[k] A.unop.unop⸨X⸩)⟩, hg⟩, rfl⟩
    refine ⟨_, mem_conjNegativeLoopSubfunctor_iff.1 hg, (loopGrassmannianClass_def _).symm.trans ?_⟩
    rw [mul_assoc, ← smul_loopGrassmannianClass]
    exact congrArg _ (loopGrassmannianBigCellMapAt_app x A hg).symm
  · rintro ⟨g : WithConv (H →ₐ[k] A.unop.unop⸨X⸩), hg : g ∈ negativeLoopSubgroup k H _, h⟩
    have hy : (extendLoop A.unop.unop x)⁻¹ * (extendLoop A.unop.unop x * g *
        (extendLoop A.unop.unop x)⁻¹) * extendLoop A.unop.unop x ∈
          negativeLoopSubgroup k H A.unop.unop := by
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hg
    refine ⟨⟨_, mem_conjNegativeLoopSubfunctor_iff.2 hy⟩,
      (loopGrassmannianBigCellMapAt_app x A _).trans ?_⟩
    rw [inv_mul_cancel_right, ← smul_loopGrassmannianClass]
    exact (inv_smul_eq_iff.1 ((loopGrassmannianClass_def g).trans h).symm).symm

/-- The orbit map `g ↦ g • [x]` on `x L⁻⁻G x⁻¹` is injective on points over every commutative
algebra. -/
theorem loopGrassmannianBigCellMapAt_app_injective (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    Function.Injective ((loopGrassmannianBigCellMapAt x).app A) := by
  rintro ⟨⟨g : WithConv (H →ₐ[k] A.unop.unop⸨X⸩)⟩, hg⟩
    ⟨⟨g' : WithConv (H →ₐ[k] A.unop.unop⸨X⸩)⟩, hg'⟩ h
  have h1 : loopGrassmannianClass (g * extendLoop A.unop.unop x) =
      loopGrassmannianClass (g' * extendLoop A.unop.unop x) :=
    (loopGrassmannianBigCellMapAt_app x A hg).symm.trans
      (h.trans (loopGrassmannianBigCellMapAt_app x A hg'))
  replace h1 := congrArg ((extendLoop A.unop.unop x)⁻¹ • ·) h1
  simp only [smul_loopGrassmannianClass, ← mul_assoc] at h1
  rw [loopGrassmannianClass_def, loopGrassmannianClass_def] at h1
  have hgg' : g = g' := mul_left_cancel (mul_right_cancel
    ((loopGrassmannianProjection_app_eq_iff_of_mem_negativeLoopSubgroup hg hg').1 h1))
  exact Subtype.ext (congrArg ULift.up hgg')

/-- If the big cell is an open subfunctor, then so is its translate by a loop `x` over `k`. -/
theorem isOpenSubfunctor_loopGrassmannianBigCellAt
    (h : IsOpenSubfunctor (loopGrassmannianBigCell k H)) :
    IsOpenSubfunctor (loopGrassmannianBigCellAt x) := by
  refine (isOpenSubfunctor_iff _).2 fun A z ↦ ?_
  let w : LoopGrassmannianPoints k H A := z
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff _).1 h A ((extendLoop A x)⁻¹ • w)
  refine ⟨I, fun B φ ↦ ?_⟩
  rw [← hI]
  exact mem_loopGrassmannianBigCellAt_iff_smul.trans <| iff_of_eq <|
    congrArg (· ∈ (loopGrassmannianBigCell k H).obj (op (op B)))
      (loopGrassmannian_map_inv_extendLoop_smul x φ w).symm

/-- **The chart at `[x]`.** If the big cell is an open subfunctor, then the orbit map
`x L⁻⁻G x⁻¹ ⟶ Gr_G`, `g ↦ g • [x]`, is an open immersion, for every loop `x` over `k`. For
`x = t^λ` this is the chart of the loop Grassmannian around the point `t^λ`. -/
theorem isOpenImmersion_loopGrassmannianBigCellMapAt
    (h : IsOpenSubfunctor (loopGrassmannianBigCell k H)) :
    IsOpenImmersion (loopGrassmannianBigCellMapAt x) where
  injective := loopGrassmannianBigCellMapAt_app_injective x
  isOpenSubfunctor_range := by
    rw [range_loopGrassmannianBigCellMapAt]
    exact isOpenSubfunctor_loopGrassmannianBigCellAt x h

end Translate

end

end TauCeti.HopfAlgebra
