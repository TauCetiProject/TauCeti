/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# A distributive action on the additive type tag

`Mathlib/Algebra/Group/Action/TypeTags.lean` transports an action along the type tags on the
*acting* monoid: `Additive.addAction` turns a `MulAction α β` into an `AddAction (Additive α) β`.
This file is the missing counterpart on the side that is acted **on**: a monoid `M` acting on a
monoid `A` by monoid endomorphisms acts distributively on `Additive A`, because `g • 1 = 1` and
`g • (a * b) = g • a * g • b` are literally `g • 0 = 0` and `g • (x + y) = g • x + g • y` read in
additive notation.

Mathlib records the same transport only as a representation,
`Representation.ofMulDistribMulAction : Representation ℤ M (Additive G)` for a commutative `G`,
which is not usable where a bare `DistribMulAction M (Additive A)` instance is what typeclass
search must find. Multiplicative coefficient modules — the units of a field, the roots of unity —
reach the additive world of cohomology through exactly this instance, and their equivariant
homomorphisms through `MulDistribMulActionHom.toAdditive`, which reads a monoid homomorphism
`A →ₑ*[φ] B` equivariant along `φ : M →* N` as an additive homomorphism
`Additive A →ₑ+[φ] Additive B` equivariant along the same `φ` (in particular `A →*[M] B` as
`Additive A →+[M] Additive B`).

The inverse transport `Multiplicative.mulDistribMulAction` reads a distributive action on an
additive monoid `A` as an action by monoid endomorphisms on `Multiplicative A`. It is what lets an
additive coefficient module enter a construction stated for multiplicative ones, such as the
twisted product of a factor set.

This file also transfers cancellativity (`Additive.isLeftCancelVAdd`, `Additive.isCancelVAdd`,
`Multiplicative.isLeftCancelSMul`, `Multiplicative.isCancelSMul`) and point stabilizers
(`TauCeti.stabilizer_multiplicative`, `TauCeti.stabilizer_additive`) on the *acting* side,
complementing `Additive.vadd` and `Multiplicative.smul`. For an additive subgroup `H ≤ G`, the
stabilizer of a point in the multiplicative subgroup `H.toSubgroup` is the stabilizer of that point
in `H`, read multiplicatively (`AddSubgroup.stabilizerToSubgroupMulEquiv`).

The two transported actions have the same fixed points as the original ones:
`FixedPoints.addSubgroup_additive` and `FixedPoints.subgroup_multiplicative` identify the fixed
subgroup on a type tag with the image of the original fixed subgroup under Mathlib's subgroup
correspondences `Subgroup.toAddSubgroup` and `AddSubgroup.toSubgroup`. Likewise
`AddMonoidHom.toMultiplicative_map_smul` says that an additive homomorphism compatible with a map
of acting monoids stays compatible on the multiplicative type tags.

A submodule `W ≤ V` acts on `V` by translations; on the multiplicative type tag this reads
`g • x = toAdd g + x` (`Submodule.multiplicative_smul_eq_add`).
-/

public section

namespace Additive

section Cancel

variable {G X : Type*} [SMul G X]

/-- Left-cancellative scalar multiplication becomes left-cancellative vector addition on the
additive type tag. -/
instance isLeftCancelVAdd [IsLeftCancelSMul G X] : IsLeftCancelVAdd (Additive G) X where
  left_cancel' g := IsLeftCancelSMul.left_cancel (toMul g)

/-- Cancellative scalar multiplication becomes cancellative vector addition on the additive type
tag. -/
instance isCancelVAdd [IsCancelSMul G X] : IsCancelVAdd (Additive G) X where
  right_cancel' g h x hgh := toMul.injective (IsCancelSMul.right_cancel (toMul g) (toMul h) x hgh)

end Cancel

variable {M A : Type*} [Monoid M] [Monoid A] [MulDistribMulAction M A]

/-- A monoid acting on a monoid by monoid endomorphisms acts distributively on the additive type
tag: `smul_one` becomes `smul_zero` and `smul_mul'` becomes `smul_add`. -/
instance distribMulAction : DistribMulAction M (Additive A) where
  smul g x := ofMul (g • x.toMul)
  one_smul x := congrArg ofMul (one_smul M x.toMul)
  mul_smul g h x := congrArg ofMul (mul_smul g h x.toMul)
  smul_zero g := congrArg ofMul (smul_one g)
  smul_add g x y := congrArg ofMul (smul_mul' g x.toMul y.toMul)

@[simp]
theorem ofMul_smul (g : M) (a : A) : ofMul (g • a) = g • ofMul a :=
  rfl

@[simp]
theorem toMul_smul (g : M) (x : Additive A) : (g • x).toMul = g • x.toMul :=
  rfl

open scoped Pointwise in
/-- The additive tags of the orbit of a set under a set of monoid elements are the orbit of the
additive tags. -/
theorem ofMul_image_smul (s : Set M) (t : Set A) : ofMul '' (s • t) = s • (ofMul '' t) :=
  Set.image_image2_distrib_right fun _ _ ↦ rfl

end Additive

namespace Multiplicative

section Cancel

variable {G X : Type*} [VAdd G X]

/-- Left-cancellative vector addition becomes left-cancellative scalar multiplication on the
multiplicative type tag. -/
instance isLeftCancelSMul [IsLeftCancelVAdd G X] : IsLeftCancelSMul (Multiplicative G) X where
  left_cancel' g := IsLeftCancelVAdd.left_cancel (toAdd g)

/-- Cancellative vector addition becomes cancellative scalar multiplication on the multiplicative
type tag. -/
instance isCancelSMul [IsCancelVAdd G X] : IsCancelSMul (Multiplicative G) X where
  right_cancel' g h x hgh := toAdd.injective (IsCancelVAdd.right_cancel (toAdd g) (toAdd h) x hgh)

end Cancel

variable {M A : Type*} [Monoid M] [AddMonoid A] [DistribMulAction M A]

/-- A monoid acting distributively on an additive monoid acts by monoid endomorphisms on the
multiplicative type tag: `smul_zero` becomes `smul_one` and `smul_add` becomes `smul_mul`. -/
instance mulDistribMulAction : MulDistribMulAction M (Multiplicative A) where
  smul g x := ofAdd (g • x.toAdd)
  one_smul x := congrArg ofAdd (one_smul M x.toAdd)
  mul_smul g h x := congrArg ofAdd (mul_smul g h x.toAdd)
  smul_one g := congrArg ofAdd (smul_zero g)
  smul_mul g x y := congrArg ofAdd (smul_add g x.toAdd y.toAdd)

@[simp]
theorem ofAdd_smul (g : M) (a : A) : ofAdd (g • a) = g • ofAdd a :=
  rfl

@[simp]
theorem toAdd_smul (g : M) (x : Multiplicative A) : (g • x).toAdd = g • x.toAdd :=
  rfl

end Multiplicative

namespace Submodule

/-- **Translations along a submodule.** An element `g` of `Multiplicative W` acts on `V` by the
translation `x ↦ toAdd g + x`. -/
@[simp]
theorem multiplicative_smul_eq_add {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (W : Submodule R V) (g : Multiplicative W) (x : V) :
    g • x = (g.toAdd : V) + x :=
  rfl

end Submodule

namespace AddMonoidHom

/-- An additive homomorphism `φ` compatible with a map of acting monoids `ψ`, in the sense that
`φ (ψ g • m) = g • φ m`, stays compatible with `ψ` on the multiplicative type tags. -/
theorem toMultiplicative_map_smul {M N A B : Type*} [Monoid M] [Monoid N] [AddMonoid A]
    [AddMonoid B] [DistribMulAction M A] [DistribMulAction N B] (φ : A →+ B) (ψ : N → M)
    (h : ∀ (g : N) (a : A), φ (ψ g • a) = g • φ a) (g : N) (x : Multiplicative A) :
    φ.toMultiplicative (ψ g • x) = g • φ.toMultiplicative x := by
  simp only [coe_toMultiplicative, Function.comp_apply, Multiplicative.toAdd_smul, h,
    Multiplicative.ofAdd_smul]

end AddMonoidHom

namespace FixedPoints

/-- The fixed points of the distributive action on `Additive A` are the fixed points of the action
on `A`, read additively. -/
theorem addSubgroup_additive (M A : Type*) [Monoid M] [Group A] [MulDistribMulAction M A] :
    FixedPoints.addSubgroup M (Additive A) = (FixedPoints.subgroup M A).toAddSubgroup := by
  ext x
  simp [← Additive.toMul_smul, Additive.toMul.injective.eq_iff]

/-- The fixed points of the action on `Multiplicative A` are the fixed points of the distributive
action on `A`, read multiplicatively. -/
theorem subgroup_multiplicative (M A : Type*) [Monoid M] [AddGroup A] [DistribMulAction M A] :
    FixedPoints.subgroup M (Multiplicative A) = (FixedPoints.addSubgroup M A).toSubgroup := by
  ext x
  simp [← Multiplicative.toAdd_smul, Multiplicative.toAdd.injective.eq_iff]

end FixedPoints

namespace MulDistribMulActionHom

variable {M N A B : Type*} [Monoid M] [Monoid N] {φ : M →* N} [Monoid A] [Monoid B]
  [MulDistribMulAction M A] [MulDistribMulAction N B]

/-- A monoid homomorphism equivariant along `φ`, read on the additive type tags as an additive
homomorphism equivariant along `φ` for the distributive actions `Additive.distribMulAction`. -/
def toAdditive (f : A →ₑ*[φ] B) : Additive A →ₑ+[φ] Additive B where
  toFun x := Additive.ofMul (f x.toMul)
  map_smul' g x := congrArg Additive.ofMul (map_smulₛₗ f g x.toMul)
  map_zero' := congrArg Additive.ofMul (map_one f)
  map_add' x y := congrArg Additive.ofMul (map_mul f x.toMul y.toMul)

@[simp]
theorem toAdditive_apply (f : A →ₑ*[φ] B) (x : Additive A) :
    f.toAdditive x = Additive.ofMul (f x.toMul) :=
  (rfl)

/-- Reading equivariant monoid homomorphisms additively commutes with composition. -/
@[simp]
theorem toAdditive_comp {P C : Type*} [Monoid P] [Monoid C] [MulDistribMulAction P C]
    {ψ : N →* P} {χ : M →* P} [MonoidHom.CompTriple φ ψ χ] (g : B →ₑ*[ψ] C) (f : A →ₑ*[φ] B) :
    (g.comp f).toAdditive = g.toAdditive.comp f.toAdditive := by
  ext x
  simp

end MulDistribMulActionHom

namespace TauCeti

/-- The stabilizer of `x` under `Multiplicative G` is the multiplicative subgroup corresponding to
the additive stabilizer of `x` under `G`. -/
@[simp]
theorem stabilizer_multiplicative {G X : Type*} [AddGroup G] [AddAction G X] (x : X) :
    MulAction.stabilizer (Multiplicative G) x = (AddAction.stabilizer G x).toSubgroup := by
  ext g
  simp [MulAction.mem_stabilizer_iff, AddAction.mem_stabilizer_iff]

/-- The stabilizer of `x` under `Additive G` is the additive subgroup corresponding to the
multiplicative stabilizer of `x` under `G`. -/
@[simp]
theorem stabilizer_additive {G X : Type*} [Group G] [MulAction G X] (x : X) :
    AddAction.stabilizer (Additive G) x = (MulAction.stabilizer G x).toAddSubgroup := by
  ext g
  simp [AddAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]

end TauCeti

namespace AddSubgroup

variable {G X : Type*} [AddGroup G] [AddAction G X]

/-- **Stabilizers in the multiplicative copy of an additive subgroup.** For an additive subgroup
`H` of `G` acting on `X`, the stabilizer of `x` in the multiplicative subgroup `H.toSubgroup`,
acting through `Multiplicative G`, is the stabilizer `H ⊓ AddAction.stabilizer G x` of `x` in `H`,
read multiplicatively. An element is sent to the same element of `G`. -/
def stabilizerToSubgroupMulEquiv (H : AddSubgroup G) (x : X) :
    MulAction.stabilizer H.toSubgroup x ≃* Multiplicative ↥(H ⊓ AddAction.stabilizer G x) where
  toFun g := Multiplicative.ofAdd ⟨(g : H.toSubgroup).val.toAdd,
    AddSubgroup.mem_inf.2 ⟨(g : H.toSubgroup).property, g.property⟩⟩
  invFun θ := ⟨⟨Multiplicative.ofAdd θ.toAdd.val, (AddSubgroup.mem_inf.1 θ.toAdd.property).1⟩,
    (AddSubgroup.mem_inf.1 θ.toAdd.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- An element of the stabilizer in `H.toSubgroup` is sent to the same element of `G`. -/
@[simp]
theorem coe_toAdd_stabilizerToSubgroupMulEquiv_apply (H : AddSubgroup G) (x : X)
    (g : MulAction.stabilizer H.toSubgroup x) :
    ((H.stabilizerToSubgroupMulEquiv x g).toAdd : G) =
      ((g : H.toSubgroup) : Multiplicative G).toAdd :=
  (rfl)

/-- An element of the stabilizer in `H` is sent to the same element of `Multiplicative G`. -/
@[simp]
theorem coe_coe_stabilizerToSubgroupMulEquiv_symm_apply (H : AddSubgroup G) (x : X)
    (θ : Multiplicative ↥(H ⊓ AddAction.stabilizer G x)) :
    (((H.stabilizerToSubgroupMulEquiv x).symm θ : H.toSubgroup) : Multiplicative G) =
      Multiplicative.ofAdd (θ.toAdd : G) :=
  (rfl)

end AddSubgroup
