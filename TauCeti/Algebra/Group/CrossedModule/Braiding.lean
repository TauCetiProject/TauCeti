/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.Group
public import TauCeti.Algebra.Group.CrossedModule.Equivariant

/-!
# Braided crossed modules

A **braiding** on a crossed module `∂ : T → H` is a map `{-, -} : H → H → T` lifting the
commutator, `∂ {x, y} = x * y * x⁻¹ * y⁻¹`, such that

* `{∂ a, y} = a * y • a⁻¹` and `{x, ∂ b} = x • b * b⁻¹`;
* `{x, y * z} = {x, y} * y • {x, z}` and `{x * y, z} = x • {y, z} * {x, z}`.

It is **symmetric** when `{x, y} * {y, x} = 1`. Braided crossed modules model braided
categorical groups, and symmetric ones model Picard categories (Joyal–Street). A braiding is what
makes the Galois cohomology of a crossed module commutative: a braiding compatible with the
Galois action makes `H⁰` a commutative group, and a symmetric one is the structure behind
Borovoi's abelian group law on `H¹`, constructed in
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/CrossedModule/Braided.lean`.

This file builds two basic examples:

* a crossed module whose boundary is surjective, such as `G_sc → G_ad`, or `G_sc → G` for a
  semisimple group `G`, over an algebraically closed field, has exactly one braiding
  (`CrossedModule.Braiding.ofSurjective`): `{x, y}` is the commutator in `T` of preimages of `x`
  and `y`. It is symmetric.
* a crossed module with `H` commutative acting trivially on `T`, that is a two-term complex of
  commutative groups such as `Z(G_sc) → Z(G)`, has the trivial braiding
  (`CrossedModule.Braiding.trivial`), which is symmetric.

The crossed module `G_sc → G` of a general connected reductive group `G`, whose braiding gives
Borovoi's abelian group law, is covered by neither example: its boundary is not surjective unless
`G` is semisimple, and `G` is not commutative. Its braiding is a case of
`TauCeti.CrossedModule.IsFlippableButterfly.braiding`, in
`TauCeti/Algebra/Group/CrossedModule/Butterfly.lean`.

A braiding forces `H` to act trivially on the kernel of `∂`
(`CrossedModule.Braiding.act_eq_self_of_mem_ker`). So the crossed module `ℤ/3 → ℤ/2` with trivial
boundary and `ℤ/2` acting by inversion has no braiding, although its kernel is central and its
cokernel is commutative.

## Main definitions

* `TauCeti.CrossedModule.Braiding M`: the braidings of the crossed module `M`.
* `TauCeti.CrossedModule.Braiding.IsSymmetric`: a braiding is symmetric.
* `TauCeti.CrossedModule.Braiding.IsEquivariant`: a braiding is compatible with actions of a
  monoid `G` on `T` and on `H`.
* `TauCeti.CrossedModule.Braiding.ofSurjective`: the braiding of a crossed module with surjective
  boundary.
* `TauCeti.CrossedModule.Braiding.trivial`: the trivial braiding of a crossed module with
  commutative target acting trivially.

## Main results

* `TauCeti.CrossedModule.Braiding.apply_boundary_mul_boundary_mul`: the braiding of
  `∂ a * x` and `∂ c * y` in terms of the braiding of `x` and `y`.
* `TauCeti.CrossedModule.Braiding.apply_boundary_mul_left`,
  `TauCeti.CrossedModule.Braiding.apply_boundary_mul_right`,
  `TauCeti.CrossedModule.Braiding.apply_inv_left`, `TauCeti.CrossedModule.Braiding.apply_inv_right`:
  the braiding of a product with a boundary and of an inverse.
* `TauCeti.CrossedModule.Braiding.apply_mul_act`: conjugation by `{x, y}` is the action of the
  commutator of `x` and `y`.
* `TauCeti.CrossedModule.Braiding.act_eq_self_of_mem_ker`: a braided crossed module acts
  trivially on the kernel of its boundary.
* `TauCeti.CrossedModule.Braiding.subsingleton_of_surjective`: a crossed module with surjective
  boundary has at most one braiding.
* `TauCeti.CrossedModule.Braiding.isEquivariant_subgroup`: a `G`-equivariant braiding is
  equivariant for every subgroup of `G`.

## References

* R. Brown, N. D. Gilbert, *Algebraic models of 3-types and automorphism structures for crossed
  modules*, Proc. London Math. Soc. (3) 59 (1989), §1.
* A. Joyal, R. Street, *Braided tensor categories*, Adv. Math. 102 (1993), §3.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
-/

public section

namespace TauCeti

namespace CrossedModule

variable {T H : Type*} [Group T] [Group H]

/-- A **braiding** on the crossed module `M : T → H`: a map `{-, -} : H → H → T` lifting the
commutator, `∂ {x, y} = x * y * x⁻¹ * y⁻¹`, with `{∂ a, y} = a * y • a⁻¹`,
`{x, ∂ b} = x • b * b⁻¹`, `{x, y * z} = {x, y} * y • {x, z}` and
`{x * y, z} = x • {y, z} * {x, z}`. -/
structure Braiding (M : CrossedModule T H) where
  /-- The braiding `{x, y}` of two elements of `H`. -/
  toFun : H → H → T
  /-- The braiding lifts the commutator. -/
  boundary_toFun (x y : H) : M.boundary (toFun x y) = x * y * x⁻¹ * y⁻¹
  /-- The braiding of a boundary on the left. -/
  toFun_boundary_left (a : T) (y : H) : toFun (M.boundary a) y = a * M.act y a⁻¹
  /-- The braiding of a boundary on the right. -/
  toFun_boundary_right (x : H) (b : T) : toFun x (M.boundary b) = M.act x b * b⁻¹
  /-- The braiding is a crossed homomorphism in its second argument. -/
  toFun_mul_right (x y z : H) : toFun x (y * z) = toFun x y * M.act y (toFun x z)
  /-- The braiding is a crossed homomorphism in its first argument. -/
  toFun_mul_left (x y z : H) : toFun (x * y) z = M.act x (toFun y z) * toFun x z

namespace Braiding

variable {M : CrossedModule T H}

instance : FunLike M.Braiding H (H → T) where
  coe := toFun
  coe_injective B B' h := by cases B; cases B'; congr

@[simp]
theorem toFun_eq_coe (B : M.Braiding) : B.toFun = ⇑B :=
  (rfl)

@[simp]
theorem coe_mk (f : H → H → T) (h₁ h₂ h₃ h₄ h₅) :
    ⇑(⟨f, h₁, h₂, h₃, h₄, h₅⟩ : M.Braiding) = f :=
  (rfl)

/-- Two braidings are equal when they agree on all pairs. -/
@[ext]
theorem ext {B B' : M.Braiding} (h : ∀ x y, B x y = B' x y) : B = B' :=
  DFunLike.ext _ _ fun x ↦ funext (h x)

variable (B : M.Braiding)

/-- The braiding lifts the commutator: `∂ {x, y} = x * y * x⁻¹ * y⁻¹`. -/
@[simp]
theorem boundary_apply (x y : H) : M.boundary (B x y) = x * y * x⁻¹ * y⁻¹ :=
  B.boundary_toFun x y

/-- `{∂ a, y} = a * y • a⁻¹`. -/
@[simp]
theorem apply_boundary_left (a : T) (y : H) : B (M.boundary a) y = a * M.act y a⁻¹ :=
  B.toFun_boundary_left a y

/-- `{x, ∂ b} = x • b * b⁻¹`. -/
@[simp]
theorem apply_boundary_right (x : H) (b : T) : B x (M.boundary b) = M.act x b * b⁻¹ :=
  B.toFun_boundary_right x b

/-- `{x, y * z} = {x, y} * y • {x, z}`. -/
theorem apply_mul_right (x y z : H) : B x (y * z) = B x y * M.act y (B x z) :=
  B.toFun_mul_right x y z

/-- `{x * y, z} = x • {y, z} * {x, z}`. -/
theorem apply_mul_left (x y z : H) : B (x * y) z = M.act x (B y z) * B x z :=
  B.toFun_mul_left x y z

@[simp]
theorem apply_one_left (y : H) : B 1 y = 1 := by
  simpa using B.apply_boundary_left 1 y

@[simp]
theorem apply_one_right (x : H) : B x 1 = 1 := by
  simpa using B.apply_boundary_right x 1

/-- The braiding of `∂ a * x` and `∂ c * y` is `a * x • c * {x, y} * y • a⁻¹ * c⁻¹`. -/
theorem apply_boundary_mul_boundary_mul (a c : T) (x y : H) :
    B (M.boundary a * x) (M.boundary c * y) =
      a * M.act x c * B x y * M.act y a⁻¹ * c⁻¹ := by
  simp only [apply_mul_left, apply_mul_right, apply_boundary_left, apply_boundary_right,
    act_boundary, act_boundary_mul]
  group

/-- The braiding of `∂ a * x` and `y` is `a * {x, y} * y • a⁻¹`. -/
theorem apply_boundary_mul_left (a : T) (x y : H) :
    B (M.boundary a * x) y = a * B x y * M.act y a⁻¹ := by
  simpa using B.apply_boundary_mul_boundary_mul a 1 x y

/-- The braiding of `x` and `∂ b * y` is `x • b * {x, y} * b⁻¹`. -/
theorem apply_boundary_mul_right (x : H) (b : T) (y : H) :
    B x (M.boundary b * y) = M.act x b * B x y * b⁻¹ := by
  simpa using B.apply_boundary_mul_boundary_mul 1 b x y

/-- The braiding of `x⁻¹` and `y` is `x⁻¹ • {x, y}⁻¹`. -/
theorem apply_inv_left (x y : H) : B x⁻¹ y = M.act x⁻¹ (B x y)⁻¹ := by
  have h := B.apply_mul_left x⁻¹ x y
  rw [inv_mul_cancel, apply_one_left, eq_comm, mul_eq_one_iff_eq_inv] at h
  rw [map_inv (M.act x⁻¹), h, inv_inv]

/-- The braiding of `x` and `y⁻¹` is `y⁻¹ • {x, y}⁻¹`. -/
theorem apply_inv_right (x y : H) : B x y⁻¹ = M.act y⁻¹ (B x y)⁻¹ := by
  have h := B.apply_mul_right x y y⁻¹
  rw [mul_inv_cancel, apply_one_right, eq_comm, mul_eq_one_iff_inv_eq] at h
  rw [h, map_inv, MulAut.inv_apply_self]

/-- Conjugation by the braiding `{x, y}` is the action of the commutator of `x` and `y`. -/
theorem apply_mul_act (x y h : H) (t : T) :
    B x y * M.act h t = M.act (x * y * x⁻¹ * y⁻¹ * h) t * B x y := by
  rw [← boundary_apply B, act_boundary_mul, inv_mul_cancel_right]

/-- A braided crossed module acts trivially on the kernel of its boundary. In particular a
crossed module whose target acts nontrivially on the kernel of its boundary has no braiding. -/
theorem act_eq_self_of_mem_ker (B : M.Braiding) {a : T} (ha : a ∈ M.boundary.ker) (y : H) :
    M.act y a = a := by
  have h := B.apply_boundary_left a y
  rw [MonoidHom.mem_ker.mp ha, apply_one_left, eq_comm, mul_eq_one_iff_eq_inv, map_inv,
    inv_inv] at h
  exact h.symm

/-- A braiding is **symmetric** when `{x, y} * {y, x} = 1` for all `x` and `y`. -/
class IsSymmetric : Prop where
  /-- The braiding of `y` and `x` is inverse to the braiding of `x` and `y`. -/
  apply_mul_apply_swap (x y : H) : B x y * B y x = 1

attribute [simp] IsSymmetric.apply_mul_apply_swap

/-- For a symmetric braiding, `{y, x} = {x, y}⁻¹`. -/
theorem IsSymmetric.apply_swap [B.IsSymmetric] (x y : H) : B y x = (B x y)⁻¹ :=
  eq_inv_of_mul_eq_one_right (IsSymmetric.apply_mul_apply_swap x y)

/-- A braiding is **equivariant** for actions of `G` on `T` and on `H`:
`g • {x, y} = {g • x, g • y}`. -/
class IsEquivariant (G : Type*) [Monoid G] [MulDistribMulAction G T] [MulDistribMulAction G H] :
    Prop where
  /-- The braiding commutes with the actions of `G`. -/
  smul_apply (g : G) (x y : H) : g • B x y = B (g • x) (g • y)

attribute [simp] IsEquivariant.smul_apply

/-- A `G`-equivariant braiding of `M` is equivariant for the restricted action of any subgroup `S`
of `G`. -/
instance isEquivariant_subgroup {G : Type*} [Group G] [MulDistribMulAction G T]
    [MulDistribMulAction G H] [B.IsEquivariant G] (S : Subgroup G) : B.IsEquivariant S where
  smul_apply s x y := by simp [Subgroup.smul_def]

/-- Every braiding of a crossed module `1 → H` with trivial source is symmetric. -/
instance (priority := 100) isSymmetric_of_subsingleton [Subsingleton T] : B.IsSymmetric where
  apply_mul_apply_swap _ _ := Subsingleton.elim _ _

/-- Every braiding of a crossed module `1 → H` with trivial source is equivariant. -/
instance (priority := 100) isEquivariant_of_subsingleton [Subsingleton T] {G : Type*} [Monoid G]
    [MulDistribMulAction G T] [MulDistribMulAction G H] : B.IsEquivariant G where
  smul_apply _ _ _ := Subsingleton.elim _ _

section Surjective

/-- In a crossed module with surjective boundary, `a * y • a⁻¹` depends only on `∂ a`. -/
private theorem mul_act_inv_eq_of_boundary_eq (hs : Function.Surjective M.boundary) {a a' : T}
    (h : M.boundary a = M.boundary a') (y : H) :
    a * M.act y a⁻¹ = a' * M.act y a'⁻¹ := by
  obtain ⟨s, rfl⟩ := hs y
  obtain ⟨z, rfl⟩ : ∃ z, a' = a * z := ⟨a⁻¹ * a', (mul_inv_cancel_left a a').symm⟩
  have hz : z ∈ M.boundary.ker := by
    rw [MonoidHom.mem_ker]
    simpa using h
  have hc : s * z = z * s := Subgroup.mem_center_iff.mp (M.ker_le_center hz) s
  have hz' : M.act (M.boundary s) z = z := by
    rw [act_boundary, hc, mul_inv_cancel_right]
  simp only [mul_inv_rev, map_mul, map_inv, hz']
  group

/-- The commutator `a * y • a⁻¹` of a chosen preimage `a` of `x` with `y`. -/
private noncomputable def surjectiveBraid (hs : Function.Surjective M.boundary) (x y : H) : T :=
  (hs x).choose * M.act y (hs x).choose⁻¹

private theorem surjectiveBraid_boundary (hs : Function.Surjective M.boundary) (a : T) (y : H) :
    surjectiveBraid hs (M.boundary a) y = a * M.act y a⁻¹ :=
  mul_act_inv_eq_of_boundary_eq hs (hs _).choose_spec y

/-- The **braiding of a crossed module with surjective boundary**: `{x, y} = a * y • a⁻¹` for any
`a` with `∂ a = x`, that is, the commutator `a * b * a⁻¹ * b⁻¹` of preimages `a` of `x` and `b`
of `y`. It is the only braiding (`CrossedModule.Braiding.subsingleton_of_surjective`). -/
noncomputable def ofSurjective (hs : Function.Surjective M.boundary) : M.Braiding where
  toFun := surjectiveBraid hs
  boundary_toFun x y := by
    obtain ⟨a, rfl⟩ := hs x
    simp [surjectiveBraid_boundary, mul_assoc]
  toFun_boundary_left := surjectiveBraid_boundary hs
  toFun_boundary_right x b := by
    obtain ⟨a, rfl⟩ := hs x
    simp [surjectiveBraid_boundary, mul_assoc]
  toFun_mul_right x y z := by
    obtain ⟨a, rfl⟩ := hs x
    simp only [surjectiveBraid_boundary, map_mul, MulAut.mul_apply, map_inv, mul_assoc,
      inv_mul_cancel_left]
  toFun_mul_left x y z := by
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    rw [← map_mul, surjectiveBraid_boundary, surjectiveBraid_boundary, surjectiveBraid_boundary,
      act_boundary]
    simp only [mul_inv_rev, map_mul, map_inv]
    group

variable (hs : Function.Surjective M.boundary)

/-- A crossed module with surjective boundary has at most one braiding. -/
theorem subsingleton_of_surjective (hs : Function.Surjective M.boundary) :
    Subsingleton M.Braiding where
  allEq B B' := ext fun x y ↦ by
    obtain ⟨a, rfl⟩ := hs x
    rw [apply_boundary_left, apply_boundary_left]

instance isSymmetric_ofSurjective : (ofSurjective hs).IsSymmetric where
  apply_mul_apply_swap x y := by
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨c, rfl⟩ := hs y
    simp only [apply_boundary_left, act_boundary]
    group

instance isEquivariant_ofSurjective {G : Type*} [Monoid G] [MulDistribMulAction G T]
    [MulDistribMulAction G H] [M.IsEquivariant G] : (ofSurjective hs).IsEquivariant G where
  smul_apply g x y := by
    obtain ⟨a, rfl⟩ := hs x
    rw [← CrossedModule.IsEquivariant.boundary_smul, apply_boundary_left,
      apply_boundary_left, smul_mul', CrossedModule.IsEquivariant.smul_act, smul_inv']

end Surjective

section Trivial

variable [IsMulCommutative H]

/-- The **trivial braiding** `{x, y} = 1` of a crossed module whose target `H` is commutative and
acts trivially on `T`, that is, of a two-term complex of commutative groups. -/
def trivial (hact : M.act = 1) : M.Braiding where
  toFun _ _ := 1
  boundary_toFun x y := by simp [mul_comm' x y]
  toFun_boundary_left a y := by simp [hact]
  toFun_boundary_right x b := by simp [hact]
  toFun_mul_right _ _ _ := by simp
  toFun_mul_left _ _ _ := by simp

variable (hact : M.act = 1)

@[simp]
theorem trivial_apply (x y : H) : trivial hact x y = 1 :=
  (rfl)

instance isSymmetric_trivial : (trivial hact).IsSymmetric where
  apply_mul_apply_swap x y := by simp

instance isEquivariant_trivial {G : Type*} [Monoid G] [MulDistribMulAction G T]
    [MulDistribMulAction G H] : (trivial hact).IsEquivariant G where
  smul_apply g _ _ := by simp only [trivial_apply, smul_one]

end Trivial

end Braiding

end CrossedModule

end TauCeti
