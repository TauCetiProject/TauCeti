/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Group.Action.Basic

/-!
# Regular actions

An action is *regular* when it is transitive and free: `MulAction.IsPretransitive N Ω` together
with `IsCancelSMul N Ω`. For a regular action and a base point `a`, the orbit map `n ↦ n • a` is a
bijection from `N` to `Ω`, which identifies the action with `N` acting on itself by left
multiplication. Every action on the empty type is regular, which is why the bijection takes a base
point.

A regular subgroup `N` of a group `G` acting on `Ω` is a complement of every point stabilizer: each
`g : G` is a unique product `n * h` with `n ∈ N` and `h` fixing the base point.

The order of a group acting freely divides the degree by
`MulAction.natCard_dvd_natCard_of_isCancelSMul`, freeness passes to subgroups by
`IsCancelSMul.of_le`, and transitivity ascends along group inclusions by
`MulAction.IsPretransitive.of_compHom`.

## Main definitions

* `MulAction.regularEquiv`: the base-point bijection `N ≃ Ω`, `n ↦ n • a`, of a regular action.

## Main results

* `MulAction.regularEquiv_apply`, `MulAction.regularEquiv_symm_apply_eq_iff`: the base-point
  bijection is the orbit map, and its inverse sends `b` to the unique `n` with `n • a = b`.
* `MulAction.regularEquiv_mul`, `MulAction.regularEquiv_symm_apply_smul_eq_mul`: the bijection and
  its inverse intertwine left multiplication with the action.
* `MulAction.regularEquiv_smul_base`, `MulAction.regularEquiv_smul_base_symm_apply`: moving the
  base point by `m` multiplies coordinates on the right by `m⁻¹`.
* `MulAction.smul_regularEquiv_of_mem_stabilizer`,
  `MulAction.regularEquiv_symm_apply_smul_of_mem_stabilizer`: an element `g` fixing the base point
  of a regular normal subgroup acts on coordinates by conjugation.
* `MulAction.natCard_eq_of_regular`, `MulAction.enatCard_eq_of_regular`: the order of a group
  acting regularly on a nonempty set is the degree, as a natural number and as an extended natural
  number.
* `MulAction.isPretransitive_of_natCard_eq`, `MulAction.isCancelSMul_of_natCard_eq`: for a finite
  set acted on by a monoid of the same order, freeness gives transitivity and transitivity gives
  freeness.
* `MulAction.isCancelSMul_of_isMulCommutative`: a faithful transitive action of a commutative
  semigroup is regular.
* `Subgroup.isComplement'_stabilizer_of_regular`,
  `Subgroup.natCard_mul_natCard_stabilizer_of_regular`: a regular subgroup is a complement of each
  point stabilizer, so the product of their orders is the order of the group.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7, for regular normal subgroups and their complements.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2, for the complement of a regular normal subgroup.
-/

public section

namespace MulAction

section BasePoint

variable (N : Type*) {Ω : Type*} [SMul N Ω] [IsPretransitive N Ω] [IsCancelSMul N Ω]

/-- The base-point bijection of a regular action sends `n` to `n • a`. -/
noncomputable def regularEquiv (a : Ω) : N ≃ Ω :=
  Equiv.ofBijective (· • a)
    ⟨fun m n ↦ IsCancelSMul.right_cancel m n a, exists_smul_eq N a⟩

variable {N}

/-- The base-point bijection is the orbit map. -/
@[simp] theorem regularEquiv_apply (a : Ω) (n : N) : regularEquiv N a n = n • a := (rfl)

/-- The inverse of the base-point bijection selects the unique element carrying `a` to `b`. -/
theorem regularEquiv_symm_apply_eq_iff {a b : Ω} {n : N} :
    (regularEquiv N a).symm b = n ↔ n • a = b := by
  rw [Equiv.symm_apply_eq, regularEquiv_apply, eq_comm]

/-- The coordinate of a translate of the base point is the translating element. -/
@[simp] theorem regularEquiv_symm_apply_smul (a : Ω) (n : N) :
    (regularEquiv N a).symm (n • a) = n :=
  regularEquiv_symm_apply_eq_iff.mpr rfl

variable (N)

/-- The coordinate of a point carries the base point to that point. -/
@[simp] theorem regularEquiv_symm_smul (a b : Ω) : (regularEquiv N a).symm b • a = b :=
  regularEquiv_symm_apply_eq_iff.mp rfl

/-- In a regular action with a base point the order equals the degree. -/
theorem natCard_eq_of_regular (a : Ω) : Nat.card N = Nat.card Ω :=
  Nat.card_congr (regularEquiv N a)

/-- In a regular action with a base point the order equals the degree, as extended natural numbers:
this includes the infinite case, where `natCard_eq_of_regular` says `0 = 0`. -/
theorem enatCard_eq_of_regular (a : Ω) : ENat.card N = ENat.card Ω :=
  ENat.card_congr (regularEquiv N a)

end BasePoint

section Monoid

variable (N : Type*) {Ω : Type*} [Monoid N] [MulAction N Ω]
  [IsPretransitive N Ω] [IsCancelSMul N Ω]

/-- The identity goes to the base point. -/
theorem regularEquiv_one (a : Ω) : regularEquiv N a 1 = a := by
  rw [regularEquiv_apply, one_smul]

/-- The coordinate of the base point is the identity. -/
@[simp] theorem regularEquiv_symm_apply_self (a : Ω) : (regularEquiv N a).symm a = 1 :=
  regularEquiv_symm_apply_eq_iff.mpr (one_smul N a)

variable {N}

/-- The base-point bijection intertwines left multiplication and the action on points. -/
theorem regularEquiv_mul (a : Ω) (m n : N) :
    regularEquiv N a (m * n) = m • regularEquiv N a n := by
  simp_rw [regularEquiv_apply, mul_smul]

/-- The inverse of the base-point bijection intertwines the action on points and left
multiplication. -/
theorem regularEquiv_symm_apply_smul_eq_mul (a b : Ω) (m : N) :
    (regularEquiv N a).symm (m • b) = m * (regularEquiv N a).symm b := by
  rw [regularEquiv_symm_apply_eq_iff, mul_smul, regularEquiv_symm_smul]

/-- Translating the base point corresponds to right multiplication in the acting monoid. -/
theorem regularEquiv_smul_base (a : Ω) (m n : N) :
    regularEquiv N (m • a) n = regularEquiv N a (n * m) := by
  simp_rw [regularEquiv_apply, mul_smul]

end Monoid

variable {G Ω : Type*}

/-- A free action whose group order equals the finite degree is transitive. -/
theorem isPretransitive_of_natCard_eq [SMul G Ω] [Finite Ω] [IsCancelSMul G Ω]
    (h : Nat.card G = Nat.card Ω) : IsPretransitive G Ω :=
  ⟨fun a ↦
    (Function.Injective.bijective_of_nat_card_le (fun _ _ ↦ IsCancelSMul.right_cancel _ _ a)
      h.ge).surjective⟩

/-- A transitive action of a monoid whose order equals the finite degree is free. -/
theorem isCancelSMul_of_natCard_eq [Monoid G] [MulAction G Ω] [Finite Ω] [IsPretransitive G Ω]
    (h : Nat.card G = Nat.card Ω) : IsCancelSMul G Ω := by
  have hinj {g g' : G} {a : Ω} (e : g • a = g' • a) : g = g' := by
    have : Nonempty Ω := ⟨a⟩
    have : Finite G := Nat.finite_of_card_ne_zero (h ▸ Nat.card_pos.ne')
    exact (Function.Surjective.bijective_of_nat_card_le (exists_smul_eq G a) h.le).injective e
  refine { left_cancel' := fun g a b e ↦ ?_, right_cancel' := fun _ _ _ ↦ hinj }
  obtain ⟨k, hk⟩ := exists_smul_eq G (g • a) a
  have hkg : k * g = 1 := hinj (a := a) (by rw [mul_smul, hk, one_smul])
  rw [← one_smul G a, ← one_smul G b, ← hkg, mul_smul, mul_smul, e]

/-- A faithful transitive action of a commutative semigroup is free. -/
theorem isCancelSMul_of_isMulCommutative [Semigroup G] [SemigroupAction G Ω]
    [IsMulCommutative G] [FaithfulSMul G Ω] [IsPretransitive G Ω] : IsCancelSMul G Ω := by
  have hcomm (m n : G) (c : Ω) : m • n • c = n • m • c := by
    rw [← mul_smul, mul_comm', mul_smul]
  refine { left_cancel' := fun g a b e ↦ ?_, right_cancel' := fun g g' a e ↦ ?_ }
  · obtain ⟨h, hh⟩ := exists_smul_eq G (g • a) a
    obtain ⟨k, rfl⟩ := exists_smul_eq G a b
    calc a = h • g • a := hh.symm
      _ = h • g • k • a := by rw [e]
      _ = k • h • g • a := by rw [hcomm g k, hcomm h k]
      _ = k • a := by rw [hh]
  · refine eq_of_smul_eq_smul fun b : Ω ↦ ?_
    obtain ⟨k, rfl⟩ := exists_smul_eq G a b
    rw [hcomm g k, hcomm g' k, e]

variable [Group G] [MulAction G Ω]

/-- Translating the base point by `m` multiplies the coordinate of a point on the right by
`m⁻¹`. -/
theorem regularEquiv_smul_base_symm_apply [IsPretransitive G Ω] [IsCancelSMul G Ω] (a b : Ω)
    (m : G) : (regularEquiv G (m • a)).symm b = (regularEquiv G a).symm b * m⁻¹ := by
  rw [regularEquiv_symm_apply_eq_iff, mul_smul, inv_smul_smul, regularEquiv_symm_smul]

/-- For a normal subgroup `N` of `G` acting regularly on `Ω`, an element `g` of `G` fixing the
base point `a` acts on the coordinates of a point by conjugation: it sends `n • a` to
`(g * n * g⁻¹) • a`. -/
theorem smul_regularEquiv_of_mem_stabilizer {N : Subgroup G} [N.Normal] [IsPretransitive N Ω]
    [IsCancelSMul N Ω] {a : Ω} {g : G} (hg : g ∈ stabilizer G a) (n : N) :
    g • regularEquiv N a n = regularEquiv N a (MulAut.conjNormal g n) := by
  rw [regularEquiv_apply, regularEquiv_apply, Subgroup.smul_def, Subgroup.smul_def,
    MulAut.conjNormal_apply, TauCeti.smul_smul_eq_mul_mul_inv_smul_smul,
    mem_stabilizer_iff.mp hg]

/-- For a normal subgroup `N` of `G` acting regularly on `Ω`, an element `g` of `G` fixing the
base point `a` conjugates the coordinate of a point: the coordinate of `g • b` is `g * n * g⁻¹`,
where `n` is the coordinate of `b`. -/
theorem regularEquiv_symm_apply_smul_of_mem_stabilizer {N : Subgroup G} [N.Normal]
    [IsPretransitive N Ω] [IsCancelSMul N Ω] {a : Ω} {g : G} (hg : g ∈ stabilizer G a) (b : Ω) :
    (regularEquiv N a).symm (g • b) = MulAut.conjNormal g ((regularEquiv N a).symm b) := by
  rw [Equiv.symm_apply_eq, ← smul_regularEquiv_of_mem_stabilizer hg, Equiv.apply_symm_apply]

/-- For a normal subgroup `N` of `G` acting regularly on `Ω`, every element `g` of `G` carries
`n • b` to `(g * n * g⁻¹) • g • b`: the coordinate of `g • n • b` is `g * n * g⁻¹` times the
coordinate of `g • b`. -/
theorem regularEquiv_symm_apply_smul_smul {N : Subgroup G} [N.Normal] [IsPretransitive N Ω]
    [IsCancelSMul N Ω] (a b : Ω) (g : G) (n : N) :
    (regularEquiv N a).symm (g • n • b) =
      MulAut.conjNormal g n * (regularEquiv N a).symm (g • b) := by
  rw [← regularEquiv_symm_apply_smul_eq_mul, Subgroup.smul_def, Subgroup.smul_def,
    MulAut.conjNormal_apply, TauCeti.smul_smul_eq_mul_mul_inv_smul_smul]

/-- A regular subgroup is complementary to any point stabilizer. -/
theorem _root_.Subgroup.isComplement'_stabilizer_of_regular (N : Subgroup G)
    [IsPretransitive N Ω] [IsCancelSMul N Ω] (a : Ω) :
    N.IsComplement' (stabilizer G a) :=
  Subgroup.isComplement'_stabilizer a (fun _ ↦ IsCancelSMul.eq_one_of_smul)
    (fun g ↦ exists_smul_eq N (g • a) a)

/-- The orders of a regular subgroup and a point stabilizer multiply to the group order. -/
theorem _root_.Subgroup.natCard_mul_natCard_stabilizer_of_regular (N : Subgroup G)
    [IsPretransitive N Ω] [IsCancelSMul N Ω] (a : Ω) :
    Nat.card N * Nat.card (stabilizer G a) = Nat.card G :=
  (N.isComplement'_stabilizer_of_regular a).card_mul_card

end MulAction
