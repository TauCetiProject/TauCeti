/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Torsion

import TauCeti.Data.Nat.GCD

/-!
# Basic properties of primary components of commutative groups

This file records foundational properties of Mathlib's `CommGroup.primaryComponent G n` and
`AddCommGroup.primaryComponent A n`, the subgroup of elements annihilated by a power of `n`:

* Functoriality under homomorphisms and isomorphisms (`MonoidHom.map_primaryComponent_le`,
  `MonoidHom.primaryComponent`, `MulEquiv.map_primaryComponent`, `MulEquiv.primaryComponent`, and
  their additive counterparts).
* Compatibility with binary products (`CommGroup.primaryComponent_prod`,
  `CommGroup.primaryComponentProdMulEquiv`, and their additive counterparts).
* Identification of the `n`-primary component of an `n`-group with the whole group
  (`IsPGroup.primaryComponentEquiv` and its additive counterpart).
* Every `n`-primary component is an `n`-group (`AddCommGroup.primaryComponent.isAddPGroup`).
* Elementwise consequences of coprimality to `p`: a `p`-primary element killed by `p ^ N * m`, with
  `m` prime to `p`, is killed by `p ^ N`
  (`TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent`); a `p`-primary image of an
  element of finite order is the image of a `p`-primary element
  (`TauCeti.exists_mem_primaryComponent_apply_eq`); and a `p`-group has trivial `q`-primary
  component for every `q` coprime to `p` (`IsAddPGroup.primaryComponent_eq_bot`).

## Main definitions and statements

* `MonoidHom.primaryComponent`, `AddMonoidHom.primaryComponent`, injective for an injective
  homomorphism (`MonoidHom.primaryComponent_injective`, `AddMonoidHom.primaryComponent_injective`)
* `MulEquiv.primaryComponent`, `AddEquiv.primaryComponent`
* `CommGroup.primaryComponentProdMulEquiv`, `AddCommGroup.primaryComponentProdAddEquiv`
* `IsPGroup.primaryComponentEquiv`, `IsAddPGroup.primaryComponentEquiv`
* `AddCommGroup.primaryComponent.isAddPGroup`
* `TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent`
* `TauCeti.exists_mem_primaryComponent_apply_eq`
* `IsAddPGroup.primaryComponent_eq_bot`
-/

public section

/-- A group homomorphism maps `CommGroup.primaryComponent G n` into
`CommGroup.primaryComponent H n`. -/
@[to_additive /-- An additive group homomorphism maps `AddCommGroup.primaryComponent G n` into
`AddCommGroup.primaryComponent H n`. -/]
theorem MonoidHom.map_primaryComponent_le {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (n : ℕ) :
    (CommGroup.primaryComponent G n).map f ≤ CommGroup.primaryComponent H n := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp hx
  exact CommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_pow, hk, map_one]⟩

/-- A group homomorphism restricts to a homomorphism between `n`-primary components. -/
@[to_additive /-- An additive group homomorphism restricts to a homomorphism between `n`-primary
components. -/]
def MonoidHom.primaryComponent {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H) (n : ℕ) :
    CommGroup.primaryComponent G n →* CommGroup.primaryComponent H n :=
  f.restrict fun x hx ↦ f.map_primaryComponent_le n ⟨x, hx, rfl⟩

/-- Applying `MonoidHom.primaryComponent f n` agrees with `f` on the underlying elements. -/
@[to_additive (attr := simp)
  /-- Applying `AddMonoidHom.primaryComponent f n` agrees with `f` on the underlying elements. -/]
theorem MonoidHom.coe_primaryComponent_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (n : ℕ) (x : CommGroup.primaryComponent G n) :
    (f.primaryComponent n x : H) = f x :=
  (rfl)

/-- An injective homomorphism is injective on `n`-primary components. -/
@[to_additive /-- An injective homomorphism is injective on `n`-primary components. -/]
theorem MonoidHom.primaryComponent_injective {G H : Type*} [CommGroup G] [CommGroup H]
    {f : G →* H} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (f.primaryComponent n) :=
  MonoidHom.restrict_injective _ hf

@[to_additive (attr := simp)]
theorem MonoidHom.primaryComponent_id (G : Type*) [CommGroup G] (n : ℕ) :
    (MonoidHom.id G).primaryComponent n = MonoidHom.id _ :=
  (rfl)

@[to_additive (attr := simp)]
theorem MonoidHom.primaryComponent_comp {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K]
    (g : H →* K) (f : G →* H) (n : ℕ) :
    (g.comp f).primaryComponent n = (g.primaryComponent n).comp (f.primaryComponent n) :=
  (rfl)

/-- A group isomorphism maps the `n`-primary component onto the `n`-primary component. -/
@[to_additive /-- An additive group isomorphism maps the `n`-primary component onto the
`n`-primary component. -/]
theorem MulEquiv.map_primaryComponent {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    (CommGroup.primaryComponent G n).map (e : G →* H) = CommGroup.primaryComponent H n := by
  refine le_antisymm (MonoidHom.map_primaryComponent_le (e : G →* H) n) fun y hy ↦ ?_
  refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  exact MonoidHom.map_primaryComponent_le (e.symm : H →* G) n ⟨y, hy, rfl⟩

/-- A group isomorphism restricts to an isomorphism between `n`-primary components. -/
@[to_additive /-- An additive group isomorphism restricts to an isomorphism between `n`-primary
components. -/]
def MulEquiv.primaryComponent {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    CommGroup.primaryComponent G n ≃* CommGroup.primaryComponent H n :=
  (e.subgroupMap (CommGroup.primaryComponent G n)).trans
    (MulEquiv.subgroupCongr (e.map_primaryComponent n))

/-- Applying `MulEquiv.primaryComponent e n` agrees with `e` on the underlying elements. -/
@[to_additive (attr := simp)
  /-- Applying `AddEquiv.primaryComponent e n` agrees with `e` on the underlying elements. -/]
theorem MulEquiv.coe_primaryComponent_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) (x : CommGroup.primaryComponent G n) :
    (e.primaryComponent n x : H) = e x := by
  simp [MulEquiv.primaryComponent]

/-- The homomorphism underlying `MulEquiv.primaryComponent e n` is the restriction of the
homomorphism underlying `e`. -/
@[to_additive (attr := simp)
  /-- The homomorphism underlying `AddEquiv.primaryComponent e n` is the restriction of the
  homomorphism underlying `e`. -/]
theorem MulEquiv.toMonoidHom_primaryComponent {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    (e.primaryComponent n : CommGroup.primaryComponent G n →* CommGroup.primaryComponent H n) =
      (e : G →* H).primaryComponent n := by
  ext x
  simp

/-- Applying `(MulEquiv.primaryComponent e n).symm` agrees with `e.symm` on the underlying
elements. -/
@[to_additive (attr := simp)
  /-- Applying `(AddEquiv.primaryComponent e n).symm` agrees with `e.symm` on the underlying
  elements. -/]
theorem MulEquiv.coe_primaryComponent_symm_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) (y : CommGroup.primaryComponent H n) :
    ((e.primaryComponent n).symm y : G) = e.symm y := by
  simp [MulEquiv.primaryComponent]

/-- The `n`-primary component of an `n`-group is isomorphic to the group itself. -/
@[to_additive /-- The `n`-primary component of an additive `n`-group is isomorphic to the group
itself. -/]
def IsPGroup.primaryComponentEquiv {G : Type*} [CommGroup G] {n : ℕ}
    (hG : IsPGroup n G) :
    CommGroup.primaryComponent G n ≃* G :=
  (MulEquiv.subgroupCongr ((Subgroup.eq_top_iff' (CommGroup.primaryComponent G n)).mpr hG)).trans
    Subgroup.topEquiv

/-- `IsPGroup.primaryComponentEquiv` acts as the subtype coercion. -/
@[to_additive (attr := simp)
  /-- `IsAddPGroup.primaryComponentEquiv` acts as the subtype coercion. -/]
theorem IsPGroup.primaryComponentEquiv_apply {G : Type*} [CommGroup G] {n : ℕ}
    (hG : IsPGroup n G) (x : CommGroup.primaryComponent G n) :
    hG.primaryComponentEquiv x = x := by
  simp [IsPGroup.primaryComponentEquiv]

/-- The inverse of `IsPGroup.primaryComponentEquiv` preserves the underlying element. -/
@[to_additive (attr := simp)
  /-- The inverse of `IsAddPGroup.primaryComponentEquiv` preserves the underlying element. -/]
theorem IsPGroup.coe_primaryComponentEquiv_symm_apply {G : Type*} [CommGroup G] {n : ℕ}
    (hG : IsPGroup n G) (x : G) :
    (hG.primaryComponentEquiv.symm x : G) = x := by
  simp [IsPGroup.primaryComponentEquiv]

namespace CommGroup

/-- The `n`-primary component of a binary product of commutative groups is the product of their
`n`-primary components. -/
@[to_additive primaryComponent_prod
  /-- The `n`-primary component of a binary product of additive commutative groups is the product of
  their `n`-primary components. -/]
theorem primaryComponent_prod (G H : Type*) [CommGroup G] [CommGroup H] (n : ℕ) :
    CommGroup.primaryComponent (G × H) n =
      (CommGroup.primaryComponent G n).prod (CommGroup.primaryComponent H n) := by
  ext ⟨x, y⟩
  simp only [CommGroup.mem_primaryComponent, Subgroup.mem_prod, Prod.pow_mk, Prod.mk_eq_one]
  constructor
  · rintro ⟨k, hx, hy⟩
    exact ⟨⟨k, hx⟩, ⟨k, hy⟩⟩
  · rintro ⟨⟨k₁, hx⟩, ⟨k₂, hy⟩⟩
    refine ⟨k₁ + k₂, ?_, ?_⟩
    · rw [pow_add, pow_mul, hx, one_pow]
    · rw [add_comm, pow_add, pow_mul, hy, one_pow]

/-- The `n`-primary component of a binary product of commutative groups splits as the product of
their `n`-primary components. -/
@[to_additive primaryComponentProdAddEquiv
  /-- The `n`-primary component of a binary product of additive commutative groups splits as the
  product of their `n`-primary components. -/]
def primaryComponentProdMulEquiv (G H : Type*) [CommGroup G] [CommGroup H] (n : ℕ) :
    CommGroup.primaryComponent (G × H) n ≃*
      CommGroup.primaryComponent G n × CommGroup.primaryComponent H n :=
  (MulEquiv.subgroupCongr (primaryComponent_prod G H n)).trans (Subgroup.prodEquiv _ _)

/-- The first component of `CommGroup.primaryComponentProdMulEquiv` preserves the underlying first
coordinate. -/
@[to_additive (attr := simp) coe_primaryComponentProdAddEquiv_apply_fst
  /-- The first component of `AddCommGroup.primaryComponentProdAddEquiv` preserves the underlying
  first coordinate. -/]
theorem coe_primaryComponentProdMulEquiv_apply_fst (G H : Type*) [CommGroup G] [CommGroup H]
    (n : ℕ) (x : CommGroup.primaryComponent (G × H) n) :
    ((primaryComponentProdMulEquiv G H n x).1 : G) = x.val.1 := by
  rw [primaryComponentProdMulEquiv, MulEquiv.trans_apply]
  exact congrArg Prod.fst (MulEquiv.subgroupCongr_apply (primaryComponent_prod G H n) x)

/-- The second component of `CommGroup.primaryComponentProdMulEquiv` preserves the underlying
second coordinate. -/
@[to_additive (attr := simp) coe_primaryComponentProdAddEquiv_apply_snd
  /-- The second component of `AddCommGroup.primaryComponentProdAddEquiv` preserves the underlying
  second coordinate. -/]
theorem coe_primaryComponentProdMulEquiv_apply_snd (G H : Type*) [CommGroup G] [CommGroup H]
    (n : ℕ) (x : CommGroup.primaryComponent (G × H) n) :
    ((primaryComponentProdMulEquiv G H n x).2 : H) = x.val.2 := by
  rw [primaryComponentProdMulEquiv, MulEquiv.trans_apply]
  exact congrArg Prod.snd (MulEquiv.subgroupCongr_apply (primaryComponent_prod G H n) x)

/-- The inverse of `CommGroup.primaryComponentProdMulEquiv` preserves underlying coordinates. -/
@[to_additive (attr := simp) coe_primaryComponentProdAddEquiv_symm_apply
  /-- The inverse of `AddCommGroup.primaryComponentProdAddEquiv` preserves underlying
  coordinates. -/]
theorem coe_primaryComponentProdMulEquiv_symm_apply (G H : Type*) [CommGroup G] [CommGroup H]
    (n : ℕ) (x : CommGroup.primaryComponent G n) (y : CommGroup.primaryComponent H n) :
    ((primaryComponentProdMulEquiv G H n).symm (x, y) : G × H) = (x.val, y.val) := by
  rw [primaryComponentProdMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply]
  rfl

end CommGroup

namespace AddCommGroup

/-- Every element of `AddCommGroup.primaryComponent A n` is annihilated by a power of `n`. -/
theorem primaryComponent.isAddPGroup (A : Type*) [AddCommGroup A] (n : ℕ) :
    IsAddPGroup n (AddCommGroup.primaryComponent A n) := by
  intro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hx
  exact ⟨k, Subtype.ext hk⟩

end AddCommGroup

attribute [to_additive existing] CommGroup.primaryComponent.isPGroup

namespace TauCeti

variable {p : ℕ}

/-- A `p`-primary element killed by `p ^ N * m`, with `m` prime to `p`, is killed by `p ^ N`.
Here `p` need not be prime, and the ambient monoid need not be a group. -/
theorem AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent {M : Type*} [AddCommMonoid M]
    {N m : ℕ} (hm : p.Coprime m) {x : M} (hA : (p ^ N * m) • x = 0)
    (hx : x ∈ AddCommMonoid.primaryComponent M p) : p ^ N • x = 0 := by
  obtain ⟨k, hk⟩ := AddCommMonoid.mem_primaryComponent.mp hx
  have hcop : (addOrderOf x).Coprime m :=
    Nat.Coprime.coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero hk) (hm.pow_left k)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (hcop.dvd_of_dvd_mul_right (addOrderOf_dvd_of_nsmul_eq_zero hA))

/-- **A `p`-primary image of an element of finite order has a `p`-primary preimage.** For a
homomorphism `f` of additive commutative monoids and an element `m` of finite order with `f m` in
the `p`-primary component, some element of the `p`-primary component has the same image. Here `p`
need not be prime: the order of `m` splits as `a * c` with `a ∣ p ^ addOrderOf m` and `c` prime to
`p` (`Nat.exists_eq_mul_dvd_pow_coprime`), and a multiple of `c • m` is the preimage. -/
theorem exists_mem_primaryComponent_apply_eq {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) {m : M} (hm : IsOfFinAddOrder m)
    (hfm : f m ∈ AddCommMonoid.primaryComponent N p) :
    ∃ m' ∈ AddCommMonoid.primaryComponent M p, f m' = f m := by
  obtain ⟨k, hk⟩ := hfm
  obtain ⟨a, c, hac, hap, hcp⟩ := Nat.exists_eq_mul_dvd_pow_coprime hm.addOrderOf_pos.ne' p
  have hcop : c.Coprime (addOrderOf (f m)) :=
    (hcp.pow_right k).of_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hk)
  obtain ⟨b, hb⟩ := exists_nsmul_eq_self_of_coprime hcop
  refine ⟨b • c • m, ⟨addOrderOf m, ?_⟩, by simpa only [map_nsmul] using hb⟩
  rw [smul_comm _ b, smul_smul (p ^ _) c, addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((dvd_of_eq hac).trans (mul_dvd_mul_right hap c)), smul_zero]

end TauCeti

/-- **A `p`-group has no `q`-primary elements** for `q` coprime to `p`, for instance a prime
`q ≠ p` when `p` is prime: the whole group, a `p`-group, is disjoint from the `q`-primary
component, a `q`-group (`IsAddPGroup.disjoint_of_coprime`). -/
theorem IsAddPGroup.primaryComponent_eq_bot {p : ℕ} {M : Type*} [AddCommGroup M]
    (h : IsAddPGroup p M) {q : ℕ} (hpq : p.Coprime q) :
    AddCommGroup.primaryComponent M q = ⊥ :=
  top_disjoint.mp ((h.to_addSubgroup ⊤).disjoint_of_coprime
    (AddCommGroup.primaryComponent.isAddPGroup M q) hpq)
