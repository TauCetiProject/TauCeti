/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.Algebra.Group.End
public import TauCeti.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Coset.Card
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# The outer automorphism group of a group

For an arbitrary group `G`, the inner automorphisms `MulAut.conj g : x ↦ g * x * g⁻¹` form a normal
subgroup of the automorphism group `MulAut G`, because `φ * conj g * φ⁻¹ = conj (φ g)`. The
quotient is the **outer automorphism group** `TauCeti.OuterAut G = Aut(G) / Inn(G)`. No finiteness
or topology is assumed: the main examples are fundamental groups of closed surfaces, which are
infinite, and whose outer automorphism groups receive the mapping class groups in the
Dehn–Nielsen–Baer theorem.

An isomorphism `e : G ≃* H` transports automorphisms by `MulAut.congr e`, which carries the inner
automorphism by `g` to the inner automorphism by `e g`, and hence induces
`TauCeti.OuterAut.congr e : OuterAut G ≃* OuterAut H`. The case used for fundamental groups is the
inversion `(MulEquiv.inv' G).symm : Gᵐᵒᵖ ≃* G`, `op g ↦ g⁻¹`, which identifies the opposite group
(the fundamental group with first-traverse concatenation as its product) with `G`; on
automorphisms it is the identification `φ ↦ MulEquiv.op φ` (`MulAut.congr_inv'`), so the two natural
ways of comparing `OuterAut Gᵐᵒᵖ` with `OuterAut G` agree.

For commutative `G` every inner automorphism is trivial, and `OuterAut G` is `MulAut G`
(`TauCeti.OuterAut.mulEquivOfIsMulCommutative`).

## Main definitions

* `TauCeti.OuterAut G`: the quotient of `MulAut G` by the range of `MulAut.conj`.
* `TauCeti.OuterAut.mk`: the quotient map `MulAut G →* OuterAut G`; it is surjective
  (`QuotientGroup.mk'_surjective`) with kernel the inner automorphisms (`QuotientGroup.ker_mk'`).
* `TauCeti.OuterAut.congr`: the isomorphism of outer automorphism groups induced by an isomorphism
  of groups.
* `TauCeti.OuterAut.mulEquivOfIsMulCommutative`: for commutative `G`, `OuterAut G ≃* MulAut G`.
* `MonoidHom.outerAutMulActionOfCommMonoid`: for a commutative monoid `K`, the based action
  `φ • ρ = ρ ∘ φ⁻¹` of `MulAut G` on `G →* K` descends to `OuterAut G`.

## Main results

* `MulAut.normal_range_conj`: the inner automorphisms form a normal subgroup, because
  `φ * conj g * φ⁻¹ = conj (φ g)` (`MulAut.mul_conj_mul_inv`).
* `MulAut.ker_conj`: the kernel of `MulAut.conj` is the centre, and the inner automorphisms are
  all trivial exactly when `G` is commutative (`MulAut.range_conj_eq_bot_iff`).
* `MulAut.conj_injective_iff`: conjugation is injective exactly when the centre is trivial.
* `MulAut.centralizer_range_conj_eq_bot`: over a group with trivial centre, the inner automorphisms
  have trivial centralizer in the automorphism group.
* `MulAut.quotientCenterEquivRangeConj`: conjugation induces an isomorphism from the quotient by the
  centre onto the inner automorphism subgroup, using `QuotientGroup.quotientKerEquivRange`.
* `MulAut.map_congr_range_conj`: transport along an isomorphism `e`, which sends `conj g` to
  `conj (e g)` (`MulAut.congr_conj`), identifies the inner automorphism subgroups.
* `MulAut.congr_inv'`: transport along the inversion `G ≃* Gᵐᵒᵖ` is `MulEquiv.op`.
* `TauCeti.OuterAut.mk_eq_one_iff` and `TauCeti.OuterAut.mk_eq_mk_iff`: two automorphisms have the
  same outer class exactly when they differ by an inner automorphism.
* `TauCeti.OuterAut.card_mul_card_quotient_center`: the order of the outer automorphism group times
  the order of the quotient by the centre is the order of the automorphism group.
* `TauCeti.OuterAut.subsingleton_iff`: the outer automorphism group is trivial exactly when all
  automorphisms are inner.
* `TauCeti.OuterAut.instSubsingleton`: the outer automorphism group of a trivial group is trivial.

## References

* B. Farb, D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press (2012),
  Chapter 8 (the outer automorphism group of a surface group and the Dehn–Nielsen–Baer theorem).
-/

public section

open MulOpposite

namespace MulAut

variable {G H : Type*} [Group G] [Group H]

/-- The inner automorphisms form a normal subgroup of the automorphism group. -/
instance normal_range_conj : (conj : G →* MulAut G).range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ φ
    exact ⟨φ g, (mul_conj_mul_inv φ g).symm⟩

/-- The kernel of the conjugation homomorphism `G →* MulAut G` is the centre of `G`. -/
theorem ker_conj : (conj : G →* MulAut G).ker = Subgroup.center G := by
  ext g
  simp only [MonoidHom.mem_ker, MulEquiv.ext_iff, conj_apply, one_apply,
    Subgroup.mem_center_iff, mul_inv_eq_iff_eq_mul]
  exact forall_congr' fun _ ↦ eq_comm

/-- Conjugation induces an isomorphism from `G ⧸ Subgroup.center G` to the inner
automorphism subgroup `(MulAut.conj : G →* MulAut G).range`. -/
noncomputable def quotientCenterEquivRangeConj (G : Type*) [Group G] :
    G ⧸ Subgroup.center G ≃* (conj : G →* MulAut G).range :=
  (QuotientGroup.quotientMulEquivOfEq ker_conj.symm).trans
    (QuotientGroup.quotientKerEquivRange conj)

/-- The isomorphism `quotientCenterEquivRangeConj` sends the class of `g` to conjugation by `g`
as an element of the inner automorphism subgroup. -/
@[simp] theorem quotientCenterEquivRangeConj_apply_mk (g : G) :
    quotientCenterEquivRangeConj G (QuotientGroup.mk g) = conj.rangeRestrict g := by
  rw [quotientCenterEquivRangeConj, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivRange_apply_mk]
  exact Subtype.ext (MonoidHom.coe_rangeRestrict conj g).symm

/-- The inverse of `quotientCenterEquivRangeConj` sends conjugation by `g` to the class of `g`. -/
@[simp] theorem quotientCenterEquivRangeConj_symm_apply (g : G) :
    (quotientCenterEquivRangeConj G).symm (conj.rangeRestrict g) = QuotientGroup.mk g :=
  (quotientCenterEquivRangeConj G).symm_apply_eq.mpr (quotientCenterEquivRangeConj_apply_mk g)

/-- Every inner automorphism is trivial exactly when `G` is commutative. -/
theorem range_conj_eq_bot_iff : (conj : G →* MulAut G).range = ⊥ ↔ IsMulCommutative G := by
  rw [MonoidHom.range_eq_bot_iff, ← MonoidHom.ker_eq_top_iff, ker_conj,
    Subgroup.center_eq_top_iff]

/-- The conjugation homomorphism `G →* MulAut G` is injective exactly when `G` has trivial
centre. -/
theorem conj_injective_iff :
    Function.Injective (conj : G →* MulAut G) ↔ Subgroup.center G = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_conj]

/-- Over a group with trivial centre, the only automorphism commuting with every inner
automorphism is the identity. -/
theorem centralizer_range_conj_eq_bot (h : Subgroup.center G = ⊥) :
    Subgroup.centralizer ((conj : G →* MulAut G).range : Set (MulAut G)) = ⊥ := by
  refine eq_bot_iff.2 fun φ hφ ↦ Subgroup.mem_bot.2 (MulEquiv.ext fun g ↦ ?_)
  -- `φ` commutes with `conj g`, so `conj (φ g) = φ * conj g * φ⁻¹ = conj g`.
  have hc : conj g * φ = φ * conj g :=
    Subgroup.mem_centralizer_iff.1 hφ _ (SetLike.mem_coe.2 (MonoidHom.mem_range.2 ⟨g, rfl⟩))
  have hφg : conj (φ g) = conj g := by
    rw [← mul_conj_mul_inv, ← hc, mul_inv_cancel_right]
  rw [one_apply]
  exact conj_injective_iff.2 h hφg

/-- Transport along an isomorphism `e` carries the inner automorphisms of `G` onto those of
`H`. -/
theorem map_congr_range_conj (e : G ≃* H) :
    (conj : G →* MulAut G).range.map (congr e : MulAut G →* MulAut H) =
      (conj : H →* MulAut H).range := by
  rw [MonoidHom.map_range]
  ext ψ
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨e g, (congr_conj e g).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨e.symm h, (congr_conj e _).trans (by rw [MulEquiv.apply_symm_apply])⟩

/-- Transport along the inversion `g ↦ op g⁻¹` from `G` to its opposite group is the
identification `φ ↦ MulEquiv.op φ` of automorphisms: an automorphism commutes with inversion. -/
theorem congr_inv' (φ : MulAut G) : congr (MulEquiv.inv' G) φ = MulEquiv.op φ := by
  ext x
  simp

end MulAut

namespace TauCeti

/-- The **outer automorphism group** `Out(G) = Aut(G) / Inn(G)` of a group `G`: the automorphisms
of `G` modulo the inner automorphisms, the range of `MulAut.conj`. -/
abbrev OuterAut (G : Type*) [Group G] : Type _ :=
  MulAut G ⧸ (MulAut.conj : G →* MulAut G).range

namespace OuterAut

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- The quotient map from automorphisms to outer automorphisms. -/
abbrev mk : MulAut G →* OuterAut G :=
  QuotientGroup.mk' _

/-- Inner automorphisms have trivial outer class. -/
@[simp]
theorem mk_conj (g : G) : ((MulAut.conj g : MulAut G) : OuterAut G) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩

/-- The outer automorphism group of a trivial group is trivial. -/
instance instSubsingleton [Subsingleton G] : Subsingleton (OuterAut G) :=
  have : Subsingleton (MulAut G) := DFunLike.subsingleton_cod
  QuotientGroup.mk_surjective.subsingleton

/-- The outer class of an automorphism is trivial exactly when the automorphism is inner. -/
theorem mk_eq_one_iff {φ : MulAut G} : (φ : OuterAut G) = 1 ↔ ∃ g : G, MulAut.conj g = φ :=
  QuotientGroup.eq_one_iff φ

/-- The order of the outer automorphism group times the order of the quotient by the centre is
the order of the automorphism group. For infinite types these orders use the convention
`Nat.card = 0`. -/
theorem card_mul_card_quotient_center :
    Nat.card (OuterAut G) * Nat.card (G ⧸ Subgroup.center G) = Nat.card (MulAut G) := by
  rw [Nat.card_congr (MulAut.quotientCenterEquivRangeConj G).toEquiv]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAut.conj : G →* MulAut G).range).symm

/-- The outer automorphism group is trivial exactly when every automorphism is inner. -/
theorem subsingleton_iff :
    Subsingleton (OuterAut G) ↔ ∀ φ : MulAut G, ∃ g : G, MulAut.conj g = φ := by
  constructor
  · intro h φ
    exact mk_eq_one_iff.mp (h.elim _ _)
  · intro h
    have eq_one (a : OuterAut G) : a = 1 := by
      obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective a
      exact mk_eq_one_iff.mpr (h φ)
    exact ⟨fun a b ↦ (eq_one a).trans (eq_one b).symm⟩

/-- Two automorphisms have the same outer class exactly when they differ by an inner
automorphism. -/
theorem mk_eq_mk_iff {φ ψ : MulAut G} :
    (φ : OuterAut G) = ψ ↔ ∃ g : G, ψ = φ * MulAut.conj g := by
  rw [QuotientGroup.eq]
  exact exists_congr fun g ↦ by rw [eq_comm, inv_mul_eq_iff_eq_mul]

/-- An isomorphism of groups induces an isomorphism of their outer automorphism groups, by
transporting automorphisms along it. -/
def congr (e : G ≃* H) : OuterAut G ≃* OuterAut H :=
  QuotientGroup.congr _ _ (MulAut.congr e) (MulAut.map_congr_range_conj e)

@[simp]
theorem congr_mk (e : G ≃* H) (φ : MulAut G) :
    congr e (φ : OuterAut G) = (MulAut.congr e φ : OuterAut H) :=
  (rfl)

@[simp]
theorem congr_refl : congr (MulEquiv.refl G) = MulEquiv.refl (OuterAut G) := by
  ext φ
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective φ
  simp

@[simp]
theorem congr_symm (e : G ≃* H) : (congr e).symm = congr e.symm :=
  (rfl)

@[simp]
theorem congr_trans (e : G ≃* H) (f : H ≃* K) : congr (e.trans f) = (congr e).trans (congr f) := by
  ext φ
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective φ
  simp

/-- Transport of outer automorphisms along an inner automorphism is the identity. -/
@[simp]
theorem congr_conj (g : G) : congr (MulAut.conj g) = MulEquiv.refl (OuterAut G) := by
  ext a
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  have hf : MulAut.congr (MulAut.conj g) f = MulAut.conj g * f * (MulAut.conj g)⁻¹ :=
    MulEquiv.ext fun _ ↦ rfl
  rw [congr_mk, hf, MulEquiv.refl_apply]
  simp

/-- Inversion `Gᵐᵒᵖ ≃* G`, `op g ↦ g⁻¹`, identifies the outer automorphism group of the opposite
group with that of `G`; it sends the class of `MulEquiv.op φ` to the class of `φ`. -/
theorem congr_symm_inv'_mk_op (φ : MulAut G) :
    congr (MulEquiv.inv' G).symm (MulEquiv.op φ : OuterAut Gᵐᵒᵖ) = (φ : OuterAut G) := by
  rw [congr_mk, ← MulAut.congr_inv', ← MulAut.congr_symm, MulEquiv.symm_apply_apply]

/-- For commutative `G` every inner automorphism is trivial, so the outer automorphism group is
the automorphism group. -/
def mulEquivOfIsMulCommutative [IsMulCommutative G] : OuterAut G ≃* MulAut G :=
  (QuotientGroup.quotientMulEquivOfEq
    (MulAut.range_conj_eq_bot_iff.mpr inferInstance)).trans QuotientGroup.quotientBot

@[simp]
theorem mulEquivOfIsMulCommutative_mk [IsMulCommutative G] (φ : MulAut G) :
    mulEquivOfIsMulCommutative (φ : OuterAut G) = φ :=
  (rfl)

@[simp]
theorem mulEquivOfIsMulCommutative_symm_apply [IsMulCommutative G] (φ : MulAut G) :
    mulEquivOfIsMulCommutative.symm φ = (φ : OuterAut G) := by
  rw [MulEquiv.symm_apply_eq, mulEquivOfIsMulCommutative_mk]

end OuterAut

end TauCeti

namespace MonoidHom

namespace ConjugacyClass

variable {G K : Type*} [Group G] [Group K]

/-- The pullback action descends to the outer automorphism group. -/
instance : MulAction (TauCeti.OuterAut G) (ConjugacyClass G K) :=
  MulAction.ofEndHom <| QuotientGroup.lift _
    (MulAction.toEndHom (M := MulAut G) (α := ConjugacyClass G K)) <| by
      rintro _ ⟨g, rfl⟩
      exact funext (conj_smul g)

/-- Passing to the outer class preserves the action on conjugacy classes. -/
@[simp]
theorem outerAut_coe_smul (φ : MulAut G) (c : ConjugacyClass G K) :
    (φ : TauCeti.OuterAut G) • c = φ • c := by
  rfl

/-- Changing the source group by an isomorphism intertwines the outer automorphism actions. -/
theorem congr_outerAut_smul {G' : Type*} [Group G'] (e : G ≃* G')
    (a : TauCeti.OuterAut G) (c : ConjugacyClass G K) :
    congr e (a • c) = TauCeti.OuterAut.congr e a • congr e c := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective a
  refine c.induction_on fun ρ ↦ ?_
  simp only [outerAut_coe_smul, TauCeti.OuterAut.congr_mk, smul_conjugacyClass,
    congr_conjugacyClass]
  congr 1
  ext g
  simp [MulAut.congr_apply]

/-- The target homomorphism intertwines the actions of outer automorphisms of the source. -/
theorem postcomp_outerAut_smul {L : Type*} [Group L] (f : K →* L)
    (a : TauCeti.OuterAut G) (c : ConjugacyClass G K) :
    postcomp f (a • c) = a • postcomp f c := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective a
  rw [outerAut_coe_smul, outerAut_coe_smul, postcomp_smul]

end ConjugacyClass

section CommMonoid

variable {G K : Type*} [Group G] [CommMonoid K]

/-- For a commutative target, the based action descends to an action of the outer automorphism
group on homomorphisms. -/
instance outerAutMulActionOfCommMonoid : MulAction (TauCeti.OuterAut G) (G →* K) :=
  MulAction.ofEndHom <| QuotientGroup.lift _
    (MulAction.toEndHom (M := MulAut G) (α := G →* K)) <| by
      rintro _ ⟨g, rfl⟩
      exact funext (conj_smul_eq_self_of_commMonoid g)

/-- For a commutative target, the outer class of an automorphism acts as the automorphism. -/
@[simp]
theorem outerAut_coe_smul (φ : MulAut G) (ρ : G →* K) :
    (φ : TauCeti.OuterAut G) • ρ = φ • ρ :=
  rfl

end CommMonoid

end MonoidHom
