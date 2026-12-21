/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

/-!
# Automorphisms trivial on a quotient by a cyclic subgroup

A finite subgroup of automorphisms of a torsion-free abelian group acting trivially on the
quotient by a cyclic subgroup embeds into the two possible images of its generator.
In additive notation a nonidentity automorphism has the form of a reflection
`x ↦ x - c(x) • a`, with an integral additive functional satisfying `c(a) = 2`.

The cyclic subgroup need not be a direct summand.
-/

public section

namespace MulAut

variable {G : Type*} [CommGroup G] [IsMulTorsionFree G] {a : G} {w : MulAut G}

/-- An automorphism inducing the identity modulo a cyclic subgroup sends its
generator to itself or its inverse. -/
theorem apply_eq_self_or_inv_of_quotient_zpowers
    (hw : ∀ x : G, (w x : G ⧸ Subgroup.zpowers a) = x) :
    w a = a ∨ w a = a⁻¹ := by
  by_cases ha : a = 1
  · simp [ha]
  have hmem (x : G) : w x ∈ Subgroup.zpowers a ↔ x ∈ Subgroup.zpowers a := by
    rw [← QuotientGroup.eq_one_iff, hw, QuotientGroup.eq_one_iff]
  have he : (Subgroup.zpowers a).map w.toMonoidHom = Subgroup.zpowers a := by
    ext x
    rw [Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (hmem y).2 hy,
      fun hx ↦ ⟨w.symm x, (hmem _).1 (by simpa using hx), w.apply_symm_apply x⟩⟩
  rw [MonoidHom.map_zpowers] at he
  exact ((Subgroup.zpowers_eq_zpowers_iff
    (not_isOfFinOrder_of_isMulTorsionFree ha)).1 he.symm).imp Eq.symm Eq.symm

/-- A finite-order automorphism that fixes a cyclic subgroup pointwise and induces the
identity on the quotient is the identity. -/
theorem eq_one_of_isOfFinOrder_of_quotient_zpowers (hfin : IsOfFinOrder w)
    (hw : ∀ x : G, (w x : G ⧸ Subgroup.zpowers a) = x) (ha : w a = a) :
    w = 1 := by
  obtain ⟨n, hn, hp⟩ := hfin.exists_pow_eq_one
  ext x
  have hmem := QuotientGroup.eq_iff_div_mem.mp (hw x)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hfix : w (w x / x) = w x / x := by rw [← hm, map_zpow, ha]
  have hpow (j : ℕ) : (w ^ j) x = x * (w x / x) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply, ih, map_mul, map_pow, hfix, pow_succ']
      rw [← mul_assoc, mul_comm x, div_mul_cancel]
  have h := hpow n
  rw [hp, one_apply, eq_comm, mul_eq_left] at h
  have hdiv : w x / x = 1 := (pow_eq_one_iff_left hn.ne').1 h
  simpa only [one_apply, div_eq_one] using hdiv

end MulAut

namespace Subgroup

variable {G : Type*} [CommGroup G] [IsMulTorsionFree G]

/-- Evaluation at the cyclic generator is injective on a finite group of automorphisms
acting trivially modulo that generator. -/
theorem injective_eval_of_quotient_zpowers (W : Subgroup (MulAut G)) [Finite W] (a : G)
    (hW : ∀ w : W, ∀ x : G, ((w : MulAut G) x : G ⧸ Subgroup.zpowers a) = x) :
    Function.Injective (fun w : W ↦ (w : MulAut G) a) := by
  intro u v huv
  dsimp only at huv
  have hw : (u⁻¹ * v : W) = 1 := by
    apply Subtype.ext
    apply MulAut.eq_one_of_isOfFinOrder_of_quotient_zpowers
      (a := a) (W.subtype.isOfFinOrder (isOfFinOrder_of_finite (u⁻¹ * v)))
      (hW (u⁻¹ * v))
    exact (show (u : MulAut G)⁻¹ ((v : MulAut G) a) = a by
      rw [← huv, MulAut.inv_apply_self])
  exact inv_mul_eq_one.mp hw

/-- A finite group of automorphisms of a torsion-free abelian group acting trivially on the
quotient by a cyclic subgroup has at most two elements. -/
theorem enatCard_le_two_of_quotient_zpowers (W : Subgroup (MulAut G)) [Finite W] {a : G}
    (hW : ∀ w : W, ∀ x : G, ((w : MulAut G) x : G ⧸ Subgroup.zpowers a) = x) :
    ENat.card W ≤ 2 := by
  classical
  let f (w : W) : Bool := decide ((w : MulAut G) a = a)
  have hf : Function.Injective f := by
    intro u v huv
    apply W.injective_eval_of_quotient_zpowers a hW
    have hu := MulAut.apply_eq_self_or_inv_of_quotient_zpowers (hW u)
    have hv := MulAut.apply_eq_self_or_inv_of_quotient_zpowers (hW v)
    by_cases h : a⁻¹ = a <;>
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all [f]
  simpa [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card] using
    ENat.card_le_card_of_injective hf

end Subgroup

namespace AddMonoidHom

variable {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]

/-- An endomorphism inducing the identity modulo `ℤa` and negating `a ≠ 0` is a reflection
with a unique integral coefficient homomorphism. -/
theorem existsUnique_reflection_of_sub_mem_zmultiples (w : A →+ A) {a : A} (ha : a ≠ 0)
    (hw : ∀ x : A, x - w x ∈ AddSubgroup.zmultiples a) (hneg : w a = -a) :
    ∃! c : A →+ ℤ, c a = 2 ∧ ∀ x : A, w x = x - c x • a := by
  let d : A →+ A := AddMonoidHom.id A - w
  let c : A →+ ℤ := (AddSubgroup.zmultiplesEquivInt ha).toAddMonoidHom.comp
    (d.codRestrict (AddSubgroup.zmultiples a) hw)
  have hc (x : A) : c x • a = x - w x := by
    rw [← AddSubgroup.coe_zmultiplesEquivInt_symm_apply ha (c x)]
    exact congrArg Subtype.val ((AddSubgroup.zmultiplesEquivInt ha).symm_apply_apply
      (⟨x - w x, hw x⟩ : AddSubgroup.zmultiples a))
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · apply (IsAddTorsionFree.zsmul_left_injective ha)
    dsimp only
    rw [hc, hneg, sub_neg_eq_add, two_zsmul]
  · intro x
    rw [hc]
    abel
  · intro c' hc'
    ext x
    apply (IsAddTorsionFree.zsmul_left_injective ha)
    dsimp only
    rw [hc, hc'.2 x]
    abel

end AddMonoidHom
