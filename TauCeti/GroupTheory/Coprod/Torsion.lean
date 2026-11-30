/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import TauCeti.GroupTheory.Coprod.Factors
import TauCeti.GroupTheory.CoprodI.Torsion
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Torsion in binary free products

In a binary free product `M ∗ N` of monoids, the products `inl x * inr y` and `inr y * inl x` of
two nonidentity elements from distinct factors have infinite order
(`Monoid.Coprod.not_isOfFinOrder_inl_mul_inr`, `Monoid.Coprod.not_isOfFinOrder_inr_mul_inl`,
`Monoid.Coprod.orderOf_inl_mul_inr_eq_zero`, and `Monoid.Coprod.orderOf_inr_mul_inl_eq_zero`).

When the factors are groups, transporting the indexed classification
`Monoid.CoprodI.isOfFinOrder_iff` across `Monoid.Coprod.equivCoprodI` shows that every
finite-order element of `G ∗ H` is conjugate to an element of `G` or `H` of the same order.

## Main results

* `Monoid.Coprod.not_isOfFinOrder_inl_mul_inr`, `Monoid.Coprod.not_isOfFinOrder_inr_mul_inl`,
  `Monoid.Coprod.orderOf_inl_mul_inr_eq_zero`, `Monoid.Coprod.orderOf_inr_mul_inl_eq_zero`: the
  product of two nonidentity elements from distinct factors of `M ∗ N` has infinite order
  (`orderOf = 0`).
* `Monoid.Coprod.isOfFinOrder_iff`, `Monoid.Coprod.orderOf_eq_iff`: classification of
  finite-order elements and elements of given finite order `n > 1` in a binary free product `G ∗ H`
  of groups.

## References

* R. C. Lyndon, P. E. Schupp, *Combinatorial Group Theory*, Springer, 1977, Chapter IV, §1,
  Theorem 1.4.
* J.-P. Serre, *Trees*, Springer, 1980, Chapter I, §4.2, Corollary 1.
-/

public section

open scoped Monoid.Coprod

namespace Monoid.Coprod

section Monoid

variable {M : Type u₁} {N : Type u₂} [Monoid M] [Monoid N]

/-- In a free product `M ∗ N` of monoids, the product `inl x * inr y` of two nontrivial elements
`x ≠ 1` and `y ≠ 1` has infinite order. -/
theorem not_isOfFinOrder_inl_mul_inr {x : M} {y : N} (hx : x ≠ 1) (hy : y ≠ 1) :
    ¬IsOfFinOrder (inl x * inr y : M ∗ N) := by
  let w : CoprodI.NeWord (Factors M N) false true :=
    CoprodI.NeWord.append
      (CoprodI.NeWord.singleton (M := Factors M N) (i := false) (ULift.up x)
        (by simpa [ULift.ext_iff] using hx))
      Bool.false_ne_true
      (CoprodI.NeWord.singleton (M := Factors M N) (i := true) (ULift.up y)
        (by simpa [ULift.ext_iff] using hy))
  have hprod : w.prod = equivCoprodI (inl x * inr y : M ∗ N) := by
    simp [w, CoprodI.NeWord.append_prod, CoprodI.NeWord.prod_singleton]
  intro hfin
  exact CoprodI.NeWord.not_isOfFinOrder_prod_of_ne Bool.false_ne_true w
    (hprod ▸ (equivCoprodI (M := M) (N := N)).toMonoidHom.isOfFinOrder hfin)

/-- In a free product `M ∗ N` of monoids, the product `inr y * inl x` of two nontrivial elements
`x ≠ 1` and `y ≠ 1` has infinite order. -/
theorem not_isOfFinOrder_inr_mul_inl {x : M} {y : N} (hx : x ≠ 1) (hy : y ≠ 1) :
    ¬IsOfFinOrder (inr y * inl x : M ∗ N) := by
  let e : M ∗ N ≃* N ∗ M := MulEquiv.coprodComm M N
  intro hfin
  exact not_isOfFinOrder_inl_mul_inr hy hx (by simpa [e] using e.toMonoidHom.isOfFinOrder hfin)

/-- In `M ∗ N`, the product `inl x * inr y` of two nonidentity elements from distinct factors has
infinite order (`orderOf = 0`). -/
@[simp]
theorem orderOf_inl_mul_inr_eq_zero {x : M} {y : N} (hx : x ≠ 1) (hy : y ≠ 1) :
    orderOf (inl x * inr y : M ∗ N) = 0 :=
  orderOf_eq_zero (not_isOfFinOrder_inl_mul_inr hx hy)

/-- In `M ∗ N`, the product `inr y * inl x` of two nonidentity elements from distinct factors has
infinite order (`orderOf = 0`). -/
@[simp]
theorem orderOf_inr_mul_inl_eq_zero {x : M} {y : N} (hx : x ≠ 1) (hy : y ≠ 1) :
    orderOf (inr y * inl x : M ∗ N) = 0 :=
  orderOf_eq_zero (not_isOfFinOrder_inr_mul_inl hx hy)

end Monoid

section Group

variable {G : Type u₁} {H : Type u₂} [Group G] [Group H]

/-- **Torsion in a binary free product of groups.** An element of `G ∗ H` has finite order if and
only if it is conjugate to `inl x` for a finite-order element `x : G` or to `inr y` for a
finite-order element `y : H`. -/
theorem isOfFinOrder_iff {g : G ∗ H} :
    IsOfFinOrder g ↔
      (∃ x : G, IsOfFinOrder x ∧ IsConj g (inl x)) ∨
        (∃ y : H, IsOfFinOrder y ∧ IsConj g (inr y)) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hg' : IsOfFinOrder (equivCoprodI g) :=
      (equivCoprodI (M := G) (N := H)).toMonoidHom.isOfFinOrder hg
    rcases CoprodI.isOfFinOrder_iff.mp hg' with h1 | ⟨b, x, -, hx, hconj⟩
    · have hg1 : g = 1 := equivCoprodI.injective (by simpa using h1)
      exact Or.inl ⟨1, IsOfFinOrder.one, by simp [hg1]⟩
    · cases b
      · refine Or.inl ⟨x.down, (MulEquiv.ulift : ULift.{u₂} G ≃* G).toMonoidHom.isOfFinOrder hx, ?_⟩
        have hc := equivCoprodI.symm.toMonoidHom.map_isConj hconj
        rwa [MulEquiv.coe_toMonoidHom, equivCoprodI.symm_apply_apply,
          equivCoprodI_symm_of_false] at hc
      · refine Or.inr ⟨x.down, (MulEquiv.ulift : ULift.{u₁} H ≃* H).toMonoidHom.isOfFinOrder hx, ?_⟩
        have hc := equivCoprodI.symm.toMonoidHom.map_isConj hconj
        rwa [MulEquiv.coe_toMonoidHom, equivCoprodI.symm_apply_apply,
          equivCoprodI_symm_of_true] at hc
  · rintro (⟨x, hx, hconj⟩ | ⟨y, hy, hconj⟩)
    · exact hconj.symm.isOfFinOrder ((inl : G →* G ∗ H).isOfFinOrder hx)
    · exact hconj.symm.isOfFinOrder ((inr : H →* G ∗ H).isOfFinOrder hy)

/-- For `1 < n`, an element of `G ∗ H` has order `n` if and only if it is conjugate to `inl x` for
some `x : G` of order `n` or to `inr y` for some `y : H` of order `n`. -/
theorem orderOf_eq_iff {g : G ∗ H} {n : ℕ} (hn : 1 < n) :
    orderOf g = n ↔
      (∃ x : G, orderOf x = n ∧ IsConj g (inl x)) ∨
        (∃ y : H, orderOf y = n ∧ IsConj g (inr y)) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
    rcases isOfFinOrder_iff.mp hfin with ⟨x, -, hconj⟩ | ⟨y, -, hconj⟩
    · exact Or.inl ⟨x, by rw [← orderOf_injective (inl : G →* G ∗ H) inl_injective x,
        ← hconj.orderOf_eq, hg], hconj⟩
    · exact Or.inr ⟨y, by rw [← orderOf_injective (inr : H →* G ∗ H) inr_injective y,
        ← hconj.orderOf_eq, hg], hconj⟩
  · rintro (⟨x, hx, hconj⟩ | ⟨y, hy, hconj⟩)
    · rw [hconj.orderOf_eq, orderOf_injective (inl : G →* G ∗ H) inl_injective x, hx]
    · rw [hconj.orderOf_eq, orderOf_injective (inr : H →* G ∗ H) inr_injective y, hy]

end Group

end Monoid.Coprod
