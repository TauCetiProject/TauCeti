/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.CoprodI.Word
import TauCeti.GroupTheory.GraphOfGroups.BassSerre.Torsion
import TauCeti.GroupTheory.GraphOfGroups.FreeProduct
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Torsion in indexed free products

Any nonempty reduced word in `Monoid.CoprodI M` whose first and last letters lie in distinct
factors is cyclically reduced of length at least `2`, so its powers concatenate without boundary
cancellation (`Monoid.CoprodI.NeWord.injective_pow_prod_of_ne`) and hence it has infinite order.

When the factors are groups, transporting through the Bass–Serre identification
`TauCeti.GraphOfGroups.coprodIEquivπ₁` with the graph of groups over a star
(`TauCeti.GraphOfGroups.freeProduct`) and applying
`TauCeti.GraphOfGroups.π₁.exists_vertexHom_eq_of_isOfFinOrder` classifies all elements of finite
order in `Monoid.CoprodI G`: every torsion element is either `1` or conjugate to a nonidentity
torsion element of a single factor, of the same order.

## Main results

* `Monoid.CoprodI.NeWord.not_isOfFinOrder_prod_of_ne`,
  `Monoid.CoprodI.NeWord.orderOf_prod_eq_zero_of_ne`: a nonempty reduced word whose endpoints lie
  in distinct factors has infinite order.
* `Monoid.CoprodI.isOfFinOrder_iff`, `Monoid.CoprodI.orderOf_eq_iff`: classification of
  finite-order elements and elements of given finite order `n > 1` in an indexed free product of
  groups.

## References

* R. C. Lyndon, P. E. Schupp, *Combinatorial Group Theory*, Springer, 1977, Chapter IV, §1,
  Theorem 1.4.
* J.-P. Serre, *Trees*, Springer, 1980, Chapter I, §4.2, Corollary 1, and §5.1–§5.5.
-/

public section

namespace Monoid.CoprodI

section Monoid

variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]

namespace NeWord

/-- A nonempty reduced word whose first and last letters lie in distinct factors has infinite
order in `CoprodI M`. -/
theorem not_isOfFinOrder_prod_of_ne {i j : ι} (hij : i ≠ j) (w : NeWord M i j) :
    ¬ IsOfFinOrder w.prod :=
  not_isOfFinOrder_of_injective_pow (injective_pow_prod_of_ne hij w)

/-- The `orderOf` a nonempty reduced word with distinct endpoint factors is `0`. -/
@[simp]
theorem orderOf_prod_eq_zero_of_ne {i j : ι} (hij : i ≠ j) (w : NeWord M i j) :
    orderOf w.prod = 0 :=
  orderOf_eq_zero (not_isOfFinOrder_prod_of_ne hij w)

end NeWord

end Monoid

section Group

open TauCeti GraphOfGroups SerreGraph

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- **Torsion in an indexed free product of groups.** An element of `CoprodI G` has finite order
if and only if it is `1` or conjugate to `of x` for a nonidentity finite-order element `x` of some
factor `G i`. -/
theorem isOfFinOrder_iff {g : CoprodI G} :
    IsOfFinOrder g ↔ g = 1 ∨ ∃ (i : ι) (x : G i), x ≠ 1 ∧ IsOfFinOrder x ∧ IsConj g (of x) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hfin : IsOfFinOrder (coprodIEquivπ₁ G g) :=
      (coprodIEquivπ₁ G).toMonoidHom.isOfFinOrder hg
    obtain ⟨b, p, y, hy, hp⟩ := π₁.exists_vertexHom_eq_of_isOfFinOrder hfin
    rcases starRose.eq_center_or_eq_tip b with rfl | ⟨i, rfl⟩
    · have hy1 : y = 1 := Subsingleton.elim y 1
      rw [hy1, map_one] at hp
      exact Or.inl ((coprodIEquivπ₁ G).injective (by simpa using hp.symm))
    · by_cases hy1 : y = 1
      · rw [hy1, map_one] at hp
        exact Or.inl ((coprodIEquivπ₁ G).injective (by simpa using hp.symm))
      · let s := (dartPrefunctor (freeProduct G PEmpty.{1})).mapPath
          ((starRoseTree ι PEmpty).path (starRose.center ι PEmpty) (starRose.tip _ i))
        have hconj_pi : IsConj (coprodIEquivπ₁ G g) (coprodIEquivπ₁ G (of (i := i) y)) := by
          rw [← hp, coprodIEquivπ₁_of (M := G) (i := i) y,
            π₁.vertexHom_eq_conj_comp_apply s p y]
          exact (isConj_iff.mpr ⟨_, rfl⟩).symm
        have hconj : IsConj g (of (i := i) y) := by
          simpa using (coprodIEquivπ₁ G).symm.toMonoidHom.map_isConj hconj_pi
        exact Or.inr ⟨i, y, hy1, hy, hconj⟩
  · rintro (rfl | ⟨i, x, -, hx, hconj⟩)
    · exact IsOfFinOrder.one
    · exact hconj.symm.isOfFinOrder (of.isOfFinOrder hx)

/-- For `1 < n`, an element of `CoprodI G` has order `n` if and only if it is conjugate to `of x`
for an element `x` of order `n` in some factor `G i`. -/
theorem orderOf_eq_iff {g : CoprodI G} {n : ℕ} (hn : 1 < n) :
    orderOf g = n ↔ ∃ (i : ι) (x : G i), orderOf x = n ∧ IsConj g (of x) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
    rcases isOfFinOrder_iff.mp hfin with rfl | ⟨i, x, -, -, hconj⟩
    · simp at hg
      omega
    · refine ⟨i, x, ?_, hconj⟩
      rw [← orderOf_injective of (of_injective i) x, ← hconj.orderOf_eq, hg]
  · rintro ⟨i, x, hx, hconj⟩
    rw [hconj.orderOf_eq, orderOf_injective of (of_injective i) x, hx]

end Group

end Monoid.CoprodI
