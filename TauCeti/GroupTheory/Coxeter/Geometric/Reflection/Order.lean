/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Reflection.Basic
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Order.Module.Synonym
import Mathlib.Analysis.Convex.Segment
import TauCeti.Data.Finsupp.Order
import TauCeti.Data.Finsupp.Weight
import TauCeti.Order.Extension.Refine

/-!
# Reflection orders of a Coxeter system

A reflection order is a linear order on the positive roots in which a positive linear
combination of two distinct roots, if it is a root, lies strictly between them. Via
`CoxeterSystem.posGeometricRootsEquiv`, these orders compare the labels of directed
Bruhat paths.

We construct reflection orders by normalizing the roots by their coefficient sums and
comparing the normalized vectors lexicographically (`CoxeterSystem.lexRootOrder`). Placing a
chosen simple coordinate first makes the corresponding simple root greatest. Reversing the
order makes it least.

Conjugating the other roots by an extremal simple reflection gives a reflection order
with that simple root at the opposite end. `CoxeterSystem.lowerConjRootOrder` moves the simple
root to the bottom and `CoxeterSystem.upperConjRootOrder` moves it to the top. On reflection
orders with the appropriate extremal simple root the two operations are mutually inverse.

## Main definitions

* `CoxeterSystem.IsReflectionOrder`: the convex betweenness condition.
* `CoxeterSystem.lexRootOrder`: the lexicographic order of normalized positive roots.
* `CoxeterSystem.lowerConjRootOrder` and `CoxeterSystem.upperConjRootOrder`: conjugation by a
  simple reflection, with its simple root made least, respectively greatest.

## Main results

* `CoxeterSystem.isReflectionOrder_lexRootOrder` and `CoxeterSystem.exists_isReflectionOrder`:
  existence of reflection orders.
* `CoxeterSystem.IsReflectionOrder.lowerConjRootOrder` and
  `CoxeterSystem.IsReflectionOrder.upperConjRootOrder`: the simple-reflection conjugation laws.
* `CoxeterSystem.upperConjRootOrder_lowerConjRootOrder` and
  `CoxeterSystem.lowerConjRootOrder_upperConjRootOrder`: the two conjugations are mutually
  inverse.

## References

* M. J. Dyer, *Hecke algebras and shellings of Bruhat intervals*,
  Compositio Math. 89 (1993), §2.2, Proposition 2.3, Remark 2.4(i), and the extremal cases
  of Proposition 2.5.
-/

public section

namespace CoxeterSystem

variable {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)

/-- The convex betweenness condition for a reflection order on the positive roots. -/
def IsReflectionOrder (o : LinearOrder cs.posGeometricRoots) : Prop :=
  ∀ ⦃α β γ : cs.posGeometricRoots⦄ ⦃a b : ℝ⦄, o.lt α β → 0 < a → 0 < b →
    γ.val = a • α.val + b • β.val → o.lt α γ ∧ o.lt γ β

variable {cs}

/-- A linear order is a reflection order exactly when positive root combinations lie between
their ordered endpoints. -/
theorem isReflectionOrder_iff {o : LinearOrder cs.posGeometricRoots} :
    cs.IsReflectionOrder o ↔
      ∀ ⦃α β γ : cs.posGeometricRoots⦄ ⦃a b : ℝ⦄, o.lt α β → 0 < a → 0 < b →
        γ.val = a • α.val + b • β.val → o.lt α γ ∧ o.lt γ β :=
  (Iff.rfl)

/-- Reversing a reflection order gives a reflection order. -/
theorem IsReflectionOrder.dual {o : LinearOrder cs.posGeometricRoots}
    (ho : cs.IsReflectionOrder o) : cs.IsReflectionOrder (@OrderDual.instLinearOrder _ o) := by
  intro α β γ a b hαβ ha hb hγ
  exact (isReflectionOrder_iff.mp ho hαβ hb ha (by rw [add_comm, ← hγ])).symm

private theorem degree_pos (α : cs.posGeometricRoots) : 0 < α.val.degree :=
  Finsupp.degree_pos (cs.mem_posGeometricRoots.mp α.property).2

private noncomputable def normalizeRoot (α : cs.posGeometricRoots) : I →₀ ℝ :=
  α.val.degree⁻¹ • α.val

private theorem normalizeRoot_simplePositiveRoot (i : I) :
    normalizeRoot (cs.simplePositiveRoot i) = Finsupp.single i 1 := by
  simp [normalizeRoot]

private theorem normalizeRoot_injective : Function.Injective (normalizeRoot (cs := cs)) := by
  intro α β h
  have hp := (degree_pos α).ne'
  have hα : α.val = (α.val.degree * β.val.degree⁻¹) • β.val := by
    simpa [normalizeRoot, smul_smul, hp] using congrArg (α.val.degree • ·) h
  have hc : 0 < α.val.degree * β.val.degree⁻¹ :=
    mul_pos (degree_pos α) (inv_pos.mpr (degree_pos β))
  have heq := (cs.eq_one_or_eq_neg_one_of_smul_mem_geometricRoots
    (cs.mem_posGeometricRoots.mp β.property).1
    (hα ▸ (cs.mem_posGeometricRoots.mp α.property).1)).resolve_right
      (ne_of_gt (neg_one_lt_zero.trans hc))
  exact Subtype.ext (by simpa [heq] using hα)

private theorem normalizeRoot_mem_openSegment {α β γ : cs.posGeometricRoots} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : γ.val = a • α.val + b • β.val) :
    toLex (normalizeRoot γ) ∈
      openSegment ℝ (toLex (normalizeRoot α)) (toLex (normalizeRoot β)) := by
  have hpos := degree_pos γ
  have hsum : γ.val.degree = a * α.val.degree + b * β.val.degree := by
    simpa [Finsupp.degree_smul] using congrArg Finsupp.degree hγ
  refine ⟨γ.val.degree⁻¹ * a * α.val.degree, γ.val.degree⁻¹ * b * β.val.degree,
    mul_pos (mul_pos (inv_pos.mpr hpos) ha) (degree_pos α),
    mul_pos (mul_pos (inv_pos.mpr hpos) hb) (degree_pos β), ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, ← mul_add, ← hsum, inv_mul_cancel₀ hpos.ne']
  · rw [← toLex_smul, ← toLex_smul, ← toLex_add]
    simp only [normalizeRoot, smul_smul, mul_assoc,
      mul_inv_cancel₀ (degree_pos α).ne', mul_inv_cancel₀ (degree_pos β).ne', mul_one]
    rw [← smul_smul, ← smul_smul, ← smul_add, ← hγ]

variable (cs) in
/-- The lexicographic order on the positive roots, for a linear order on the simple roots:
roots are normalized to have coefficient sum one and then compared lexicographically. -/
@[implicit_reducible]
noncomputable def lexRootOrder [LinearOrder I] : LinearOrder cs.posGeometricRoots :=
  LinearOrder.lift' (toLex ∘ normalizeRoot) (toLex.injective.comp normalizeRoot_injective)

/-- The lexicographic root order compares the roots divided by their coefficient sums. -/
theorem lexRootOrder_lt_iff [LinearOrder I] {α β : cs.posGeometricRoots} :
    cs.lexRootOrder.lt α β ↔
      toLex (α.val.degree⁻¹ • α.val) < toLex (β.val.degree⁻¹ • β.val) :=
  (Iff.rfl)

/-- The lexicographic root order is a reflection order. -/
theorem isReflectionOrder_lexRootOrder [LinearOrder I] :
    cs.IsReflectionOrder cs.lexRootOrder := by
  intro α β γ a b hαβ ha hb hγ
  exact openSegment_subset_Ioo (𝕜 := ℝ) (lexRootOrder_lt_iff.mp hαβ)
    (normalizeRoot_mem_openSegment ha hb hγ)

/-- Every Coxeter system has a reflection order, including those with infinitely many roots. -/
theorem exists_isReflectionOrder (cs : CoxeterSystem M W) :
    ∃ o : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  exact ⟨cs.lexRootOrder, isReflectionOrder_lexRootOrder⟩

private theorem apply_lt_degree (i : I) (β : cs.posGeometricRoots)
    (hβ : β ≠ cs.simplePositiveRoot i) : β.val i < β.val.degree := by
  classical
  obtain ⟨hroot, hpos⟩ := cs.mem_posGeometricRoots.mp β.property
  obtain ⟨j, hji, hjpos⟩ := cs.exists_ne_pos_of_mem_geometricRoots hroot hpos
    (fun heq ↦ hβ (Subtype.ext (by simpa using heq)))
  have hmem := Finsupp.mem_support_iff.mpr hjpos.ne'
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_insert i β.val.support)
    fun _ _ hk ↦ Finsupp.notMem_support_iff.mp hk]
  exact Finset.single_lt_sum hji (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hmem) hjpos (fun k _ _ ↦ hpos.le k)

private theorem normalizeRoot_apply_lt_one {i : I} (β : cs.posGeometricRoots)
    (hβ : β ≠ cs.simplePositiveRoot i) : normalizeRoot β i < 1 := by
  simp only [normalizeRoot, smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact (div_lt_one (degree_pos β)).2 (apply_lt_degree i β hβ)

/-- In the lexicographic root order the simple root of the least index is the greatest root. -/
theorem lexRootOrder_le_simplePositiveRoot [LinearOrder I] {i : I} (hi : ∀ j, i ≤ j)
    (β : cs.posGeometricRoots) : cs.lexRootOrder.le β (cs.simplePositiveRoot i) := by
  by_cases hβ : β = cs.simplePositiveRoot i
  · rw [hβ]
    exact cs.lexRootOrder.le_refl _
  · have hlt : cs.lexRootOrder.lt β (cs.simplePositiveRoot i) :=
      Finsupp.Lex.lt_iff.2 ⟨i, fun j hj ↦ ((hi j).not_gt hj).elim, by
        simpa [normalizeRoot_simplePositiveRoot] using normalizeRoot_apply_lt_one β hβ⟩
    exact @le_of_lt _ cs.lexRootOrder.toPreorder _ _ hlt

/-- A chosen simple root can be the greatest root in a reflection order. -/
theorem exists_isReflectionOrder_with_greatest (cs : CoxeterSystem M W) (i : I) :
    ∃ o : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o ∧
      ∀ β, o.le β (cs.simplePositiveRoot i) := by
  classical
  let key (j : I) : Bool := decide (j ≠ i)
  let : LinearOrder I := TauCeti.refineLinearOrder key
  refine ⟨cs.lexRootOrder, isReflectionOrder_lexRootOrder,
    lexRootOrder_le_simplePositiveRoot fun j ↦ ?_⟩
  by_cases hj : j = i
  · exact hj.ge
  · exact (TauCeti.refineLinearOrder_lt_of_lt key (by simp [key, hj, Bool.lt_iff])).le

/-- A chosen simple root can be the least root in a reflection order. -/
theorem exists_isReflectionOrder_with_least (cs : CoxeterSystem M W) (i : I) :
    ∃ o : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o ∧
      ∀ β, o.le (cs.simplePositiveRoot i) β := by
  obtain ⟨o, ho, hmax⟩ := cs.exists_isReflectionOrder_with_greatest i
  exact ⟨_, ho.dual, hmax⟩

private noncomputable def conjRootKey (i : I) (β : cs.posGeometricRoots) :
    Bool ×ₗ cs.posGeometricRoots := by
  classical
  exact toLex (decide (β ≠ cs.simplePositiveRoot i), cs.simpleConjRootEquiv i β)

/-- Conjugation of a linear order on the positive roots by a simple reflection, with its simple
root made least. The other roots are compared after conjugation. When the simple root is greatest
in a reflection order, the result is a reflection order. -/
@[implicit_reducible]
noncomputable def lowerConjRootOrder (o : LinearOrder cs.posGeometricRoots) (i : I) :
    LinearOrder cs.posGeometricRoots := by
  letI := o
  exact LinearOrder.lift' (conjRootKey i)
    (fun _ _ h ↦ (cs.simpleConjRootEquiv i).injective (congrArg (fun p ↦ (ofLex p).2) h))

/-- In the lowered order the simple root lies below every other root, and the other roots are
compared after conjugation. -/
theorem lowerConjRootOrder_lt_iff (o : LinearOrder cs.posGeometricRoots) (i : I)
    {α β : cs.posGeometricRoots} :
    (lowerConjRootOrder o i).lt α β ↔
      (α = cs.simplePositiveRoot i ∧ β ≠ cs.simplePositiveRoot i) ∨
      (α ≠ cs.simplePositiveRoot i ∧ β ≠ cs.simplePositiveRoot i ∧
        o.lt (cs.simpleConjRootEquiv i α) (cs.simpleConjRootEquiv i β)) := by
  let : LT cs.posGeometricRoots := o.toLT
  refine (Prod.Lex.lt_iff (x := conjRootKey i α) (y := conjRootKey i β)).trans ?_
  by_cases hα : α = cs.simplePositiveRoot i <;> by_cases hβ : β = cs.simplePositiveRoot i
  · subst α β
    simp [conjRootKey, o.lt_iff_le_not_ge]
  all_goals simp [conjRootKey, hα, hβ, Bool.lt_iff]

private theorem simpleConjRootEquiv_lt_simplePositiveRoot_of_ne
    {o : LinearOrder cs.posGeometricRoots} {i : I}
    (hmax : ∀ β, o.le β (cs.simplePositiveRoot i)) {β : cs.posGeometricRoots}
    (hβ : β ≠ cs.simplePositiveRoot i) :
    o.lt (cs.simpleConjRootEquiv i β) (cs.simplePositiveRoot i) := by
  exact @lt_of_le_of_ne _ o.toPartialOrder _ _ (hmax _)
    (fun heq ↦ hβ ((simpleConjRootEquiv_eq_simplePositiveRoot_iff i).mp heq))

/-- **Lowering a greatest simple root.** Conjugating a reflection order by a simple reflection
whose root is greatest gives a reflection order. -/
theorem IsReflectionOrder.lowerConjRootOrder
    {o : LinearOrder cs.posGeometricRoots} (ho : cs.IsReflectionOrder o) {i : I}
    (hmax : ∀ β, o.le β (cs.simplePositiveRoot i)) :
    cs.IsReflectionOrder (CoxeterSystem.lowerConjRootOrder o i) := by
  intro α β γ a b hαβ ha hb hγ
  rw [lowerConjRootOrder_lt_iff] at hαβ
  have hβ := hαβ.elim And.right (fun h ↦ h.2.1)
  have hγne := cs.ne_simplePositiveRoot_of_nonneg_pos_combination i ha.le hb hγ hβ
  have hmap := congrArg (M.geometricReflection i) hγ
  rw [map_add, map_smul, map_smul, ← coe_simpleConjRootEquiv_of_ne i hγne,
    ← coe_simpleConjRootEquiv_of_ne i hβ] at hmap
  rw [lowerConjRootOrder_lt_iff, lowerConjRootOrder_lt_iff]
  rcases hαβ with ⟨rfl, _⟩ | ⟨hα, _, hlt⟩
  · refine ⟨Or.inl ⟨rfl, hγne⟩, Or.inr ⟨hγne, hβ, ?_⟩⟩
    rw [cs.coe_simplePositiveRoot, M.geometricReflection_apply_single_self,
      ← cs.coe_simplePositiveRoot] at hmap
    -- Move the negated simple-root term to the other side to recover a positive combination.
    have heq : (cs.simpleConjRootEquiv i β).val =
        b⁻¹ • (cs.simpleConjRootEquiv i γ).val + (b⁻¹ * a) • (cs.simplePositiveRoot i).val := by
      simp only [hmap, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
      abel
    exact ((isReflectionOrder_iff.mp ho) (simpleConjRootEquiv_lt_simplePositiveRoot_of_ne hmax hγne)
      (inv_pos.mpr hb) (mul_pos (inv_pos.mpr hb) ha) heq).1
  · rw [← coe_simpleConjRootEquiv_of_ne i hα] at hmap
    obtain ⟨hαγ, hγβ⟩ := isReflectionOrder_iff.mp ho hlt ha hb hmap
    exact ⟨Or.inr ⟨hα, hγne, hαγ⟩, Or.inr ⟨hγne, hβ, hγβ⟩⟩

/-- The simple root is least in the lowered order. -/
theorem simplePositiveRoot_le_lowerConjRootOrder (o : LinearOrder cs.posGeometricRoots) (i : I)
    (β : cs.posGeometricRoots) : (lowerConjRootOrder o i).le (cs.simplePositiveRoot i) β := by
  by_cases hβ : β = cs.simplePositiveRoot i
  · rw [hβ]
    exact (lowerConjRootOrder o i).le_refl _
  · exact @le_of_lt _ (lowerConjRootOrder o i).toPreorder _ _
      ((lowerConjRootOrder_lt_iff o i).2 (Or.inl ⟨rfl, hβ⟩))

/-- Conjugation of a linear order on the positive roots by a simple reflection, with its simple
root made greatest. The other roots are compared after conjugation. When the simple root is least
in a reflection order, the result is a reflection order. -/
@[implicit_reducible]
noncomputable def upperConjRootOrder (o : LinearOrder cs.posGeometricRoots) (i : I) :
    LinearOrder cs.posGeometricRoots :=
  @OrderDual.instLinearOrder _ (lowerConjRootOrder (@OrderDual.instLinearOrder _ o) i)

/-- In the raised order the simple root lies above every other root, and the other roots are
compared after conjugation. -/
theorem upperConjRootOrder_lt_iff (o : LinearOrder cs.posGeometricRoots) (i : I)
    {α β : cs.posGeometricRoots} :
    (upperConjRootOrder o i).lt α β ↔
      (α ≠ cs.simplePositiveRoot i ∧ β = cs.simplePositiveRoot i) ∨
      (α ≠ cs.simplePositiveRoot i ∧ β ≠ cs.simplePositiveRoot i ∧
        o.lt (cs.simpleConjRootEquiv i α) (cs.simpleConjRootEquiv i β)) := by
  refine (lowerConjRootOrder_lt_iff (@OrderDual.instLinearOrder _ o) i (α := β) (β := α)).trans ?_
  exact or_congr and_comm and_left_comm

/-- The simple root is greatest in the raised order. -/
theorem upperConjRootOrder_le_simplePositiveRoot (o : LinearOrder cs.posGeometricRoots) (i : I)
    (β : cs.posGeometricRoots) : (upperConjRootOrder o i).le β (cs.simplePositiveRoot i) :=
  simplePositiveRoot_le_lowerConjRootOrder (@OrderDual.instLinearOrder _ o) i β

/-- **Raising a least simple root.** Conjugating a reflection order by a simple reflection whose
root is least gives a reflection order. -/
theorem IsReflectionOrder.upperConjRootOrder {o : LinearOrder cs.posGeometricRoots}
    (ho : cs.IsReflectionOrder o) {i : I} (hmin : ∀ β, o.le (cs.simplePositiveRoot i) β) :
    cs.IsReflectionOrder (CoxeterSystem.upperConjRootOrder o i) :=
  (ho.dual.lowerConjRootOrder hmin).dual

/-- **Raising undoes lowering**, for an order in which the simple root is greatest. -/
theorem upperConjRootOrder_lowerConjRootOrder {o : LinearOrder cs.posGeometricRoots} {i : I}
    (hmax : ∀ β, o.le β (cs.simplePositiveRoot i)) :
    upperConjRootOrder (lowerConjRootOrder o i) i = o := by
  refine LinearOrder.ext_lt fun α β ↦ ?_
  refine (upperConjRootOrder_lt_iff _ i).trans ?_
  simp only [lowerConjRootOrder_lt_iff, ne_eq, simpleConjRootEquiv_eq_simplePositiveRoot_iff,
    simpleConjRootEquiv_apply_apply]
  by_cases hα : α = cs.simplePositiveRoot i
  · simpa [hα] using hmax β
  · by_cases hβ : β = cs.simplePositiveRoot i
    · simpa [hα, hβ] using @lt_of_le_of_ne _ o.toPartialOrder _ _ (hmax α) hα
    · simp [hα, hβ]

/-- **Lowering undoes raising**, for an order in which the simple root is least. -/
theorem lowerConjRootOrder_upperConjRootOrder {o : LinearOrder cs.posGeometricRoots} {i : I}
    (hmin : ∀ β, o.le (cs.simplePositiveRoot i) β) :
    lowerConjRootOrder (upperConjRootOrder o i) i = o :=
  congrArg (@OrderDual.instLinearOrder _)
    (upperConjRootOrder_lowerConjRootOrder (o := @OrderDual.instLinearOrder _ o) hmin)

/-- When a simple root is greatest, conjugation on the other roots gives a reflection order
with that root least. -/
theorem IsReflectionOrder.exists_conj_with_least {o : LinearOrder cs.posGeometricRoots}
    (ho : cs.IsReflectionOrder o) {i : I} (hmax : ∀ β, o.le β (cs.simplePositiveRoot i)) :
    ∃ o' : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o' ∧
      (∀ β, o'.le (cs.simplePositiveRoot i) β) ∧
      ∀ ⦃α β⦄, α ≠ cs.simplePositiveRoot i → β ≠ cs.simplePositiveRoot i →
        (o'.lt α β ↔ o.lt (cs.simpleConjRootEquiv i α) (cs.simpleConjRootEquiv i β)) :=
  ⟨_, ho.lowerConjRootOrder hmax, simplePositiveRoot_le_lowerConjRootOrder o i,
    fun _ _ hα hβ ↦ by simp [lowerConjRootOrder_lt_iff, hα, hβ]⟩

/-- When a simple root is least, conjugation on the other roots gives a reflection order
with that root greatest. -/
theorem IsReflectionOrder.exists_conj_with_greatest {o : LinearOrder cs.posGeometricRoots}
    (ho : cs.IsReflectionOrder o) {i : I} (hmin : ∀ β, o.le (cs.simplePositiveRoot i) β) :
    ∃ o' : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o' ∧
      (∀ β, o'.le β (cs.simplePositiveRoot i)) ∧
      ∀ ⦃α β⦄, α ≠ cs.simplePositiveRoot i → β ≠ cs.simplePositiveRoot i →
        (o'.lt α β ↔ o.lt (cs.simpleConjRootEquiv i α) (cs.simpleConjRootEquiv i β)) := by
  obtain ⟨o', ho', hmin', hconj⟩ := ho.dual.exists_conj_with_least hmin
  exact ⟨_, ho'.dual, hmin', fun _ _ hα hβ ↦ hconj hβ hα⟩

end CoxeterSystem
