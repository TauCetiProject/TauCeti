/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Reflection.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finsupp.Lex
import TauCeti.Data.Finsupp.Weight
import TauCeti.Order.Extension.Refine

/-!
# Reflection orders of a Coxeter system

A reflection order is a linear order on the positive roots in which a positive linear
combination of two distinct roots, if it is a root, lies strictly between them. Via
`CoxeterSystem.posGeometricRootsEquiv`, these orders compare the labels of directed
Bruhat paths.

We construct reflection orders by normalizing the roots by their coefficient sums and
comparing the normalized vectors lexicographically. Placing a chosen simple coordinate
first makes the corresponding simple root greatest. Reversing the order makes it least.
Conjugating the other roots by an extremal simple reflection gives a reflection order
with that simple root at the opposite end.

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

private noncomputable def rootHeight : (I →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (1 : I → ℝ)

private theorem rootHeight_apply (v : I →₀ ℝ) :
    rootHeight v = v.sum (fun _ a ↦ a) := by
  rw [rootHeight, ← Finsupp.weight_eq_linearCombination, Pi.one_def,
    ← Finsupp.degree_eq_weight_one, Finsupp.degree_apply, Finsupp.sum]

private theorem rootHeight_pos (α : cs.posGeometricRoots) : 0 < rootHeight α.val := by
  rw [rootHeight_apply]
  have hpos := (cs.mem_posGeometricRoots.mp α.property).2
  exact Finsupp.sum_pos (fun i hi ↦ lt_of_le_of_ne (hpos.le i)
    (Finsupp.mem_support_iff.mp hi).symm) hpos.ne'

private noncomputable def normalizeRoot (α : cs.posGeometricRoots) : I →₀ ℝ :=
  (rootHeight α.val)⁻¹ • α.val

private theorem normalizeRoot_simplePositiveRoot (i : I) :
    normalizeRoot (cs.simplePositiveRoot i) = Finsupp.single i 1 := by
  classical
  simp [normalizeRoot, rootHeight_apply, Finsupp.sum_single_index]

private theorem normalizeRoot_injective : Function.Injective (normalizeRoot (cs := cs)) := by
  intro α β h
  have hp := (rootHeight_pos α).ne'
  have hα : α.val = (rootHeight α.val * (rootHeight β.val)⁻¹) • β.val := by
    simpa [normalizeRoot, smul_smul, hp] using congrArg (rootHeight α.val • ·) h
  have hc : 0 < rootHeight α.val * (rootHeight β.val)⁻¹ :=
    mul_pos (rootHeight_pos α) (inv_pos.mpr (rootHeight_pos β))
  have heq := (cs.eq_one_or_eq_neg_one_of_smul_mem_geometricRoots
    (cs.mem_posGeometricRoots.mp β.property).1
    (hα ▸ (cs.mem_posGeometricRoots.mp α.property).1)).resolve_right
      (ne_of_gt (neg_one_lt_zero.trans hc))
  exact Subtype.ext (by simpa [heq] using hα)

private theorem normalizeRoot_eq_convexCombination {α β γ : cs.posGeometricRoots} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : γ.val = a • α.val + b • β.val) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c + d = 1 ∧
      normalizeRoot γ = c • normalizeRoot α + d • normalizeRoot β := by
  let h : ℝ := rootHeight γ.val
  have hpos : 0 < h := rootHeight_pos γ
  have hsum : h = a * rootHeight α.val + b * rootHeight β.val := by
    simpa [h, smul_eq_mul] using congrArg rootHeight hγ
  refine ⟨h⁻¹ * a * rootHeight α.val, h⁻¹ * b * rootHeight β.val,
    mul_pos (mul_pos (inv_pos.mpr hpos) ha) (rootHeight_pos α),
    mul_pos (mul_pos (inv_pos.mpr hpos) hb) (rootHeight_pos β), ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, ← mul_add, ← hsum, inv_mul_cancel₀ hpos.ne']
  · simp only [normalizeRoot, smul_smul, mul_assoc,
      mul_inv_cancel₀ (rootHeight_pos α).ne', mul_inv_cancel₀ (rootHeight_pos β).ne', mul_one]
    rw [← smul_smul, ← smul_smul, ← smul_add, ← hγ]

private noncomputable abbrev lexRootOrder [LinearOrder I] : LinearOrder cs.posGeometricRoots :=
  LinearOrder.lift' (toLex ∘ normalizeRoot) (toLex.injective.comp normalizeRoot_injective)

private theorem lexRootOrder_lt_iff [LinearOrder I] {α β : cs.posGeometricRoots} :
    (lexRootOrder (cs := cs)).lt α β ↔
      Finsupp.Lex (· < ·) (· < ·) (normalizeRoot α) (normalizeRoot β) :=
  Iff.rfl

private theorem isReflectionOrder_lexRootOrder [LinearOrder I] :
    cs.IsReflectionOrder (lexRootOrder (cs := cs)) := by
  intro α β γ a b hαβ ha hb hγ
  obtain ⟨c, d, hc, hd, hcd, heq⟩ := normalizeRoot_eq_convexCombination ha hb hγ
  obtain ⟨i, hi, hlt⟩ := lexRootOrder_lt_iff.mp hαβ
  rw [lexRootOrder_lt_iff, lexRootOrder_lt_iff]
  have huntil (j) (hj : j < i) : normalizeRoot γ j = normalizeRoot α j := by
    simpa only [heq, add_apply, smul_apply, ← hi j hj] using
      (Convex.combo_self hcd (normalizeRoot α j))
  have hsegment : normalizeRoot γ i ∈
      openSegment ℝ (normalizeRoot α i) (normalizeRoot β i) :=
    ⟨c, d, hc, hd, hcd, by simp only [heq, add_apply, smul_apply]⟩
  have hbetween := openSegment_subset_Ioo (𝕜 := ℝ) hlt hsegment
  exact ⟨⟨i, fun j hj ↦ (huntil j hj).symm, hbetween.1⟩,
    ⟨i, fun j hj ↦ (huntil j hj).trans (hi j hj), hbetween.2⟩⟩

/-- Every Coxeter system has a reflection order, including those with infinitely many roots. -/
theorem exists_isReflectionOrder (cs : CoxeterSystem M W) :
    ∃ o : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  exact ⟨lexRootOrder, isReflectionOrder_lexRootOrder⟩

private theorem apply_lt_rootHeight (i : I) (β : cs.posGeometricRoots)
    (hβ : β ≠ cs.simplePositiveRoot i) : β.val i < rootHeight β.val := by
  classical
  obtain ⟨hroot, hpos⟩ := cs.mem_posGeometricRoots.mp β.property
  obtain ⟨j, hji, hjpos⟩ := cs.exists_ne_pos_of_mem_geometricRoots hroot hpos
    (fun heq ↦ hβ (Subtype.ext (by simpa using heq)))
  have hmem := Finsupp.mem_support_iff.mpr hjpos.ne'
  rw [rootHeight_apply,
    Finsupp.sum_of_support_subset _ (Finset.subset_insert i β.val.support) _ (fun _ _ ↦ rfl)]
  exact Finset.single_lt_sum hji (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hmem) hjpos (fun k _ _ ↦ hpos.le k)

private theorem normalizeRoot_apply_lt_one {i : I} (β : cs.posGeometricRoots)
    (hβ : β ≠ cs.simplePositiveRoot i) : normalizeRoot β i < 1 := by
  simp only [normalizeRoot, smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact (div_lt_one (rootHeight_pos β)).2 (apply_lt_rootHeight i β hβ)

/-- A chosen simple root can be the greatest root in a reflection order. -/
theorem exists_isReflectionOrder_with_greatest (cs : CoxeterSystem M W) (i : I) :
    ∃ o : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o ∧
      ∀ β, o.le β (cs.simplePositiveRoot i) := by
  classical
  let key (j : I) : Bool := decide (j ≠ i)
  let : LinearOrder I := TauCeti.refineLinearOrder key
  let o := lexRootOrder (cs := cs)
  refine ⟨o, isReflectionOrder_lexRootOrder (cs := cs), fun β ↦ ?_⟩
  by_cases hβ : β = cs.simplePositiveRoot i
  · rw [hβ]
    exact o.le_refl _
  · have hmin (j : I) : ¬ j < i := by
      by_cases hj : j = i
      · subst j
        exact lt_irrefl i
      · have hij : i < j :=
          TauCeti.refineLinearOrder_lt_of_lt key (by simp [key, hj, Bool.lt_iff])
        exact lt_asymm hij
    have hlt : o.lt β (cs.simplePositiveRoot i) :=
      (lexRootOrder_lt_iff (cs := cs)).2 ⟨i, fun j hj ↦ (hmin j hj).elim, by
        simpa [normalizeRoot_simplePositiveRoot] using (normalizeRoot_apply_lt_one β hβ)⟩
    let : Preorder cs.posGeometricRoots := o.toPreorder
    exact le_of_lt hlt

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

private noncomputable abbrev conjRootOrder (o : LinearOrder cs.posGeometricRoots) (i : I) :
    LinearOrder cs.posGeometricRoots := by
  letI := o
  exact LinearOrder.lift' (conjRootKey i)
    (fun _ _ h ↦ (cs.simpleConjRootEquiv i).injective (congrArg (fun p ↦ (ofLex p).2) h))

private theorem conjRootOrder_lt_iff (o : LinearOrder cs.posGeometricRoots) (i : I)
    {α β : cs.posGeometricRoots} :
    (conjRootOrder o i).lt α β ↔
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

private theorem isReflectionOrder_conjRootOrder
    {o : LinearOrder cs.posGeometricRoots} (ho : cs.IsReflectionOrder o) {i : I}
    (hmax : ∀ β, o.le β (cs.simplePositiveRoot i)) :
    cs.IsReflectionOrder (conjRootOrder o i) := by
  intro α β γ a b hαβ ha hb hγ
  rw [conjRootOrder_lt_iff] at hαβ
  have hβ := hαβ.elim And.right (fun h ↦ h.2.1)
  have hγne := cs.ne_simplePositiveRoot_of_nonneg_pos_combination i ha.le hb hγ hβ
  have hmap := congrArg (M.geometricReflection i) hγ
  rw [map_add, map_smul, map_smul, ← coe_simpleConjRootEquiv_of_ne i hγne,
    ← coe_simpleConjRootEquiv_of_ne i hβ] at hmap
  rw [conjRootOrder_lt_iff, conjRootOrder_lt_iff]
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

/-- When a simple root is greatest, conjugation on the other roots gives a reflection order
with that root least. -/
theorem IsReflectionOrder.exists_conj_with_least {o : LinearOrder cs.posGeometricRoots}
    (ho : cs.IsReflectionOrder o) {i : I} (hmax : ∀ β, o.le β (cs.simplePositiveRoot i)) :
    ∃ o' : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o' ∧
      (∀ β, o'.le (cs.simplePositiveRoot i) β) ∧
      ∀ ⦃α β⦄, α ≠ cs.simplePositiveRoot i → β ≠ cs.simplePositiveRoot i →
        (o'.lt α β ↔ o.lt (cs.simpleConjRootEquiv i α) (cs.simpleConjRootEquiv i β)) := by
  refine ⟨conjRootOrder o i, isReflectionOrder_conjRootOrder ho hmax, ?_, ?_⟩
  · intro β
    by_cases hβ : β = cs.simplePositiveRoot i
    · subst β
      exact (conjRootOrder o i).le_refl _
    · exact @le_of_lt _ (conjRootOrder o i).toPreorder _ _
        ((conjRootOrder_lt_iff o i).2 (Or.inl ⟨rfl, hβ⟩))
  · intro α β hα hβ
    simp [conjRootOrder_lt_iff, hα, hβ]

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
