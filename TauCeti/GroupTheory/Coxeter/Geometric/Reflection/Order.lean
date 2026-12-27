/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Reflection.Basic
import Mathlib.Data.Finsupp.Lex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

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

/-- The simple root at a given index, as a positive root. -/
noncomputable def simplePositiveRoot (i : I) : cs.posGeometricRoots :=
  ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩

/-- The underlying vector of a simple positive root is the corresponding basis vector. -/
@[simp]
theorem coe_simplePositiveRoot (i : I) :
    (cs.simplePositiveRoot i).val = Finsupp.single i 1 :=
  (rfl)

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
  Finsupp.linearCombination ℝ fun _ ↦ 1

private theorem rootHeight_apply (v : I →₀ ℝ) : rootHeight v = v.sum (fun _ x ↦ x) := by
  simp [rootHeight, Finsupp.linearCombination_apply]

private theorem rootHeight_pos (α : cs.posGeometricRoots) : 0 < rootHeight α.val := by
  rw [rootHeight_apply]
  have hpos := (cs.mem_posGeometricRoots.mp α.property).2
  exact Finsupp.sum_pos (fun i hi ↦ lt_of_le_of_ne (hpos.le i)
    (Finsupp.mem_support_iff.mp hi).symm) hpos.ne'

private noncomputable def normalizeRoot (α : cs.posGeometricRoots) : I →₀ ℝ :=
  (rootHeight α.val)⁻¹ • α.val

private theorem normalizeRoot_injective : Function.Injective (normalizeRoot (cs := cs)) := by
  intro α β h
  have hp := (rootHeight_pos α).ne'
  have hα : α.val = (rootHeight α.val * (rootHeight β.val)⁻¹) • β.val := by
    simpa [normalizeRoot, smul_smul, hp] using congrArg (rootHeight α.val • ·) h
  have hb : M.geometricForm β.val β = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β.property).1
  have ha : M.geometricForm α.val α = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp α.property).1
  rw [hα] at ha
  have hs : (rootHeight α.val * (rootHeight β.val)⁻¹) ^ 2 = 1 := by
    simpa [map_smul, LinearMap.smul_apply, smul_eq_mul, hb, pow_two] using ha
  have hc : 0 < rootHeight α.val * (rootHeight β.val)⁻¹ :=
    mul_pos (rootHeight_pos α) (inv_pos.mpr (rootHeight_pos β))
  have heq : rootHeight α.val * (rootHeight β.val)⁻¹ = 1 := by nlinarith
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
    rw [heq, add_apply, smul_apply, smul_apply, hi j hj, smul_eq_mul, smul_eq_mul,
      ← add_mul, hcd, one_mul]
  have hat : normalizeRoot γ i = c * normalizeRoot α i + d * normalizeRoot β i := by
    simp [heq, smul_eq_mul]
  refine ⟨⟨i, fun j hj ↦ (huntil j hj).symm, ?_⟩,
    ⟨i, fun j hj ↦ (huntil j hj).trans (hi j hj), ?_⟩⟩
  · nlinarith [mul_pos hd (sub_pos.mpr hlt),
      congrArg (· * normalizeRoot α i) hcd]
  · nlinarith [mul_pos hc (sub_pos.mpr hlt),
      congrArg (· * normalizeRoot β i) hcd]

/-- Every Coxeter system has a reflection order, including those with infinitely many roots. -/
theorem exists_isReflectionOrder (cs : CoxeterSystem M W) :
    ∃ o : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  exact ⟨lexRootOrder, isReflectionOrder_lexRootOrder⟩

private theorem exists_apply_pos_of_ne_simplePositiveRoot (i : I) {β : cs.posGeometricRoots}
    (hβ : β ≠ cs.simplePositiveRoot i) : ∃ j ≠ i, 0 < β.val j := by
  obtain ⟨hroot, hpos⟩ := cs.mem_posGeometricRoots.mp β.property
  by_contra! h
  have hzero (j : I) (hj : j ≠ i) : β.val j = 0 := le_antisymm (h j hj) (hpos.le j)
  rcases cs.eq_single_or_eq_neg_single_of_mem_geometricRoots hroot hzero with heq | heq
  · exact hβ (Subtype.ext (by simpa using heq))
  · exact (Finsupp.single_nonneg.mpr zero_le_one).not_gt (neg_pos.mp (heq ▸ hpos))

private theorem apply_lt_rootHeight (i : I) (β : cs.posGeometricRoots)
    (hβ : β ≠ cs.simplePositiveRoot i) : β.val i < rootHeight β.val := by
  classical
  have hnonneg (j : I) : 0 ≤ β.val j := (cs.mem_posGeometricRoots.mp β.property).2.le j
  obtain ⟨j, hji, hjpos⟩ := exists_apply_pos_of_ne_simplePositiveRoot i hβ
  have hmem := Finsupp.mem_support_iff.mpr hjpos.ne'
  rw [rootHeight_apply, Finsupp.sum]
  by_cases hi : i ∈ β.val.support
  · rw [← Finset.add_sum_erase _ _ hi, lt_add_iff_pos_right]
    exact Finset.sum_pos' (fun k _ ↦ hnonneg k)
      ⟨j, Finset.mem_erase.mpr ⟨hji, hmem⟩, hjpos⟩
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Finset.sum_pos' (fun k _ ↦ hnonneg k) ⟨j, hmem, hjpos⟩

private theorem normalizeRoot_apply_lt_one {i : I} (β : cs.posGeometricRoots)
    (hβ : β ≠ cs.simplePositiveRoot i) : normalizeRoot β i < 1 := by
  simp only [normalizeRoot, smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact (div_lt_one (rootHeight_pos β)).2 (apply_lt_rootHeight i β hβ)

/-- A chosen simple root can be the greatest root in a reflection order. -/
theorem exists_isReflectionOrder_with_greatest (cs : CoxeterSystem M W) (i : I) :
    ∃ o : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o ∧
      ∀ β, o.le β (cs.simplePositiveRoot i) := by
  classical
  let base : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let key (j : I) : Bool ×ₗ I := toLex (decide (j ≠ i), j)
  let first : LinearOrder I :=
    @LinearOrder.lift' _ _ (@Prod.Lex.instLinearOrder _ _ inferInstance base)
      key (fun _ _ h ↦ congrArg (fun p ↦ (ofLex p).2) h)
  let o := @lexRootOrder _ _ _ _ cs first
  refine ⟨o, @isReflectionOrder_lexRootOrder _ _ _ _ cs first, fun β ↦ ?_⟩
  by_cases hβ : β = cs.simplePositiveRoot i
  · rw [hβ]
    exact o.le_refl _
  · have hmin (j : I) : ¬ first.lt j i := by
      intro hji
      rcases (@Prod.Lex.toLex_lt_toLex Bool I inferInstance base.toLT
        (ofLex (key j)) (ofLex (key i))).mp hji with h | ⟨h, hj⟩
      · simp [key, Bool.lt_iff] at h
      · have : j = i := by simpa [key] using h
        subst j
        exact (@lt_irrefl I base.toPreorder i) hj
    apply @le_of_lt _ o.toPreorder
    exact (@lexRootOrder_lt_iff _ _ _ _ cs first _ _).2
      ⟨i, fun j hj ↦ (hmin j hj).elim, by
        simpa [normalizeRoot, rootHeight, Finsupp.linearCombination_single] using
          (normalizeRoot_apply_lt_one β hβ)⟩

/-- A chosen simple root can be the least root in a reflection order. -/
theorem exists_isReflectionOrder_with_least (cs : CoxeterSystem M W) (i : I) :
    ∃ o : LinearOrder cs.posGeometricRoots, cs.IsReflectionOrder o ∧
      ∀ β, o.le (cs.simplePositiveRoot i) β := by
  obtain ⟨o, ho, hmax⟩ := cs.exists_isReflectionOrder_with_greatest i
  exact ⟨_, ho.dual, hmax⟩

private theorem simpleReflection_mapsTo_compl (i : I) {β : cs.posGeometricRoots}
    (hβ : β ≠ cs.simplePositiveRoot i) :
    M.geometricReflection i β.val ∈ cs.posGeometricRoots ∧
      M.geometricReflection i β.val ≠ Finsupp.single i 1 := by
  obtain ⟨hroot, hpos⟩ := cs.mem_posGeometricRoots.mp β.property
  have h := (cs.bijOn_geometricReflection_geometricRoots i).mapsTo
    ⟨hroot, hpos, fun heq ↦ hβ (Subtype.ext (heq.trans (cs.coe_simplePositiveRoot i).symm))⟩
  exact ⟨cs.mem_posGeometricRoots.mpr ⟨h.1, h.2.1⟩, h.2.2⟩

private noncomputable def simpleConjRoot (i : I) (β : cs.posGeometricRoots) :
    cs.posGeometricRoots := by
  classical
  exact if h : β = cs.simplePositiveRoot i then cs.simplePositiveRoot i
    else ⟨_, (simpleReflection_mapsTo_compl i h).1⟩

private theorem simpleConjRoot_simplePositiveRoot (i : I) :
    simpleConjRoot i (cs.simplePositiveRoot i) = cs.simplePositiveRoot i := by
  simp [simpleConjRoot]

private theorem coe_simpleConjRoot_of_ne (i : I) {β : cs.posGeometricRoots}
    (hβ : β ≠ cs.simplePositiveRoot i) :
    (simpleConjRoot i β).val = M.geometricReflection i β.val := by
  simp [simpleConjRoot, hβ]

/-- The action of a simple reflection on positive roots, with its own root fixed. Under the
root/reflection bijection this is conjugation by the simple reflection. -/
noncomputable def simpleConjRootEquiv (cs : CoxeterSystem M W) (i : I) :
    Equiv.Perm cs.posGeometricRoots :=
  Function.Involutive.toPerm (f := simpleConjRoot i) fun β ↦ by
    by_cases hβ : β = cs.simplePositiveRoot i
    · simp [hβ, simpleConjRoot_simplePositiveRoot]
    · have hne : simpleConjRoot i β ≠ cs.simplePositiveRoot i := by
        intro h
        exact (simpleReflection_mapsTo_compl i hβ).2 (by
          simpa [coe_simpleConjRoot_of_ne i hβ] using congrArg Subtype.val h)
      apply Subtype.ext
      rw [coe_simpleConjRoot_of_ne i hne, coe_simpleConjRoot_of_ne i hβ]
      exact LinearMap.congr_fun (M.geometricReflection_mul_self i) β.val

/-- The positive-root permutation fixes the root of the conjugating simple reflection. -/
@[simp]
theorem simpleConjRootEquiv_simplePositiveRoot (i : I) :
    cs.simpleConjRootEquiv i (cs.simplePositiveRoot i) = cs.simplePositiveRoot i :=
  simpleConjRoot_simplePositiveRoot i

/-- Away from the fixed simple root the permutation acts by the geometric reflection. -/
theorem coe_simpleConjRootEquiv_of_ne (i : I) {β : cs.posGeometricRoots}
    (hβ : β ≠ cs.simplePositiveRoot i) :
    (cs.simpleConjRootEquiv i β).val = M.geometricReflection i β.val :=
  coe_simpleConjRoot_of_ne i hβ

/-- Conjugating twice by the same simple reflection recovers the original positive root. -/
@[simp]
theorem simpleConjRootEquiv_apply_apply (i : I) (β : cs.posGeometricRoots) :
    cs.simpleConjRootEquiv i (cs.simpleConjRootEquiv i β) = β :=
  (cs.simpleConjRootEquiv i).left_inv β

/-- The permutation on positive roots corresponds to conjugation on reflections. -/
theorem reflectionOfRoot_simpleConjRootEquiv (i : I) (β : cs.posGeometricRoots) :
    cs.reflectionOfRoot (cs.simpleConjRootEquiv i β).val =
      cs.simple i * cs.reflectionOfRoot β.val * cs.simple i := by
  by_cases hβ : β = cs.simplePositiveRoot i
  · simp [hβ]
  · rw [coe_simpleConjRootEquiv_of_ne i hβ, ← cs.geometricRepresentation_simple,
      cs.reflectionOfRoot_geometricRepresentation, cs.inv_simple]

private noncomputable def conjRootKey (i : I) (β : cs.posGeometricRoots) :
    Bool ×ₗ cs.posGeometricRoots := by
  classical
  exact toLex (decide (β ≠ cs.simplePositiveRoot i), cs.simpleConjRootEquiv i β)

private noncomputable abbrev conjRootOrder (o : LinearOrder cs.posGeometricRoots) (i : I) :
    LinearOrder cs.posGeometricRoots :=
  @LinearOrder.lift' _ _ (@Prod.Lex.instLinearOrder _ _ inferInstance o) (conjRootKey i)
    (fun _ _ h ↦ (cs.simpleConjRootEquiv i).injective (congrArg (fun p ↦ (ofLex p).2) h))

private theorem conjRootOrder_lt_iff (o : LinearOrder cs.posGeometricRoots) (i : I)
    {α β : cs.posGeometricRoots} :
    (conjRootOrder o i).lt α β ↔
      (α = cs.simplePositiveRoot i ∧ β ≠ cs.simplePositiveRoot i) ∨
      (α ≠ cs.simplePositiveRoot i ∧ β ≠ cs.simplePositiveRoot i ∧
        o.lt (cs.simpleConjRootEquiv i α) (cs.simpleConjRootEquiv i β)) := by
  refine (@Prod.Lex.toLex_lt_toLex Bool cs.posGeometricRoots inferInstance o.toLT
    (ofLex (conjRootKey i α)) (ofLex (conjRootKey i β))).trans ?_
  by_cases hα : α = cs.simplePositiveRoot i <;> by_cases hβ : β = cs.simplePositiveRoot i
  · subst α β
    simp [conjRootKey, @lt_irrefl _ o.toPreorder]
  all_goals simp [conjRootKey, hα, hβ, Bool.lt_iff]

private theorem ne_simplePositiveRoot_of_pos_combination (i : I)
    {α β γ : cs.posGeometricRoots} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : γ.val = a • α.val + b • β.val) (hβ : β ≠ cs.simplePositiveRoot i) :
    γ ≠ cs.simplePositiveRoot i := by
  obtain ⟨j, hji, hj⟩ := exists_apply_pos_of_ne_simplePositiveRoot i hβ
  have hαj := (cs.mem_posGeometricRoots.mp α.property).2.le j
  have hγj : 0 < γ.val j := by
    rw [hγ, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hαj) (mul_pos hb hj)
  intro heq
  simp [heq, Finsupp.single_eq_of_ne hji] at hγj

private theorem simpleConjRootEquiv_lt_simplePositiveRoot_of_ne
    {o : LinearOrder cs.posGeometricRoots} {i : I}
    (hmax : ∀ β, o.le β (cs.simplePositiveRoot i)) {β : cs.posGeometricRoots}
    (hβ : β ≠ cs.simplePositiveRoot i) :
    o.lt (cs.simpleConjRootEquiv i β) (cs.simplePositiveRoot i) := by
  apply @lt_of_le_of_ne _ o.toPartialOrder _ _ (hmax _)
  intro heq
  apply hβ
  exact (cs.simpleConjRootEquiv i).injective
    (heq.trans (cs.simpleConjRootEquiv_simplePositiveRoot i).symm)

private theorem isReflectionOrder_conjRootOrder
    {o : LinearOrder cs.posGeometricRoots} (ho : cs.IsReflectionOrder o) {i : I}
    (hmax : ∀ β, o.le β (cs.simplePositiveRoot i)) :
    cs.IsReflectionOrder (conjRootOrder o i) := by
  intro α β γ a b hαβ ha hb hγ
  rw [conjRootOrder_lt_iff] at hαβ
  have hβ := hαβ.elim And.right (fun h ↦ h.2.1)
  have hγne := ne_simplePositiveRoot_of_pos_combination i ha hb hγ hβ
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
