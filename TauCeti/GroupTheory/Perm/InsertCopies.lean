/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Inserting copies of points into the cycles of a permutation

Given a permutation `τ` of `α`, a predicate `S` and a predicate `before`, the permutation
`Equiv.Perm.insertCopies τ S before` of `α ⊕ {p // S p}` has the cycles of `τ` with the copy
`Sum.inr p` of each point `p` satisfying `S` inserted next to `p`: just before `p` when `before p`
holds, and just after `p` otherwise. It is the product
`copySwap S before * Equiv.Perm.sumCongr τ 1 * copySwap S (¬before ·)`, where
`Equiv.Perm.copySwap S s` swaps every point `p` satisfying `S p` and `s p` with its copy.

Every map `f : α → ι` invariant under `τ` extends to `α ⊕ {p // S p}` by sending each copy to the
value at its point, and when `τ` is one cycle on every fibre of `f`, so is the new permutation on
every fibre of the extension (`Equiv.Perm.isCycleOn_insertCopies_fiber`).

This is the successor along the `β`-curves after a handle slide of a Heegaard diagram, where the
copies are those of the intersection points on the curve slid over, and `before` is the sign of
the crossing.

## Main definitions

* `Equiv.Perm.copySwap`: the swap of the points satisfying a predicate with their copies.
* `Equiv.Perm.insertCopies`: the permutation with the copies inserted into the cycles.

## Main results

* `Equiv.Perm.sumElim_insertCopies`: the inserted permutation preserves the extension of every
  invariant map.
* `Equiv.Perm.isCycleOn_insertCopies_fiber`: it is one cycle on every fibre of that extension.
-/

public section

namespace Equiv.Perm

variable {α ι : Type*}

/-! ### Swapping points with their copies -/

section CopySwap

variable (S s : α → Prop)

open scoped Classical in
/-- The swap of every point `p` with `S p` and `s p` with its copy `Sum.inr ⟨p, _⟩`, as a
function. -/
private noncomputable def copySwapFun : α ⊕ {p // S p} → α ⊕ {p // S p} :=
  Sum.elim (fun p => if h : S p ∧ s p then .inr ⟨p, h.1⟩ else .inl p)
    fun q => if s q then .inl q.val else .inr q

private theorem copySwapFun_involutive : Function.Involutive (copySwapFun S s) := by
  classical
  rintro (p | q)
  · by_cases h : S p ∧ s p <;> simp [copySwapFun, h]
  · by_cases h : s q <;> simp [copySwapFun, h, q.property]

/-- The swap of every point `p` with `S p` and `s p` with its copy `Sum.inr ⟨p, _⟩` in
`α ⊕ {p // S p}`; every other point is fixed. -/
noncomputable def copySwap : Perm (α ⊕ {p // S p}) :=
  Function.Involutive.toPerm _ (copySwapFun_involutive S s)

variable {S s}

@[simp]
theorem copySwap_inl_of_mem {p : α} (hS : S p) (hs : s p) :
    copySwap S s (.inl p) = .inr ⟨p, hS⟩ := by
  classical
  simp [copySwap, copySwapFun, hS, hs]

@[simp]
theorem copySwap_inl_of_not_mem {p : α} (h : ¬(S p ∧ s p)) : copySwap S s (.inl p) = .inl p := by
  classical
  simp [copySwap, copySwapFun, h]

@[simp]
theorem copySwap_inr_of_mem {q : {p // S p}} (hs : s q) : copySwap S s (.inr q) = .inl q.val := by
  classical
  simp [copySwap, copySwapFun, hs]

@[simp]
theorem copySwap_inr_of_not_mem {q : {p // S p}} (hs : ¬s q) :
    copySwap S s (.inr q) = .inr q := by
  classical
  simp [copySwap, copySwapFun, hs]

end CopySwap

/-! ### Inserting the copies -/

section InsertCopies

/-- The permutation of `α ⊕ {p // S p}` whose cycles are those of `τ` with the copy `Sum.inr p` of
each point `p` satisfying `S` inserted just before `p` when `before p` holds, and just after `p`
otherwise. -/
noncomputable def insertCopies (τ : Perm α) (S before : α → Prop) : Perm (α ⊕ {p // S p}) :=
  copySwap S before * sumCongr τ 1 * copySwap S fun p => ¬before p

variable {τ : Perm α} {S before : α → Prop}

/-- A copy inserted after its point follows it. -/
@[simp]
theorem insertCopies_inl_of_not_before {p : α} (hS : S p) (hb : ¬before p) :
    insertCopies τ S before (.inl p) = .inr ⟨p, hS⟩ := by
  rw [insertCopies, mul_apply, mul_apply, copySwap_inl_of_mem hS hb, sumCongr_apply, Sum.map_inr,
    one_apply]
  exact copySwap_inr_of_not_mem (q := ⟨p, hS⟩) hb

/-- A copy inserted before its point is followed by it. -/
@[simp]
theorem insertCopies_inr_of_before {q : {p // S p}} (hb : before q) :
    insertCopies τ S before (.inr q) = .inl q.val := by
  rw [insertCopies, mul_apply, mul_apply,
    copySwap_inr_of_not_mem (s := fun p => ¬before p) (not_not.mpr hb), sumCongr_apply,
    Sum.map_inr, one_apply]
  exact copySwap_inr_of_mem hb

/-- A point without a copy after it is followed by the copy of its old successor when that copy
is inserted before it. -/
@[simp]
theorem insertCopies_inl_eq_inr {p : α} (hp : ¬(S p ∧ ¬before p)) (hS : S (τ p))
    (hb : before (τ p)) : insertCopies τ S before (.inl p) = .inr ⟨τ p, hS⟩ := by
  rw [insertCopies, mul_apply, mul_apply, copySwap_inl_of_not_mem hp, sumCongr_apply, Sum.map_inl]
  exact copySwap_inl_of_mem hS hb

/-- A point without a copy after it is followed by its old successor when that has no copy
before it. -/
@[simp]
theorem insertCopies_inl_eq_inl {p : α} (hp : ¬(S p ∧ ¬before p))
    (hτ : ¬(S (τ p) ∧ before (τ p))) : insertCopies τ S before (.inl p) = .inl (τ p) := by
  rw [insertCopies, mul_apply, mul_apply, copySwap_inl_of_not_mem hp, sumCongr_apply, Sum.map_inl]
  exact copySwap_inl_of_not_mem hτ

/-- A copy inserted after its point is followed by the copy of the old successor when that copy
is inserted before it. -/
@[simp]
theorem insertCopies_inr_eq_inr {q : {p // S p}} (hq : ¬before q) (hS : S (τ q))
    (hb : before (τ q)) : insertCopies τ S before (.inr q) = .inr ⟨τ q, hS⟩ := by
  rw [insertCopies, mul_apply, mul_apply, copySwap_inr_of_mem (s := fun p => ¬before p) hq,
    sumCongr_apply, Sum.map_inl]
  exact copySwap_inl_of_mem hS hb

/-- A copy inserted after its point is followed by the old successor when that has no copy before
it. -/
@[simp]
theorem insertCopies_inr_eq_inl {q : {p // S p}} (hq : ¬before q)
    (hτ : ¬(S (τ q) ∧ before (τ q))) : insertCopies τ S before (.inr q) = .inl (τ q) := by
  rw [insertCopies, mul_apply, mul_apply, copySwap_inr_of_mem (s := fun p => ¬before p) hq,
    sumCongr_apply, Sum.map_inl]
  exact copySwap_inl_of_not_mem hτ

/-- A copy inserted before its point precedes it. -/
@[simp]
theorem insertCopies_symm_inl_of_before {p : α} (hS : S p) (hb : before p) :
    (insertCopies τ S before).symm (.inl p) = .inr ⟨p, hS⟩ := by
  rw [Equiv.symm_apply_eq, insertCopies_inr_of_before hb]

/-- A copy inserted after its point is preceded by it. -/
@[simp]
theorem insertCopies_symm_inr_of_not_before {q : {p // S p}} (hb : ¬before q) :
    (insertCopies τ S before).symm (.inr q) = .inl q.val := by
  rw [Equiv.symm_apply_eq, insertCopies_inl_of_not_before q.property hb]

/-- A point without a copy before it is preceded by the copy of its old predecessor when that copy
is inserted after it. -/
@[simp]
theorem insertCopies_symm_inl_eq_inr {p : α} (hp : ¬(S p ∧ before p)) (hS : S (τ.symm p))
    (hb : ¬before (τ.symm p)) :
    (insertCopies τ S before).symm (.inl p) = .inr ⟨τ.symm p, hS⟩ := by
  rw [Equiv.symm_apply_eq, insertCopies_inr_eq_inl hb]
  · simp
  · simpa using hp

/-- A point without a copy before it is preceded by its old predecessor when that has no copy
after it. -/
@[simp]
theorem insertCopies_symm_inl_eq_inl {p : α} (hp : ¬(S p ∧ before p))
    (hτ : ¬(S (τ.symm p) ∧ ¬before (τ.symm p))) :
    (insertCopies τ S before).symm (.inl p) = .inl (τ.symm p) := by
  rw [Equiv.symm_apply_eq, insertCopies_inl_eq_inl hτ]
  · simp
  · simpa using hp

/-- A copy inserted before its point is preceded by the copy of the old predecessor when that copy
is inserted after it. -/
@[simp]
theorem insertCopies_symm_inr_eq_inr {q : {p // S p}} (hq : before q) (hS : S (τ.symm q))
    (hb : ¬before (τ.symm q)) :
    (insertCopies τ S before).symm (.inr q) = .inr ⟨τ.symm q, hS⟩ := by
  rw [Equiv.symm_apply_eq, insertCopies_inr_eq_inr (q := ⟨τ.symm q, hS⟩) hb
    (by simpa using q.property) (by simpa using hq)]
  simp

/-- A copy inserted before its point is preceded by the old predecessor when that has no copy
after it. -/
@[simp]
theorem insertCopies_symm_inr_eq_inl {q : {p // S p}} (hq : before q)
    (hτ : ¬(S (τ.symm q) ∧ ¬before (τ.symm q))) :
    (insertCopies τ S before).symm (.inr q) = .inl (τ.symm q) := by
  rw [Equiv.symm_apply_eq, insertCopies_inl_eq_inr hτ (by simpa using q.property)
    (by simpa using hq)]
  simp

/-- A map invariant under `τ`, extended to the copies by its values at their points, is invariant
under the inserted permutation. -/
theorem sumElim_insertCopies {f : α → ι} (hf : ∀ p, f (τ p) = f p) (x : α ⊕ {p // S p}) :
    Sum.elim f (f ∘ Subtype.val) (insertCopies τ S before x) = Sum.elim f (f ∘ Subtype.val) x := by
  rcases x with p | q
  · by_cases hp : S p ∧ ¬before p
    · rw [insertCopies_inl_of_not_before hp.1 hp.2]
      rfl
    by_cases hτ : S (τ p) ∧ before (τ p)
    · rw [insertCopies_inl_eq_inr hp hτ.1 hτ.2]
      exact hf p
    · rw [insertCopies_inl_eq_inl hp hτ]
      exact hf p
  · by_cases hq : before q
    · rw [insertCopies_inr_of_before hq]
      rfl
    by_cases hτ : S (τ q) ∧ before (τ q)
    · rw [insertCopies_inr_eq_inr hq hτ.1 hτ.2]
      exact hf q
    · rw [insertCopies_inr_eq_inl hq hτ]
      exact hf q

/-- A copy inserted before its point lies on the cycle of the point. -/
private theorem sameCycle_insertCopies_inr_inl {q : α} (hS : S q) (hb : before q) :
    (insertCopies τ S before).SameCycle (.inr ⟨q, hS⟩) (.inl q) :=
  ⟨1, by simpa using insertCopies_inr_of_before (τ := τ) (q := ⟨q, hS⟩) hb⟩

/-- The step from a point to its old successor stays on one cycle of the inserted
permutation. -/
private theorem sameCycle_insertCopies_inl_apply (p : α) :
    (insertCopies τ S before).SameCycle (.inl p) (.inl (τ p)) := by
  have hstep (y) : (insertCopies τ S before).SameCycle y (insertCopies τ S before y) :=
    ⟨1, by simp⟩
  -- From an old point or a copy whose next old point is `τ p`.
  have hlast (y) (hy : insertCopies τ S before y = .inl (τ p) ∨
      ∃ h : S (τ p), before (τ p) ∧ insertCopies τ S before y = .inr ⟨τ p, h⟩) :
      (insertCopies τ S before).SameCycle y (.inl (τ p)) := by
    rcases hy with hy | ⟨h, hb, hy⟩
    · exact hy ▸ hstep y
    · exact (hy ▸ hstep y).trans (sameCycle_insertCopies_inr_inl h hb)
  by_cases hp : S p ∧ ¬before p
  · refine ((insertCopies_inl_of_not_before (τ := τ) hp.1 hp.2) ▸ hstep (.inl p)).trans
      (hlast _ ?_)
    by_cases hτ : S (τ p) ∧ before (τ p)
    · exact Or.inr ⟨hτ.1, hτ.2, insertCopies_inr_eq_inr (q := ⟨p, hp.1⟩) hp.2 hτ.1 hτ.2⟩
    · exact Or.inl (insertCopies_inr_eq_inl (q := ⟨p, hp.1⟩) hp.2 hτ)
  · refine hlast _ ?_
    by_cases hτ : S (τ p) ∧ before (τ p)
    · exact Or.inr ⟨hτ.1, hτ.2, insertCopies_inl_eq_inr hp hτ.1 hτ.2⟩
    · exact Or.inl (insertCopies_inl_eq_inl hp hτ)

/-- If `τ` is one cycle on every fibre of `f`, then the inserted permutation is one cycle on every
fibre of the extension of `f` sending each copy to the value at its point. -/
theorem isCycleOn_insertCopies_fiber {f : α → ι} (hτ : ∀ i, τ.IsCycleOn {p | f p = i}) (i : ι) :
    (insertCopies τ S before).IsCycleOn {x | Sum.elim f (f ∘ Subtype.val) x = i} := by
  refine isCycleOn_fiber_of_forall_sameCycle_apply (e := Sum.inl) (f := f) hτ
    (sumElim_insertCopies fun p => (hτ (f p)).1.mapsTo rfl) (fun _ => rfl)
    sameCycle_insertCopies_inl_apply ?_ i
  rintro (p | ⟨q, hq⟩)
  · exact ⟨p, SameCycle.refl _ _⟩
  · by_cases hb : before q
    · exact ⟨q, (sameCycle_insertCopies_inr_inl hq hb).symm⟩
    · exact ⟨q, ⟨1, by simpa using insertCopies_inl_of_not_before (τ := τ) hq hb⟩⟩

end InsertCopies

end Equiv.Perm
