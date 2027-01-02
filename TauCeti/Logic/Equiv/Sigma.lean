/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Basic

/-!
# Equivalences of dependent sums

For a family `β : ℕ → Type*`, restricting `Σ m : ℕ, β m` to indices `m ≤ k` produces finite-prefix
dependent sums `{p : Σ m : ℕ, β m // p.1 ≤ k}`. At `k = 0` this subtype is equivalent to the
initial fiber `β 0` (`Equiv.sigmaFstLeZeroEquiv`), and at `k + 1` it splits into the prefix up to
`k` together with the new fiber `β (k + 1)` (`Equiv.sigmaFstLeSuccEquiv`). Similarly, for a family
`β : Fin (k + 1) → Type*`, `Equiv.sigmaFinSucc` splits `Σ i : Fin (k + 1), β i` into the initial
fiber `β 0` and the tail `Σ i : Fin k, β i.succ`. These recurrences identify stagewise cumulative
cell or generator index sets along sequential towers.

For a family over `Option α` whose fiber at `none` is empty, the values of Mathlib's
`Equiv.sigmaOptionEquivOfSome` are `Equiv.sigmaOptionEquivOfSome_mk_some` and
`Equiv.sigmaOptionEquivOfSome_symm_mk`.

For arbitrary index types, an equivalence `(Σ i, A i) ≃ Σ k, B k` that preserves and reflects lying
in a common fiber matches the nonempty fibers (`Equiv.exists_equiv_nonempty_equiv_of_fst_eq_iff`).
-/

public section

namespace Equiv

/-- Elements of `Σ m : ℕ, β m` with `m ≤ 0` correspond to elements of `β 0`. -/
def sigmaFstLeZeroEquiv (β : ℕ → Type*) : {p : Σ m : ℕ, β m // p.1 ≤ 0} ≃ β 0 :=
  (subtypeEquivRight fun _ ↦ Nat.le_zero).trans (sigmaSubtype 0)

@[simp] theorem sigmaFstLeZeroEquiv_apply_zero {β : ℕ → Type*} (x : β 0) :
    sigmaFstLeZeroEquiv β ⟨⟨0, x⟩, Nat.le_refl 0⟩ = x := (rfl)

@[simp] theorem sigmaFstLeZeroEquiv_symm_apply {β : ℕ → Type*} (x : β 0) :
    (sigmaFstLeZeroEquiv β).symm x = ⟨⟨0, x⟩, Nat.le_refl 0⟩ := (rfl)

/-- Elements of `Σ m : ℕ, β m` with `m ≤ k + 1` split into those with `m ≤ k` and `β (k + 1)`. -/
def sigmaFstLeSuccEquiv (β : ℕ → Type*) (k : ℕ) :
    {p : Σ m : ℕ, β m // p.1 ≤ k + 1} ≃ {p : Σ m : ℕ, β m // p.1 ≤ k} ⊕ β (k + 1) where
  toFun p := if hp : p.val.1 ≤ k then Sum.inl ⟨p.val, hp⟩
    else Sum.inr (Nat.le_antisymm p.property (Nat.gt_of_not_le hp) ▸ p.val.2)
  invFun | Sum.inl p => ⟨p.val, Nat.le_succ_of_le p.property⟩ | Sum.inr x => ⟨⟨k + 1, x⟩,
      Nat.le_refl _⟩
  left_inv := fun ⟨⟨m, _⟩, hm⟩ ↦ by
    by_cases hmk : m ≤ k
    · simp [hmk]
    · obtain rfl := Nat.le_antisymm hm (Nat.gt_of_not_le hmk); simp [Nat.not_succ_le_self]
  right_inv | Sum.inl ⟨_, hp⟩ => by simp [hp] | Sum.inr _ => by simp [Nat.not_succ_le_self]

@[simp] theorem sigmaFstLeSuccEquiv_apply_of_le {β : ℕ → Type*} {k : ℕ}
    (p : Σ m : ℕ, β m) (hp : p.1 ≤ k) :
    sigmaFstLeSuccEquiv β k ⟨p, Nat.le_succ_of_le hp⟩ = Sum.inl ⟨p, hp⟩ := by
  simp [sigmaFstLeSuccEquiv, hp]

@[simp] theorem sigmaFstLeSuccEquiv_apply_self {β : ℕ → Type*} (k : ℕ) (x : β (k + 1)) :
    sigmaFstLeSuccEquiv β k ⟨⟨k + 1, x⟩, Nat.le_refl (k + 1)⟩ = Sum.inr x := by
  simp [sigmaFstLeSuccEquiv, Nat.not_succ_le_self]

@[simp] theorem sigmaFstLeSuccEquiv_symm_inl {β : ℕ → Type*} {k : ℕ}
    (p : {p : Σ m : ℕ, β m // p.1 ≤ k}) :
    (sigmaFstLeSuccEquiv β k).symm (Sum.inl p) = ⟨p.val, Nat.le_succ_of_le p.property⟩ := (rfl)

@[simp] theorem sigmaFstLeSuccEquiv_symm_inr {β : ℕ → Type*} (k : ℕ) (x : β (k + 1)) :
    (sigmaFstLeSuccEquiv β k).symm (Sum.inr x) = ⟨⟨k + 1, x⟩, Nat.le_refl (k + 1)⟩ := (rfl)

/-- Splitting a dependent sum indexed by `Fin (k + 1)` into the `0`-th fiber and the remaining `k`
fibers indexed by `Fin k`. -/
def sigmaFinSucc {k : ℕ} (β : Fin (k + 1) → Type*) :
    (Σ i : Fin (k + 1), β i) ≃ β 0 ⊕ Σ i : Fin k, β i.succ where
  toFun p := Fin.cases (motive := fun i ↦ β i → β 0 ⊕ Σ j : Fin k, β j.succ)
    Sum.inl (fun j x ↦ Sum.inr ⟨j, x⟩) p.fst p.snd
  invFun
    | Sum.inl x => ⟨0, x⟩
    | Sum.inr q => ⟨q.fst.succ, q.snd⟩
  left_inv := fun ⟨i, x⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i x
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- Applying `Equiv.sigmaFinSucc` to an element of the `0`-th fiber gives `Sum.inl`. -/
@[simp] theorem sigmaFinSucc_apply_zero {k : ℕ} (β : Fin (k + 1) → Type*) (x : β 0) :
    sigmaFinSucc β ⟨0, x⟩ = Sum.inl x := (rfl)

/-- Applying `Equiv.sigmaFinSucc` to an element of the `j.succ`-th fiber gives `Sum.inr`. -/
@[simp] theorem sigmaFinSucc_apply_succ {k : ℕ} (β : Fin (k + 1) → Type*) (j : Fin k)
    (x : β j.succ) : sigmaFinSucc β ⟨j.succ, x⟩ = Sum.inr ⟨j, x⟩ := (rfl)

/-- Applying `(Equiv.sigmaFinSucc β).symm` to `Sum.inl x` recovers `⟨0, x⟩`. -/
@[simp] theorem sigmaFinSucc_symm_inl {k : ℕ} (β : Fin (k + 1) → Type*) (x : β 0) :
    (sigmaFinSucc β).symm (Sum.inl x) = ⟨0, x⟩ := (rfl)

/-- Applying `(Equiv.sigmaFinSucc β).symm` to `Sum.inr q` recovers `⟨q.fst.succ, q.snd⟩`. -/
@[simp] theorem sigmaFinSucc_symm_inr {k : ℕ} (β : Fin (k + 1) → Type*)
    (q : Σ j : Fin k, β j.succ) :
    (sigmaFinSucc β).symm (Sum.inr q) = ⟨q.fst.succ, q.snd⟩ := (rfl)

/-- `Equiv.sigmaOptionEquivOfSome` removes `some` from the index. -/
@[simp] theorem sigmaOptionEquivOfSome_mk_some {α : Type*} (β : Option α → Type*)
    (h : IsEmpty (β none)) (a : α) (x : β (some a)) :
    sigmaOptionEquivOfSome β h ⟨some a, x⟩ = ⟨a, x⟩ := (rfl)

/-- The inverse of `Equiv.sigmaOptionEquivOfSome` applies `some` to the index. -/
@[simp] theorem sigmaOptionEquivOfSome_symm_mk {α : Type*} (β : Option α → Type*)
    (h : IsEmpty (β none)) (a : α) (x : β (some a)) :
    (sigmaOptionEquivOfSome β h).symm ⟨a, x⟩ = ⟨some a, x⟩ := (rfl)

/-- Suppose that an equivalence of dependent sums sends two elements to the same fiber exactly when
they lie in the same fiber. Then it matches the nonempty fibers of the two sums: it sends the
elements of a fiber to the corresponding fiber, and corresponding fibers are equivalent. -/
theorem exists_equiv_nonempty_equiv_of_fst_eq_iff {ι κ : Type*} {A : ι → Type*} {B : κ → Type*}
    (e : (Σ i, A i) ≃ Σ k, B k) (h : ∀ x y, (e x).1 = (e y).1 ↔ x.1 = y.1) :
    ∃ σ : {i // Nonempty (A i)} ≃ {k // Nonempty (B k)},
      (∀ x, (σ ⟨x.1, ⟨x.2⟩⟩ : κ) = (e x).1) ∧
        ∀ i : {i // Nonempty (A i)}, Nonempty (A i ≃ B (σ i)) := by
  let f : {i // Nonempty (A i)} → {k // Nonempty (B k)} := fun i =>
    ⟨(e ⟨i, i.property.some⟩).1, ⟨(e ⟨i, i.property.some⟩).2⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => Subtype.ext ((h _ _).1 (congrArg Subtype.val hij)), fun ⟨k, ⟨b⟩⟩ => ?_⟩
    have hfst := h ⟨(e.symm ⟨k, b⟩).1, Nonempty.some ⟨(e.symm ⟨k, b⟩).2⟩⟩ (e.symm ⟨k, b⟩)
    rw [e.apply_symm_apply] at hfst
    exact ⟨⟨(e.symm ⟨k, b⟩).1, ⟨(e.symm ⟨k, b⟩).2⟩⟩, Subtype.ext (hfst.2 rfl)⟩
  exact ⟨ofBijective f hf, by simp [f, h], fun i => ⟨(sigmaSubtype i.val).symm.trans
    ((e.subtypeEquiv fun x => (h x ⟨i, i.property.some⟩).symm).trans (sigmaSubtype (f i).val))⟩⟩

/-- A sigma congruence sends a pair to the reindexed first component, together with the image
of the second component under the equivalence of its fiber. -/
@[simp]
theorem sigmaCongr_apply_mk {α₁ α₂ : Type*} {β₁ : α₁ → Type*} {β₂ : α₂ → Type*}
    (f : α₁ ≃ α₂) (F : ∀ a, β₁ a ≃ β₂ (f a)) (a : α₁) (b : β₁ a) :
    Equiv.sigmaCongr f F ⟨a, b⟩ = ⟨f a, F a b⟩ :=
  rfl

end Equiv
