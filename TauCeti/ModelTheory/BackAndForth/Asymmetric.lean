/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.BackAndForth.AllLevels
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Asymmetric back-and-forth relations

`BFLe α n a b` is the asymmetric (Ash–Knight) ordinal back-and-forth relation `a ≤_α b` between
finite tuples in relational structures. At level `0`, it is atomic-type agreement. At a positive
level `α`, it asserts that for every `β < α`, every length `l`, and every tuple `y : Fin l → N`,
there exists a tuple `x : Fin l → M` such that `(append b y) ≤_β (append a x)`. Notice the swap of
structures and the quantifier over arbitrary finite tuples at each step.

The comparison with Karp's symmetric one-element relation `BFEquiv` runs in both directions:

* `BFEquiv.bfLe`: `BFEquiv (ω * β) n a b` implies `BFLe β n a b`, because `ω` one-element steps
  cover any finite tuple extension.
* `BFLe.bfEquiv_of_two_mul`: `BFLe (2 * β) n a b` implies `BFEquiv β n a b`, because
  `a ≤_{γ+1} b` implies `b ≤_γ a` (extend by the empty tuple), giving one-step symmetry.
* `bfEquiv_iff_bfLe_of_isSuccLimit`: at any limit ordinal `α` satisfying `∀ β < α, ω * β < α`,
  `BFEquiv α` and `BFLe α` coincide.
* `bfLe_all_iff_bfEquiv_all` and `bfLe_all_iff_exists_equiv_comp_eq`: agreeing at all ordinal
  levels is the same for both relations, and on countable structures is lying in one isomorphism
  orbit.

## References

* C. J. Ash and J. Knight, *Computable Structures and the Hyperarithmetical Hierarchy*,
  Elsevier, 2000, Chapter 15.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter II.
-/

public section

universe u v w w' w'' o o' u₁ u₂

namespace TauCeti

open FirstOrder Fin
open scoped Ordinal

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Mutual transfinite recursion defining `BFLe` in both directions `(M, N)` and `(N, M)`. -/
private noncomputable def bfLePair (M : Type w) (N : Type w') [L.Structure M] [L.Structure N]
    (α : Ordinal.{o}) :
    ((k : ℕ) → (Fin k → M) → (Fin k → N) → Prop) ×
      ((k : ℕ) → (Fin k → N) → (Fin k → M) → Prop) :=
  Ordinal.limitRecOn α
    (fun _ a b => SameAtomicType (L := L) a b, fun _ b a => SameAtomicType (L := L) b a)
    (fun _ ih =>
      (fun k a b => ∀ (l : ℕ) (y : Fin l → N), ∃ x : Fin l → M,
        ih.2 (k + l) (append b y) (append a x),
       fun k b a => ∀ (l : ℕ) (x : Fin l → M), ∃ y : Fin l → N,
        ih.1 (k + l) (append a x) (append b y)))
    (fun _ _ ih =>
      (fun k a b => ∀ β (hβ : β < _), (ih β hβ).1 k a b,
       fun k b a => ∀ β (hβ : β < _), (ih β hβ).2 k b a))

private theorem bfLePair_swap (α : Ordinal.{o}) :
    (∀ (k : ℕ) (b : Fin k → N) (a : Fin k → M),
      (bfLePair (L := L) M N α).2 k b a ↔ (bfLePair (L := L) N M α).1 k b a) ∧
    (∀ (k : ℕ) (a : Fin k → M) (b : Fin k → N),
      (bfLePair (L := L) N M α).2 k a b ↔ (bfLePair (L := L) M N α).1 k a b) := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [bfLePair]
  | add_one α ih =>
    refine ⟨fun k b a => ?_, fun k a b => ?_⟩
    · simp only [bfLePair, Ordinal.limitRecOn_add_one]
      exact forall₂_congr fun l x => exists_congr fun y => (ih.2 (k + l) _ _).symm
    · simp only [bfLePair, Ordinal.limitRecOn_add_one]
      exact forall₂_congr fun l y => exists_congr fun x => (ih.1 (k + l) _ _).symm
  | limit α hα ih =>
    simp only [bfLePair, Ordinal.limitRecOn_limit _ _ _ _ hα]
    refine ⟨fun k b a => ?_, fun k a b => ?_⟩
    · exact forall₂_congr fun β hβ => (ih β hβ).1 k b a
    · exact forall₂_congr fun β hβ => (ih β hβ).2 k a b

/-- Ash–Knight asymmetric ordinal back-and-forth relation `a ≤_α b` between finite tuples in
relational structures. -/
noncomputable def BFLe (α : Ordinal.{o}) (n : ℕ) (a : Fin n → M) (b : Fin n → N) : Prop :=
  (bfLePair (L := L) M N α).1 n a b

namespace BFLe

variable {n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}

/-- Level zero is atomic-type agreement. -/
@[simp]
theorem zero : BFLe (L := L) (0 : Ordinal.{o}) n a b ↔ SameAtomicType (L := L) a b := by
  simp [BFLe, bfLePair]

/-- The successor step quantifies over all finite tuple extensions of the second tuple, flipping
the order of the structures. -/
@[simp]
theorem add_one (α : Ordinal.{o}) (a : Fin n → M) (b : Fin n → N) :
    BFLe (L := L) (α + 1) n a b ↔
      ∀ (l : ℕ) (y : Fin l → N), ∃ x : Fin l → M,
        BFLe (L := L) α (n + l) (append b y) (append a x) := by
  simp only [BFLe, bfLePair, Ordinal.limitRecOn_add_one]
  exact forall₂_congr fun l y => exists_congr fun x => (bfLePair_swap (M := M) (N := N) α).1 _ _ _

/-- Level one asks that every finite tuple extending `b` match some finite tuple extending `a`
in atomic type. -/
@[simp]
theorem one (a : Fin n → M) (b : Fin n → N) :
    BFLe (L := L) (1 : Ordinal.{o}) n a b ↔
      ∀ (l : ℕ) (y : Fin l → N), ∃ x : Fin l → M,
        SameAtomicType (L := L) (append b y) (append a x) := by
  rw [← zero_add (1 : Ordinal.{o}), add_one]
  simp only [zero]

/-- At a limit ordinal, `a ≤_α b` means `a ≤_β b` for every smaller ordinal `β < α`. -/
@[simp]
theorem limit {α : Ordinal.{o}} (hα : Order.IsSuccLimit α) (a : Fin n → M) (b : Fin n → N) :
    BFLe (L := L) α n a b ↔ ∀ β < α, BFLe (L := L) β n a b := by
  simp [BFLe, bfLePair, Ordinal.limitRecOn_limit _ _ _ _ hα]

private theorem comp_step {α : Ordinal.{o}} {U : Type u₁} {V : Type u₂}
    [L.Structure U] [L.Structure V]
    (ih : ∀ {n m : ℕ} {v : Fin n → V} {u : Fin n → U} (g : Fin m → Fin n),
      BFLe (L := L) α n v u → BFLe (L := L) α m (v ∘ g) (u ∘ g))
    {n m : ℕ} {u : Fin n → U} {v : Fin n → V} (g : Fin m → Fin n)
    (h : BFLe (L := L) (α + 1) n u v) : BFLe (L := L) (α + 1) m (u ∘ g) (v ∘ g) := by
  refine (add_one α _ _).mpr fun l y => ?_
  obtain ⟨x, hx⟩ := (add_one α u v).mp h l y
  let g' : Fin (m + l) → Fin (n + l) :=
    Fin.addCases (fun i => Fin.castAdd l (g i)) (Fin.natAdd n)
  have hv : append v y ∘ g' = append (v ∘ g) y :=
    funext fun i => Fin.addCases (fun j => by simp [g']) (fun j => by simp [g']) i
  have hu : append u x ∘ g' = append (u ∘ g) x :=
    funext fun i => Fin.addCases (fun j => by simp [g']) (fun j => by simp [g']) i
  have hres := ih g' hx
  rw [hv, hu] at hres
  exact ⟨x, hres⟩

private theorem comp_pair (α : Ordinal.{o}) :
    (∀ {n m : ℕ} {a : Fin n → M} {b : Fin n → N} (g : Fin m → Fin n),
      BFLe (L := L) α n a b → BFLe (L := L) α m (a ∘ g) (b ∘ g)) ∧
    (∀ {n m : ℕ} {b : Fin n → N} {a : Fin n → M} (g : Fin m → Fin n),
      BFLe (L := L) α n b a → BFLe (L := L) α m (b ∘ g) (a ∘ g)) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    exact ⟨fun g h => zero.mpr ((zero.mp h).comp g), fun g h => zero.mpr ((zero.mp h).comp g)⟩
  | add_one α ih => exact ⟨comp_step ih.2, comp_step ih.1⟩
  | limit α hα ih =>
    refine ⟨fun g h => (limit hα _ _).mpr fun β hβ => (ih β hβ).1 g ((limit hα _ _).mp h β hβ),
      fun g h => (limit hα _ _).mpr fun β hβ => (ih β hβ).2 g ((limit hα _ _).mp h β hβ)⟩

/-- `BFLe` is preserved when both tuples are reindexed along the same map of positions. -/
theorem comp {α : Ordinal.{o}} (h : BFLe (L := L) α n a b) {m : ℕ} (g : Fin m → Fin n) :
    BFLe (L := L) α m (a ∘ g) (b ∘ g) :=
  (comp_pair (M := M) (N := N) α).1 g h

/-- Extending by the empty tuple flips the direction and drops the level by one. -/
theorem flip {α : Ordinal.{o}} (h : BFLe (L := L) (α + 1) n a b) :
    BFLe (L := L) α n b a := by
  obtain ⟨x, hx⟩ := (add_one α a b).mp h 0 Fin.elim0
  rw [Fin.append_right_nil b Fin.elim0 rfl, Fin.append_right_nil a x rfl] at hx
  exact hx.comp (Fin.cast (Nat.add_zero n).symm)

private theorem of_add_one_pair (α : Ordinal.{o}) :
    (∀ {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      BFLe (L := L) (α + 1) n a b → BFLe (L := L) α n a b) ∧
    (∀ {n : ℕ} {b : Fin n → N} {a : Fin n → M},
      BFLe (L := L) (α + 1) n b a → BFLe (L := L) α n b a) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    exact ⟨fun h => zero.mpr (zero.mp h.flip).symm, fun h => zero.mpr (zero.mp h.flip).symm⟩
  | add_one α ih =>
    refine ⟨fun h => (add_one α _ _).mpr fun l y => ?_,
      fun h => (add_one α _ _).mpr fun l x => ?_⟩
    · obtain ⟨x, hx⟩ := (add_one (α + 1) _ _).mp h l y
      exact ⟨x, ih.2 hx⟩
    · obtain ⟨y, hy⟩ := (add_one (α + 1) _ _).mp h l x
      exact ⟨y, ih.1 hy⟩
  | limit α hα _ =>
    refine ⟨fun h => (limit hα _ _).mpr fun β hβ =>
        ((limit hα _ _).mp h.flip (β + 1) (hα.add_one_lt hβ)).flip,
      fun h => (limit hα _ _).mpr fun β hβ =>
        ((limit hα _ _).mp h.flip (β + 1) (hα.add_one_lt hβ)).flip⟩

/-- Dropping from a successor level `α + 1` to `α` preserves `BFLe`. -/
theorem of_add_one {α : Ordinal.{o}} (h : BFLe (L := L) (α + 1) n a b) :
    BFLe (L := L) α n a b :=
  (of_add_one_pair (M := M) (N := N) α).1 h

/-- `BFLe` is downward-closed in the ordinal level. -/
theorem mono {α β : Ordinal.{o}} (h : BFLe (L := L) β n a b) (hαβ : α ≤ β) :
    BFLe (L := L) α n a b := by
  induction β using Ordinal.limitRecOn generalizing α with
  | zero =>
    obtain rfl := le_antisymm hαβ bot_le
    exact h
  | add_one β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact h
    · exact ih h.of_add_one (Order.le_of_lt_succ hlt)
  | limit β hβ ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact h
    · exact (limit hβ a b).mp h α hlt

/-- Atomic type is preserved at every asymmetric back-and-forth level. -/
theorem sameAtomicType {α : Ordinal.{o}} (h : BFLe (L := L) α n a b) :
    SameAtomicType (L := L) a b :=
  zero.mp (h.mono bot_le)

/-- Characterization of `BFLe` at any positive ordinal level (successor or limit): for every
smaller ordinal `β < α` and every finite extension `y` of `b`, there is a matching extension `x`
of `a` with `append b y ≤_β append a x`. -/
theorem iff_of_pos {α : Ordinal.{o}} (hα : 0 < α) (a : Fin n → M) (b : Fin n → N) :
    BFLe (L := L) α n a b ↔
      ∀ β < α, ∀ (l : ℕ) (y : Fin l → N), ∃ x : Fin l → M,
        BFLe (L := L) β (n + l) (append b y) (append a x) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨γ, rfl⟩ | hlim
  · exact (lt_irrefl 0 hα).elim
  · rw [Order.succ_eq_add_one, add_one]
    refine ⟨fun h β hβ l y => ?_, fun h => h γ (lt_add_one γ)⟩
    obtain ⟨x, hx⟩ := h l y
    exact ⟨x, hx.mono (Order.le_of_lt_succ hβ)⟩
  · refine ⟨fun h β hβ => (add_one β a b).mp ((limit hlim a b).mp h (β + 1) (hlim.add_one_lt hβ)),
      fun h => (limit hlim a b).mpr fun γ hγ => ?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit γ with rfl | ⟨δ, rfl⟩ | hγlim
    · obtain ⟨x, hx⟩ := h 0 hα 0 Fin.elim0
      rw [Fin.append_right_nil b Fin.elim0 rfl, Fin.append_right_nil a x rfl] at hx
      exact zero.mpr (zero.mp (hx.comp (Fin.cast (Nat.add_zero n).symm))).symm
    · rw [Order.succ_eq_add_one] at hγ ⊢
      exact (add_one δ a b).mpr (h δ (lt_trans (lt_add_one δ) hγ))
    · refine (limit hγlim a b).mpr fun δ hδ => ?_
      exact ((add_one δ a b).mpr (h δ (lt_trans hδ hγ))).of_add_one

/-- Every tuple is `BFLe`-related to itself at every level. -/
@[refl, simp]
theorem refl (α : Ordinal.{o}) (a : Fin n → M) : BFLe (L := L) α n a a := by
  induction α using Ordinal.limitRecOn generalizing n with
  | zero => exact zero.mpr (SameAtomicType.refl a)
  | add_one α ih => exact (add_one α a a).mpr fun l y => ⟨y, ih _⟩
  | limit α hα ih => exact (limit hα a a).mpr fun β hβ => ih β hβ a

private theorem trans_pair (α : Ordinal.{o}) :
    (∀ {n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P},
      BFLe (L := L) α n a b → BFLe (L := L) α n b c → BFLe (L := L) α n a c) ∧
    (∀ {n : ℕ} {c : Fin n → P} {b : Fin n → N} {a : Fin n → M},
      BFLe (L := L) α n c b → BFLe (L := L) α n b a → BFLe (L := L) α n c a) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    exact ⟨fun hab hbc => zero.mpr ((zero.mp hab).trans (zero.mp hbc)),
      fun hcb hba => zero.mpr ((zero.mp hcb).trans (zero.mp hba))⟩
  | add_one α ih =>
    refine ⟨fun hab hbc => (add_one α _ _).mpr fun l z => ?_,
      fun hcb hba => (add_one α _ _).mpr fun l x => ?_⟩
    · obtain ⟨y, hy⟩ := (add_one α _ _).mp hbc l z
      obtain ⟨x, hx⟩ := (add_one α _ _).mp hab l y
      exact ⟨x, ih.2 hy hx⟩
    · obtain ⟨y, hy⟩ := (add_one α _ _).mp hba l x
      obtain ⟨z, hz⟩ := (add_one α _ _).mp hcb l y
      exact ⟨z, ih.1 hy hz⟩
  | limit α hα ih =>
    refine ⟨fun hab hbc => (limit hα _ _).mpr fun β hβ =>
        (ih β hβ).1 ((limit hα _ _).mp hab β hβ) ((limit hα _ _).mp hbc β hβ),
      fun hcb hba => (limit hα _ _).mpr fun β hβ =>
        (ih β hβ).2 ((limit hα _ _).mp hcb β hβ) ((limit hα _ _).mp hba β hβ)⟩

/-- `BFLe` is transitive across three structures. -/
@[trans]
theorem trans {α : Ordinal.{o}} (hab : BFLe (L := L) α n a b) (hbc : BFLe (L := L) α n b c) :
    BFLe (L := L) α n a c :=
  (trans_pair (M := M) (N := N) (P := P) α).1 hab hbc

/-- At a limit ordinal, `BFLe` is symmetric. -/
theorem symm_of_isSuccLimit {α : Ordinal.{o}} (hα : Order.IsSuccLimit α)
    (h : BFLe (L := L) α n a b) : BFLe (L := L) α n b a :=
  (limit hα b a).mpr fun β hβ => ((limit hα a b).mp h (β + 1) (hα.add_one_lt hβ)).flip

/-- At a limit ordinal, swapping the two tuples does not change `BFLe`. -/
theorem symm_iff_of_isSuccLimit {α : Ordinal.{o}} (hα : Order.IsSuccLimit α)
    (a : Fin n → M) (b : Fin n → N) :
    BFLe (L := L) α n a b ↔ BFLe (L := L) α n b a :=
  ⟨symm_of_isSuccLimit hα, symm_of_isSuccLimit hα⟩

private theorem lift_limit {α : Ordinal.{o}} (hα : Order.IsSuccLimit α)
    {U : Type u₁} {V : Type u₂} [L.Structure U] [L.Structure V]
    (ih : ∀ β < α, ∀ {n : ℕ} (u : Fin n → U) (v : Fin n → V),
      BFLe (L := L) (Ordinal.lift.{o'} β) n u v ↔ BFLe (L := L) β n u v)
    {n : ℕ} (u : Fin n → U) (v : Fin n → V) :
    BFLe (L := L) (Ordinal.lift.{o'} α) n u v ↔ BFLe (L := L) α n u v := by
  rw [limit (Ordinal.isSuccLimit_lift.mpr hα), limit hα]
  refine ⟨fun h β hβ => (ih β hβ u v).mp (h (Ordinal.lift.{o'} β) (Ordinal.lift_lt.mpr hβ)),
    fun h β hβ => ?_⟩
  obtain ⟨β', hβ', rfl⟩ := Ordinal.lt_lift_iff.mp hβ
  exact (ih β' hβ' u v).mpr (h β' hβ')

private theorem lift_pair (α : Ordinal.{o}) :
    (∀ {n : ℕ} (a : Fin n → M) (b : Fin n → N),
      BFLe (L := L) (Ordinal.lift.{o'} α) n a b ↔ BFLe (L := L) α n a b) ∧
    (∀ {n : ℕ} (b : Fin n → N) (a : Fin n → M),
      BFLe (L := L) (Ordinal.lift.{o'} α) n b a ↔ BFLe (L := L) α n b a) := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih =>
    refine ⟨fun a b => ?_, fun b a => ?_⟩
    · rw [Ordinal.lift_add_one, add_one, add_one]
      exact forall₂_congr fun l y => exists_congr fun x => ih.2 _ _
    · rw [Ordinal.lift_add_one, add_one, add_one]
      exact forall₂_congr fun l x => exists_congr fun y => ih.1 _ _
  | limit α hα ih =>
    exact ⟨lift_limit hα (fun β hβ => (ih β hβ).1), lift_limit hα (fun β hβ => (ih β hβ).2)⟩

/-- `BFLe` is invariant under lifting the ordinal depth across universes. -/
@[simp]
theorem lift (α : Ordinal.{o}) (a : Fin n → M) (b : Fin n → N) :
    BFLe (L := L) (Ordinal.lift.{o'} α) n a b ↔ BFLe (L := L) α n a b :=
  (lift_pair (M := M) (N := N) α).1 a b

end BFLe

/-! ## Comparison with symmetric one-element back-and-forth equivalence -/

private theorem bfEquiv_bfLe_step {β : Ordinal.{o}} {U : Type u₁} {V : Type u₂}
    [L.Structure U] [L.Structure V]
    (ih : ∀ {n : ℕ} {v : Fin n → V} {u : Fin n → U},
      BFEquiv (L := L) (ω * β) n v u → BFLe (L := L) β n v u)
    {n : ℕ} {u : Fin n → U} {v : Fin n → V}
    (h : BFEquiv (L := L) (ω * (β + 1)) n u v) : BFLe (L := L) (β + 1) n u v := by
  refine (BFLe.add_one β u v).mpr fun l y => ?_
  have hle : ω * β + l ≤ ω * (β + 1) := by
    rw [mul_add_one]
    exact add_le_add_right (Ordinal.natCast_lt_omega0 l).le _
  obtain ⟨x, hx⟩ := BFEquiv.exists_bfEquiv_append l (h.symm.mono hle) y
  exact ⟨x, ih hx⟩

private theorem bfEquiv_bfLe_limit {β : Ordinal.{o}} (hβ : Order.IsSuccLimit β)
    {U : Type u₁} {V : Type u₂} [L.Structure U] [L.Structure V]
    (ih : ∀ γ < β, ∀ {n : ℕ} {u : Fin n → U} {v : Fin n → V},
      BFEquiv (L := L) (ω * γ) n u v → BFLe (L := L) γ n u v)
    {n : ℕ} {u : Fin n → U} {v : Fin n → V}
    (h : BFEquiv (L := L) (ω * β) n u v) : BFLe (L := L) β n u v :=
  (BFLe.limit hβ u v).mpr fun γ hγ => ih γ hγ (h.mono (mul_le_mul_right hγ.le ω))

private theorem bfEquiv_bfLe_pair (β : Ordinal.{o}) :
    (∀ {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      BFEquiv (L := L) (ω * β) n a b → BFLe (L := L) β n a b) ∧
    (∀ {n : ℕ} {b : Fin n → N} {a : Fin n → M},
      BFEquiv (L := L) (ω * β) n b a → BFLe (L := L) β n b a) := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    exact ⟨fun h => BFLe.zero.mpr h.sameAtomicType, fun h => BFLe.zero.mpr h.sameAtomicType⟩
  | add_one β ih => exact ⟨bfEquiv_bfLe_step ih.2, bfEquiv_bfLe_step ih.1⟩
  | limit β hβ ih =>
    exact ⟨bfEquiv_bfLe_limit hβ (fun γ hγ => (ih γ hγ).1),
      bfEquiv_bfLe_limit hβ (fun γ hγ => (ih γ hγ).2)⟩

/-- One step of `BFLe` extends by an arbitrary finite tuple, which `ω` one-element steps of
`BFEquiv` cover. -/
theorem BFEquiv.bfLe {β : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : BFEquiv (L := L) (ω * β) n a b) : BFLe (L := L) β n a b :=
  (bfEquiv_bfLe_pair (M := M) (N := N) β).1 h

/-- An isomorphism carries every tuple to a tuple `BFLe`-equivalent to it at every level. -/
theorem _root_.FirstOrder.Language.Equiv.bfLe (e : M ≃[L] N) (α : Ordinal.{o}) {n : ℕ}
    (a : Fin n → M) : BFLe (L := L) α n a (e ∘ a) :=
  (e.bfEquiv (ω * α) a).bfLe

private theorem bfLe_bfEquiv_two_mul_step {β : Ordinal.{o}} {U : Type u₁} {V : Type u₂}
    [L.Structure U] [L.Structure V]
    (ih₁ : ∀ {n : ℕ} {u : Fin n → U} {v : Fin n → V},
      BFLe (L := L) (2 * β) n u v → BFEquiv (L := L) β n u v)
    (ih₂ : ∀ {n : ℕ} {v : Fin n → V} {u : Fin n → U},
      BFLe (L := L) (2 * β) n v u → BFEquiv (L := L) β n v u)
    {n : ℕ} {u : Fin n → U} {v : Fin n → V}
    (h : BFLe (L := L) (2 * (β + 1)) n u v) : BFEquiv (L := L) (β + 1) n u v := by
  have heq : (2 : Ordinal.{o}) * (β + 1) = (2 * β + 1) + 1 := by
    rw [mul_add_one, ← one_add_one_eq_two, add_assoc]
  rw [heq] at h
  refine (BFEquiv.add_one β u v).mpr ⟨ih₁ h.of_add_one.of_add_one, fun x => ?_, fun y => ?_⟩
  · obtain ⟨w, hw⟩ := (BFLe.add_one (2 * β) v u).mp h.flip 1 (fun _ => x)
    rw [Fin.append_right_eq_snoc, Fin.append_right_eq_snoc] at hw
    exact ⟨w 0, ih₁ hw⟩
  · obtain ⟨w, hw⟩ := (BFLe.add_one (2 * β) u v).mp h.of_add_one 1 (fun _ => y)
    rw [Fin.append_right_eq_snoc, Fin.append_right_eq_snoc] at hw
    exact ⟨w 0, (ih₂ hw).symm⟩

private theorem bfLe_bfEquiv_two_mul_limit {β : Ordinal.{o}} (hβ : Order.IsSuccLimit β)
    {U : Type u₁} {V : Type u₂} [L.Structure U] [L.Structure V]
    (ih : ∀ γ < β, ∀ {n : ℕ} {u : Fin n → U} {v : Fin n → V},
      BFLe (L := L) (2 * γ) n u v → BFEquiv (L := L) γ n u v)
    {n : ℕ} {u : Fin n → U} {v : Fin n → V}
    (h : BFLe (L := L) (2 * β) n u v) : BFEquiv (L := L) β n u v :=
  (BFEquiv.limit hβ u v).mpr fun γ hγ => ih γ hγ (h.mono (mul_le_mul_right hγ.le 2))

private theorem bfLe_bfEquiv_two_mul_pair (β : Ordinal.{o}) :
    (∀ {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      BFLe (L := L) (2 * β) n a b → BFEquiv (L := L) β n a b) ∧
    (∀ {n : ℕ} {b : Fin n → N} {a : Fin n → M},
      BFLe (L := L) (2 * β) n b a → BFEquiv (L := L) β n b a) := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    exact ⟨fun h => BFEquiv.zero.mpr h.sameAtomicType, fun h => BFEquiv.zero.mpr h.sameAtomicType⟩
  | add_one β ih => exact ⟨bfLe_bfEquiv_two_mul_step ih.1 ih.2, bfLe_bfEquiv_two_mul_step ih.2 ih.1⟩
  | limit β hβ ih =>
    exact ⟨bfLe_bfEquiv_two_mul_limit hβ (fun γ hγ => (ih γ hγ).1),
      bfLe_bfEquiv_two_mul_limit hβ (fun γ hγ => (ih γ hγ).2)⟩

/-- `BFLe` at level `2 * β` implies `BFEquiv` at level `β`, using the symmetry step
`a ≤_{γ+1} b → b ≤_γ a`. -/
theorem BFLe.bfEquiv_of_two_mul {β : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : BFLe (L := L) (2 * β) n a b) : BFEquiv (L := L) β n a b :=
  (bfLe_bfEquiv_two_mul_pair (M := M) (N := N) β).1 h

/-- At any limit ordinal, `2 * α = α`, so `BFLe α` implies `BFEquiv α`. -/
theorem BFLe.bfEquiv_of_isSuccLimit {α : Ordinal.{o}} (hα : Order.IsSuccLimit α)
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : BFLe (L := L) α n a b) :
    BFEquiv (L := L) α n a b := by
  have h2 : (2 : Ordinal.{o}) * α = α :=
    Ordinal.mul_omega0_dvd (show (0 : Ordinal.{o}) < 2 from by exact_mod_cast (by decide : 0 < 2))
      (Ordinal.natCast_lt_omega0 2) (Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hα.isSuccPrelimit)
  rw [← h2] at h
  exact h.bfEquiv_of_two_mul

/-- At every limit ordinal `α` closed under left multiplication by `ω`, Karp's symmetric relation
`BFEquiv α` coincides with Ash–Knight's asymmetric relation `BFLe α`. -/
theorem bfEquiv_iff_bfLe_of_isSuccLimit {α : Ordinal.{o}} (hα : Order.IsSuccLimit α)
    (hω : ∀ β < α, ω * β < α) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    BFEquiv (L := L) α n a b ↔ BFLe (L := L) α n a b := by
  refine ⟨fun h => (BFLe.limit hα a b).mpr fun β hβ =>
      ((BFEquiv.limit hα a b).mp h (ω * β) (hω β hβ)).bfLe,
    BFLe.bfEquiv_of_isSuccLimit hα⟩

/-- Tuples are `BFLe`-related at every ordinal level exactly when they are `BFEquiv`-related at
every ordinal level. -/
theorem bfLe_all_iff_bfEquiv_all {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    (∀ α : Ordinal.{o}, BFLe (L := L) α n a b) ↔ (∀ α : Ordinal.{o}, BFEquiv (L := L) α n a b) :=
  ⟨fun h α => (h (2 * α)).bfEquiv_of_two_mul, fun h α => (h (ω * α)).bfLe⟩

/-- On countable structures, tuples are `BFLe`-related at every ordinal level in the joint
structure universe exactly when an isomorphism carries one to the other. -/
theorem bfLe_all_iff_exists_equiv_comp_eq [Countable M] [Countable N] {n : ℕ}
    (a : Fin n → M) (b : Fin n → N) :
    (∀ α : Ordinal.{max w w'}, BFLe (L := L) α n a b) ↔ ∃ e : M ≃[L] N, e ∘ a = b :=
  (bfLe_all_iff_bfEquiv_all a b).trans bfEquiv_all_iff_exists_equiv_comp_eq

/-! ## Asymmetry example -/

namespace BackAndForthExamples

private instance : Language.empty.Structure Unit := Language.emptyStructure
private instance : Language.empty.Structure Empty := Language.emptyStructure

-- At level `1`, the empty tuple of `Unit` is `BFLe`-below that of `Empty` because `Empty` has
-- no nonempty extension tuples to match.
example : BFLe (L := Language.empty) 1 0
    (Fin.elim0 : Fin 0 → Unit) (Fin.elim0 : Fin 0 → Empty) := by
  refine (BFLe.one _ _).mpr fun l y => ?_
  cases l with
  | zero =>
    refine ⟨Fin.elim0, (sameAtomicType_iff _ _).mpr ⟨fun i => i.elim0, fun r => isEmptyElim r⟩⟩
  | succ l => exact isEmptyElim (y 0)

-- The converse fails: `Unit` has a length-`1` extension tuple that `Empty` cannot match.
example : ¬ BFLe (L := Language.empty) 1 0
    (Fin.elim0 : Fin 0 → Empty) (Fin.elim0 : Fin 0 → Unit) := by
  intro h
  obtain ⟨x, _⟩ := (BFLe.one _ _).mp h 1 (fun _ => ())
  exact isEmptyElim (x 0)

end BackAndForthExamples

end TauCeti
