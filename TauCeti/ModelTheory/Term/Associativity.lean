/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Term.PathOrder

/-!
# Orienting associativity by path orders

Right association decreases the lexicographic path order for any precedence.
Thus even the system allowing every binary symbol to associate to the right terminates.
In contrast, the recursive path order cannot orient the variable pattern in either
direction unless the binary symbol precedes itself. This separates the two termination
criteria even for a single rule.
-/

public section

namespace TauCeti

open FirstOrder Language Term Finset

variable {L : Language} {α : Type*} {f : L.Functions 2}
  {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}

/-- Right association decreases the lexicographic path order, even on arbitrary terms. -/
theorem lpoLT_assoc {s t u : L.Term α} :
    LpoLT prec (f.apply₂ s (f.apply₂ t u)) (f.apply₂ (f.apply₂ s t) u) :=
  .apply₂_of_left (hasSubtermProperty_lpoLT.apply₂_left f)
    (.apply₂_of_left (hasSubtermProperty_lpoLT.apply₂_right f)
      (hasSubtermProperty_lpoLT.apply₂_right f))

/-- Any system consisting of right-association rules terminates. The symbol and the
three terms may vary from rule to rule. -/
theorem wellFounded_rewrites_of_assoc {R : L.Term α → L.Term α → Prop}
    (hR : ∀ l r, R l r → ∃ (g : L.Functions 2) (s t u : L.Term α),
      l = g.apply₂ (g.apply₂ s t) u ∧ r = g.apply₂ s (g.apply₂ t u)) :
    WellFounded (flip (Rewrites R)) := by
  apply wellFounded_rewrites_of_lpoLT emptyWf.wf
  intro l r h
  obtain ⟨g, s, t, u, rfl, rfl⟩ := hR l r h
  exact lpoLT_assoc

section Recursive

open Multiset

/-- With one variable argument, a multiset decrease must remove the other argument
and replace it by at least one smaller term. Only the variable can cancel. -/
private theorem cases_var_arg (hp : ¬ prec ⟨2, f⟩ ⟨2, f⟩)
    {ss ts : Fin 2 → L.Term α} {t : L.Term α} {z : α}
    (ht : univ.val.map ts = t ::ₘ {var z}) (h : RpoLT prec (func f ss) (func f ts)) :
    func f ss = t ∨ RpoLT prec (func f ss) t ∨
      (∃ a, RpoLT prec a t) ∧ ∀ u ∈ univ.val.map ss, u = var z ∨ RpoLT prec u t := by
  have harg (i : Fin 2) : ts i = t ∨ ts i = var z := by
    simpa [ht] using Multiset.mem_map_of_mem ts (mem_univ_val i)
  rcases rpoLT_func_func_iff.mp h with ⟨i, hi⟩ | ⟨hprec, _⟩ | ⟨_, hm⟩
  · rcases harg i with hi' | hi' <;> rw [hi'] at hi
    · exact hi.imp_right Or.inl
    · simp only [reduceCtorEq, not_rpoLT_var, or_self] at hi
  · exact (hp hprec).elim
  · obtain ⟨Z, Y, X, hy, hs, hX, hr⟩ := hm.exists_add_of_card_le (by simp)
    rw [ht] at hX
    have below (a) (ha : a ∈ Y) : t ∈ X ∧ RpoLT prec a t := by
      obtain ⟨x, hx, hax⟩ := hr a ha
      have hx' : x ∈ Z + X := Multiset.mem_add.mpr (.inr hx)
      rw [← hX, Multiset.mem_cons, Multiset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact ⟨hx, hax⟩
      · exact (not_rpoLT_var hax).elim
    obtain ⟨a, ha⟩ := exists_mem_of_ne_zero hy
    obtain ⟨hmem, hlt⟩ := below a ha
    obtain ⟨W, hw⟩ := exists_cons_of_mem hmem
    rw [hw, add_cons, cons_inj_right] at hX
    refine .inr (.inr ⟨⟨a, hlt⟩, ?_⟩)
    intro u hu
    rw [hs, Multiset.mem_add] at hu
    rcases hu with hz | hy
    · have hm : u ∈ Z + W := Multiset.mem_add.mpr (.inl hz)
      rw [← hX] at hm
      exact .inl (Multiset.mem_singleton.mp hm)
    · exact .inr (below u hy).2

/-- Neither argument order allows a nested application below a flat one paired
with a variable. -/
private theorem not_below_nested (hp : ¬ prec ⟨2, f⟩ ⟨2, f⟩)
    {ss ts us : Fin 2 → L.Term α} {x y z : α}
    (hs : func f us ∈ univ.val.map ss)
    (ht : univ.val.map ts = f.apply₂ (var x) (var y) ::ₘ {var z}) :
    ¬ RpoLT prec (func f ss) (func f ts) := by
  intro h
  unfold Functions.apply₂ at ht
  have hvars : ∀ j, ∃ a, (![var x, var y] : Fin 2 → L.Term α) j = var a :=
    Fin.forall_fin_two.mpr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  rcases cases_var_arg hp ht h with he | hlt | ⟨_, hall⟩
  · cases he
    simp [Fin.univ_val_map, List.ofFn_succ] at hs
  · exact hp (hlt.prec_of_forall_eq_var hvars)
  · exact hp (((hall _ hs).resolve_left (by simp)).prec_of_forall_eq_var hvars)

/-- No recursive path order can orient associativity to the right if the binary
symbol does not precede itself. The variables need not be distinct. -/
theorem not_rpoLT_assoc (hp : ¬ prec ⟨2, f⟩ ⟨2, f⟩) {x y z : α} :
    ¬ RpoLT prec (f.apply₂ (var x) (f.apply₂ (var y) (var z)))
      (f.apply₂ (f.apply₂ (var x) (var y)) (var z)) := by
  unfold Functions.apply₂
  apply not_below_nested hp (us := ![var y, var z]) (x := x) (y := y) (z := z)
  · exact Multiset.mem_map_of_mem _ (mem_univ_val (1 : Fin 2))
  · simp [Fin.univ_val_map, List.ofFn_succ, Functions.apply₂, ← Multiset.cons_coe]

/-- Reversing associativity also fails for the recursive path order whenever the
binary symbol does not precede itself. -/
theorem not_rpoLT_assoc_symm (hp : ¬ prec ⟨2, f⟩ ⟨2, f⟩) {x y z : α} :
    ¬ RpoLT prec (f.apply₂ (f.apply₂ (var x) (var y)) (var z))
      (f.apply₂ (var x) (f.apply₂ (var y) (var z))) := by
  unfold Functions.apply₂
  apply not_below_nested hp (us := ![var x, var y]) (x := y) (y := z) (z := x)
  · exact Multiset.mem_map_of_mem _ (mem_univ_val (0 : Fin 2))
  · rw [← Multiset.cons_zero, Multiset.cons_swap, Multiset.cons_zero]
    simp [Fin.univ_val_map, List.ofFn_succ, Functions.apply₂, ← Multiset.cons_coe]

end Recursive

end TauCeti
