/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LinearExtension.Promotion.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Recursive evacuation of a linear extension

Evacuation by adjacent exchanges agrees with Schützenberger's recursive algorithm.
Promote once, freeze the last letter, and evacuate the remaining linear extension in the
induced preorder. The two parts of the output are given by
`TauCeti.LinExt.val_evacuation_last` and `TauCeti.LinExt.val_evacuation_castSucc`.
In particular the recursion can be used without transporting an extension between
subtypes defined by propositionally equal last letters.

## References

* R. P. Stanley, *Promotion and evacuation*, Electron. J. Combin. 16(2) (2009), #R9, §2.
-/

public section

namespace TauCeti.LinExt

variable {P : Type*} [Preorder P] {n : ℕ}

-- Keeping the smaller carrier fixed lets us iterate this step without dependent casts.
private theorem tau_snoc {p : P → Prop} {w : LinExt P (n + 1)}
    {u : LinExt (Subtype p) n} {z : P}
    (h : ⇑w.val = Fin.snoc (Subtype.val ∘ u.val) z) {i : ℕ} (hi : i + 1 < n) :
    ⇑(w.tau i).val = Fin.snoc (Subtype.val ∘ (u.tau i).val) z := by
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, hi⟩
  have cmp : w.val a.castSucc < w.val b.castSucc ↔ u.val a < u.val b := by
    rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact Subtype.coe_lt_coe
  by_cases hab : u.val a < u.val b
  · rw [w.tau_of_lt (by omega) (cmp.mpr hab), u.tau_of_lt hi hab]
    exact h
  · rw [w.val_tau_of_not_lt (by omega) (mt cmp.mp hab), u.val_tau_of_not_lt hi hab]
    simp only [Equiv.coe_trans, h]
    exact Fin.snoc_comp_swap_castSucc (Subtype.val ∘ u.val) z a b

private theorem val_evacuation_succ (w : LinExt P (n + 1)) :
    ⇑(evacuation P (n + 1) w).val =
      Fin.snoc (Subtype.val ∘ (evacuation _ n (promotion P (n + 1) w).init).val)
        ((promotion P (n + 1) w).val (Fin.last n)) := by
  rw [evacuation_apply, evacuation_apply, promotion_apply, Nat.add_sub_cancel]
  have splitWord : (List.range n).reverse.flatMap (fun j => List.range (j + 1)) =
      List.range n ++ (List.range (n - 1)).reverse.flatMap (fun j => List.range (j + 1)) := by
    cases n with
    | zero => rfl
    | succ n => simp [List.range_succ]
  rw [splitWord, List.foldl_append]
  generalize (List.range n).foldl tau w = v
  refine List.foldl_rel (f := tau) (g := tau)
    (r := fun (x : LinExt P (n + 1)) (y : LinExt {a // a ≠ v.val (Fin.last n)} n) =>
      ⇑x.val = Fin.snoc (Subtype.val ∘ y.val) (v.val (Fin.last n))) ?_ ?_
  · simpa only [Function.comp_def, coe_val_init_apply, Fin.init_def] using
      (Fin.snoc_init_self (⇑v.val)).symm
  · intro i hi x y h
    apply tau_snoc h
    obtain ⟨j, hj, hij⟩ := List.mem_flatMap.mp hi
    simp only [List.mem_reverse, List.mem_range] at hj hij
    omega

/-- Evacuation freezes the last letter of the promoted word. -/
@[simp]
theorem val_evacuation_last (w : LinExt P (n + 1)) :
    (evacuation P (n + 1) w).val (Fin.last n) =
      (promotion P (n + 1) w).val (Fin.last n) := by
  rw [val_evacuation_succ, Fin.snoc_last]

-- Keep this rewrite explicit since it introduces a new subtype at each recursive step.
/-- Every earlier position is filled by evacuating the promoted word with its last letter
deleted, in the preorder obtained by removing that letter. -/
theorem val_evacuation_castSucc (w : LinExt P (n + 1)) (i : Fin n) :
    (evacuation P (n + 1) w).val i.castSucc =
      ((evacuation _ n (promotion P (n + 1) w).init).val i).val := by
  rw [val_evacuation_succ, Fin.snoc_castSucc, Function.comp_apply]

end TauCeti.LinExt
