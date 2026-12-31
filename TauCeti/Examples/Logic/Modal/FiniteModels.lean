/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.FiniteModel

/-!
# Regression examples: small filtrations and finite countermodels

These examples exercise filtrations and the bounded finite model property from a downstream
module, through public statements only. Throughout, `p` is a variable.

* **A transitive three-world model.** On `Fin 3` with arrows `1 → 0`, `1 → 2` and `2 → 0`,
  which is transitive, and `p` true only at `2`, the worlds agreeing on `Φ = {p}` form the two
  classes `{0, 1}` and `{2}`, so the bound `2 ^ 1 = 2` on the number of classes is attained.
* **The finest filtration need not be transitive.** On that model the image of the relation
  under the quotient map has every arrow between the two classes except the loop at `{2}`, so it
  is a filtration that is not transitive, although the original frame is. Lemmon's filtration
  relates every pair of classes, since `Φ` has no boxed formula.
* **The filtration theorem needs subformula closure.** On the one-world frame without arrows,
  with `p` false, take `Φ = {□□p}`. The relation relating the single class to itself is a
  filtration, but in the filtered model `□□p` is false at the class, although it is true at the
  world.
* **Countermodels within the bound.** `□p → □□p` has four subformulas and is a theorem of K4. It
  is not a theorem of K or of T: the path `0 → 1 → 2` with `p` true only at `1`, and the
  reflexive closure of that path with `p` true at `0` and `1`, refute it at `0`. Both are frames
  on `Fin 3`, within the bound `2 ^ 4 = 16` of the finite model property.
* **Universal frames.** `◇p → □◇p` is a theorem of S5, so it is valid on every universal frame.
* **Empty frames.** On `Fin 0` every formula is valid, so a countermodel given by the finite
  model property always has at least one world.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definitions 5.2, 5.4 and 5.7, Theorem 5.5,
  Propositions 5.12 and 5.14, Corollary 5.16 and Theorem 5.18.
-/

public section

namespace TauCeti.Examples.ModalFiniteModel

open TauCeti.Modal Formula

variable {α : Type*} (p : α)

/-! ### A filtration of a transitive three-world model -/

/-- The relation on `Fin 3` with arrows `1 → 0`, `1 → 2` and `2 → 0`. -/
abbrev threeRel (x y : Fin 3) : Prop :=
  (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)

/-- The valuation making every variable true exactly at `2`. -/
abbrev atTwo : α → Set (Fin 3) := fun _ => {2}

/-- The classes of worlds agreeing on `p`. -/
abbrev ThreeClasses : Type := Quotient (agreeSetoid threeRel (atTwo (α := α)) {var p})

-- The relation is transitive, so the frame belongs to the class of K4.
example : ModalSystem.K4.frameClass (Fin 3) threeRel :=
  (ModalSystem.frameClass_K4 _ _).mpr (by decide)

/-- Two worlds agree on `p` exactly when both or neither are `2`. -/
theorem mk_eq_mk_iff_eq_two {x y : Fin 3} :
    Quotient.mk (agreeSetoid threeRel (atTwo (α := α)) {var p}) x = Quotient.mk _ y ↔
      (x = 2 ↔ y = 2) := by
  simp

-- The classes are `{0, 1}` and `{2}`.
example : Quotient.mk (agreeSetoid threeRel (atTwo (α := α)) {var p}) 0 = Quotient.mk _ 1 :=
  (mk_eq_mk_iff_eq_two p).mpr (by decide)

example : Quotient.mk (agreeSetoid threeRel (atTwo (α := α)) {var p}) 0 ≠ Quotient.mk _ 2 :=
  fun h => absurd ((mk_eq_mk_iff_eq_two p).mp h) (by decide)

-- The number of classes attains the bound `2 ^ 1 = 2`.
example : Nat.card (ThreeClasses p) = 2 ^ ({var p} : Set (Formula α)).ncard := by
  rw [Set.ncard_singleton, pow_one]
  refine Nat.card_eq_two_iff.mpr ⟨Quotient.mk _ 0, Quotient.mk _ 2,
    fun h => absurd ((mk_eq_mk_iff_eq_two p).mp h) (by decide), ?_⟩
  refine Set.eq_univ_of_forall fun a => ?_
  induction a using Quotient.inductionOn with
  | _ x =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mk_eq_mk_iff_eq_two]
    revert x
    decide

/-! ### The finest filtration and Lemmon's filtration of the three-world model -/

/-- `Φ = {p}` contains the argument of each of its boxed formulas, since it has none. -/
theorem mem_of_box_mem_singleton_var {φ : Formula α} (h : box φ ∈ ({var p} : Set (Formula α))) :
    φ ∈ ({var p} : Set (Formula α)) := by
  simp at h

/-- The finest filtration has every arrow between the classes except the loop at `{2}`. -/
theorem relationMap_threeRel_iff (a b : ThreeClasses p) :
    Relation.Map threeRel (Quotient.mk _) (Quotient.mk _) a b ↔
      a ≠ Quotient.mk _ 2 ∨ b ≠ Quotient.mk _ 2 := by
  induction a, b using Quotient.inductionOn₂ with
  | _ x y =>
    simp only [Relation.Map, ne_eq, mk_eq_mk_iff_eq_two]
    revert x y
    decide

-- It is a filtration through `Φ` ...
example : IsFiltration threeRel (atTwo (α := α)) {var p}
    (Relation.Map threeRel (Quotient.mk _) (Quotient.mk _)) :=
  isFiltration_map (mem_of_box_mem_singleton_var p)

-- ... and it is not transitive, although the original relation is: it has arrows from `{2}` to
-- `{0, 1}` and back, but no loop at `{2}`.
example : ¬∀ a b c : ThreeClasses p,
    Relation.Map threeRel (Quotient.mk _) (Quotient.mk _) a b →
      Relation.Map threeRel (Quotient.mk _) (Quotient.mk _) b c →
        Relation.Map threeRel (Quotient.mk _) (Quotient.mk _) a c := by
  intro h
  have h₂₀ := (relationMap_threeRel_iff p (Quotient.mk _ 2) (Quotient.mk _ 0)).mpr
    (Or.inr fun e => absurd ((mk_eq_mk_iff_eq_two p).mp e) (by decide))
  have h₀₂ := (relationMap_threeRel_iff p (Quotient.mk _ 0) (Quotient.mk _ 2)).mpr
    (Or.inl fun e => absurd ((mk_eq_mk_iff_eq_two p).mp e) (by decide))
  simpa using (relationMap_threeRel_iff p _ _).mp (h _ _ _ h₂₀ h₀₂)

-- Lemmon's filtration relates every pair of classes, since `Φ` has no boxed formula.
example (a b : ThreeClasses p) : lemmonFiltration threeRel (atTwo (α := α)) {var p} a b := by
  induction a, b using Quotient.inductionOn₂ with
  | _ x y => simp [lemmonFiltration_mk_iff (mem_of_box_mem_singleton_var p)]

/-! ### The filtration theorem needs subformula closure -/

-- The set `{□□p}` is not closed under subformulas: it omits `□p`.
example : ¬IsSubformulaClosed ({box (box (var p))} : Set (Formula α)) :=
  fun h => by simpa using h.mem_of_box_mem (Set.mem_singleton (box (box (var p))))

-- On the one-world frame without arrows and with `p` false, the relation relating the single
-- class of `Φ = {□□p}` to itself is a filtration ...
example : IsFiltration (fun _ _ : Unit => False) (fun _ : α => ∅) {box (box (var p))}
    fun _ _ => True where
  map_rel h := h.elim
  sat_of_box _ hφ _ := by
    obtain rfl : _ = box (var p) := box.inj (Set.mem_singleton_iff.mp hφ)
    simp

-- ... but `□□p` is true at the world and false at its class in the filtered model.
example : Sat (fun _ _ : Unit => False) (fun _ : α => ∅) () (box (box (var p))) := by
  simp

example : ¬Sat (fun _ _ => True)
    (filtrationVal (fun _ _ : Unit => False) (fun _ : α => ∅) {box (box (var p))})
    (Quotient.mk _ ()) (box (box (var p))) := by
  simp [mem_filtrationVal_iff]

/-! ### Countermodels within the bound -/

/-- The formula 4, `□p → □□p`. -/
abbrev four : Formula α := imp (box (var p)) (box (box (var p)))

-- It has four subformulas, so the bound of the finite model property is `2 ^ 4 = 16`.
example [DecidableEq α] : (four p).subformulas.card = 4 := by
  simp [four]

-- It is a theorem of K4 ...
example : Proves (ModalSystem.K4.axioms : Set (Formula α)) (four p) :=
  .ax (by rw [ModalSystem.axioms_K4, ax4_def]; exact ⟨var p, rfl⟩)

-- ... but not of K: the path `0 → 1 → 2` on `Fin 3`, with `p` true only at `1`, refutes it.
example [DecidableEq α] : ¬Proves (ModalSystem.K.axioms : Set (Formula α)) (four p) := by
  intro h
  have hv := (ModalSystem.proves_iff_forall_fin .K (four p)).mp h 3
    (by simp [four]) (fun i j => j.val = i.val + 1) (ModalSystem.frameClass_K _ _)
  have := (frameValid_iff _).mp hv (fun _ => {1}) 0
  simp [Fin.forall_fin_succ] at this

-- ... and not of T: the reflexive closure of that path, with `p` true at `0` and `1`, refutes it.
example [DecidableEq α] : ¬Proves (ModalSystem.T.axioms : Set (Formula α)) (four p) := by
  intro h
  have hv := (ModalSystem.proves_iff_forall_fin .T (four p)).mp h 3
    (by simp [four]) (fun i j => i.val ≤ j.val ∧ j.val ≤ i.val + 1)
    ((ModalSystem.frameClass_T _ _).mpr fun i => ⟨le_rfl, Nat.le_succ _⟩)
  have := (frameValid_iff _).mp hv (fun _ => {0, 1}) 0
  simp [Fin.forall_fin_succ] at this

/-! ### Universal frames and empty frames -/

/-- The schema 5, `◇p → □◇p`, is a theorem of S5. -/
theorem proves_S5_five : Proves (ModalSystem.S5.axioms : Set (Formula α))
    (imp (var p).dia (box (var p).dia)) :=
  .ax (by rw [ModalSystem.axioms_S5, ax5_def]; exact Or.inr ⟨var p, rfl⟩)

-- So, as it has seven subformulas, the finite universal model property makes it valid on the
-- universal frame on `Fin n` for every `n ≤ 2 ^ 7 = 128` ...
example [DecidableEq α] (n : ℕ) (hn : n ≤ 128) :
    FrameValid (fun _ _ : Fin n => True) (imp (var p).dia (box (var p).dia)) :=
  (proves_S5_iff_forall_fin_universal _).mp (proves_S5_five p) n
    (hn.trans_eq (by simp [neg_def, dia_def]))

-- ... and, by soundness, on every universal frame.
example (W : Type*) : FrameValid (fun _ _ : W => True) (imp (var p).dia (box (var p).dia)) :=
  (proves_S5_five p).frameValid fun _ =>
    ModalSystem.S5.frameValid_of_mem_axioms ((ModalSystem.frameClass_S5 _ _).mpr true_equivalence)

-- Every formula is valid on every frame on `Fin 0` ...
example (R : Fin 0 → Fin 0 → Prop) (φ : Formula α) : FrameValid R φ :=
  (frameValid_iff _).mpr fun _ w => w.elim0

-- ... so a countermodel given by the finite model property has between one and
-- `2 ^ φ.subformulas.card` worlds.
example [DecidableEq α] (L : ModalSystem) {φ : Formula α} (h : ¬Proves L.axioms φ) :
    ∃ n, 0 < n ∧ n ≤ 2 ^ φ.subformulas.card ∧
      ∃ R : Fin n → Fin n → Prop, L.frameClass (Fin n) R ∧ ¬FrameValid R φ := by
  rw [L.proves_iff_forall_fin] at h
  push Not at h
  obtain ⟨n, hn, R, hR, hv⟩ := h
  refine ⟨n, Nat.pos_of_ne_zero ?_, hn, R, hR, hv⟩
  rintro rfl
  exact hv ((frameValid_iff _).mpr fun _ w => w.elim0)

end TauCeti.Examples.ModalFiniteModel
