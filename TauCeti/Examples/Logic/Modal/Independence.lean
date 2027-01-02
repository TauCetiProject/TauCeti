/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Logic.Modal.Correspondence
import TauCeti.Logic.Modal.Soundness

/-!
# Regression examples: independence of the schemas and hypotheses that cannot be dropped

These examples exercise the Hilbert systems, the Geach schemas and the Lemmon–Scott
correspondence from a downstream module, through public statements only. They show that
hypotheses of library theorems cannot be dropped, that systems differ, and how the Geach
parameters behave. Throughout, `p` is a variable.

* **Substitution instances need enough variables.** Over a type with the single variable `p`, the
  formula `□p → (□□p → □p)` is a tautological instance, its atoms being `□p` and `□□p`, but it is
  not a substitution instance of a modal-free tautology. A source `χ₁ → χ₂` forces `p ↦ □p`. If
  `χ₂` is `p`, it also forces `p ↦ (□□p → □p)`, and if `χ₂` is an implication, it also forces
  `p ↦ □□p`; either way `p` has two different images. The source `p` is no tautology. So the
  hypothesis `[Infinite α]` of `isTautology_iff_exists_propositionalSubst` cannot simply be
  dropped: the equivalence fails for a one-element type of variables.
* **Degenerate Geach parameters.** The parameters `(0, 1, 0, 1)` give the schema D, `□φ → ◇φ`.
  The parameters `(0, 0, 0, 0)` give the formulas `φ → φ`, which are tautological instances, so
  adding them as axioms proves nothing new.
* **The two axiomatizations of S5 need T.** The frame on `Fin 2` with arrows `0 → 1` and `1 → 1`
  is euclidean and not symmetric, so it validates 5 and refutes B. Hence K5 does not prove B,
  while KB4 does: without T, the presentations compared in `proves_axT_union_ax5_iff` differ.
  On the one-world frame without arrows every box is true and every diamond false, so the frame
  validates B, 4 and 5, while it refutes the instance `□⊥ → ⊥` of T. So B, 4 and 5 together do
  not prove T.
* **The order of the parameters matters.** The transitive frame `0 → 1`, `1 → 2`, `0 → 2`
  validates 4, whose parameters are `(0, 1, 2, 0)`, but it is not `(0, 0, 2, 1)`-convergent.
  Exchanging the roles of `i` and `k` in the conclusion of convergence would turn the frame
  condition of 4 into the requirement that `R x y` and `R y z` imply `R z x`.
* **Equivalence frames need not be universal.** Equality on a two-element type is an
  equivalence relation that is not universal. Still, since equivalence frames and universal
  frames have the same local consequences (`entails_equivalence_iff_universal`), every formula
  valid on all universal frames is valid on it. This is the step that shows that no formula
  defines universality.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definition 1.14, Table 2.1, Corollary 2.8,
  Proposition 2.14, §2.5, Proposition 3.28 and Proposition 3.30.
* James Garson, *Modal Logic*, Stanford Encyclopedia of Philosophy, revision of 23 January 2023,
  §9.
-/

public section

namespace TauCeti.Examples.ModalIndependence

universe u

open TauCeti.Modal Formula Relation

variable {α : Type u} (p : α)

/-! ### Tautological instances over a one-element type of variables -/

-- Over any type of variables, `□p → (□□p → □p)` is a tautological instance: its atoms are `□p`
-- and `□□p`.
example : IsTautology (imp (box (var p)) (imp (box (box (var p))) (box (var p)))) :=
  isTautology_iff.mpr fun v => by simp only [boolEval_imp, boolEval_box]; exact fun h _ => h

-- If `p` is the only variable, it is not a substitution instance of a modal-free tautology. A
-- boxed formula in the target comes from a variable of the source, so a source `χ₁ → χ₂` sends
-- the only variable to `□p`. If `χ₂` is that variable, it also sends it to `□□p → □p`, and if
-- `χ₂` is an implication, it also sends it to `□□p`. The remaining source `p` is no tautology.
example [Subsingleton α] : ¬∃ (χ : Formula α) (σ : α → Formula α), IsTautology χ ∧
    χ.PropositionalSubst σ (imp (box (var p)) (imp (box (box (var p))) (box (var p)))) := by
  rintro ⟨χ, σ, hχ, hs⟩
  have hbox {ξ ψ : Formula α} (h : ξ.PropositionalSubst σ (box ψ)) :
      ∃ q, σ q = box ψ := by
    cases ξ with
    | var q => exact ⟨q, (PropositionalSubst.var_iff.mp h).symm⟩
    | bot => simp at h
    | imp => simp at h
    | box => simp at h
  cases χ with
  | var q => simpa using isTautology_iff.mp hχ fun _ => False
  | bot => simp at hs
  | box => simp at hs
  | imp χ₁ χ₂ =>
    obtain ⟨_, _, h, h₁, h₂⟩ := PropositionalSubst.imp_iff.mp hs
    obtain ⟨rfl, rfl⟩ := imp.inj h
    obtain ⟨q₁, hq₁⟩ := hbox h₁
    cases χ₂ with
    | var q₂ => simp [Subsingleton.elim q₂ q₁, hq₁] at h₂
    | bot => simp at h₂
    | box => simp at h₂
    | imp χ₃ χ₄ =>
      obtain ⟨_, _, h', h₃, -⟩ := PropositionalSubst.imp_iff.mp h₂
      obtain ⟨rfl, rfl⟩ := imp.inj h'
      obtain ⟨q₃, hq₃⟩ := hbox h₃
      simp [Subsingleton.elim q₃ q₁, hq₁] at hq₃

/-! ### Degenerate Geach parameters -/

-- The schema D, `□φ → ◇φ`, is the Geach schema with parameters `(0, 1, 0, 1)`.
example (φ : Formula α) : geachFormula 0 1 0 1 φ = imp (box φ) φ.dia := by
  simp [geachFormula_def]

-- The parameters `(0, 0, 0, 0)` give the tautological instances `φ → φ` ...
example (φ : Formula α) : geachFormula 0 0 0 0 φ = imp φ φ := by
  simp [geachFormula_def]

-- ... so adding them as axioms proves nothing new.
example (Ax : Set (Formula α)) (φ : Formula α) :
    Proves (Ax ∪ geachAxioms 0 0 0 0) φ ↔ Proves Ax φ := by
  refine ⟨fun h => h.of_axioms ?_, fun h => h.mono Set.subset_union_left⟩
  rintro ψ (hψ | hψ)
  · exact .ax hψ
  · obtain ⟨χ, rfl⟩ := mem_geachAxioms.mp hψ
    exact .taut (isTautology_iff.mpr fun v => by simp [geachFormula_def])

/-! ### The two axiomatizations of S5 need T -/

/-- The relation on `Fin 2` with arrows `0 → 1` and `1 → 1`. -/
abbrev toOne : Fin 2 → Fin 2 → Prop := fun _ y => y = 1

-- It is euclidean ...
example : ∀ x y z, toOne x y → toOne x z → toOne y z := fun _ _ _ _ h => h

-- ... and not symmetric ...
example : ¬∀ x y, toOne x y → toOne y x := fun h => by simpa using h 0 1 rfl

-- ... and with `p` true only at `0`, it refutes the instance `p → □◇p` of B at `0`.
example : ¬Sat toOne (fun _ => {0}) 0 (imp (var p) (box (var p).dia)) := by
  simp

-- So K5 does not prove the instance `p → □◇p` of B, while KB4 does: without T, the two
-- axiomatizations of S5 prove different formulas.
example : ¬∀ φ : Formula α, Proves ax5 φ ↔ Proves (axB ∪ ax4) φ := fun h => by
  have hB := (h (imp (var p) (box (var p).dia))).mpr (.ax (Or.inl (mem_axB.mpr ⟨var p, rfl⟩)))
  have hv := hB.frameValid (R := toOne) fun _ =>
    frameValid_of_mem_ax5 fun _ _ _ _ h => h
  simpa using (frameValid_iff _).mp hv (fun _ => {0}) 0

-- The one-world frame without arrows is symmetric, transitive and euclidean, so it validates B,
-- 4 and 5, and it refutes the instance `□⊥ → ⊥` of T. So B, 4 and 5 together do not prove T, and
-- in particular neither KB4 nor K5 proves it.
example : ¬Proves (axB ∪ ax4 ∪ ax5 : Set (Formula α)) (imp (box bot) bot) := fun h => by
  have hv := h.frameValid (R := fun _ _ : Unit => False) fun _ hψ =>
    hψ.elim (fun hψ => hψ.elim (frameValid_of_mem_axB fun _ _ h => h.elim)
      (frameValid_of_mem_ax4 fun _ _ _ h => h.elim)) (frameValid_of_mem_ax5 fun _ _ _ h => h.elim)
  simpa using (frameValid_iff _).mp hv (fun _ => ∅) ()

/-! ### The order of the Geach parameters -/

-- The transitive frame `0 → 1`, `1 → 2`, `0 → 2` validates the formula 4, `□p → □□p` ...
example : FrameValid (fun i j : Fin 3 => i < j) (imp (box (var p)) (box (box (var p)))) :=
  (frameValid_box_imp_box_box_iff _ p).mpr fun _ _ _ => Fin.lt_trans

-- ... but it is not `(0, 0, 2, 1)`-convergent: that condition, obtained from the parameters
-- `(0, 1, 2, 0)` of 4 by exchanging the roles of `i` and `k`, asks that `R x y` and `R y z`
-- imply `R z x`.
example : ¬Convergent 0 0 2 1 (fun i j : Fin 3 => i < j) := fun h => by
  obtain ⟨u, hu, hzu⟩ := convergent_iff.mp h 0 0 2 (by simp)
    (relPow_succ_iff.mpr ⟨1, by decide, by simp⟩)
  simp only [relPow_zero, relPow_one] at hu hzu
  subst hu
  exact absurd hzu (by decide)

/-! ### Equivalence frames and universal frames -/

-- Equality on a two-element type is an equivalence relation that is not universal ...
example : Equivalence (Eq : Bool → Bool → Prop) ∧ ¬∀ x y : Bool, x = y :=
  ⟨eq_equivalence, fun h => Bool.false_ne_true (h false true)⟩

-- ... but every formula valid on all universal frames is valid on it, since equivalence frames and
-- universal frames have the same local consequences.
example (φ : Formula α)
    (h : ∀ (X : Type u) (R : X → X → Prop), (∀ x y, R x y) → FrameValid R φ) :
    FrameValid (Eq : ULift.{u} Bool → ULift.{u} Bool → Prop) φ :=
  entails_empty_iff.mp ((entails_equivalence_iff_universal ∅ φ).mpr (entails_empty_iff.mpr h))
    _ _ eq_equivalence

end TauCeti.Examples.ModalIndependence
