/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Finite filtrations with projective graded pieces

Let `F` be a decreasing filtration of a module `M` by submodules, indexed by integers, with
projective graded pieces `F k / F (k + 1)`. All subquotients `F i / F j` are then projective. If `F`
ends at zero, its steps are projective. If `F` starts at `M`, the quotients `M / F i` are
projective, so the steps are direct summands (`Submodule.isComplemented_of_projective_quotient`).
If the graded pieces are finitely generated, so are the subquotients.

## Main results

* `Submodule.projective_subquotient_of_antitone`, `Submodule.finite_subquotient_of_antitone`: the
  subquotients `F i / F j`.
* `Submodule.projective_of_antitone`, `Submodule.projective_quotient_of_antitone`: the steps and
  the quotients by the steps.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F : ℤ → Submodule R M}
  (hF : Antitone F)

include hF

/-- The subquotients `F i / F j` of a decreasing filtration with projective graded pieces are
projective. -/
theorem projective_subquotient_of_antitone {i j : ℤ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → Module.Projective R ((F k).Subquotient (F (k + 1)))) :
    Module.Projective R ((F i).Subquotient (F j)) := by
  induction j, hij using Int.leInduction with
  | base =>
    have := Subquotient.subsingleton_iff.2 (le_refl (F i))
    infer_instance
  | succ j hij ih =>
    have := ih fun k hik hkj ↦ h k hik (by lia)
    have := h j hij (by lia)
    have hj : F (j + 1) ≤ F j := hF (by lia)
    exact .of_exact ((Subquotient.map_injective_iff _ _ _).2 (by simp))
      ((Subquotient.map_surjective_iff _ _ _).2 (by simp))
      (Subquotient.exact_map_id_map_id (hF hij) hj)

/-- The subquotients `F i / F j` of a decreasing filtration with finitely generated graded pieces
are finitely generated. -/
theorem finite_subquotient_of_antitone {i j : ℤ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → Module.Finite R ((F k).Subquotient (F (k + 1)))) :
    Module.Finite R ((F i).Subquotient (F j)) := by
  induction j, hij using Int.leInduction with
  | base =>
    have := Subquotient.subsingleton_iff.2 (le_refl (F i))
    infer_instance
  | succ j hij ih =>
    have := ih fun k hik hkj ↦ h k hik (by lia)
    have := h j hij (by lia)
    exact .of_exact (Subquotient.exact_map_id_map_id (hF hij) (hF (by lia)))
      ((Subquotient.map_surjective_iff _ _ _).2 (by simp))

variable [h : ∀ k, Module.Projective R ((F k).Subquotient (F (k + 1)))]

/-- If a decreasing filtration with projective graded pieces ends at zero, its steps are
projective. -/
theorem projective_of_antitone {b : ℤ} (hb : F b = ⊥) (i : ℤ) : Module.Projective R (F i) := by
  have hbot : F (max i b) = ⊥ := le_bot_iff.1 (hb ▸ hF (le_max_right i b))
  have := projective_subquotient_of_antitone hF (le_max_left i b) fun k _ _ ↦ h k
  exact .of_equiv (quotEquivOfEqBot _ (by simp [hbot]) : (F i).Subquotient (F (max i b)) ≃ₗ[R] F i)

/-- If a decreasing filtration with projective graded pieces starts at the whole module, the
quotients by its steps are projective. -/
theorem projective_quotient_of_antitone {a : ℤ} (ha : F a = ⊤) (i : ℤ) :
    Module.Projective R (M ⧸ F i) := by
  have htop : F (min a i) = ⊤ := top_le_iff.1 (ha ▸ hF (min_le_left a i))
  have := projective_subquotient_of_antitone hF (min_le_right a i) fun k _ _ ↦ h k
  exact .of_equiv (subquotientEquivOfEqTop (F i) htop)

end Submodule
