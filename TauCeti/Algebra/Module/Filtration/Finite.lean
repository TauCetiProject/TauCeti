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
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Finitely generated steps of a finite filtration

Let `F 0 ≤ F 1 ≤ ⋯ ≤ F n = V` be submodules of a finitely generated module `V` over a ring. The
steps `F j` need not be finitely generated, but they are if the subquotients `F (j + 1) / F j` are
projective: then `F j` is a direct summand of `F (j + 1)`.

For a decreasing filtration `F` of a module `M` indexed by integers, finite generation of the graded
pieces `F k / F (k + 1)` implies that of the subquotients `F i / F j`, of the steps if `F` ends at
zero, and of the quotients `M / F i` if `F` starts at `M`.

## Main results

* `Submodule.finite_of_projective_subquotient`: if `F 0 ≤ ⋯ ≤ F n = V` has projective subquotients
  and `V` is finitely generated, every step is finitely generated.
* `Antitone.finite_subquotient`, `Antitone.finite_of_eq_bot`, `Antitone.finite_quotient_of_eq_top`:
  finite generation of the subquotients, the steps and the quotients by the steps of a decreasing
  filtration, from finite generation of its graded pieces.
-/

public section

/-- Let `V` be a finitely generated module over a ring and `F 0 ≤ F 1 ≤ ⋯ ≤ F n = V` submodules with
projective subquotients `F (j + 1) / F j`. Then every `F m` is finitely generated. -/
theorem Submodule.finite_of_projective_subquotient {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [Module.Finite R V] {n : ℕ} {F : Fin (n + 1) → Submodule R V}
    [∀ j : Fin n, Module.Projective R ((F j.succ).Subquotient (F j.castSucc))]
    (hF : ∀ j : Fin n, F j.castSucc ≤ F j.succ) (hn : F (Fin.last n) = ⊤) (m : Fin (n + 1)) :
    Module.Finite R (F m) := by
  induction m using Fin.reverseInduction with
  | last => exact .equiv (LinearEquiv.ofTop _ hn).symm
  | cast j ih =>
    -- `F j` is a direct summand of `F (j + 1)`, as the quotient is projective.
    obtain ⟨_, hW⟩ :=
      ((F j.castSucc).comap (F j.succ).subtype).isComplemented_of_projective_quotient
    have := Module.Finite.of_isCompl hW
    exact .equiv (Submodule.comapSubtypeEquivOfLe (hF j))

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F : ℤ → Submodule R M}
  (hF : Antitone F)

include hF

/-- The subquotients `F i / F j` of a decreasing filtration are finitely generated if the graded
pieces `F k / F (k + 1)` with `i ≤ k < j` are. -/
theorem Antitone.finite_subquotient {i j : ℤ}
    (h : ∀ k, i ≤ k → k < j → Module.Finite R ((F k).Subquotient (F (k + 1)))) :
    Module.Finite R ((F i).Subquotient (F j)) :=
  hF.subquotient_induction (P := fun N _ _ ↦ Module.Finite R N) (fun _ _ _ ↦ inferInstance)
    (fun _ _ _ _ _ _ _ _ _ hg hfg _ _ ↦ .of_exact hfg hg) h

/-- If a decreasing filtration is zero at the step `b`, the step `F i` is finitely generated if the
graded pieces `F k / F (k + 1)` with `i ≤ k < b` are. -/
theorem Antitone.finite_of_eq_bot {i b : ℤ} (hb : F b = ⊥)
    (h : ∀ k, i ≤ k → k < b → Module.Finite R ((F k).Subquotient (F (k + 1)))) :
    Module.Finite R (F i) :=
  have := hF.finite_subquotient h
  .equiv (Submodule.quotEquivOfEqBot _ (by simp [hb]) : (F i).Subquotient (F b) ≃ₗ[R] F i)

/-- If a decreasing filtration is the whole module at the step `a`, the quotient `M / F i` is
finitely generated if the graded pieces `F k / F (k + 1)` with `a ≤ k < i` are. -/
theorem Antitone.finite_quotient_of_eq_top {a i : ℤ} (ha : F a = ⊤)
    (h : ∀ k, a ≤ k → k < i → Module.Finite R ((F k).Subquotient (F (k + 1)))) :
    Module.Finite R (M ⧸ F i) :=
  have := hF.finite_subquotient h
  .equiv (Submodule.subquotientEquivOfEqTop (F i) ha)
