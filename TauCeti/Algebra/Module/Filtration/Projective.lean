/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Finite filtrations with projective graded pieces

Let `F` be a decreasing filtration of a module `M` by submodules, indexed by integers. If the graded
pieces `F k / F (k + 1)` with `i ≤ k < j` are projective, then so is the subquotient `F i / F j`. If
`F` ends at zero, the steps are therefore projective. If `F` starts at `M`, the quotients `M / F i`
are projective, so the steps are direct summands
(`Submodule.isComplemented_of_projective_quotient`).

The same statements for finitely generated modules are in
`TauCeti.Algebra.Module.Filtration.Finite`.

## Main results

* `Antitone.projective_subquotient`: the subquotients `F i / F j`.
* `Antitone.projective_of_eq_bot`, `Antitone.projective_quotient_of_eq_top`: the steps and the
  quotients by the steps.
-/

public section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F : ℤ → Submodule R M}
  (hF : Antitone F)

include hF

/-- The subquotients `F i / F j` of a decreasing filtration are projective if the graded
pieces `F k / F (k + 1)` with `i ≤ k < j` are. -/
theorem Antitone.projective_subquotient {i j : ℤ}
    (h : ∀ k, i ≤ k → k < j → Module.Projective R ((F k).Subquotient (F (k + 1)))) :
    Module.Projective R ((F i).Subquotient (F j)) :=
  hF.subquotient_induction (P := fun N _ _ ↦ Module.Projective R N) (fun _ _ _ ↦ inferInstance)
    (fun _ _ _ _ _ _ _ _ hf hg hfg _ _ ↦ .of_exact hf hg hfg) h

/-- If a decreasing filtration is zero at the step `b`, the step `F i` is projective if the graded
pieces `F k / F (k + 1)` with `i ≤ k < b` are. -/
theorem Antitone.projective_of_eq_bot {i b : ℤ} (hb : F b = ⊥)
    (h : ∀ k, i ≤ k → k < b → Module.Projective R ((F k).Subquotient (F (k + 1)))) :
    Module.Projective R (F i) :=
  have := hF.projective_subquotient h
  .of_equiv (Submodule.quotEquivOfEqBot _ (by simp [hb]) : (F i).Subquotient (F b) ≃ₗ[R] F i)

/-- If a decreasing filtration is the whole module at the step `a`, the quotient `M / F i` is
projective if the graded pieces `F k / F (k + 1)` with `a ≤ k < i` are. -/
theorem Antitone.projective_quotient_of_eq_top {a i : ℤ} (ha : F a = ⊤)
    (h : ∀ k, a ≤ k → k < i → Module.Projective R ((F k).Subquotient (F (k + 1)))) :
    Module.Projective R (M ⧸ F i) :=
  have := hF.projective_subquotient h
  .of_equiv (Submodule.subquotientEquivOfEqTop (F i) ha)
