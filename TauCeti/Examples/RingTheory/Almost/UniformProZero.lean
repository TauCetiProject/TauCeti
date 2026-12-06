/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Almost.UniformProZero

/-!
# Examples of uniformly almost-pro-zero towers

These examples test uniformly almost-pro-zero towers:

* for a basic setup with `m ≠ V`, the constant tower `V ⧸ m` is uniformly almost-pro-zero, with
  constants `0`, but not pro-zero;
* a tower whose transitions `F (n + 1) ⟶ F n` vanish is uniformly almost-pro-zero with constants
  `1`, whatever its terms;
* for the classical setup of a nontrivial ring and `g = 1`, the constant tower `V` is not uniformly
  almost-pro-zero, for any constants.
-/

open CategoryTheory Opposite TauCeti TauCeti.Almost TauCeti.Almost.BasicSetup

variable {V : Type} [CommRing V]

-- For `m ≠ V` the constant tower `V ⧸ m` is uniformly almost-pro-zero but not pro-zero.
example (S : BasicSetup V) (h : S.ideal ≠ ⊤) (g : ℕ → V) :
    S.IsUniformlyAlmostProZero g (fun _ ↦ 0)
        ((Functor.const ℕᵒᵖ).obj (ModuleCat.of V (V ⧸ S.ideal))) ∧
      ¬ ((Functor.const ℕᵒᵖ).obj (ModuleCat.of V (V ⧸ S.ideal))).IsProZero := by
  refine ⟨isUniformlyAlmostProZero_of_forall_isAlmostZero fun _ ↦ S.isAlmostZero_quotient,
    fun hF ↦ h ?_⟩
  rw [← isAlmostProZero_classical_iff (V := V), isAlmostProZero_const_iff,
    isAlmostZero_classical_iff] at hF
  exact Ideal.Quotient.subsingleton_iff.mp hF

-- A tower with zero transitions is uniformly almost-pro-zero with constants `1`.
example (S : BasicSetup V) (g : ℕ → V) (F : ModuleTower.{0} V)
    (hF : ∀ n, F.map (homOfLE (Nat.le_succ n)).op = 0) :
    S.IsUniformlyAlmostProZero g (fun _ ↦ 1) F :=
  (isUniformlyAlmostProZero_iff_map S g _ F).mpr fun _ n _ _ ↦ by
    rw [Subsingleton.elim (homOfLE _).op (homOfLE (Nat.le_succ n)).op, hF, smul_zero]

-- For the classical setup of a nontrivial ring and `g = 1`, the constant tower `V` is not
-- uniformly almost-pro-zero.
example [Nontrivial V] (c : ℕ → ℕ) :
    ¬ (classical V).IsUniformlyAlmostProZero (fun _ ↦ 1) c
        ((Functor.const ℕᵒᵖ).obj (ModuleCat.of V V)) := fun hF ↦ by
  have h := (isUniformlyAlmostProZero_iff _ _ _ _).mp hF 0 0 1
    ((classical_ideal (V := V)).symm ▸ Submodule.mem_top) (1 : V)
  simp [ModuleTower.transitionOfLE_def] at h
