/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.LexChamber
import TauCeti.MeasureTheory.Group.FundamentalDomain.Permutation
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Independence.InfinitePi

/-!
# Integration over the lexicographic chamber of complex tuples

The lexicographic chamber `TauCeti.lexChamber n` is measurable
(`TauCeti.measurableSet_lexChamber`). It is a fundamental domain for the permutation action on
tuples with distinct entries, and almost every tuple has distinct entries, so the integral over
`ℂ ^ n` of a symmetric function is `n!` times its integral over the chamber
(`TauCeti.lintegral_eq_factorial_mul_setLIntegral_lexChamber`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {n : ℕ}

/-- The lexicographic chamber is measurable. -/
theorem measurableSet_lexChamber : MeasurableSet (lexChamber n) := by
  have h : lexChamber n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
      ({z | (z i).re < (z j).re} ∪ ({z | (z i).re = (z j).re} ∩ {z | (z i).im < (z j).im})) := by
    ext z
    simp only [mem_lexChamber_iff, StrictMono, Prod.Lex.toLex_lt_toLex, mem_iInter, mem_union,
      mem_inter_iff, mem_ofPred_eq]
  rw [h]
  refine .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ ?_
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).union
    ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop)))

/-- **Symmetrization over the lexicographic chamber.** The integral over `ℂ ^ n` of a function
invariant under permutations of the coordinates is `n!` times its integral over the lexicographic
chamber. -/
theorem lintegral_eq_factorial_mul_setLIntegral_lexChamber {φ : (Fin n → ℂ) → ℝ≥0∞}
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), φ (z ∘ σ) = φ z) :
    ∫⁻ z, φ z = n.factorial * ∫⁻ z in lexChamber n, φ z := by
  have hperm (σ : Equiv.Perm (Fin n)) :
      MeasurePreserving (fun z : Fin n → ℂ ↦ z ∘ σ) volume volume := by
    simpa only [MeasurableEquiv.coe_arrowCongr'_symm_refl] using
      volume_preserving_arrowCongr' σ.symm (.refl ℂ) (.id volume)
  have hinj : ∀ᵐ z : Fin n → ℂ, Function.Injective z := by
    simpa only [volume_pi] using Probability.ae_injective_pi fun _ : Fin n ↦ (volume : Measure ℂ)
  have h := lintegral_eq_factorial_mul_setLIntegral_of_comp_perm hperm
    measurableSet_lexChamber.nullMeasurableSet
    (hinj.mono fun _ hz ↦ existsUnique_of_exists_of_unique hz.exists_comp_perm_mem_lexChamber
      fun _ _ ↦ eq_of_comp_perm_mem_lexChamber) hsymm
  rwa [Fintype.card_fin] at h

end TauCeti
