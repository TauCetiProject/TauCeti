/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Fundamental domains for permutations of the coordinates

The permutations of a finite index type `ι` act on the tuples `ι → α` by reindexing, `x ↦ x ∘ σ`;
this is Mathlib's domain action of `(Equiv.Perm ι)ᵈᵐᵃ`. A **chamber** is a set of tuples that
contains exactly one reordering of almost every tuple, for instance the strictly increasing tuples
in a linear order. It is a fundamental domain for this action
(`TauCeti.isFundamentalDomain_domMulAct_perm`), so the integral of a symmetric function against a
measure invariant under reindexing is `(card ι)!` times its integral over the chamber
(`TauCeti.lintegral_eq_factorial_mul_setLIntegral_of_comp_perm`).
-/

public section

open MeasureTheory
open scoped ENNReal Nat

namespace TauCeti

variable {ι α : Type*}

/-- The domain action of a permutation on a tuple reindexes the tuple. -/
private theorem domMulAct_perm_smul_eq (g : (Equiv.Perm ι)ᵈᵐᵃ) (x : ι → α) :
    g • x = x ∘ ⇑(DomMulAct.mk.symm g : Equiv.Perm ι) := by
  funext i
  rw [DomMulAct.smul_apply, Equiv.Perm.smul_def, Function.comp_apply]

variable [MeasurableSpace α] {ρ : Measure (ι → α)} {C : Set (ι → α)}

/-- A null-measurable set `C` of tuples is a fundamental domain for the permutations of the
coordinates when almost every tuple has exactly one reordering in `C`. -/
theorem isFundamentalDomain_domMulAct_perm (hC : NullMeasurableSet C ρ)
    (hexists : ∀ᵐ x ∂ρ, ∃! σ : Equiv.Perm ι, x ∘ σ ∈ C) :
    IsFundamentalDomain (Equiv.Perm ι)ᵈᵐᵃ C ρ where
  nullMeasurableSet := hC
  ae_covers := hexists.mono fun _ hx ↦ hx.exists.imp' DomMulAct.mk fun σ hσ ↦ by
    rwa [domMulAct_perm_smul_eq, Equiv.symm_apply_apply]
  aedisjoint g h hgh := measure_eq_zero_iff_ae_notMem.2 <| hexists.mono fun x hx ⟨hxg, hxh⟩ ↦ by
    rw [Set.mem_smul_set_iff_inv_smul_mem, domMulAct_perm_smul_eq] at hxg hxh
    exact hgh <| inv_injective <| DomMulAct.mk.symm.injective <| hx.unique hxg hxh

/-- **Folding a symmetric integral onto a chamber.** Let `ρ` be a measure on tuples that is
invariant under permutations of the coordinates, and let `C` contain exactly one reordering of
almost every tuple. The integral of a permutation-invariant function is `(card ι)!` times its
integral over `C`. The function need not be measurable. -/
theorem lintegral_eq_factorial_mul_setLIntegral_of_comp_perm [Fintype ι]
    (hρ : ∀ σ : Equiv.Perm ι, MeasurePreserving (fun x : ι → α ↦ x ∘ σ) ρ ρ)
    (hC : NullMeasurableSet C ρ) (hexists : ∀ᵐ x ∂ρ, ∃! σ : Equiv.Perm ι, x ∘ σ ∈ C)
    {F : (ι → α) → ℝ≥0∞} (hF : ∀ (σ : Equiv.Perm ι) (x : ι → α), F (x ∘ σ) = F x) :
    ∫⁻ x, F x ∂ρ = (Fintype.card ι)! * ∫⁻ x in C, F x ∂ρ := by
  classical
  have hg (g : (Equiv.Perm ι)ᵈᵐᵃ) : MeasurePreserving (fun x : ι → α ↦ g • x) ρ ρ := by
    simpa only [domMulAct_perm_smul_eq] using hρ (DomMulAct.mk.symm g)
  have : MeasurableConstSMul (Equiv.Perm ι)ᵈᵐᵃ (ι → α) := ⟨fun g ↦ (hg g).measurable⟩
  have : SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → α) ρ :=
    ⟨fun g _ hs ↦ (hg g).measure_preimage hs.nullMeasurableSet⟩
  have : Fintype (Equiv.Perm ι)ᵈᵐᵃ := .ofEquiv _ DomMulAct.mk
  rw [(isFundamentalDomain_domMulAct_perm hC hexists).lintegral_eq_tsum'', tsum_fintype]
  simp only [domMulAct_perm_smul_eq, hF]
  rw [Finset.sum_const, Finset.card_univ, ← Fintype.card_congr DomMulAct.mk, Fintype.card_perm,
    nsmul_eq_mul]

end TauCeti
