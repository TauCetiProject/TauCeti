/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.NumberTheory.ModularForms.Basic

/-!
# Restriction and trace preserve the cusp forms

For subgroups `Γ' ≤ Γ` of `GL₂(ℝ)` of determinant one, the cusp-form submodule of Mathlib's
`ModularForm.cuspFormSubmodule` is preserved by both maps between `M_k(Γ)` and `M_k(Γ')`:
restricting a cusp form to `Γ'` keeps it cuspidal
(`ModularForm.restrict_mem_cuspFormSubmodule`), and when `Γ'` has finite index in `Γ` a form whose
restriction is cuspidal is itself cuspidal, since every cusp of `Γ` is a cusp of `Γ'`
(`ModularForm.restrict_mem_cuspFormSubmodule_iff`), and so does tracing a cusp form from `Γ'` up to
`Γ` (`ModularForm.traceₗ_mem_cuspFormSubmodule`), because the trace of a cusp form is Mathlib's
`CuspForm.trace`.

## Main results

* `ModularForm.restrict_mem_cuspFormSubmodule`: restriction preserves cusp forms, and
  `ModularForm.restrict_mem_cuspFormSubmodule_iff`: along a finite-index restriction it also
  reflects them.
* `ModularForm.traceₗ_mem_cuspFormSubmodule`: the trace preserves cusp forms.
-/

public section

open UpperHalfPlane

namespace ModularForm

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

/-- Restricting a cusp form for `Γ` to a subgroup `Γ'` gives a cusp form for `Γ'`. -/
theorem restrict_mem_cuspFormSubmodule [Γ.HasDetOne] [Γ'.HasDetOne] (h : Γ' ≤ Γ)
    {f : ModularForm Γ k} (hf : f ∈ cuspFormSubmodule Γ k) :
    restrict h f ∈ cuspFormSubmodule Γ' k := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨CuspForm.restrict h g, ext fun z ↦ ?_⟩
  rw [CuspForm.toModularFormₗ_apply, CuspForm.coe_restrict, coe_restrict,
    CuspForm.toModularFormₗ_apply]

/-- **Vanishing at the cusps reflects along a finite-index restriction.** If `Γ'` has finite index
in `Γ`, a form for `Γ` whose restriction to `Γ'` is a cusp form is a cusp form for `Γ`: every cusp
of `Γ` is a cusp of `Γ'` (`IsCusp.of_isFiniteRelIndex`), at which the restriction, and so the
form, vanishes. Without finite index `Γ` can have cusps that `Γ'` lacks. -/
theorem restrict_mem_cuspFormSubmodule_iff [Γ.HasDetOne] [Γ'.HasDetOne] [Γ'.IsFiniteRelIndex Γ]
    (h : Γ' ≤ Γ) {f : ModularForm Γ k} :
    restrict h f ∈ cuspFormSubmodule Γ' k ↔ f ∈ cuspFormSubmodule Γ k := by
  refine ⟨fun hf ↦ ?_, restrict_mem_cuspFormSubmodule h⟩
  obtain ⟨g, hg⟩ := hf
  have hgf : ⇑g = ⇑f := by
    funext z
    rw [← CuspForm.toModularFormₗ_apply, hg, coe_restrict]
  refine ⟨CuspForm.ofSlashInvariant (fun _ hc ↦ hc.of_isFiniteRelIndex) g
    (fun γ hγ ↦ by rw [hgf]; exact f.slash_action_eq' γ hγ), ext fun z ↦ ?_⟩
  rw [CuspForm.toModularFormₗ_apply, CuspForm.coe_ofSlashInvariant, hgf]

/-- The trace of a cusp form is a cusp form. -/
theorem traceₗ_mem_cuspFormSubmodule [Γ.HasDetOne] [Γ'.HasDetOne] [Γ'.IsFiniteRelIndex Γ]
    {f : ModularForm Γ' k} (hf : f ∈ cuspFormSubmodule Γ' k) :
    traceₗ Γ f ∈ cuspFormSubmodule Γ k := by
  obtain ⟨g, rfl⟩ := hf
  have hg : ⇑(CuspForm.toModularFormₗ g) = ⇑g := funext (CuspForm.toModularFormₗ_apply g)
  refine ⟨CuspForm.trace Γ g, ext fun z ↦ ?_⟩
  simp only [CuspForm.toModularFormₗ_apply, CuspForm.coe_trace, traceₗ_apply, coe_trace,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using QuotientGroup.induction_on' with
  | H h => rw [SlashInvariantForm.quotientFunc_mk, SlashInvariantForm.quotientFunc_mk, hg]

end ModularForm
