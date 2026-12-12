/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Basic

/-!
# Translation of adelic Schwartz–Bruhat functions

Translations preserve the Schwartz–Bruhat class: on each pure tensor they translate the
archimedean Schwartz function and the finite adelic coset separately.
-/

public section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

/-- The Schwartz–Bruhat space is stable under translation by any adele. -/
theorem comp_add_right_mem_adeleSchwartzBruhat {K : Type*} [Field K] [NumberField K]
    {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (a : 𝔸[K]) :
    (fun x ↦ f (x + a)) ∈ adeleSchwartzBruhat K := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L b hL =>
    convert adeleTensor_indicator_mem_adeleSchwartzBruhat
      (φ.compSubConstCLM ℂ (-InfiniteAdeleRing.continuousAddEquivMixedSpace K a.1)) hL
      (b - a.2) using 1
    ext x
    simp only [adeleTensor_apply, AdeleRing.fst_add, AdeleRing.snd_add, map_add,
      SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, sub_sub_eq_add_sub, add_sub_assoc]
  | zero => exact (adeleSchwartzBruhat K).zero_mem
  | add _ _ _ _ hf hg => exact add_mem hf hg
  | smul c _ _ hf => exact (adeleSchwartzBruhat K).smul_mem c hf

end TauCeti.GlobalNumberFields
