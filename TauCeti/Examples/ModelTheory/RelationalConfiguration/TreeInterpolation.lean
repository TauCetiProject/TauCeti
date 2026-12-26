/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.RelationalConfiguration.TreeInterpolation

/-!
# Tree interpolation and the role of invariance

Apply interpolation to trees for an invariant Borel class and its complement to obtain a
defining sentence. For a singleton moved by a permutation, the projective class of its tree
sentence strictly contains the singleton.
-/

open FirstOrder FirstOrder.Language TauCeti RelationalConfiguration Descriptive Tree Set
open scoped Pointwise

variable {L : Language} [L.IsRelational] [∀ n, Countable (L.Relations n)]

-- The hard direction of López–Escobar using just the two tree presentations.
example {A : Set (RelationalConfiguration L ℕ)} (hA : MeasurableSet A)
    (hi : IsomorphismInvariant A) : ∃ θ : L.Sentenceω, modelsOf θ = A := by
  obtain ⟨T, hT⟩ := exists_tree_of_analyticSet hA.analyticSet
  obtain ⟨U, hU⟩ := exists_tree_of_analyticSet hA.compl.analyticSet
  obtain ⟨θ, hθ, hnot⟩ := (exists_interpolant_pcSentence_iff hT hU).2
    fun _ ha _ hb hab => hb ((hi.mem_iff hab).1 ha)
  rw [← LHom.onBoundedFormulaInf_not, pcSentence_entails_iff hU, modelsOf_not,
    compl_subset_compl] at hnot
  exact ⟨θ, hnot.antisymm ((pcSentence_entails_iff hT).1 hθ)⟩

-- The tree for a single labelled copy already allows every other labelling in its PC class.
example {c : RelationalConfiguration L ℕ} {σ : Equiv.Perm ℕ} (hne : σ • c ≠ c)
    {T : tree (Bool × ℕ)}
    (hT : {c} = {d | ∃ g : ℕ → ℕ, (fun n => (queryCode d n, g n)) ∈ body T}) :
    {c} ⊂ {d | @LHom.PCMem L _ LHom.sumInl (pcSentence T) ℕ d.toStructure} := by
  rw [← iUnion_smul_eq_setOf_pcMem_pcSentence hT]
  refine ⟨singleton_subset_iff.2 (mem_iUnion.2 ⟨1, by simp⟩), fun h => hne ?_⟩
  exact h (mem_iUnion.2 ⟨σ, smul_mem_smul_set (mem_singleton c)⟩)
