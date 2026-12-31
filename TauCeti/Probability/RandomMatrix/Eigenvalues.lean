/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Eigenvalues of random Hermitian matrices

The law of a random Hermitian matrix `H` determines the law of every measurable statistic of its
eigenvalues that does not depend on their order, such as their number in a window or the largest
one. This file states this for the probabilities of events, which are then computed under the law
of `H` in terms of the decreasing eigenvalues `selfAdjoint.orderedEigenvalues`. The eigenvalues may
be read off from any Hermitian matrix `M` with almost surely the same decreasing eigenvalues,
possibly over another field, for instance the complexification of a real symmetric `H`.

## Main results

* `ProbabilityTheory.HasLaw.measureReal_comp_eigenvalues_mem`: probabilities of symmetric
  eigenvalue events in terms of the law of the matrix.
-/

public section

open MeasureTheory Matrix selfAdjoint

namespace ProbabilityTheory.HasLaw

/-- **Symmetric eigenvalue events of a random Hermitian matrix.** Let the self-adjoint matrix `H`
over `𝕜` have law `ν`, and let `M` be Hermitian matrices, over `𝕜` or another field `𝕜'`, which
almost surely have the decreasing eigenvalues of `H`; for `M = H` the hypothesis `heig` holds by
`.of_forall fun _ ↦ rfl`. For a measurable statistic `F` of the eigenvalues that does not depend on
their order and a measurable set `B`, the probability that `F` of the eigenvalues of `M` lies in `B`
is the probability under `ν` that `F` of the decreasing eigenvalues does. -/
theorem measureReal_comp_eigenvalues_mem {n : ℕ} {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))}
    {H : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)} (hH : HasLaw H ν P)
    {M : Ω → Matrix (Fin n) (Fin n) 𝕜'} (hM : ∀ ω, (M ω).IsHermitian)
    (heig : ∀ᵐ ω ∂P, (hM ω).eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm =
      orderedEigenvalues (H ω)) {X : Type*} [MeasurableSpace X]
    {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) {B : Set X}
    (hB : MeasurableSet B) :
    P.real {ω | F (hM ω).eigenvalues ∈ B} = ν.real {A | F (orderedEigenvalues A) ∈ B} := by
  rw [← hH.measureReal_eq (p := fun A ↦ F (orderedEigenvalues A) ∈ B)
    ((hF.comp continuous_orderedEigenvalues.measurable) hB)]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (heig.mono fun ω hω ↦ ?_))
  simp only [Set.mem_ofPred_eq, IsHermitian.apply_eigenvalues_eq hFσ, hω]

end ProbabilityTheory.HasLaw
