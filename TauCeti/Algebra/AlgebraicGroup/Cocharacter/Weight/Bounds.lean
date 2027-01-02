/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
import TauCeti.Algebra.Module.Filtration.Finrank
import TauCeti.Algebra.Module.GradedModule.Finite.Rank

/-!
# Bounds for the weight filtration of a cocharacter

Let `l` be a cocharacter of an affine group and `V` a representation, with its decreasing
filtration `Fᵃ V = ⨁_{n ≥ a} Vₙ` (`BialgHom.weightFiltration`).

* The filtration is exhaustive, `⋃ₐ Fᵃ V = V` (`BialgHom.iSup_weightFiltration_eq_top`), and
  separated, `⋂ₐ Fᵃ V = 0` (`BialgHom.iInf_weightFiltration_eq_bot`), for every `V`.
* If `V` is finitely generated as a module, then only finitely many weights occur
  (`BialgHom.finite_setOf_cocharacterWeightSpace_ne_bot`), and, over a nontrivial semiring, only
  finitely many weight spaces have nonzero rank
  (`BialgHom.finite_support_finrank_cocharacterWeightSpace`). A vector of `Fᵃ V` is the sum of its
  components of these weights
  (`BialgHom.sum_cocharacterWeightProj_of_mem_weightFiltration`). So `Fᵃ V = V` for all
  sufficiently small `a` (`BialgHom.eventually_weightFiltration_eq_top`) and `Fᵃ V = 0` for all
  sufficiently large `a` (`BialgHom.eventually_weightFiltration_eq_bot`).

Finite generation is needed for these statements. The Laurent polynomials over a nonzero
ring, as the regular representation of the multiplicative group, have every integer as a weight,
so none of the filtration steps is zero or everything.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, arXiv:1111.1981v4,
  §4.1, for exhaustive and separated decreasing filtrations of quasi-coherent sheaves.
-/

public section

open Filter TauCeti TauCeti.DiagonalizableGroup

namespace BialgHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The weight filtration is exhaustive: its steps span the whole comodule. -/
@[simp]
theorem iSup_weightFiltration_eq_top : ⨆ a, l.weightFiltration V a = ⊤ :=
  top_unique <| (l.iSup_cocharacterWeightSpace_eq_top V).ge.trans <|
    iSup_mono fun _ ↦ l.cocharacterWeightSpace_le_weightFiltration V le_rfl

/-- The weight filtration is separated: only zero lies in every step. -/
@[simp]
theorem iInf_weightFiltration_eq_bot : ⨅ a, l.weightFiltration V a = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  -- Every weight component of `v` vanishes, and `v` is the sum of finitely many of them.
  obtain ⟨s, hs⟩ := (l.eventually_sum_cocharacterWeightProj v).exists
  rw [← hs]
  exact Finset.sum_eq_zero fun i _ ↦ l.mem_weightFiltration_iff.mp
    ((Submodule.mem_iInf _).mp hv (i + 1)) i (Int.lt_add_one_iff.mpr le_rfl)

/-- A finitely generated comodule has only finitely many weights for a cocharacter. -/
theorem finite_setOf_cocharacterWeightSpace_ne_bot [Module.Finite R V] :
    {n | l.cocharacterWeightSpace V n ≠ ⊥}.Finite := by
  simp only [cocharacterWeightSpace_def]
  exact (finite_setOf_weightSpace_ne_bot V _).preimage Multiplicative.ofAdd.injective.injOn

/-- A vector of `Fᵃ V` is the sum of its components of the finitely many weights `n ≥ a` that occur
in `V`. -/
theorem sum_cocharacterWeightProj_of_mem_weightFiltration [Module.Finite R V] {a : ℤ} {v : V}
    (hv : v ∈ l.weightFiltration V a) :
    ∑ n ∈ (l.finite_setOf_cocharacterWeightSpace_ne_bot V).toFinset with a ≤ n,
      l.cocharacterWeightProj V n v = v := by
  obtain ⟨T, hT, hST⟩ := ((l.eventually_sum_cocharacterWeightProj v).and (eventually_ge_atTop
    {n ∈ (l.finite_setOf_cocharacterWeightSpace_ne_bot V).toFinset | a ≤ n})).exists
  refine (Finset.sum_subset hST fun n _ hn ↦ ?_).trans hT
  rcases lt_or_ge n a with h | h
  · exact l.mem_weightFiltration_iff.mp hv n h
  · have hbot : l.cocharacterWeightSpace V n = ⊥ := by
      by_contra hn'
      exact hn (by simp [hn', h])
    exact (Submodule.mem_bot R).mp (hbot ▸ l.cocharacterWeightProj_mem n v)

/-- Only finitely many weight spaces of a finitely generated comodule over a nontrivial semiring
have nonzero `Module.finrank`. (Over the zero ring, `Module.finrank` is `1`.) -/
theorem finite_support_finrank_cocharacterWeightSpace [Nontrivial R] [Module.Finite R V] :
    (Function.support fun n ↦ Module.finrank R (l.cocharacterWeightSpace V n)).Finite :=
  (InternalGrading.mk _ (l.isInternal_cocharacterWeightSpace V)).finite_support_finrank_piece

/-- For a finitely generated comodule, every sufficiently small filtration step is the whole
comodule. -/
theorem eventually_weightFiltration_eq_top [Module.Finite R V] :
    ∀ᶠ a in atBot, l.weightFiltration V a = ⊤ := by
  obtain ⟨b, hb⟩ := exists_eq_top_of_antitone_iSup_eq_top (l.weightFiltration_antitone V)
    (l.iSup_weightFiltration_eq_top V)
  filter_upwards [eventually_le_atBot b] with a ha
  exact top_unique (hb.ge.trans (l.weightFiltration_antitone V ha))

/-- For a finitely generated comodule, every sufficiently large filtration step is zero. -/
theorem eventually_weightFiltration_eq_bot [Module.Finite R V] :
    ∀ᶠ a in atTop, l.weightFiltration V a = ⊥ := by
  obtain ⟨c, hc⟩ := (l.finite_setOf_cocharacterWeightSpace_ne_bot V).bddAbove
  filter_upwards [eventually_gt_atTop c] with a ha
  rw [weightFiltration_def, iSup₂_eq_bot]
  intro n hn
  by_contra h
  exact (hc h).not_gt (ha.trans_le hn)

end BialgHom
