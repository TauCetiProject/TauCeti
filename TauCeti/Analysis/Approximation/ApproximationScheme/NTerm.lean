/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.Basic

/-!
# The scheme of `n`-term approximation

For a family `e` of vectors of a seminormed space, *`n`-term approximation* approximates `f` by the
linear combinations of at most `n` members of `e`. These sets are not submodules in general, but the
sum of a combination of `m` terms and one of `n` terms has at most `m + n` terms, so they are the
levels of an approximation scheme for the norm.

The error of best `n`-term approximation is then `TauCeti.ApproximationScheme.approxError`, which is
the distance to the level by `TauCeti.ApproximationScheme.approxError_ofENorm`, and the
approximation spaces of `n`-term approximation are `TauCeti.ApproximationScheme.approxSpace`.

## Main definitions

* `TauCeti.nTermScheme`: the approximation scheme of the linear combinations of at most `n` members
  of a family.

## References

* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7.
-/

public section

open Finset

namespace TauCeti

variable {ι 𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  [NormSMulClass 𝕜 X]

variable (𝕜) in
/-- The approximation scheme of **`n`-term approximation** from a family `e`, for the norm of a
seminormed space: level `n` is the set of the linear combinations of at most `n` members of `e`. -/
def nTermScheme (e : ι → X) : ApproximationScheme (QuasiENorm.ofENorm 𝕜 X) where
  level n := {g | ∃ Λ : Finset ι, #Λ ≤ n ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • e i}
  monotone_level := fun _ _ hmn _ ⟨Λ, hΛ, hg⟩ ↦ ⟨Λ, hΛ.trans hmn, hg⟩
  level_zero := by
    ext g
    simp
  level_subset_finiteSubmodule _ g _ := by simp [QuasiENorm.mem_finiteSubmodule]
  smul_mem := by
    rintro c n _ ⟨Λ, hΛ, a, rfl⟩
    exact ⟨Λ, hΛ, c • a, by simp [smul_sum, smul_smul]⟩
  add_mem := by
    classical
    rintro m n _ _ ⟨Λ, hΛ, a, rfl⟩ ⟨Λ', hΛ', a', rfl⟩
    refine ⟨Λ ∪ Λ', (card_union_le _ _).trans (add_le_add hΛ hΛ'),
      Set.indicator Λ a + Set.indicator Λ' a', ?_⟩
    simp only [Pi.add_apply, add_smul, sum_add_distrib, Set.indicator_apply, ite_smul, zero_smul,
      mem_coe, sum_ite_mem, union_inter_cancel_left, union_inter_cancel_right]

variable {e : ι → X} {n : ℕ}

/-- Level `n` of the scheme of `n`-term approximation consists of the linear combinations of at most
`n` members of the family. -/
theorem mem_level_nTermScheme_iff {g : X} :
    g ∈ (nTermScheme 𝕜 e).level n ↔
      ∃ Λ : Finset ι, #Λ ≤ n ∧ ∃ c : ι → 𝕜, g = ∑ i ∈ Λ, c i • e i :=
  Iff.rfl

/-- A linear combination over at most `n` indices belongs to level `n` of the scheme of `n`-term
approximation. -/
theorem sum_smul_mem_level_nTermScheme {Λ : Finset ι} (hΛ : #Λ ≤ n) (c : ι → 𝕜) :
    ∑ i ∈ Λ, c i • e i ∈ (nTermScheme 𝕜 e).level n :=
  mem_level_nTermScheme_iff.2 ⟨Λ, hΛ, c, rfl⟩

end TauCeti
