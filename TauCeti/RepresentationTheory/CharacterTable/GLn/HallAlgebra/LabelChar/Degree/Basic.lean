/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Degree

/-!
# Green's degree formula for `Ξ_c = labelChar T c`

For a finite field `k`, extension `K / k`, `T : MulChar K ℂ`, nonzero `c ∈ k[X]` splitting over
`K`, and finite type `n` with `|n| = deg c`, `toClassFunction_labelChar_one_mul_prod` proves
`Ξ_c(1) · ∏_{P ∈ normalizedFactors c} (|k| ^ deg P - 1) = ∏_{i < |n|} (|k| ^ (i + 1) - 1)`
(product over irreducible factors counted with multiplicity), derived from
`TauCeti.HallAlgebra.prod_greenTau_ofEnd_one_mul`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. AMS 80 (1955), 402–447.
* Adapted from `New.labelChar_degree_bounds` in `grh/src/Lib/LocalGL/Green/TauFunctions.lean`
  (`https://github.com/lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to the exact degree formula.
-/

public section

open Module Polynomial UniqueFactorizationMonoid Finset TauCeti.SimilarityClass

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k]

open scoped Classical in
/-- **Green's degree formula** for `Ξ_c = labelChar T c`: for nonzero `c ∈ k[X]` splitting over `K`
and finite type `n` with `|n| = deg c`,
`Ξ_c(1) · ∏_{P ∈ normalizedFactors c} (|k| ^ deg P - 1) = ∏_{i < |n|} (|k| ^ (i + 1) - 1)`. -/
theorem toClassFunction_labelChar_one_mul_prod {K : Type*} [Field K] [Algebra k K]
    (T : MulChar K ℂ) {c : k[X]} (hc : c ≠ 0) (hsplits : (c.map (algebraMap k K)).Splits)
    {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n = c.natDegree) :
    ((labelChar T c).toClassFunction n).val 1 *
        ((normalizedFactors c).map fun P ↦ (Nat.card k : ℂ) ^ P.natDegree - 1).prod =
      ∏ i ∈ range (Fintype.card n), ((Nat.card k : ℂ) ^ (i + 1) - 1) := by
  have h1 := prod_greenTau_ofEnd_one_mul T (normalizedFactors c) fun P hP ↦ by
    have hP' := irreducible_of_normalized_factor P hP
    obtain ⟨x, hx⟩ := (hsplits.of_dvd (map_ne_zero hc) (map_dvd _ <| dvd_of_mem_normalizedFactors
      hP)).exists_eval_eq_zero (by
      rw [degree_map_eq_of_injective (algebraMap k K).injective]; exact hP'.degree_pos.ne')
    exact ⟨hP', x, by rwa [aeval_def, ← eval_map]⟩
  rw [sum_natDegree_normalizedFactors, ← labelChar_apply_of_ne_zero T hc, ← hn] at h1
  have hval : ((labelChar T c).toClassFunction n).val 1 =
      labelChar T c (ofEnd (1 : End k (Fin (Fintype.card n) → k))) := by
    rw [toClassFunction_apply]
    exact congrArg _ (ofEnd_eq_of_apply_eq
      (LinearEquiv.funCongrLeft k k (Fintype.equivFin n).symm) fun x ↦ by simp)
  rw [← hval, natCast_natCard_GL, Fintype.card_fin] at h1
  have hq : (Nat.card k : ℂ) ^ (Fintype.card n).choose 2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := k)).ne')
  exact mul_right_cancel₀ hq (by linear_combination h1)

end TauCeti.HallAlgebra
