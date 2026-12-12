/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.PairExchange.Local
public import TauCeti.Algebra.Cluster.Seed.UpperBound.Basic

import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Rank
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Upper-bound invariance for cluster seeds over a division ring

With all frozen coordinates inverted, the upper bound is invariant along reachability
if every reachable commuting pair satisfies simultaneous divisibility. Full column rank
supplies this condition, so the upper bound equals the intersection of the reachable charts.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Theorem 1.5 and Corollaries 1.7 and 1.9.
* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Theorem 5.1 and the
  intersection formula following it.
-/

public section

namespace TauCeti.Seed

open scoped Matrix

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- For an admissible seed, simultaneous divisibility at every reachable commuting pair
makes the upper bound with all frozen coordinates inverted invariant along reachability. -/
theorem upperBound_eq_of_reachable_of_pairExchangeDivisibility (s : Seed c row u D)
    (hs : s.Admissible)
    (hdiv : ∀ a, s.Reachable a → ∀ {i j : K} (hne : i ≠ j)
      (hzero : a.state.exchange.matrix (row i) j = 0), a.PairExchangeDivisibility hne hzero)
    {t : Seed c row u D} (ht : s.Reachable t) :
    t.upperBound Set.univ = s.upperBound Set.univ := by
  let A := {a : Seed c row u D | s.Reachable a}
  have hA : IsTotal A :=
    { isUnit_exchangeElement := fun {a} ha ↦
        (admissible_iff_isUnit_exchangeElement a).mp (ha.admissible_iff.mpr hs)
      mem_of_isMutation := fun {_ _ _} ha h ↦ ha.trans h.step.reachable }
  obtain ⟨w, hw⟩ := (hA.reachable_iff ⟨s, .refl s⟩ t).mp ht
  rw [← hw, IsTotal.mutationWord_eq_foldl]
  refine upperBound_foldl_eq_of_local Subtype.val
    (fun k a ↦ hA.mutation a k) (fun k a ↦ hA.isMutation_mutation a k) Set.univ
    (fun a i j hij ↦ ?_) ⟨s, .refl s⟩ w
  exact (hA.isMutation_mutation a i).chartAlgebra_inf_inf_le_of_pairExchangeDivisibility
    (hA.isMutation_mutation a j) (hA.isMutation_mutation (hA.mutation a i) j) hij
    (hdiv a.val a.property hij)

/-- Under full column rank, the upper bound with all frozen coordinates inverted is
invariant across all reachable seeds. -/
theorem upperBound_eq_of_reachable (s : Seed c row u D)
    (hrank : LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col)
    {t : Seed c row u D} (ht : s.Reachable t) :
    t.upperBound Set.univ = s.upperBound Set.univ := by
  have hs : s.Admissible := admissible_iff.mpr fun k hk ↦ (hrank.ne_zero k (by
    ext i
    simp [Matrix.col_apply, hk i])).elim
  refine s.upperBound_eq_of_reachable_of_pairExchangeDivisibility hs
    (fun a ha i j hij hzero ↦ ?_) ht
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ha
  have hli : LinearIndependent ℚ (a.state.exchange.matrix.map (Int.castRingHom ℚ)).col := by
    rw [hw.state_eq, ExchangeData.mutationWord_exchange, ExchangeMatrix.mutationWord_matrix]
    exact (s.state.exchange.linearIndependent_col_matrixMutationWord_iff (R := ℚ) w).mpr hrank
  have hcol : LinearIndependent ℤ a.state.exchange.matrix.col := by
    have hrows := Matrix.linearIndependent_rat_row_iff (A := a.state.exchange.matrixᵀ)
    rw [Matrix.transpose_map, Matrix.row_transpose, Matrix.row_transpose] at hrows
    exact hrows.mp hli
  have hpair := hcol.comp ![i, j] (Matrix.injective_pair_iff_ne.mpr hij)
  exact a.pairExchangeDivisibility_of_linearIndependent hij hzero (by
    simpa only [Matrix.comp_vec2] using hpair)

/-- Under full column rank, the upper bound equals the intersection of the reachable
chart algebras, with all frozen coordinates inverted on both sides. -/
theorem upperBound_eq_iInf_chartAlgebra_reachable (s : Seed c row u D)
    (hrank : LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col) :
    s.upperBound Set.univ =
      ⨅ (t : Seed c row u D) (_ : s.Reachable t), t.chartAlgebra Set.univ :=
  s.upperBound_eq_iInf_chartAlgebra_reachable_of_invariant Set.univ
    fun _ ht ↦ s.upperBound_eq_of_reachable hrank ht

end TauCeti.Seed
