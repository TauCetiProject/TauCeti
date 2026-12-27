/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Regular
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Johnson

/-!
# The Lovász theta function of the Kneser graphs

For `2k ≤ n`, the Kneser graph `KG(n, k)` has `ϑ = C(n - 1, k - 1)`, its independence
number. For `k ≥ 1` it is `d`-regular on `C(n, k)` vertices with `d = C(n - k, k)`
(`TauCeti.isRegularOfDegree_kneserGraph`), and its smallest adjacency eigenvalue is
`-s` with `s = C(n - k - 1, k - 1)` (`TauCeti.smallestEigenvalue_kneserGraph`). The ratio bound
`SimpleGraph.lovaszTheta_mul_le` reads `ϑ (d + s) ≤ C(n, k) s`, and the identity

`C(n, k) C(n - k - 1, k - 1) = C(n - 1, k - 1) (C(n - k, k) + C(n - k - 1, k - 1))`

turns it into `ϑ ≤ C(n - 1, k - 1)`. The star of the `k`-subsets through a fixed point is an
independent set of that size (`TauCeti.indepNum_kneserGraph`), so `α = ϑ` and the ratio bound is
attained. The Petersen graph `KG(5, 2)` is the case `ϑ = 4`.

The hypothesis `2k ≤ n` is needed: `KG(5, 3)` has no edge, so `ϑ = C(5, 3) = 10 ≠ C(4, 2)`. The
case `k = 0` is included: `KG(n, 0)` has a single vertex, so `ϑ = 1 = C(n - 1, 0)`, with the
truncated subtraction `0 - 1 = 0`.

## Main results

* `TauCeti.lovaszTheta_kneserGraph`: `ϑ(KG(n, k)) = C(n - 1, k - 1)` for `2k ≤ n`.
* `TauCeti.lovaszTheta_petersenGraph`: `ϑ(KG(5, 2)) = 4`.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 7.8.1, p. 146, and Theorem 9.4.3, p. 200.
* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §24, Lemma 24 and
  (24.2), pp. 27–28.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7,
  Theorem 13.
-/

public section

open SimpleGraph

namespace TauCeti

variable {α : Type*} [Fintype α] {k : ℕ}

/-- The binomial identity `C(n, k) C(n - k - 1, k - 1) = C(n - 1, k - 1) (C(n - k, k) +
C(n - k - 1, k - 1))` behind the ratio bound for `KG(n, k)`: multiplied by `k`, both sides are
`n C(n - 1, k - 1) C(n - k - 1, k - 1)`, by `k C(n, k) = n C(n - 1, k - 1)` and
`k C(n - k, k) = (n - k) C(n - k - 1, k - 1)`. -/
private theorem choose_mul_choose_sub_one_eq {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    n.choose k * (n - k - 1).choose (k - 1) =
      (n - 1).choose (k - 1) * ((n - k).choose k + (n - k - 1).choose (k - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_sub_add_right]
  rcases lt_or_ge n k with hnk | hnk
  · simp [Nat.choose_eq_zero_of_lt hnk, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hnk)]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hnk
  rcases p with _ | q
  · simp
  have h₁ := Nat.add_one_mul_choose_eq (k + (q + 1)) k
  have h₂ := Nat.add_one_mul_choose_eq q k
  rw [show k + (q + 1) - k = q + 1 by omega, Nat.add_sub_cancel]
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < k + 1) ?_
  linear_combination (k + (q + 1)).choose k * h₂ - q.choose k * h₁

/-- **The Lovász theta function of the Kneser graph.** For `2k ≤ n`,
`ϑ(KG(n, k)) = C(n - 1, k - 1)`, the independence number of `KG(n, k)`. For `k ≥ 1` this is the
case of equality in the ratio bound `ϑ (d - θₙ) ≤ C(n, k) (-θₙ)`, with `d = C(n - k, k)` and
`θₙ = -C(n - k - 1, k - 1)`; for `k = 0` the graph has a single vertex and `ϑ = 1`. -/
theorem lovaszTheta_kneserGraph (hv : 2 * k ≤ Fintype.card α) :
    (kneserGraph α k).lovaszTheta = (Fintype.card α - 1).choose (k - 1) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [kneserGraph_zero, lovaszTheta_bot]
  refine le_antisymm ?_ ?_
  · have hcard : Fintype.card {s : Finset α | s.card = k} = (Fintype.card α).choose k :=
      Fintype.card_finset_len k
    have : Nonempty {s : Finset α | s.card = k} :=
      Fintype.card_pos_iff.1 (hcard ▸ Nat.choose_pos (by omega))
    have h := lovaszTheta_mul_le (isRegularOfDegree_kneserGraph (α := α) hk)
    rw [smallestEigenvalue_kneserGraph hk hv, neg_neg, hcard, sub_neg_eq_add] at h
    have hkey : ((Fintype.card α).choose k : ℝ) * (Fintype.card α - k - 1).choose (k - 1) =
        (Fintype.card α - 1).choose (k - 1) *
          ((Fintype.card α - k).choose k + (Fintype.card α - k - 1).choose (k - 1)) := by
      exact_mod_cast choose_mul_choose_sub_one_eq (by omega) (by omega)
    rw [hkey] at h
    have hs0 : (0 : ℝ) < (Fintype.card α - k - 1).choose (k - 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    exact le_of_mul_le_mul_right h (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs0)
  · rw [← indepNum_kneserGraph hv]
    exact (kneserGraph α k).indepNum_le_lovaszTheta

/-- **The Lovász theta function of the Petersen graph is `4`**, its independence number: the
case `n = 5`, `k = 2` of `TauCeti.lovaszTheta_kneserGraph`. -/
theorem lovaszTheta_petersenGraph : petersenGraph.lovaszTheta = 4 := by
  rw [lovaszTheta_kneserGraph (by simp)]
  simp

-- `KG(9, 4)` has `ϑ = C(8, 3) = 56`.
example : (kneserGraph (Fin 9) 4).lovaszTheta = 56 := by
  rw [lovaszTheta_kneserGraph (by simp)]
  simp [Nat.choose]

end TauCeti
