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

/-- **The Lovász theta function of the Kneser graph.** For `2k ≤ n`,
`ϑ(KG(n, k)) = C(n - 1, k - 1)`, the independence number of `KG(n, k)`. For `k ≥ 1` this is the
case of equality in the ratio bound `ϑ (d - θₙ) ≤ C(n, k) (-θₙ)`, with `d = C(n - k, k)` and
`θₙ = -C(n - k - 1, k - 1)`; for `k = 0` the graph has a single vertex and `ϑ = 1`. -/
theorem lovaszTheta_kneserGraph (hv : 2 * k ≤ Fintype.card α) :
    (kneserGraph α k).lovaszTheta = (Fintype.card α - 1).choose (k - 1) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [kneserGraph_zero, lovaszTheta_bot, Fintype.card_unique, Nat.zero_sub,
      Nat.choose_zero_right, Nat.cast_one]
  refine le_antisymm ?_ ?_
  · have hcard : Fintype.card {s : Finset α | s.card = k} = (Fintype.card α).choose k :=
      Fintype.card_finset_len k
    have : Nonempty {s : Finset α | s.card = k} :=
      Fintype.card_pos_iff.1 (hcard ▸ Nat.choose_pos (by omega))
    have h := lovaszTheta_mul_le (isRegularOfDegree_kneserGraph (α := α) hk)
    rw [smallestEigenvalue_kneserGraph hk hv, neg_neg, hcard, sub_neg_eq_add] at h
    -- Write `k = k' + 1` and `n = m' + 2k' + 2`, so that `s = C(m' + k', k')` and
    -- `d = C(m' + k' + 1, k' + 1)`.
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨m', hm'⟩ : ∃ m', Fintype.card α = m' + 2 * k' + 2 :=
      ⟨Fintype.card α - 2 * k' - 2, by omega⟩
    have hd : Fintype.card α - (k' + 1) = m' + k' + 1 := by omega
    have hs : Fintype.card α - (k' + 1) - 1 = m' + k' := by omega
    have hc : Fintype.card α - 1 = m' + 2 * k' + 1 := by omega
    rw [hs, hd, hm', Nat.add_sub_cancel] at h
    rw [hc, Nat.add_sub_cancel]
    -- The identity `C(n, k) s = C(n - 1, k - 1) (d + s)`, from `k C(n, k) = n C(n - 1, k - 1)` and
    -- `k C(m + 1, k) = (m + 1) C(m, k - 1)`.
    have h₁ := Nat.add_one_mul_choose_eq (m' + k') k'
    have h₂ : (m' + 2 * k' + 2) * (m' + 2 * k' + 1).choose k' =
        (m' + 2 * k' + 2).choose (k' + 1) * (k' + 1) :=
      Nat.add_one_mul_choose_eq (m' + 2 * k' + 1) k'
    have hkey : ((m' + 2 * k' + 2).choose (k' + 1) : ℝ) * (m' + k').choose k' =
        (m' + 2 * k' + 1).choose k' * ((m' + k' + 1).choose (k' + 1) + (m' + k').choose k') := by
      refine mul_right_cancel₀ (b := ((k' : ℝ) + 1)) (by positivity) ?_
      have h₁' : ((m' + k' + 1 : ℕ) : ℝ) * (m' + k').choose k' =
          (m' + k' + 1).choose (k' + 1) * ((k' : ℝ) + 1) := by exact_mod_cast h₁
      have h₂' : ((m' + 2 * k' + 2 : ℕ) : ℝ) * (m' + 2 * k' + 1).choose k' =
          (m' + 2 * k' + 2).choose (k' + 1) * ((k' : ℝ) + 1) := by exact_mod_cast h₂
      push_cast at h₁' h₂'
      linear_combination (↑((m' + 2 * k' + 1).choose k') : ℝ) * h₁' -
        (↑((m' + k').choose k') : ℝ) * h₂'
    rw [hkey] at h
    have hs0 : (0 : ℝ) < (m' + k').choose k' := by exact_mod_cast Nat.choose_pos (by omega)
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
