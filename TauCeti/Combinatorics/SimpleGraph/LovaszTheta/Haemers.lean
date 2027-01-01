/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.Basic
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.ShannonCapacity
import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.Quadrangle
import TauCeti.Combinatorics.SimpleGraph.Haemers
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.RatioBound

/-!
# Haemers' bound and Lovász theta for generalized quadrangles

Haemers' rank bound can be smaller than the Lovász theta function `ϑ(G)`, which also bounds `Θ(G)`.
For the point graph of a generalized quadrangle of order `(s, t)`, the theta function is `st + 1`.
For `s > 1`, the eigenvalue `s - 1` gives `Θ ≤ 1 + s²(st + 1)/(s + t)`. This is smaller when
`s² < s + t`. For order `(2, 4)` the two bounds are `9` and `7`.

## Main results

* `SimpleGraph.IsGeneralizedPolygon.lovaszTheta_pointGraph`: its theta function is `st + 1`.
* `SimpleGraph.IsGeneralizedPolygon.shannonCapacity_pointGraph_le`: its Shannon capacity is at most
  `1 + s²(st + 1)/(s + t)` when `s > 1`.
* `SimpleGraph.IsGeneralizedPolygon.shannonCapacity_pointGraph_lt_lovaszTheta`: its Shannon capacity
  is less than its theta function when `s > 1` and `s² < s + t`.

## References

* W. Haemers, *On some problems of Lovász concerning the Shannon capacity of a graph*, IEEE Trans.
  Inform. Theory 25 (1979), 231–232.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §3.7,
  pp. 43–46, Theorem 3.7.8.
-/

public section

namespace SimpleGraph

variable {V : Type*}

namespace IsGeneralizedPolygon

variable {G : SimpleGraph V} [G.LocallyFinite] {c : G.Coloring Bool} {s t : ℕ}

/-- The Lovász theta function of the point graph of a generalized quadrangle of order `(s, t)` is
`st + 1`. -/
theorem lovaszTheta_pointGraph [Fintype {v // c v = false}] (hP : G.IsGeneralizedPolygon 4)
    (hc : G.HasOrder c s t) : (G.pointGraph c false).lovaszTheta = s * t + 1 := by
  classical
  have := hP.finite
  have := Fintype.ofFinite V
  obtain rfl : ‹Fintype {v // c v = false}› = Subtype.fintype _ := Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := hP.exists_apply_eq c false
  have : Nonempty {v // c v = false} := ⟨⟨x, hx⟩⟩
  have hs := (hP.one_le_order hc).1
  have hsrg := isSRGWith_pointGraph hP (c := c) (s := s) (t := t) (by convert hc)
  have h := hsrg.lovaszTheta_eq (by positivity)
  rw [smallestEigenvalue_pointGraph hP hc, hsrg.card] at h
  convert h using 1
  push_cast
  rw [eq_div_iff (by nlinarith [mul_nonneg (s.cast_nonneg : (0 : ℝ) ≤ s) t.cast_nonneg,
    (s.cast_nonneg : (0 : ℝ) ≤ s), (t.cast_nonneg : (0 : ℝ) ≤ t)])]
  ring

/-- **Haemers' bound for generalized quadrangles.** The Shannon capacity of the point graph of a
generalized quadrangle of order `(s, t)` with `s > 1` is at most `1 + s²(st + 1)/(s + t)`. -/
theorem shannonCapacity_pointGraph_le (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t)
    (hs : 1 < s) :
    (G.pointGraph c false).shannonCapacity ≤ 1 + (s : ℝ) ^ 2 * (s * t + 1) / (s + t) := by
  classical
  have := hP.finite
  have := Fintype.ofFinite V
  obtain ⟨-, hdvd, hspec⟩ := adjSpectrum_pointGraph hP (c := c) (s := s) (t := t) (by convert hc)
  have hs' : (1 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨-, hfN, -⟩ := adjEigenMultiplicity_pointGraph hP (c := c) (s := s) (t := t)
    (by convert hc)
  have hcard := congrArg Multiset.card hspec
  rw [card_adjSpectrum, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate,
    Multiset.card_replicate, ← hfN, Nat.mul_div_cancel _ (by omega),
    adjEigenMultiplicity_eq_count_adjSpectrum] at hcard
  refine ((G.pointGraph c false).shannonCapacity_le_card_sub_count_adjSpectrum
    (sub_ne_zero.2 hs'.ne')).trans_eq ?_
  rw [hcard]
  push_cast [Nat.cast_div hdvd (by positivity : ((s + t : ℕ) : ℝ) ≠ 0)]
  ring

/-- For a generalized quadrangle of order `(s, t)` with `s > 1` and `s² < s + t`, for instance of
order `(2, 4)`, the Shannon capacity of the point graph is less than its Lovász theta function. -/
theorem shannonCapacity_pointGraph_lt_lovaszTheta [Fintype {v // c v = false}]
    (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) (hs : 1 < s) (hst : s ^ 2 < s + t) :
    (G.pointGraph c false).shannonCapacity < (G.pointGraph c false).lovaszTheta := by
  refine (shannonCapacity_pointGraph_le hP hc hs).trans_lt ?_
  have hs' : (1 : ℝ) < s := by exact_mod_cast hs
  have hst' : (s : ℝ) ^ 2 + 1 ≤ s + t := by exact_mod_cast hst
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  rw [lovaszTheta_pointGraph hP hc, add_comm, add_lt_add_iff_right, div_lt_iff₀ (by positivity)]
  have hts : (s : ℝ) < t := by nlinarith [sq_pos_of_pos (sub_pos.2 hs')]
  have key : (s : ℝ) * (s * t + 1) < t * (s + t) := by nlinarith [mul_nonneg ht (sub_nonneg.2 hst')]
  nlinarith [mul_lt_mul_of_pos_left key (one_pos.trans hs')]

end IsGeneralizedPolygon

end SimpleGraph
