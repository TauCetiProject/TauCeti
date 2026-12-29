/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.Basic
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.ShannonCapacity
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.Quadrangle
import TauCeti.Combinatorics.SimpleGraph.Haemers
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.RatioBound

/-!
# Haemers' rank bound for the Shannon capacity

A matrix `B` over a field *fits* a graph `G` if its diagonal entries are nonzero and its entries at
distinct nonadjacent vertices vanish. Haemers proved that the Shannon capacity `Θ(G)` of a finite
graph is at most the rank of every fitting matrix. For real `θ ≠ 0` the matrix `θ I - A`, with `A`
the adjacency matrix, fits `G`, so `Θ(G)` is at most the number of vertices minus the multiplicity
of `θ` as an adjacency eigenvalue.

This bound can be smaller than the Lovász theta function `ϑ(G)`, which also bounds `Θ(G)`. For the
point graph of a generalized quadrangle of order `(s, t)`, the theta function is `st + 1`, while for
`s > 1` the eigenvalue `s - 1` gives `Θ ≤ 1 + s²(st + 1)/(s + t)`. The second number is smaller when
`s² < s + t`. For order `(2, 4)` the two bounds are `9` and `7`.

## Main results

* `SimpleGraph.shannonCapacity_le_rank`: **Haemers' rank bound**, `Θ(G) ≤ rank B` for every
  matrix `B` over a field that fits the finite graph `G`.
* `SimpleGraph.shannonCapacity_le_card_sub_count_adjSpectrum`: `Θ(G) ≤ n - m(θ)`, where `m(θ)` is
  the multiplicity of `θ ≠ 0` in the adjacency spectrum of a graph on `n` vertices.
* `SimpleGraph.IsGeneralizedPolygon.smallestEigenvalue_pointGraph`: the smallest adjacency
  eigenvalue of the point graph of a generalized quadrangle of order `(s, t)` is `-t - 1`.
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

open Matrix

namespace SimpleGraph

variable {V : Type*}

/-! ### The rank bound -/

/-- **Haemers' rank bound.** If a matrix `B` over a field has nonzero diagonal and vanishes at
distinct nonadjacent pairs of a finite graph `G`, then the Shannon capacity of `G` is at most the
rank of `B`. -/
theorem shannonCapacity_le_rank [Finite V] (G : SimpleGraph V) {K : Type*} [Field K]
    (B : Matrix V V K) (hdiag : ∀ x, B x x ≠ 0)
    (hoff : ∀ x y, x ≠ y → ¬ G.Adj x y → B x y = 0) :
    G.shannonCapacity ≤ B.rank := by
  refine G.shannonCapacity_le fun k hk ↦ ?_
  rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity), Real.rpow_natCast]
  exact_mod_cast G.indepNum_strongPow_le_rank_pow B hdiag hoff k

/-- The Shannon capacity of a graph on `n` vertices is at most `n` minus the multiplicity of `θ` in
the adjacency spectrum, for every `θ ≠ 0`. If `θ` is not an eigenvalue, the bound is `n`. -/
theorem shannonCapacity_le_card_sub_count_adjSpectrum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] {θ : ℝ} (hθ : θ ≠ 0) :
    G.shannonCapacity ≤ (Fintype.card V : ℝ) - G.adjSpectrum.count θ := by
  have h := G.shannonCapacity_le_rank (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)
    (fun x ↦ by simpa using hθ) (fun x y hxy hadj ↦ by simp [hxy, hadj])
  rwa [G.count_adjSpectrum_eq_card_sub_rank, Nat.cast_sub (rank_le_card_width _), sub_sub_cancel]

/-! ### Generalized quadrangles -/

namespace IsGeneralizedPolygon

variable {G : SimpleGraph V} [G.LocallyFinite] {c : G.Coloring Bool} {s t : ℕ}

/-- The first parameter of the order of a generalized quadrangle is positive. -/
private lemma order_pos (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) : 0 < s := by
  classical
  have := hP.finite
  have := Fintype.ofFinite V
  obtain ⟨x, y, hxy⟩ := hP.exists_dist_pointGraph_eq c false (i := 1) (by norm_num)
  have hdeg := (isSRGWith_pointGraph hP (by convert hc)).regular.degree_eq x
  have hpos := (dist_eq_one_iff_adj.1 hxy).degree_pos_left
  exact Nat.pos_of_ne_zero fun hs ↦ by simp [hdeg, hs] at hpos

/-- The smallest adjacency eigenvalue of the point graph of a generalized quadrangle of order
`(s, t)` is `-t - 1`. -/
theorem smallestEigenvalue_pointGraph [Fintype {v // c v = false}] [Nonempty {v // c v = false}]
    [DecidableEq {v // c v = false}] [DecidableRel (G.pointGraph c false).Adj]
    (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) :
    (G.pointGraph c false).smallestEigenvalue = -(t : ℝ) - 1 := by
  classical
  have := hP.finite
  have := Fintype.ofFinite V
  have hs := order_pos hP hc
  obtain ⟨-, hdvd, hspec⟩ := adjSpectrum_pointGraph hP (c := c) (s := s) (t := t) (by convert hc)
  have hmult : s ^ 2 * (s * t + 1) / (s + t) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) (by positivity)).ne'
  have hmem (x : ℝ) : x ∈ (G.pointGraph c false).adjSpectrum ↔
      x = s * (t + 1) ∨ s * t * (s + 1) * (t + 1) / (s + t) ≠ 0 ∧ x = s - 1 ∨ x = -t - 1 := by
    trans x ∈ (s * (t + 1) : ℝ) ::ₘ (Multiset.replicate (s * t * (s + 1) * (t + 1) / (s + t))
      ((s : ℝ) - 1) + Multiset.replicate (s ^ 2 * (s * t + 1) / (s + t)) (-(t : ℝ) - 1))
    · rw [← hspec]
      congr!
    · simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate, ne_eq, hmult,
        not_false_eq_true, true_and]
  refine smallestEigenvalue_eq_of_isLeast _ ⟨(hmem _).2 (.inr (.inr rfl)), fun x hx ↦ ?_⟩
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rcases (hmem x).1 hx with rfl | ⟨-, rfl⟩ | rfl
  · linarith [mul_nonneg hs'.le (add_nonneg ht zero_le_one)]
  · linarith
  · exact le_rfl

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
  have hs := order_pos hP hc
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
  -- The other two eigenvalues have total multiplicity `1 + s²(st + 1)/(s + t)`.
  have hcount : (G.pointGraph c false).adjSpectrum.count ((s : ℝ) - 1) =
      s * t * (s + 1) * (t + 1) / (s + t) := by
    have ht : (0 : ℝ) ≤ t := t.cast_nonneg
    have h₁ : (s : ℝ) - 1 ≠ s * (t + 1) := by linarith [mul_nonneg (one_pos.trans hs').le ht]
    have h₂ : -(t : ℝ) - 1 ≠ s - 1 := by linarith
    simp [hspec, Multiset.count_replicate, h₁, h₂]
  have hcard := congrArg Multiset.card hspec
  rw [card_adjSpectrum, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate,
    Multiset.card_replicate, ← hcount] at hcard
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
