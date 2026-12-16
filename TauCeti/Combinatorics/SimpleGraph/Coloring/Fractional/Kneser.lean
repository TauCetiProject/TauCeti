/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Basic
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Sigma
import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Attainment
import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Bounds
import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado

/-!
# The fractional chromatic number through homomorphisms to Kneser graphs

The stars of the Kneser graph `K(α, r)`, the `r`-subsets containing a point, are cocliques, and
every vertex lies in exactly `r` of them; with weight `1/r` each they form a fractional colouring
of total weight `|α|/r`, so `χ_f(K(α, r)) ≤ |α|/r` for `r ≥ 1`
(`SimpleGraph.fractionalChromaticNumber_kneserGraph_le`), and by monotonicity a homomorphism
`G → K(v, r)` gives `χ_f(G) ≤ v/r`. For `1 ≤ r` and `2r ≤ |α|` the Erdős–Ko–Rado theorem gives
equality, `χ_f(K(α, r)) = |α|/r` (`SimpleGraph.fractionalChromaticNumber_kneserGraph`).

Conversely, if a list of `v` cocliques of `G`, with repetitions, contains every vertex at least
`r ≥ 1` times, then sending a vertex to `r` of the members containing it is a homomorphism
`G → K(v, r)`, because no coclique contains two adjacent vertices
(`SimpleGraph.nonempty_hom_kneserGraph_of_le_sum`). A rational optimal fractional colouring,
multiplied by a common denominator `r` of its weights, is such a list with `v = r χ_f(G)`. Hence
`χ_f(G)` is the least ratio `v/r` over `r ≥ 1` and `v` with a homomorphism `G → K(v, r)`
(`SimpleGraph.isLeast_fractionalChromaticNumber_kneser`).

## Main results

* `SimpleGraph.exists_isFractionalColoring_kneserGraph_sum_eq`,
  `SimpleGraph.fractionalChromaticNumber_kneserGraph_le`: for `r ≥ 1`, the stars give a fractional
  colouring of `K(α, r)` of total weight `|α|/r`, so `χ_f(K(α, r)) ≤ |α|/r`.
* `SimpleGraph.fractionalChromaticNumber_kneserGraph`: `χ_f(K(α, r)) = |α|/r` for `1 ≤ r` and
  `2r ≤ |α|`.
* `SimpleGraph.nonempty_hom_kneserGraph_of_le_sum`: cocliques with multiplicities `m` that contain
  every vertex at least `r ≥ 1` times give a homomorphism `G → K(∑ₛ m(s), r)`.
* `SimpleGraph.exists_hom_kneserGraph_of_isFractionalColoring`: a fractional colouring `w` of `G`
  and `r ≥ 1` give a homomorphism `G → K(v, r)` with `v/r ≤ ∑ₛ w(s) + 2^|V|/r`.
* `SimpleGraph.isLeast_fractionalChromaticNumber_kneser`: `χ_f(G)` is the least of the `v/r`
  over `r ≥ 1` and `v` with a homomorphism `G → K(v, r)`.

The constructions are adapted from B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
`ASGT/CocliquesColouringsAndTheta/Colouring.lean` (`exists_fractionalColouring_of_kneserHom`,
`exists_kneserHom_of_fractionalColouring`).

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer GTM 207 (2001), §7.1, p. 136,
  Theorem 7.4.5, p. 140, and Corollary 7.7.3, p. 146.
-/

public section

open Finset TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

section KneserGraph

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}

/-- **A fractional colouring of a Kneser graph** (Godsil–Royle, p. 136). For `r ≥ 1`, the
Kneser graph `K(α, r)` has a fractional colouring of total weight `|α|/r` (it comes from the stars
`TauCeti.kneserStar r a`, each of weight `1/r`). -/
theorem exists_isFractionalColoring_kneserGraph_sum_eq (hr : 0 < r) :
    ∃ w, (kneserGraph α r).IsFractionalColoring w ∧ ∑ s, w s = Fintype.card α / r := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hcover (x : {s : Finset α | s.card = r}) :
      1 ≤ ∑ a with x ∈ kneserStar r a, (r : ℝ)⁻¹ := by
    simp [Set.mem_ofPred_eq.mp x.property, hr']
  obtain ⟨w, hw, hsum⟩ := exists_isFractionalColoring_sum_eq_of_cover (kneserStar r)
    (fun _ ↦ (r : ℝ)⁻¹) (fun _ ↦ inv_nonneg.mpr r.cast_nonneg)
    (fun a _ ↦ isIndepSet_kneserStar a) hcover
  refine ⟨w, hw, ?_⟩
  simp [hsum, div_eq_mul_inv]

/-- For `r ≥ 1`, the fractional chromatic number of the Kneser graph `K(α, r)` is at most
`|α|/r` (Godsil–Royle, p. 136). -/
theorem fractionalChromaticNumber_kneserGraph_le (hr : 0 < r) :
    (kneserGraph α r).fractionalChromaticNumber ≤ Fintype.card α / r := by
  obtain ⟨w, hw, hsum⟩ := exists_isFractionalColoring_kneserGraph_sum_eq (α := α) hr
  exact hsum ▸ fractionalChromaticNumber_le_sum hw

/-- **The fractional chromatic number of Kneser graphs** (Godsil–Royle, Corollary 7.7.3). For
`1 ≤ r` and `2r ≤ |α|`, the fractional chromatic number of the Kneser graph `K(α, r)` is
`|α|/r`. -/
theorem fractionalChromaticNumber_kneserGraph (hr : 1 ≤ r) (hα : 2 * r ≤ Fintype.card α) :
    (kneserGraph α r).fractionalChromaticNumber = Fintype.card α / r := by
  rw [(isVertexTransitive_kneserGraph α r).fractionalChromaticNumber_eq, indepNum_kneserGraph hα]
  have hcard : Fintype.card {s : Finset α | s.card = r} = (Fintype.card α).choose r :=
    Fintype.card_finset_len r
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (by omega : 0 < Fintype.card α)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hc : ((n.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
  rw [hcard, hn, zero_add, Nat.add_sub_cancel, Nat.add_sub_cancel, div_eq_div_iff hc hk]
  exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

end KneserGraph

/-- **Homomorphisms to Kneser graphs from lists of cocliques** (Godsil–Royle, p. 140). Let `m`
assign multiplicities to the vertex sets of `G`, vanishing off the cocliques, such that the sets
containing each vertex have total multiplicity at least `r`. For `r ≥ 1` there is a homomorphism
from `G` to the Kneser graph `K(v, r)`, where `v = ∑ₛ m(s)`. -/
theorem nonempty_hom_kneserGraph_of_le_sum {m : Finset V → ℕ}
    (hm : ∀ s, m s ≠ 0 → G.IsIndepSet (s : Set V)) {r : ℕ} (hr : 0 < r)
    (hcover : ∀ x, r ≤ ∑ s with x ∈ s, m s) :
    Nonempty (G →g kneserGraph (Fin (∑ s, m s)) r) := by
  let L := Σ s : Finset V, Fin (m s)
  have hcap (x : V) : r ≤ #({i : L | x ∈ i.1}) := by
    refine (hcover x).trans_eq (Eq.symm ?_)
    rw [card_eq_sum_ones, sum_filter, Fintype.sum_sigma, sum_filter]
    exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp
  choose T hsub hT using fun x ↦ exists_subset_card_eq (hcap x)
  let e : L ≃ Fin (∑ s, m s) := Fintype.equivFinOfCardEq (by simp [L])
  let f (x : V) : {s : Finset (Fin (∑ s, m s)) | s.card = r} :=
    ⟨(T x).map e.toEmbedding, by rw [Set.mem_ofPred_eq, card_map, hT]⟩
  refine ⟨⟨f, fun {x y} hxy ↦ ?_⟩⟩
  -- Copies of one coclique never contain two adjacent vertices.
  have hdis : Disjoint (T x) (T y) := Finset.disjoint_left.mpr fun i hix hiy ↦
    hm i.1 i.2.pos.ne' (mem_filter.mp (hsub x hix)).2 (mem_filter.mp (hsub y hiy)).2 hxy.ne hxy
  exact (kneserGraph_adj_iff_disjoint hr).mpr ((disjoint_map e.toEmbedding).mpr hdis)

/-- **Homomorphisms to Kneser graphs from fractional colourings** (Godsil–Royle, p. 140). For a
fractional colouring `w` of `G` and `r ≥ 1` there is a homomorphism from `G` to a Kneser graph
`K(v, r)` with `v/r ≤ ∑ₛ w(s) + 2^|V|/r`, where `2^|V| = Fintype.card (Finset V)`. -/
theorem exists_hom_kneserGraph_of_isFractionalColoring {w : Finset V → ℝ}
    (hw : G.IsFractionalColoring w) {r : ℕ} (hr : 0 < r) :
    ∃ v : ℕ, Nonempty (G →g kneserGraph (Fin v) r) ∧
      (v : ℝ) / r ≤ ∑ s, w s + Fintype.card (Finset V) / r := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  refine ⟨∑ s, ⌈(r : ℝ) * w s⌉₊, nonempty_hom_kneserGraph_of_le_sum (fun s hs ↦ ?_) hr
    fun x ↦ ?_, ?_⟩
  · exact hw.isIndepSet fun h ↦ hs (by simp [h])
  · have hle : (r : ℝ) ≤ ∑ s with x ∈ s, (⌈(r : ℝ) * w s⌉₊ : ℝ) := calc
      (r : ℝ) = r * 1 := (mul_one _).symm
      _ ≤ r * ∑ s with x ∈ s, w s := mul_le_mul_of_nonneg_left (hw.one_le_sum x) hr'.le
      _ = ∑ s with x ∈ s, r * w s := mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun s _ ↦ Nat.le_ceil _
    exact_mod_cast hle
  · have hc : ((∑ s, ⌈(r : ℝ) * w s⌉₊ : ℕ) : ℝ) ≤ ∑ s : Finset V, ((r : ℝ) * w s + 1) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun s _ ↦ (Nat.ceil_lt_add_one (mul_nonneg hr'.le (hw.nonneg s))).le
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_one] at hc
    rw [div_le_iff₀ hr']
    field_simp
    linarith

variable (G) in
/-- **The fractional chromatic number through Kneser graphs** (Godsil–Royle, Theorem 7.4.5):
`χ_f(G)` is the least of the ratios `v/r` over `r ≥ 1` and `v` such that `G` has a homomorphism
to the Kneser graph `K(v, r)` of the `r`-subsets of `Fin v`. -/
theorem isLeast_fractionalChromaticNumber_kneser :
    IsLeast {q : ℝ | ∃ v r : ℕ, 0 < r ∧ Nonempty (G →g kneserGraph (Fin v) r) ∧
      q = (v : ℝ) / r} G.fractionalChromaticNumber := by
  constructor
  · obtain ⟨w, hw, hrat, hsum⟩ := G.exists_isFractionalColoring_sum_eq
    choose q hq using hrat
    have hq₀ (s : Finset V) : 0 ≤ q s := by exact_mod_cast hq s ▸ hw.nonneg s
    -- Multiply the weights by the product `r` of their denominators.
    let r := ∏ s, (q s).den
    have hr : 0 < r := prod_pos fun s _ ↦ (q s).den_pos
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    have hint (s : Finset V) : ∃ k : ℕ, (k : ℝ) = r * w s := by
      obtain ⟨d, hd⟩ : (q s).den ∣ r := dvd_prod_of_mem (fun s ↦ (q s).den) (mem_univ s)
      have hnum : (((q s).num.toNat : ℤ) : ℚ) = (q s).num := by
        rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 (hq₀ s))]
      refine ⟨d * (q s).num.toNat, ?_⟩
      rw [hq, hd]
      have hrat : ((d * (q s).num.toNat : ℕ) : ℚ) = ((q s).den * d : ℕ) * q s := by
        push_cast
        rw [mul_right_comm, Rat.den_mul_eq_num, ← hnum, Int.cast_natCast, mul_comm]
      exact_mod_cast hrat
    choose m hm using hint
    refine ⟨∑ s, m s, r, hr, nonempty_hom_kneserGraph_of_le_sum (fun s hs ↦ ?_) hr fun x ↦ ?_, ?_⟩
    · exact hw.isIndepSet fun h ↦ hs (by simpa [h] using hm s)
    · have hle := mul_le_mul_of_nonneg_left (hw.one_le_sum x) (Nat.cast_nonneg (α := ℝ) r)
      rw [mul_one, mul_sum] at hle
      simp only [← hm] at hle
      exact_mod_cast hle
    · rw [Nat.cast_sum, eq_div_iff hr', ← hsum, mul_comm, mul_sum]
      exact sum_congr rfl fun s _ ↦ (hm s).symm
  · rintro _ ⟨v, r, hr, ⟨f⟩, rfl⟩
    simpa using (fractionalChromaticNumber_mono_of_hom f).trans
      (fractionalChromaticNumber_kneserGraph_le hr)

end SimpleGraph
