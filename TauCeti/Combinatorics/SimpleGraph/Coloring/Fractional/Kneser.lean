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
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Sigma
import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado

/-!
# The fractional chromatic number through homomorphisms to Kneser graphs

The stars of the Kneser graph `K(α, r)`, the `r`-subsets containing a point, are cocliques, and
every vertex lies in exactly `r` of them; with weight `1/r` each they form a fractional colouring
of total weight `|α|/r`, so `χ_f(K(α, r)) ≤ |α|/r` for `r ≥ 1`
(`SimpleGraph.fractionalChromaticNumber_kneserGraph_le`), and by monotonicity a homomorphism
`G → K(v, r)` gives `χ_f(G) ≤ v/r`.

Conversely, from a fractional colouring `w` of `G` and `r ≥ 1`, list each vertex set `s` with
multiplicity `⌈r w(s)⌉`; every vertex lies in at least `r` of the copies, and sending a vertex to
`r` of the copies containing it is a homomorphism `G → K(v, r)` with
`v ≤ r ∑ₛ w(s) + 2^|V|`, because no coclique contains two adjacent vertices
(`SimpleGraph.exists_hom_kneserGraph_of_isFractionalColoring`). Letting `r → ∞` gives
`χ_f(G) = inf {v/r : r ≥ 1, G → K(v, r)}`
(`SimpleGraph.fractionalChromaticNumber_eq_sInf_kneser`). That the infimum is attained needs a
rational optimal fractional colouring, which is not proved here.

## Main results

* `SimpleGraph.exists_isFractionalColoring_kneserGraph_sum_eq`,
  `SimpleGraph.fractionalChromaticNumber_kneserGraph_le`: for `r ≥ 1`, the stars give a fractional
  colouring of `K(α, r)` of total weight `|α|/r`, so `χ_f(K(α, r)) ≤ |α|/r`.
* `SimpleGraph.exists_hom_kneserGraph_of_isFractionalColoring`: a fractional colouring `w` of `G`
  and `r ≥ 1` give a homomorphism `G → K(v, r)` with `v/r ≤ ∑ₛ w(s) + 2^|V|/r`.
* `SimpleGraph.fractionalChromaticNumber_eq_sInf_kneser`: `χ_f(G)` is the infimum of the `v/r`
  over `r ≥ 1` and `v` with a homomorphism `G → K(v, r)`.

The constructions are adapted from B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
`ASGT/CocliquesColouringsAndTheta/Colouring.lean` (`exists_fractionalColouring_of_kneserHom`,
`exists_kneserHom_of_fractionalColouring`, `fractionalChromaticNumber_eq_sInf_kneser`).

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer GTM 207 (2001), §7.1, p. 136, and
  Theorem 7.4.5, p. 140.
-/

public section

open Finset TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

section KneserGraph

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}

/-- **The stars of a Kneser graph** (Godsil–Royle, p. 136). For `r ≥ 1`, weight `1/r` on each of
the stars `TauCeti.kneserStar r a` of `K(α, r)` gives a fractional colouring of total weight
`|α|/r`: every `r`-subset lies in exactly `r` stars. -/
theorem exists_isFractionalColoring_kneserGraph_sum_eq (hr : 0 < r) :
    ∃ w, (kneserGraph α r).IsFractionalColoring w ∧ ∑ s, w s = Fintype.card α / r := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hcover (x : {s : Finset α | s.card = r}) :
      1 ≤ ∑ a with x ∈ kneserStar r a, (r : ℝ)⁻¹ := by
    have hx : ({a | x ∈ kneserStar r a} : Finset α) = (x : Finset α) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_kneserStar]
    rw [hx, sum_const, nsmul_eq_mul, show (x : Finset α).card = r from x.property,
      mul_inv_cancel₀ hr']
  obtain ⟨w, hw, hsum⟩ := exists_isFractionalColoring_sum_eq_of_cover (kneserStar r)
    (fun _ ↦ (r : ℝ)⁻¹) (fun _ ↦ inv_nonneg.mpr r.cast_nonneg)
    (fun a _ ↦ isIndepSet_kneserStar a) hcover
  refine ⟨w, hw, ?_⟩
  rw [hsum, sum_const, card_univ, nsmul_eq_mul, div_eq_mul_inv]

/-- For `r ≥ 1`, the fractional chromatic number of the Kneser graph `K(α, r)` is at most
`|α|/r` (Godsil–Royle, p. 136). -/
theorem fractionalChromaticNumber_kneserGraph_le (hr : 0 < r) :
    (kneserGraph α r).fractionalChromaticNumber ≤ Fintype.card α / r := by
  obtain ⟨w, hw, hsum⟩ := exists_isFractionalColoring_kneserGraph_sum_eq (α := α) hr
  exact hsum ▸ fractionalChromaticNumber_le_sum hw

end KneserGraph

/-- **Homomorphisms to Kneser graphs from fractional colourings** (Godsil–Royle, p. 140). For a
fractional colouring `w` of `G` and `r ≥ 1` there is a homomorphism from `G` to a Kneser graph
`K(v, r)` with `v/r ≤ ∑ₛ w(s) + 2^|V|/r`: list each vertex set `s` with multiplicity
`⌈r w(s)⌉` and send each vertex to `r` of the copies of the cocliques containing it. -/
theorem exists_hom_kneserGraph_of_isFractionalColoring {w : Finset V → ℝ}
    (hw : G.IsFractionalColoring w) {r : ℕ} (hr : 0 < r) :
    ∃ v : ℕ, Nonempty (G →g kneserGraph (Fin v) r) ∧
      (v : ℝ) / r ≤ ∑ s, w s + Fintype.card (Finset V) / r := by
  let m (s : Finset V) := ⌈(r : ℝ) * w s⌉₊
  let L := Σ s : Finset V, Fin (m s)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  -- every vertex lies in at least `r` of the copies
  have hcap (x : V) : r ≤ #({i : L | x ∈ i.1}) := by
    have hcard : #({i : L | x ∈ i.1}) = ∑ s with x ∈ s, m s := by
      rw [card_eq_sum_ones, sum_filter, Fintype.sum_sigma, sum_filter]
      exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp
    have hle : (r : ℝ) ≤ ∑ s with x ∈ s, (m s : ℝ) := calc
      (r : ℝ) = r * 1 := (mul_one _).symm
      _ ≤ r * ∑ s with x ∈ s, w s := mul_le_mul_of_nonneg_left (hw.one_le_sum x) hr'.le
      _ = ∑ s with x ∈ s, r * w s := mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun s _ ↦ Nat.le_ceil _
    rw [hcard]
    exact_mod_cast hle
  choose T hsub hT using fun x ↦ exists_subset_card_eq (hcap x)
  let e : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  let f (x : V) : {s : Finset (Fin (Fintype.card L)) | s.card = r} :=
    ⟨(T x).map e.toEmbedding, by rw [Set.mem_ofPred_eq, card_map, hT]⟩
  refine ⟨Fintype.card L, ⟨⟨f, fun {x y} hxy ↦ ?_⟩⟩, ?_⟩
  · -- copies of one coclique never contain two adjacent vertices
    have hdis : Disjoint (T x) (T y) := by
      refine Finset.disjoint_left.mpr fun i hix hiy ↦ ?_
      have hw₀ : w i.1 ≠ 0 := fun h ↦ by
        have hlt := i.2.isLt
        simp [m, h] at hlt
      exact hw.isIndepSet hw₀ (mem_filter.mp (hsub x hix)).2 (mem_filter.mp (hsub y hiy)).2
        hxy.ne hxy
    refine (kneserGraph_adj_iff_disjoint hr).mpr ?_
    exact (disjoint_map e.toEmbedding).mpr hdis
  · rw [div_le_iff₀ hr', add_mul, div_mul_cancel₀ _ hr'.ne']
    have hc : (Fintype.card L : ℝ) ≤ ∑ s : Finset V, ((r : ℝ) * w s + 1) := by
      rw [Fintype.card_sigma, Nat.cast_sum]
      refine sum_le_sum fun s _ ↦ ?_
      rw [Fintype.card_fin]
      exact (Nat.ceil_lt_add_one (mul_nonneg hr'.le (hw.nonneg s))).le
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_one] at hc
    linarith

/-- **The fractional chromatic number through Kneser graphs** (Godsil–Royle, Theorem 7.4.5):
`χ_f(G)` is the infimum of the ratios `v/r` over `r ≥ 1` and `v` such that `G` has a
homomorphism to the Kneser graph `K(v, r)` of the `r`-subsets of `Fin v`. -/
theorem fractionalChromaticNumber_eq_sInf_kneser :
    G.fractionalChromaticNumber =
      sInf {q : ℝ | ∃ v r : ℕ, 0 < r ∧ Nonempty (G →g kneserGraph (Fin v) r) ∧
        q = (v : ℝ) / r} := by
  obtain ⟨w₀, hw₀, -⟩ := G.exists_isFractionalColoring_sum_eq_card
  obtain ⟨v₀, hf₀, -⟩ := exists_hom_kneserGraph_of_isFractionalColoring hw₀ one_pos
  have hb : BddBelow {q : ℝ | ∃ v r : ℕ, 0 < r ∧ Nonempty (G →g kneserGraph (Fin v) r) ∧
      q = (v : ℝ) / r} := ⟨0, by rintro _ ⟨v, r, -, -, rfl⟩; positivity⟩
  refine le_antisymm (le_csInf ⟨_, v₀, 1, one_pos, hf₀, rfl⟩ ?_)
    (le_fractionalChromaticNumber fun w hw ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rintro _ ⟨v, r, hr, ⟨f⟩, rfl⟩
    simpa using (fractionalChromaticNumber_mono_of_hom f).trans
      (fractionalChromaticNumber_kneserGraph_le hr)
  · obtain ⟨r, hr⟩ := exists_nat_gt ((Fintype.card (Finset V) : ℝ) / ε)
    have hr' : (0 : ℝ) < r := (div_nonneg (Nat.cast_nonneg _) hε.le).trans_lt hr
    have hclose : (Fintype.card (Finset V) : ℝ) / r ≤ ε := by
      rw [div_le_iff₀ hr', mul_comm]
      exact ((div_lt_iff₀ hε).mp hr).le
    obtain ⟨v, hf, hbound⟩ := exists_hom_kneserGraph_of_isFractionalColoring hw
      (Nat.cast_pos.mp hr')
    exact (csInf_le hb ⟨v, r, Nat.cast_pos.mp hr', hf, rfl⟩).trans (by linarith)

end SimpleGraph
