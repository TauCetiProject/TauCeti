/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Data.Nat.Choose.Lucas
import TauCeti.Data.Nat.Pow
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.LeadingTerm

/-!
# Regular subgraphs of multigraphs

A finite multigraph is given by a map `ends : E → Sym2 V` that sends each edge to its unordered
pair of ends; parallel edges and loops are allowed. The degree `subDegree ends S v` of a vertex
`v` in a set `S` of edges is the number of edges of `S` with `v` among their ends, so that a loop
counts once.

The theorem of Alon, Friedland and Kalai says that for a prime power `q`, a multigraph with more
than `(q - 1) |V|` edges and all degrees at most `2q - 1` has a nonempty set of edges in which
every vertex has degree `0` or `q`. The proof is the polynomial method: over `ZMod p`, with
`q = p ^ k`, the polynomial `∏_{j < k} (1 - e_{p ^ j}(x_e : v ∈ ends e) ^ (p - 1))` is the
indicator of `q ∣ subDegree` on `{0, 1}`-points by Lucas' theorem, and the Combinatorial
Nullstellensatz gives a nonzero such point where every one of these polynomials is nonzero.

## Main definitions

* `TauCeti.subDegree ends S v`: the number of edges of `S` incident to `v`.

## Main statements

* `TauCeti.exists_nonempty_forall_dvd_subDegree`: for a prime power `q`, a multigraph with more
  than `(q - 1) |V|` edges has a nonempty set of edges in which `q` divides every degree.
* `TauCeti.exists_regular_subgraph`: the theorem of Alon, Friedland and Kalai.

## References

* Noga Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999),
  7-29, Theorem 6.1, and the remark after it.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {V E : Type*} [DecidableEq V] (ends : E → Sym2 V)

/-- The degree of a vertex `v` in a set `S` of edges of the multigraph whose edges `e` have ends
`ends e`: the number of edges of `S` incident to `v`. A loop at `v` counts once. -/
def subDegree (S : Finset E) (v : V) : ℕ :=
  #{e ∈ S | v ∈ ends e}

/-- Unfolding lemma for `subDegree`. -/
theorem subDegree_def (S : Finset E) (v : V) : subDegree ends S v = #{e ∈ S | v ∈ ends e} :=
  (rfl)

/-- The empty set of edges gives degree `0` at every vertex. -/
@[simp]
theorem subDegree_empty (v : V) : subDegree ends ∅ v = 0 := by
  simp [subDegree_def]

/-- The degree of a vertex grows with the set of edges. -/
theorem subDegree_mono {S T : Finset E} (h : S ⊆ T) (v : V) :
    subDegree ends S v ≤ subDegree ends T v :=
  card_le_card (filter_subset_filter _ h)

variable [Fintype E]

/-- The polynomial `∏_{j < k} (1 - e_{p ^ j}(x_e : v ∈ ends e) ^ (p - 1))` over `ZMod p`. -/
private noncomputable def vertexPoly (p k : ℕ) (v : V) : MvPolynomial E (ZMod p) :=
  ∏ j ∈ range k, (1 - (({e | v ∈ ends e} : Finset E).val.map X).esymm (p ^ j) ^ (p - 1))

/-- The polynomial `vertexPoly ends p k v` has total degree at most `p ^ k - 1`. -/
private theorem totalDegree_vertexPoly_le (p k : ℕ) (v : V) :
    (vertexPoly ends p k v).totalDegree ≤ p ^ k - 1 := by
  refine (totalDegree_finsetProd _ _).trans ?_
  have hj (j : ℕ) : (1 - (({e | v ∈ ends e} : Finset E).val.map
      (X : E → MvPolynomial E (ZMod p))).esymm (p ^ j) ^ (p - 1)).totalDegree ≤ p ^ j * (p - 1) :=
    (totalDegree_sub _ _).trans <| max_le (by simp) <| (totalDegree_pow _ _).trans <| by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (totalDegree_esymm_map_X_le _ _)
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hgeom := geom_sum_mul_add (p - 1) k
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt hp)] at hgeom
  rw [← Finset.sum_mul]
  omega

/-- The number of edges at `v` where a point takes the value `1` is the degree of `v` in the set
of these edges. -/
private theorem count_map_eq_subDegree {R : Type*} [DecidableEq R] [One R] (x : E → R) (v : V) :
    ((({e | v ∈ ends e} : Finset E).val.map x).count 1) = subDegree ends {e | x e = 1} v := by
  rw [Multiset.count_map, subDegree_def, ← Finset.filter_val, Finset.card_val, filter_filter,
    filter_filter]
  congr 1
  ext e
  simp [and_comm, eq_comm]

/-- At a `{0, 1}`-point `x`, the factor `j` of `vertexPoly ends p k v` is
`1 - (t / p ^ j) ^ (p - 1)`, with `t` the degree of `v` in the set of edges where `x` is `1`. -/
private theorem eval_vertexPoly {p : ℕ} [Fact p.Prime] (k : ℕ) {x : E → ZMod p}
    (hx : ∀ e, x e = 0 ∨ x e = 1) (v : V) :
    eval x (vertexPoly ends p k v) =
      ∏ j ∈ range k, (1 - ((subDegree ends {e | x e = 1} v / p ^ j : ℕ) : ZMod p) ^ (p - 1)) := by
  simp only [vertexPoly, map_prod, map_sub, map_one, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Multiset.esymm_map (eval x), Multiset.map_map, Function.comp_def]
  simp only [eval_X]
  rw [Multiset.esymm_eq_choose_count_one (by simp [hx]), count_map_eq_subDegree]
  congr 2
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Choose.choose_pow_mul_modEq_choose_div_nat (subDegree ends {e | x e = 1} v) j 1)

/-- The polynomial `vertexPoly ends p k v` takes the value `1` at the point `0`. -/
private theorem eval_vertexPoly_zero {p : ℕ} (hp : p ≠ 0) (k : ℕ) (v : V) :
    eval 0 (vertexPoly ends p k v) = 1 := by
  rcases eq_or_ne p 1 with rfl | hp1
  · exact Subsingleton.elim _ _
  rw [vertexPoly, map_prod]
  refine prod_eq_one fun j _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr (Nat.pow_pos (n := j) (Nat.pos_of_ne_zero hp))
  rw [map_sub, map_one, map_pow, ← Multiset.esymm_map, Multiset.map_map, Function.comp_def]
  simp only [eval_X, Pi.zero_apply, Multiset.map_const', hm, Multiset.esymm_replicate_zero]
  rw [zero_pow (by omega), sub_zero]

variable [Fintype V]

/-- The polynomial step: by the Combinatorial Nullstellensatz, applied to
`∏_v D_v - (-1) ^ |E| ∏_e (x_e - 1)` on `{0, 1} ^ E`, some `{0, 1}`-point other than `0` is not a
zero of any of the polynomials `D_v = vertexPoly ends p k v`. -/
private theorem exists_eval_vertexPoly_ne_zero {p k : ℕ} (hp : p.Prime)
    (hedges : (p ^ k - 1) * Fintype.card V < Fintype.card E) :
    ∃ x : E → ZMod p, (∀ e, x e = 0 ∨ x e = 1) ∧ (∃ e, x e = 1) ∧
      ∀ v, eval x (vertexPoly ends p k v) ≠ 0 := by
  classical
  have := Fact.mk hp
  set D : MvPolynomial E (ZMod p) := ∏ v, vertexPoly ends p k v with hD
  set c : ZMod p := (-1) ^ Fintype.card E with hc
  set P := D - C c * ∏ e, (X e - C 1) with hP
  set t : E →₀ ℕ := ∑ e, Finsupp.single e 1 with ht
  have htdeg : t.degree = Fintype.card E := by simp [ht, map_sum, Finsupp.degree_single]
  have hDdeg : D.totalDegree < t.degree := by
    rw [htdeg]
    refine lt_of_le_of_lt ((totalDegree_finsetProd _ _).trans ?_) (by rwa [mul_comm] at hedges)
    refine (Finset.sum_le_sum fun v _ => totalDegree_vertexPoly_le ends p k v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcoeff : P.coeff t ≠ 0 := by
    have hDt : D.coeff t = 0 :=
      coeff_eq_zero_of_totalDegree_lt (by rwa [Finsupp.degree_apply] at hDdeg)
    have hX := coeff_sum_single_prod_X_sub_C (univ : Finset E) fun _ => (1 : ZMod p)
    rw [← ht, map_one] at hX
    have hPt : P.coeff t = -c := by simp [hP, hDt, hX]
    simp [hPt, hc]
  have hPdeg : P.totalDegree = t.degree := by
    refine le_antisymm ((totalDegree_sub _ _).trans (max_le hDdeg.le ?_)) ?_
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, htdeg]
      simpa using totalDegree_prod_X_sub_C_le (univ : Finset E) (fun _ => (1 : ZMod p))
    · rw [Finsupp.degree_apply]
      exact le_totalDegree (mem_support_iff.mpr hcoeff)
  obtain ⟨x, hx, hPx⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P t hcoeff
    hPdeg (fun _ => {0, 1}) fun e => by simp [ht, Finset.sum_apply', Finsupp.single_apply]
  replace hx : ∀ e, x e = 0 ∨ x e = 1 := by simpa using hx
  obtain ⟨e₀, he₀⟩ : ∃ e, x e = 1 := by
    by_contra! h0
    have hx0 : x = 0 := funext fun e => (hx e).resolve_right (h0 e)
    have hD0 : eval 0 D = 1 := by
      simp only [hD, map_prod, eval_vertexPoly_zero ends hp.ne_zero, prod_const_one]
    have hX0 : eval 0 (∏ e, (X e - C 1) : MvPolynomial E (ZMod p)) = c := by simp [hc]
    apply hPx
    rw [hx0, hP, map_sub, map_mul, eval_C, hD0, hX0, hc, ← mul_pow]
    simp
  have hDx : eval x D ≠ 0 := by
    have hprod : (∏ e, (x e - 1)) = 0 := prod_eq_zero (mem_univ e₀) (by rw [he₀, sub_self])
    simpa [hP, hprod] using hPx
  rw [hD, map_prod] at hDx
  exact ⟨x, hx, ⟨e₀, he₀⟩, fun v => prod_ne_zero_iff.mp hDx v (mem_univ v)⟩

/-- The divisibility form of the theorem of Alon, Friedland and Kalai: for a prime power `q`, a
finite multigraph with more than `(q - 1) |V|` edges has a nonempty set of edges in which `q`
divides the degree of every vertex. -/
theorem exists_nonempty_forall_dvd_subDegree {q : ℕ} (hq : IsPrimePow q)
    (hedges : (q - 1) * Fintype.card V < Fintype.card E) :
    ∃ S : Finset E, S.Nonempty ∧ ∀ v, q ∣ subDegree ends S v := by
  obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have := Fact.mk hp
  obtain ⟨x, hx, ⟨e₀, he₀⟩, hD⟩ := exists_eval_vertexPoly_ne_zero ends hp hedges
  refine ⟨({e | x e = 1} : Finset E), ⟨e₀, by simp [he₀]⟩, fun v => ?_⟩
  have hv := hD v
  rw [eval_vertexPoly ends k hx] at hv
  refine Nat.pow_dvd_iff_forall_dvd_div_pow.mpr fun j hj => ?_
  rw [← ZMod.natCast_eq_zero_iff]
  have hfac := prod_ne_zero_iff.mp hv j (mem_range.mpr hj)
  -- By Fermat, a factor `1 - a ^ (p - 1)` with `a ≠ 0` vanishes.
  by_contra ha
  rw [ZMod.pow_card_sub_one_eq_one ha, sub_self] at hfac
  exact hfac rfl

/-- The theorem of Alon, Friedland and Kalai: let `q` be a prime power and let a finite
multigraph have more than `(q - 1) |V|` edges and every degree at most `2q - 1`. Then some
nonempty set of edges has degree `0` or `q` at every vertex: the multigraph has a `q`-regular
subgraph. -/
theorem exists_regular_subgraph {q : ℕ} (hq : IsPrimePow q)
    (hedges : (q - 1) * Fintype.card V < Fintype.card E)
    (hdeg : ∀ v, subDegree ends univ v ≤ 2 * q - 1) :
    ∃ S : Finset E, S.Nonempty ∧ ∀ v, subDegree ends S v = 0 ∨ subDegree ends S v = q := by
  obtain ⟨S, hS, hdvd⟩ := exists_nonempty_forall_dvd_subDegree ends hq hedges
  refine ⟨S, hS, fun v => ?_⟩
  obtain ⟨m, hm⟩ := hdvd v
  have hle := (subDegree_mono ends (subset_univ S) v).trans (hdeg v)
  have hq0 : 0 < q := hq.pos
  rw [hm] at hle ⊢
  rcases m with _ | _ | m
  · exact Or.inl (mul_zero _)
  · exact Or.inr (mul_one _)
  · have h2 : q * 2 ≤ q * (m + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

end TauCeti
