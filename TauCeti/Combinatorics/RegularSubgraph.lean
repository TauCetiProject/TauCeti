/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Data.Nat.Choose.Lucas
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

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

* `TauCeti.exists_nonempty_forall_pow_dvd_subDegree`: for a prime `p`, a multigraph with more
  than `(p ^ k - 1) |V|` edges has a nonempty set of edges in which `p ^ k` divides every degree.
* `TauCeti.exists_regular_subgraph`: the theorem of Alon, Friedland and Kalai.
* `Multiset.esymm_eq_choose_count_one`: the elementary symmetric functions of a multiset of zeros
  and ones are binomial coefficients.
* `MvPolynomial.coeff_sum_single_prod_X_sub_C`: the coefficient of `∏ i ∈ s, xᵢ` in
  `∏ i ∈ s, (xᵢ - aᵢ)` is `1`.

## References

* Noga Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999),
  7-29, Theorem 6.1, and the remark after it.
-/

public section

open Finset MvPolynomial

/-- The elementary symmetric functions of a multiset of zeros and ones are binomial
coefficients: `e_n(m) = (c choose n)`, where `c` is the number of ones in `m`. -/
theorem Multiset.esymm_eq_choose_count_one {R : Type*} [CommSemiring R] [DecidableEq R]
    {m : Multiset R} (h : ∀ a ∈ m, a = 0 ∨ a = 1) (n : ℕ) :
    m.esymm n = ((m.count 1).choose n : R) := by
  nontriviality R
  induction m using Multiset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n => rw [Multiset.esymm_of_card_lt (by simp)]; simp
  | cons a m ih =>
    have ih' := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    cases n with
    | zero => simp
    | succ n =>
      rcases h a (Multiset.mem_cons_self a m) with rfl | rfl
      · rw [Multiset.esymm_cons_zero, ih', Multiset.count_cons_of_ne one_ne_zero]
      · rw [Multiset.esymm_cons, ih', ih', one_mul, Multiset.count_cons_self,
          Nat.choose_succ_succ', Nat.cast_add, add_comm]

/-- If `p` divides `n / p ^ j` for every `j < k`, then `p ^ k` divides `n`. -/
theorem Nat.pow_dvd_of_forall_dvd_div_pow {p n k : ℕ} (h : ∀ j < k, p ∣ n / p ^ j) :
    p ^ k ∣ n := by
  induction k with
  | zero => exact one_dvd n
  | succ k ih =>
    rcases eq_or_ne p 0 with rfl | hp
    · have h0 := h 0 k.succ_pos
      rw [pow_zero, Nat.div_one, zero_dvd_iff] at h0
      rw [h0]
      exact dvd_zero _
    obtain ⟨m, rfl⟩ := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hk := h k k.lt_succ_self
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (pow_ne_zero k hp))] at hk
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ hk

namespace MvPolynomial

variable {σ R : Type*}

/-- A variable has total degree at most `1` (equal to `1` over a nontrivial ring). -/
theorem totalDegree_X_le [CommSemiring R] (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim (X i : MvPolynomial σ R) 0]
  · exact (totalDegree_X i).le

/-- The elementary symmetric function of degree `n` in the variables of a finite set has total
degree at most `n`. -/
theorem totalDegree_esymm_map_X_le [CommSemiring R] (s : Finset σ) (n : ℕ) :
    ((s.val.map (X : σ → MvPolynomial σ R)).esymm n).totalDegree ≤ n := by
  rw [Finset.esymm_map_val]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [← (Finset.mem_powersetCard.mp ht).2, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i _ => totalDegree_X_le i

variable [CommRing R]

/-- A product of `#s` polynomials `xᵢ - aᵢ` has total degree at most `#s`. -/
theorem totalDegree_prod_X_sub_C_le (s : Finset σ) (a : σ → R) :
    (∏ i ∈ s, (X i - C (a i))).totalDegree ≤ #s := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i _ => (totalDegree_sub_C_le _ _).trans (totalDegree_X_le i)

/-- The coefficient of the monomial `∏ i ∈ s, xᵢ` in `∏ i ∈ s, (xᵢ - aᵢ)` is `1`. -/
theorem coeff_sum_single_prod_X_sub_C (s : Finset σ) (a : σ → R) :
    (∏ i ∈ s, (X i - C (a i))).coeff (∑ i ∈ s, Finsupp.single i 1) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hdeg : (∏ i ∈ s, (X i - C (a i))).totalDegree <
        (Finsupp.single j 1 + ∑ i ∈ s, Finsupp.single i 1).degree := by
      simpa [map_sum, Finsupp.degree_single] using
        Nat.lt_one_add_iff.mpr (totalDegree_prod_X_sub_C_le s a)
    have h0 : (∏ i ∈ s, (X i - C (a i))).coeff (Finsupp.single j 1 + ∑ i ∈ s, Finsupp.single i 1)
        = 0 := coeff_eq_zero_of_totalDegree_lt (by rwa [Finsupp.degree_apply] at hdeg)
    simp [Finset.prod_insert hj, Finset.sum_insert hj, sub_mul, ih, h0]

end MvPolynomial

namespace TauCeti

variable {V E : Type*} [DecidableEq V] (ends : E → Sym2 V)

/-- The degree of a vertex `v` in a set `S` of edges of the multigraph whose edges `e` have ends
`ends e`: the number of edges of `S` incident to `v`. A loop at `v` counts once. -/
def subDegree (S : Finset E) (v : V) : ℕ :=
  #{e ∈ S | v ∈ ends e}

theorem subDegree_def (S : Finset E) (v : V) : subDegree ends S v = #{e ∈ S | v ∈ ends e} :=
  (rfl)

@[simp]
theorem subDegree_empty (v : V) : subDegree ends ∅ v = 0 := by
  simp [subDegree_def]

theorem subDegree_mono {S T : Finset E} (h : S ⊆ T) (v : V) :
    subDegree ends S v ≤ subDegree ends T v :=
  card_le_card (filter_subset_filter _ h)

variable [Fintype E]

/-- The polynomial `∏_{j < k} (1 - e_{p ^ j}(x_e : v ∈ ends e) ^ (p - 1))` over `ZMod p`. -/
private noncomputable def vertexPoly (p k : ℕ) (v : V) : MvPolynomial E (ZMod p) :=
  ∏ j ∈ range k, (1 - (({e | v ∈ ends e} : Finset E).val.map X).esymm (p ^ j) ^ (p - 1))

private theorem totalDegree_vertexPoly_le {p : ℕ} (hp : p.Prime) (k : ℕ) (v : V) :
    (vertexPoly ends p k v).totalDegree ≤ p ^ k - 1 := by
  have hgeom := geom_sum_mul_add (p - 1) k
  rw [Nat.sub_add_cancel hp.one_le] at hgeom
  refine (totalDegree_finsetProd _ _).trans ?_
  have hj (j : ℕ) : (1 - (({e | v ∈ ends e} : Finset E).val.map
      (X : E → MvPolynomial E (ZMod p))).esymm (p ^ j) ^ (p - 1)).totalDegree ≤ p ^ j * (p - 1) :=
    (totalDegree_sub _ _).trans <| max_le (by simp) <| (totalDegree_pow _ _).trans <| by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (totalDegree_esymm_map_X_le _ _)
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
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

/-- A factor `1 - a ^ (p - 1)` over `ZMod p` that does not vanish has `a = 0`. -/
private theorem eq_zero_of_one_sub_pow_ne_zero {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (h : 1 - a ^ (p - 1) ≠ 0) : a = 0 := by
  by_contra ha
  rw [ZMod.pow_card_sub_one_eq_one ha, sub_self] at h
  exact h rfl

private theorem eval_vertexPoly_zero {p : ℕ} [Fact p.Prime] (k : ℕ) (v : V) :
    eval 0 (vertexPoly ends p k v) = 1 := by
  rw [eval_vertexPoly ends k (x := 0) (fun _ => Or.inl rfl)]
  have hp : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  simp [hp]

variable [Fintype V]

/-- The divisibility form of the theorem of Alon, Friedland and Kalai: for a prime `p`, a finite
multigraph with more than `(p ^ k - 1) |V|` edges has a nonempty set of edges in which `p ^ k`
divides the degree of every vertex. -/
theorem exists_nonempty_forall_pow_dvd_subDegree {p k : ℕ} (hp : p.Prime)
    (hedges : (p ^ k - 1) * Fintype.card V < Fintype.card E) :
    ∃ S : Finset E, S.Nonempty ∧ ∀ v, p ^ k ∣ subDegree ends S v := by
  classical
  have := Fact.mk hp
  set D : MvPolynomial E (ZMod p) := ∏ v, vertexPoly ends p k v with hD
  set c : ZMod p := (-1) ^ Fintype.card E with hc
  set P := D - C c * ∏ e, (X e - C 1) with hP
  set t : E →₀ ℕ := ∑ e, Finsupp.single e 1 with ht
  have htdeg : t.degree = Fintype.card E := by simp [ht, map_sum, Finsupp.degree_single]
  have hDdeg : D.totalDegree < t.degree := by
    have hedges' : Fintype.card V * (p ^ k - 1) < Fintype.card E := by rwa [mul_comm]
    refine htdeg ▸ lt_of_le_of_lt ((totalDegree_finsetProd _ _).trans ?_) hedges'
    refine (Finset.sum_le_sum fun v _ => totalDegree_vertexPoly_le ends hp k v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcoeff : P.coeff t = -c := by
    have hDt : D.coeff t = 0 :=
      coeff_eq_zero_of_totalDegree_lt (by rwa [Finsupp.degree_apply] at hDdeg)
    have hX := coeff_sum_single_prod_X_sub_C (univ : Finset E) fun _ => (1 : ZMod p)
    rw [← ht, map_one] at hX
    simp [hP, hDt, hX]
  have hc0 : -c ≠ 0 := by simp [hc]
  have hPdeg : P.totalDegree = t.degree := by
    refine le_antisymm ((totalDegree_sub _ _).trans (max_le hDdeg.le ?_)) ?_
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, htdeg]
      simpa using totalDegree_prod_X_sub_C_le (univ : Finset E) (fun _ => (1 : ZMod p))
    · rw [Finsupp.degree_apply]
      exact le_totalDegree (mem_support_iff.mpr (hcoeff ▸ hc0))
  obtain ⟨x, hx, hPx⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P t (hcoeff ▸ hc0)
    hPdeg (fun _ => {0, 1}) fun e => by simp [ht, Finset.sum_apply', Finsupp.single_apply]
  replace hx : ∀ e, x e = 0 ∨ x e = 1 := by simpa using hx
  obtain ⟨e₀, he₀⟩ : ∃ e, x e = 1 := by
    by_contra! h0
    have hx0 : x = 0 := funext fun e => (hx e).resolve_right (h0 e)
    apply hPx
    simp only [hP, hD, hx0, map_sub, map_mul, map_prod, eval_C, eval_X, eval_vertexPoly_zero,
      prod_const_one, Pi.zero_apply, map_one, zero_sub, prod_const, card_univ, hc]
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, sub_self]
  have hDx : eval x D ≠ 0 := by
    have hprod : (∏ e, (x e - 1)) = 0 := prod_eq_zero (mem_univ e₀) (by rw [he₀, sub_self])
    simpa [hP, hprod] using hPx
  refine ⟨({e | x e = 1} : Finset E), ⟨e₀, by simp [he₀]⟩, fun v => ?_⟩
  rw [hD, map_prod] at hDx
  have hv := (prod_ne_zero_iff.mp hDx) v (mem_univ v)
  rw [eval_vertexPoly ends k hx] at hv
  refine Nat.pow_dvd_of_forall_dvd_div_pow fun j hj => ?_
  rw [← ZMod.natCast_eq_zero_iff]
  exact eq_zero_of_one_sub_pow_ne_zero ((prod_ne_zero_iff.mp hv) j (mem_range.mpr hj))

/-- The theorem of Alon, Friedland and Kalai: let `q` be a prime power and let a finite
multigraph have more than `(q - 1) |V|` edges and every degree at most `2q - 1`. Then some
nonempty set of edges has degree `0` or `q` at every vertex: the multigraph has a `q`-regular
subgraph. -/
theorem exists_regular_subgraph {q : ℕ} (hq : IsPrimePow q)
    (hedges : (q - 1) * Fintype.card V < Fintype.card E)
    (hdeg : ∀ v, subDegree ends univ v ≤ 2 * q - 1) :
    ∃ S : Finset E, S.Nonempty ∧ ∀ v, subDegree ends S v = 0 ∨ subDegree ends S v = q := by
  obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  obtain ⟨S, hS, hdvd⟩ := exists_nonempty_forall_pow_dvd_subDegree ends hp hedges
  refine ⟨S, hS, fun v => ?_⟩
  obtain ⟨m, hm⟩ := hdvd v
  have hle := (subDegree_mono ends (subset_univ S) v).trans (hdeg v)
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  rw [hm] at hle ⊢
  rcases m with _ | _ | m
  · exact Or.inl (mul_zero _)
  · exact Or.inr (mul_one _)
  · have h2 : p ^ k * 2 ≤ p ^ k * (m + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

end TauCeti
