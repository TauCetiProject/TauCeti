/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Binomial
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Algebra.Polynomial.Taylor.LinearIndependent
import TauCeti.NumberTheory.Transcendental.Baker.Delta

/-!
# The polynomial part of Yu's auxiliary functions

In Yu's `p`-adic method for linear forms in logarithms, the auxiliary function at stage `J` of the
main induction is a sum over exponent vectors `λ = (λ₋₁, λ₀, λ₁, …, λ_n)` whose polynomial factor
in the variable `z` is

`P_{λ₋₁, λ₀}(z) = Δ(u z + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)`,

where `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` is Baker's binomial polynomial, `u = q⁻ᴶ` and
`0 ≤ λ₋₁ ≤ L₋₁`, `0 ≤ λ₀ ≤ L₀`. When the exponential factors of the terms of a support class
coincide, as they do once the class fixes the exponents `λ₁, …, λ_n`, the vanishing of the
auxiliary function on that class to order `T` at the grid points is the vanishing of a combination
of these polynomials. This file shows that such a vanishing forces every coefficient to vanish,
which is how a nonzero coefficient, as supplied by Yu's Lemma 2.1
(`TauCeti.Yu.exists_auxiliaryCoefficients`), leads to a contradiction.

* The polynomials `P_{λ₋₁, λ₀}` are linearly independent over every field of characteristic zero
  (`TauCeti.Yu.linearIndependent_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow`). Indeed
  `Δ(u z + λ₋₁; L₋₁ + 1)` is the translate by `λ₋₁ / u` of the polynomial `Δ(u z; L₋₁ + 1)` of
  degree `L₋₁ + 1`, and there are `L₋₁ + 1` distinct shifts, so this is
  `Polynomial.linearIndependent_taylor_pow`.
* A combination `Q = ∑ c(λ₋₁, λ₀) P_{λ₋₁, λ₀}` has degree at most `(L₋₁ + 1) (L₀ + 1)`. If its
  Hasse derivatives of order `< T` vanish at the points of a finite set `S` with
  `(L₋₁ + 1) (L₀ + 1) < T · #S`, then `Q` has too many zeros counted with multiplicity, so `Q = 0`
  and every coefficient vanishes. This is proved for combinations indexed by an arbitrary finite
  set, in which several indices may share one polynomial; then the coefficients sharing a
  polynomial sum to zero (the second main result below).

## Main results

* `TauCeti.Yu.linearIndependent_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow`: the
  polynomials `Δ(u X + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)` are linearly independent.
* In `TauCeti.Yu`,
`sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_eq_zero`
  says that if a combination of them, indexed by an arbitrary finite set, vanishes to order `T` at
  more than `(L₋₁ + 1) (L₀ + 1) / T` points, then the coefficients sharing one polynomial sum to
  zero. This is the form used at the last stage of Yu's main induction
  (`TauCeti.NumberTheory.Transcendental.Yu.FinalStage`).
* In `TauCeti.Yu`,
`eq_zero_of_forall_sum_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow_eq_zero`
  is its case of a combination indexed by the polynomial parts, which is then trivial.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1,
  Lemma 1.6, and §2.
-/

public section

open Finset Polynomial

namespace TauCeti.Yu

variable {F : Type*} [Field F] [CharZero F]

/-- `Δ(u X + l; k)` is the translate by `l / u` of `Δ(u X; k)`, over a field of characteristic
zero. -/
private theorem map_multichoose_X_add_one_comp_C_mul_X_add_C_eq_taylor {u : ℚ} (hu : u ≠ 0) (k : ℕ)
    (l : ℚ) :
    ((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C u * X + C l)).map (algebraMap ℚ F) =
      taylor (algebraMap ℚ F (l / u))
        (((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C u * X)).map (algebraMap ℚ F)) := by
  rw [taylor_apply, ← map_X (algebraMap ℚ F), ← map_C, ← Polynomial.map_add, ← Polynomial.map_comp,
    comp_assoc]
  congr 2
  simp only [mul_comp, C_comp, X_comp, mul_add, ← C_mul, mul_div_cancel₀ l hu]

/-- **The polynomial parts of Yu's auxiliary functions are linearly independent.** Over a field of
characteristic zero and for `u ≠ 0`, the polynomials `Δ(u X + λ₋₁; L + 1) ^ (λ₀ + 1)` with
`0 ≤ λ₋₁ ≤ L` and `λ₀ : ℕ` are linearly independent. -/
theorem linearIndependent_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow {u : ℚ} (hu : u ≠ 0)
    (L : ℕ) :
    LinearIndependent F fun x : Fin (L + 1) × ℕ ↦
      (((Ring.multichoose (X + 1 : ℚ[X]) (L + 1)).comp (C u * X + C (x.1 : ℚ))).map
        (algebraMap ℚ F)) ^ (x.2 + 1) := by
  simp_rw [map_multichoose_X_add_one_comp_C_mul_X_add_C_eq_taylor (F := F) hu]
  refine linearIndependent_taylor_pow (g := ((Ring.multichoose (X + 1 : ℚ[X]) (L + 1)).comp
    (C u * X)).map (algebraMap ℚ F)) (a := fun i : Fin (L + 1) ↦ algebraMap ℚ F ((i : ℚ) / u))
    (fun i j hij ↦ ?_) ?_
  · have := (algebraMap ℚ F).injective hij
    rw [div_left_inj₀ hu, Nat.cast_inj] at this
    exact Fin.ext this
  · rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, natDegree_comp,
      natDegree_multichoose_X_add_one, natDegree_C_mul_X _ hu, Fintype.card_fin, mul_one]

/-- The Hasse derivatives of Yu's polynomial part `Δ(u X + l; k) ^ e` at `s` are `u ^ t` times those
of `Δ(X; k) ^ e` at `u s + l`. -/
private theorem eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow (u l : ℚ)
    (k e t : ℕ) (s : F) :
    (hasseDeriv t ((((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C u * X + C l)).map
      (algebraMap ℚ F)) ^ e)).eval s =
      algebraMap ℚ F u ^ t * aeval (algebraMap ℚ F u * s + algebraMap ℚ F l)
        (hasseDeriv t (Ring.multichoose (X + 1 : ℚ[X]) k ^ e)) := by
  rw [Polynomial.map_comp, ← pow_comp, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
    map_C, eval_hasseDeriv_comp_C_mul_X_add_C, ← Polynomial.map_pow, hasseDeriv_map, eval_map,
    aeval_def]

/-- Yu's polynomial part `Δ(u X + l; L + 1) ^ (e + 1)` has degree at most `(L + 1) (E + 1)` when
`e ≤ E`. -/
private theorem natDegree_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow_le {u : ℚ} (hu : u ≠ 0)
    {L e E : ℕ} (l : ℚ) (he : e ≤ E) :
    ((((Ring.multichoose (X + 1 : ℚ[X]) (L + 1)).comp (C u * X + C l)).map
      (algebraMap ℚ F)) ^ (e + 1)).natDegree ≤ (L + 1) * (E + 1) := by
  refine natDegree_pow_le.trans ?_
  rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, natDegree_comp,
    natDegree_multichoose_X_add_one, natDegree_add_C, natDegree_C_mul_X _ hu, mul_one, mul_comm]
  gcongr

/-- **The coefficients of a vanishing combination of Yu's polynomial parts, grouped.** Let `F` be
a field of characteristic zero, `u ≠ 0` rational, and `S ⊆ F` a finite set with
`(L₋₁ + 1) (L₀ + 1) < T · #S`. Let `a_i ∈ F`, `m_i ≤ L₋₁` and `1 ≤ e_i ≤ L₀ + 1` for `i ∈ t`. If

`∑_{i ∈ t} a_i (D^τ Δ(X; L₋₁ + 1) ^ e_i)(u s + m_i) = 0`

for every `s ∈ S` and every order `τ < T`, where `D^τ` is the `τ`-th Hasse derivative, then for
every `i₀ ∈ t` the coefficients `a_i` with `(m_i, e_i) = (m_{i₀}, e_{i₀})` sum to zero.

Several indices may share the same polynomial part; in Yu's auxiliary function they
differ by the algebraic factor `ξ_d` of the coefficient, or by the exponents of the exponential
factor. When `i ↦ (m_i, e_i)` is injective on `t`, every `a_i` vanishes. -/
theorem sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_eq_zero
    {κ : Type*} {u : ℚ} (hu : u ≠ 0) {L₁ L₀ T : ℕ} {S : Finset F}
    (hST : (L₁ + 1) * (L₀ + 1) < T * #S) {t : Finset κ} {a : κ → F} {m e : κ → ℕ}
    (hm : ∀ i ∈ t, m i ≤ L₁) (he : ∀ i ∈ t, 1 ≤ e i ∧ e i ≤ L₀ + 1)
    (h : ∀ s ∈ S, ∀ τ < T, ∑ i ∈ t, a i * aeval (algebraMap ℚ F u * s + m i)
      (hasseDeriv τ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) = 0)
    {i₀ : κ} (hi₀ : i₀ ∈ t) : ∑ i ∈ t with m i = m i₀ ∧ e i = e i₀, a i = 0 := by
  classical
  set P : ℕ → ℕ → F[X] := fun l₁ l₀ ↦ (((Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1)).comp
    (C u * X + C (l₁ : ℚ))).map (algebraMap ℚ F)) ^ (l₀ + 1)
  -- the polynomial part `(λ₋₁, λ₀) = (m_i, e_i - 1)` of the index `i`
  set g : κ → ℕ × ℕ := fun i ↦ (m i, e i - 1)
  have hg : ∀ i ∈ t, g i ∈ range (L₁ + 1) ×ˢ range (L₀ + 1) := fun i hi ↦ by
    have := hm i hi
    have := he i hi
    simp only [g, mem_product, mem_range]
    omega
  set Q := ∑ i ∈ t, a i • P (g i).1 (g i).2 with hQ_def
  -- `Q` has degree at most `(L₁ + 1) (L₀ + 1)`
  have hdeg : Q.natDegree ≤ (L₁ + 1) * (L₀ + 1) :=
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_smul_le _ _).trans <|
      natDegree_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow_le hu _ <|
        Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (hg i hi)).2)
  -- and too many zeros, so it vanishes
  have hQ : Q = 0 := by
    by_contra hQ
    refine (hdeg.trans_lt hST).not_ge
      (mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero hQ fun s hs τ hτ ↦ ?_)
    simp only [Q, map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul]
    rw [sum_congr rfl fun i hi ↦ by
      rw [eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow, map_natCast,
        Nat.sub_add_cancel (he i hi).1, mul_left_comm], ← mul_sum, h s hs τ hτ, mul_zero]
  -- the coefficients of `Q`, grouped by polynomial part
  have hsum : ∑ x : Fin (L₁ + 1) × Fin (L₀ + 1),
      (∑ i ∈ t with g i = ((x.1 : ℕ), (x.2 : ℕ)), a i) • P x.1 x.2 = 0 := by
    rw [Fintype.sum_prod_type' (f := fun (x₁ : Fin (L₁ + 1)) (x₂ : Fin (L₀ + 1)) ↦
      (∑ i ∈ t with g i = ((x₁ : ℕ), (x₂ : ℕ)), a i) • P x₁ x₂), ← hQ,
      hQ_def, ← sum_fiberwise_of_maps_to hg,
      sum_product]
    refine (Fin.sum_univ_eq_sum_range (fun l₁ ↦ ∑ x₂ : Fin (L₀ + 1),
      (∑ i ∈ t with g i = (l₁, (x₂ : ℕ)), a i) • P l₁ x₂) _).trans
        (sum_congr rfl fun l₁ _ ↦ ?_)
    refine (Fin.sum_univ_eq_sum_range (fun l₀ ↦
      (∑ i ∈ t with g i = (l₁, l₀), a i) • P l₁ l₀) _).trans (sum_congr rfl fun l₀ _ ↦ ?_)
    rw [sum_smul]
    exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]
  -- so they vanish, by linear independence
  have hli :=
    (linearIndependent_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow (F := F) hu L₁).comp
      (fun x : Fin (L₁ + 1) × Fin (L₀ + 1) ↦ (x.1, (x.2 : ℕ)))
      (fun x y hxy ↦ Prod.ext (Prod.ext_iff.1 hxy).1 (Fin.ext (Prod.ext_iff.1 hxy).2))
  have hc := Fintype.linearIndependent_iff.1 hli _ hsum
    (⟨m i₀, by have := hm i₀ hi₀; omega⟩, ⟨e i₀ - 1, by have := he i₀ hi₀; omega⟩)
  refine (sum_congr (filter_congr fun i hi ↦ ?_) fun _ _ ↦ rfl).trans hc
  simp only [g, Prod.mk.injEq]
  have := he i hi
  have := he i₀ hi₀
  omega

/-- **Yu's polynomial parts admit no nontrivial vanishing combination.** Let `F` be a field of
characteristic zero, `u ≠ 0` rational, and `S ⊆ F` a finite set with
`(L₋₁ + 1) (L₀ + 1) < T · #S`. If the combination

`Q(z) = ∑_{λ₋₁ ≤ L₋₁} ∑_{λ₀ ≤ L₀} c(λ₋₁, λ₀) Δ(u z + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)`

has all Hasse derivatives of order `t < T` vanishing at every point of `S`, then every coefficient
`c(λ₋₁, λ₀)` with `λ₋₁ ≤ L₋₁` and `λ₀ ≤ L₀` vanishes. This is the case of
`TauCeti.Yu.sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_eq_zero`
in which the coefficients are indexed by their polynomial parts. -/
theorem
  eq_zero_of_forall_sum_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow_eq_zero
    {u : ℚ} (hu : u ≠ 0) {L₁ L₀ T : ℕ} {S : Finset F} (hST : (L₁ + 1) * (L₀ + 1) < T * #S)
    {c : ℕ → ℕ → F}
    (h : ∀ s ∈ S, ∀ t < T, ∑ l₁ ∈ range (L₁ + 1), ∑ l₀ ∈ range (L₀ + 1), c l₁ l₀ *
      (hasseDeriv t ((((Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1)).comp
        (C u * X + C (l₁ : ℚ))).map (algebraMap ℚ F)) ^ (l₀ + 1))).eval s = 0)
    {l₁ l₀ : ℕ} (hl₁ : l₁ ≤ L₁) (hl₀ : l₀ ≤ L₀) : c l₁ l₀ = 0 := by
  have hl : (l₁, l₀) ∈ range (L₁ + 1) ×ˢ range (L₀ + 1) := by
    simp only [mem_product, mem_range]
    omega
  have h' := sum_filter_eq_zero_of_forall_sum_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_eq_zero
    hu hST (a := fun x ↦ c x.1 x.2) (m := Prod.fst) (e := fun x ↦ x.2 + 1)
    (fun x hx ↦ Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hx).1))
    (fun x hx ↦ ⟨Nat.le_add_left 1 x.2, Nat.succ_le_succ (Nat.lt_succ_iff.1
      (mem_range.1 (mem_product.1 hx).2))⟩) (fun s hs τ hτ ↦ ?_) hl
  · rwa [sum_eq_single_of_mem (l₁, l₀) (mem_filter.2 ⟨hl, rfl, rfl⟩) fun x hx hne ↦
      absurd (Prod.ext (mem_filter.1 hx).2.1 (Nat.succ_injective (mem_filter.1 hx).2.2)) hne] at h'
  have hu' : algebraMap ℚ F u ^ τ ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hu)
  refine (mul_eq_zero.1 ?_).resolve_left hu'
  rw [← h s hs τ hτ, mul_sum, sum_product]
  refine sum_congr rfl fun l₁ _ ↦ sum_congr rfl fun l₀ _ ↦ ?_
  rw [eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow, map_natCast]
  ring

end TauCeti.Yu
