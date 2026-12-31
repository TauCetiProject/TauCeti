/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.IntegralForm.StringIdeal
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Polynomial.Laurent.NegativePart
import TauCeti.LinearAlgebra.BilinearForm.BarInvariant
import TauCeti.QuantumGroups.HalfAlgebra.PowerNorm
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.LaurentPolynomial

/-!
# Almost orthonormal bases of the string ideals

Let `f` be Lusztig's half algebra over a field `K`, with Lusztig's form, and let `f_A` be its
integral form over `A = ℤ[v, v⁻¹]`. Let `w` be a valuation of `K` with `w v > 1`, for instance the
valuation at `v = ∞` of `K = ℚ(v)`. Call a subset of `f_A` almost orthonormal if its elements have
norm congruent to `1` and are pairwise orthogonal, modulo elements of value less than `1`.

Fix a simple root `i`, and let `Rᵢ` be the right skew derivative at `θᵢ`. This file constructs
almost orthonormal bases, fixed by the bar map, of the homogeneous parts of the string ideals
`∑_{m ≥ n} f_A θᵢ^(m)`. The input is an almost orthonormal spanning set `S m` of the kernel of `Rᵢ`
in `f_A`, in each degree `ν - m αᵢ` with `n ≤ m ≤ νᵢ`, whose elements are fixed by the bar map
modulo `∑_{k ≥ 1} f_A θᵢ^(k)`.

The products `s θᵢ^(m)` with `s ∈ S m` are an almost orthonormal basis of the part of degree `ν` of
the ideal, and the bar map is unitriangular in it for the order by `m`. The basis
`Module.Basis.barInvariant` of vectors fixed by the bar map is then almost orthonormal too.

This is a step in the construction, by induction on the degree, of bases of `f_A` in finite type
that are canonical up to signs. It does not use Kashiwara's global bases, and no comparison with
them is made here.

## Main definitions

* `TauCeti.IsHalfStringLayer`: the conditions on `S m`.

## Main results

* `TauCeti.linearIndependent_of_valuation_lusztigHalfPairing`: almost orthonormal families in `f_A`
  are linearly independent over `A`.
* `TauCeti.exists_span_range_eq_of_halfDividedBar_sub_mem`: if the bar map is unitriangular in an
  almost orthonormal family, then the span of the family has an almost orthonormal basis of elements
  fixed by the bar map.
* `TauCeti.exists_span_eq_halfStringIdeal`: the construction.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 14 and §24.2.
-/

public section

open Finset LaurentPolynomial _root_.Submodule

namespace TauCeti

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {K Γ₀ : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]
  [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation K Γ₀}

local notation "v" => laurentParameter K
local notation "H" => Half (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "form" => CartanDatum.lusztigHalfPairing D (laurentParameter K)

/-- If `ℤ[v, v⁻¹]` embeds in `K`, then a family in the integral half that is almost orthonormal for
Lusztig's form is linearly independent over `ℤ[v, v⁻¹]`. -/
theorem linearIndependent_of_valuation_lusztigHalfPairing [FaithfulSMul ℤ[T;T⁻¹] K] {κ : Type*}
    [DecidableEq κ] {b : κ → halfDividedForm D K}
    (hb : ∀ k l, w (D.lusztigHalfPairing (laurentParameter K) (b k) (b l) -
      if k = l then 1 else 0) < 1) : LinearIndependent ℤ[T;T⁻¹] b :=
  .of_comp (halfDividedForm D K).val.toLinearMap <|
    (LinearMap.BilinForm.linearIndependent_of_valuation_apply_sub_lt_one
      (b := fun k ↦ (b k : H)) hb).restrict_scalars' ℤ[T;T⁻¹]

variable (w) {τ : K →+* K} (hτ : τ (laurentParameter K) = (laurentParameter K)⁻¹)

/-- A set `S` of elements of degree `ν` of the integral half that spans the kernel of the right skew
derivative `Rᵢ` in this degree over `ℤ[v, v⁻¹]`, is almost orthonormal for Lusztig's form and the
valuation `w`, and is fixed by the bar map modulo `∑_{m ≥ 1} f_A θᵢ^(m)`. -/
structure IsHalfStringLayer (i : ι) (ν : ι →₀ ℕ) (S : Set (halfDividedForm D K)) : Prop where
  /-- The elements of `S` have degree `ν`. -/
  mem_halfDividedPiece : ∀ s ∈ S, s ∈ halfDividedPiece D K ν
  /-- The elements of `S` are in the kernel of `Rᵢ`. -/
  halfRemoveRight_eq_zero : ∀ s ∈ S, halfRemoveRight _ _ i (s : H) = 0
  /-- The set `S` spans the kernel of `Rᵢ` in degree `ν`. -/
  mem_span : ∀ x ∈ halfDividedPiece D K ν, halfRemoveRight _ _ i (x : H) = 0 → x ∈ span ℤ[T;T⁻¹] S
  /-- The norms of the elements of `S` are congruent to `1`. -/
  valuation_sub_one_lt_one : ∀ s ∈ S, w (form s s - 1) < 1
  /-- Distinct elements of `S` are orthogonal modulo elements of value less than `1`. -/
  valuation_lt_one : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → w (form s t) < 1
  /-- The elements of `S` are fixed by the bar map modulo `∑_{m ≥ 1} f_A θᵢ^(m)`. -/
  halfDividedBar_sub_mem : ∀ s ∈ S, halfDividedBar D hτ s - s ∈ halfStringIdeal D K i 1

variable {w hτ}

/-- The norms of the divided powers of the generators are congruent to `1`. -/
private theorem valuation_prod_sub_one_lt_one (hv : 1 < w v) {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    w ((∏ t ∈ range n, (1 - ((v ^ d) ^ (2 * (t + 1)))⁻¹)⁻¹) - 1) < 1 := by
  refine prod_induction _ (fun x ↦ w (x - 1) < 1) (fun _ _ ↦ w.map_mul_sub_one_lt_one) (by simp)
    fun t _ ↦ w.map_inv_sub_one_lt_one ?_
  rw [sub_sub_cancel_left, Valuation.map_neg, map_inv₀, ← pow_mul, map_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hv (by positivity))

/-- The part of degree `ν` of `∑_{m ≥ n} f_A θᵢ^(m)` is spanned by the products `s θᵢ^(m)` with
`s ∈ S m` and `n ≤ m ≤ νᵢ`. -/
private theorem mem_span_mul_halfDividedGenerator {i : ι} {ν : ι →₀ ℕ} {n : ℕ}
    {S : ℕ → Set (halfDividedForm D K)}
    (hS : ∀ m, n ≤ m → m ≤ ν i → IsHalfStringLayer w hτ i (ν - Finsupp.single i m) (S m))
    {x : halfDividedForm D K} (hx : x ∈ halfStringIdeal D K i n) (hν : x ∈ halfDividedPiece D K ν) :
    x ∈ span ℤ[T;T⁻¹] {y | ∃ m, n ≤ m ∧ m ≤ ν i ∧ ∃ s ∈ S m,
      s * halfDividedGenerator D K i m = y} := by
  obtain ⟨s, hs, hsν, hsupp, rfl⟩ :=
    exists_sum_mul_halfDividedGenerator_eq_of_mem_halfDividedPiece hx hν
  refine sum_mem fun m hm ↦ ?_
  obtain ⟨hnm, hmν⟩ := hsupp m hm
  have h := mem_map_of_mem (f := LinearMap.mulRight ℤ[T;T⁻¹] (halfDividedGenerator D K i m))
    ((hS m hnm hmν).mem_span _ (hsν m) (hs m))
  rw [map_span, LinearMap.mulRight_apply] at h
  refine span_mono ?_ h
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨m, hnm, hmν, y, hy, (LinearMap.mulRight_apply ..).symm⟩

/-- The products `s θᵢ^(m)`, with `s` in a string layer, are almost orthonormal. -/
private theorem valuation_lusztigHalfPairing_mul_sub_lt_one [DecidableEq (halfDividedForm D K)]
    (hv : 1 < w v) {i : ι} {μ μ' : ι →₀ ℕ} {m k : ℕ} {S : ℕ → Set (halfDividedForm D K)}
    (hm : IsHalfStringLayer w hτ i μ (S m)) (hk : IsHalfStringLayer w hτ i μ' (S k))
    {s t : halfDividedForm D K} (hs : s ∈ S m) (ht : t ∈ S k) :
    w (form ((s * halfDividedGenerator D K i m : halfDividedForm D K) : H)
      ((t * halfDividedGenerator D K i k : halfDividedForm D K) : H) -
        if m = k ∧ s = t then 1 else 0) < 1 := by
  simp only [Subalgebra.coe_mul, coe_halfDividedGenerator]
  rw [D.lusztigHalfPairing_mul_quantumDividedPower (laurentParameter_ne_zero K)
    (mem_halfRemoveRightKer.2 (hm.halfRemoveRight_eq_zero s hs))
    (mem_halfRemoveRightKer.2 (hk.halfRemoveRight_eq_zero t ht))]
  have hnorm := valuation_prod_sub_one_lt_one hv (D.symmetrizer_pos i).ne' k
  by_cases hmk : m = k
  · subst hmk
    by_cases hst : s = t
    · subst hst
      simpa using w.map_mul_sub_one_lt_one hnorm (hm.valuation_sub_one_lt_one s hs)
    · rw [ite_eq_left rfl, ite_eq_right fun h ↦ hst h.2, sub_zero, map_mul,
        w.map_eq_one_of_sub_one_lt_one hnorm, one_mul]
      exact hm.valuation_lt_one s hs t ht hst
  · simp [hmk]

variable (hτ) in
/-- Let `ℤ[v, v⁻¹]` embed in `K`, and let `w v > 1`. If the bar map is unitriangular in an almost
orthonormal family `b` of the integral half, then the span of `b` over `ℤ[v, v⁻¹]` is also the span
of an almost orthonormal family of elements fixed by the bar map. -/
theorem exists_span_range_eq_of_halfDividedBar_sub_mem [FaithfulSMul ℤ[T;T⁻¹] K]
    (hv : 1 < w (laurentParameter K)) {κ : Type*} [DecidableEq κ] {b : κ → halfDividedForm D K}
    (hb : ∀ k l, w (D.lusztigHalfPairing (laurentParameter K) (b k) (b l) -
      if k = l then 1 else 0) < 1) (r : κ → ℕ)
    (htri : ∀ k, halfDividedBar D hτ (b k) - b k ∈ span ℤ[T;T⁻¹] (b '' {l | r l < r k})) :
    ∃ c : κ → halfDividedForm D K,
      span ℤ[T;T⁻¹] (Set.range c) = span ℤ[T;T⁻¹] (Set.range b) ∧
      (∀ k, halfDividedBar D hτ (c k) = c k) ∧
      ∀ k l, w (D.lusztigHalfPairing (laurentParameter K) (c k) (c l) -
        if k = l then 1 else 0) < 1 := by
  have hN (s : ℤ[T;T⁻¹]) (hs : invert s = -s) : ∃ p ∈ negativePart ℤ, p - invert p = s :=
    (existsUnique_mem_negativePart_sub_invert_eq (IsRegular.of_ne_zero two_ne_zero) hs).exists
  have hNv (p : ℤ[T;T⁻¹]) (hp : p ∈ negativePart ℤ) : w (algebraMap _ K p) < 1 :=
    valuation_algebraMap_lt_one_of_one_lt
      (fun a ↦ by rw [eq_intCast, map_intCast]; exact w.map_intCast_le_one a)
      (by rwa [← laurentParameter_def]) (mem_negativePart.1 hp)
  obtain ⟨c, hcb, hc, hcc⟩ := (linearIndependent_of_valuation_lusztigHalfPairing hb)
    |>.exists_map_eq_self_and_valuation_apply_sub_lt_one (β := halfDividedBarₛₗ D hτ)
      (halfDividedForm D K).val.toLinearMap r
      (fun k ↦ by rw [halfDividedBarₛₗ_apply]; exact htri k)
      (fun k ↦ by simp only [halfDividedBarₛₗ_apply, halfDividedBar_halfDividedBar])
      hN hNv hb
  exact ⟨c, hcb, fun k ↦ by rw [← halfDividedBarₛₗ_apply, hc], hcc⟩

/-- **Bases of the string ideals.** Let `ℤ[v, v⁻¹]` embed in `K`, and let `w v > 1`. Suppose that
for every `m` with `n ≤ m ≤ νᵢ` the set `S m` spans the kernel of `Rᵢ` in degree `ν - m αᵢ` of the
integral half, is almost orthonormal, and is fixed by the bar map modulo `∑_{k ≥ 1} f_A θᵢ^(k)`.
Then the part of degree `ν` of the ideal `∑_{m ≥ n} f_A θᵢ^(m)` is spanned over `ℤ[v, v⁻¹]` by an
almost orthonormal set of elements fixed by the bar map. By
`TauCeti.linearIndependent_of_valuation_lusztigHalfPairing` this set is a basis. -/
theorem exists_span_eq_halfStringIdeal [FaithfulSMul ℤ[T;T⁻¹] K] (hv : 1 < w (laurentParameter K))
    {i : ι} {ν : ι →₀ ℕ} {n : ℕ} {S : ℕ → Set (halfDividedForm D K)}
    (hS : ∀ m, n ≤ m → m ≤ ν i → IsHalfStringLayer w hτ i (ν - Finsupp.single i m) (S m)) :
    ∃ C : Set (halfDividedForm D K),
      span ℤ[T;T⁻¹] C =
        (halfStringIdeal D K i n).restrictScalars ℤ[T;T⁻¹] ⊓ halfDividedPiece D K ν ∧
      (∀ c ∈ C, halfDividedBar D hτ c = c) ∧
      (∀ c ∈ C, w (D.lusztigHalfPairing (laurentParameter K) c c - 1) < 1) ∧
      ∀ c ∈ C, ∀ d ∈ C, c ≠ d → w (D.lusztigHalfPairing (laurentParameter K) c d) < 1 := by
  classical
  -- The products `s θᵢ^(m)`, indexed by the pairs `(m, s)`.
  let J := {p : ℕ × halfDividedForm D K // n ≤ p.1 ∧ p.1 ≤ ν i ∧ p.2 ∈ S p.1}
  have hJ (p : J) := hS p.val.1 p.property.1 p.property.2.1
  let b (p : J) : halfDividedForm D K := p.val.2 * halfDividedGenerator D K i p.val.1
  have hgram (p q : J) : w (form (b p) (b q) - if p = q then 1 else 0) < 1 := by
    have h : p = q ↔ p.val.1 = q.val.1 ∧ p.val.2 = q.val.2 := by rw [Subtype.ext_iff, Prod.ext_iff]
    simp only [h]
    convert valuation_lusztigHalfPairing_mul_sub_lt_one hv (hJ p) (hJ q) p.property.2.2
      q.property.2.2
  -- The products with `m ≥ k` span the elements of degree `ν` in the ideal for `k`.
  have hspan (k : ℕ) (hk : n ≤ k) (x : halfDividedForm D K) (hx : x ∈ halfStringIdeal D K i k)
      (hν : x ∈ halfDividedPiece D K ν) : x ∈ span ℤ[T;T⁻¹] (b '' {p | k ≤ p.val.1}) := by
    refine span_mono ?_ (mem_span_mul_halfDividedGenerator
      (fun m hm hmν ↦ hS m (hk.trans hm) hmν) hx hν)
    rintro _ ⟨m, hm, hmν, s, hs, rfl⟩
    exact ⟨⟨(m, s), hk.trans hm, hmν, hs⟩, hm, rfl⟩
  have hbν (p : J) : b p ∈ halfDividedPiece D K ν := by
    have h := SetLike.mul_mem_graded ((hJ p).mem_halfDividedPiece _ p.property.2.2)
      (halfDividedGenerator_mem_halfDividedPiece D K i p.val.1)
    rwa [Finsupp.smul_single_one,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 p.property.2.1)] at h
  -- The bar map is unitriangular in `b`, for the order by `νᵢ - m`.
  have htri (p : J) : halfDividedBar D hτ (b p) - b p ∈
      span ℤ[T;T⁻¹] (b '' {q | ν i - q.val.1 < ν i - p.val.1}) := by
    refine span_mono (Set.image_mono (s := {q | p.val.1 + 1 ≤ q.val.1}) fun q hq ↦ ?_)
      (hspan (p.val.1 + 1) (p.property.1.trans (Nat.le_succ _)) _ ?_
        (sub_mem ((halfDividedBar_mem_halfDividedPiece_iff hτ).2 (hbν p)) (hbν p)))
    · have := q.property.2.1
      simp only [Set.mem_ofPred_eq] at hq ⊢
      omega
    · have h := mul_halfDividedGenerator_mem_halfStringIdeal
        ((hJ p).halfDividedBar_sub_mem _ p.property.2.2) p.val.1
      rw [sub_mul, add_comm 1] at h
      simpa only [b, map_mul, halfDividedBar_halfDividedGenerator] using h
  obtain ⟨c, hcb, hc, hcc⟩ := exists_span_range_eq_of_halfDividedBar_sub_mem hτ hv hgram _ htri
  refine ⟨Set.range c, hcb.trans (le_antisymm (span_le.2 ?_) fun x hx ↦ ?_), ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨Ideal.mul_mem_left _ _
      (halfDividedGenerator_mem_halfStringIdeal D K i p.property.1), hbν p⟩
  · exact span_mono (Set.image_subset_range _ _) (hspan n le_rfl x hx.1 hx.2)
  · exact Set.forall_mem_range.2 hc
  · exact Set.forall_mem_range.2 fun p ↦ by simpa using hcc p p
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    simpa [show p ≠ q from fun h ↦ hpq (h ▸ rfl)] using hcc p q

end TauCeti
