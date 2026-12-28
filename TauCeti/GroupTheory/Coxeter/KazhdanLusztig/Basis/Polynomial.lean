/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Basis.Basic
public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.PPolynomial
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# The coordinates of the Kazhdan–Lusztig basis

Let `cs : CoxeterSystem M W` be a Coxeter system and let `H` be its Hecke algebra over
`ℤ[v, v⁻¹]` with the normalized quadratic relation `T_s ^ 2 = (v - v⁻¹) T_s + 1`. This file
identifies the coordinates of the Kazhdan–Lusztig basis element `C_w`
(`CoxeterSystem.kazhdanLusztigBasis`) in the standard basis `T_x` with the Kazhdan–Lusztig
polynomials `P(x, w)` (`CoxeterSystem.pPolynomial`) of the reciprocal characterization:

`C_w = Σ_(x ≤ w) v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2) T_x`.

In the unnormalized standard basis `T'_x = v ^ ℓ(x) T_x`, with `q = v ^ 2`, this is
`C'_w = v ^ (-ℓ(w)) Σ_(x ≤ w) P(x, w)(q) T'_x` in the notation of Kazhdan and Lusztig.

The proof checks that the right-hand side satisfies the conditions
`CoxeterSystem.IsKazhdanLusztigElement` characterizing `C_w`. The degree bound
`2 deg P(x, w) < ℓ(w) - ℓ(x)` puts every coordinate other than the top one into `v⁻¹ ℤ[v⁻¹]`.
Bar invariance is the reciprocal identity `q ^ d P(u, w)(1/q) = Σ_(u ≤ a ≤ w) R(u, a) P(a, w)`
of `TauCeti.PConditions`: after inverting `v`, the coordinate of `bar C` at `T_u` is
`v ^ (ℓ(u) - ℓ(w))` times the right-hand side evaluated at `v ^ 2`, while the inverted coordinate
of `C` at `T_u` is `v ^ (ℓ(u) - ℓ(w))` times the left-hand side evaluated at `v ^ 2`.

## Main results

* `CoxeterSystem.basisTw_repr_kazhdanLusztigBasis`: the coordinate of `C_w` at `T_x` is
  `v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2)`.
* `CoxeterSystem.kazhdanLusztigBasis_eq_sum`: `C_w` as a sum over the Bruhat interval below `w`.
* `CoxeterSystem.coeff_basisTw_repr_kazhdanLusztigBasis`: the coefficient of `q ^ i` in
  `P(x, w)` is the coefficient of `v ^ (ℓ(x) - ℓ(w) + 2 i)` in the coordinate of `C_w` at `T_x`.
* `CoxeterSystem.coeff_neg_one_basisTw_repr_kazhdanLusztigBasis`: `μ(x, w)` is the coefficient of
  `v⁻¹` in the coordinate of `C_w` at `T_x`.

## References

* D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. 53 (1979), 165–184, Theorem 1.1.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), §5.1,
  for the reciprocal characterization of Theorem 5.1.4.
-/

public section

open Polynomial LaurentPolynomial CoxeterMatrix.HeckeAlgebra

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The basis `T_w` of the Hecke algebra over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`. -/
local notation "𝒯" => basisTw (T 1 - T (-1) : ℤ[T;T⁻¹])

/-- The bar involution of the Hecke algebra over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`, over the
inversion `v ↦ v⁻¹`. -/
local notation "barKL" =>
  bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one

variable (cs) in
/-- The Laurent polynomial `v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2)`, the coordinate of `C_w` at
`T_x` (`CoxeterSystem.basisTw_repr_kazhdanLusztigBasis`). -/
private noncomputable def klCoeff (x w : W) : ℤ[T;T⁻¹] :=
  T ((cs.length x : ℤ) - cs.length w) * toLaurent (expand ℤ 2 (cs.pPolynomial x w))

/-- Inverting `v` in `v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2)` gives
`v ^ (ℓ(x) - ℓ(w)) (q ^ d P(x, w)(1/q))(v ^ 2)`, where `d = ℓ(w) - ℓ(x)`. -/
private theorem invert_klCoeff {x w : W} (h : cs.BruhatLE x w) :
    invert (klCoeff cs x w) = T ((cs.length x : ℤ) - cs.length w) *
      toLaurent (expand ℤ 2 (reflect (cs.length w - cs.length x) (cs.pPolynomial x w))) := by
  have hdeg : (cs.pPolynomial x w).natDegree ≤ cs.length w - cs.length x := by
    by_cases hxw : x = w
    · simp [hxw]
    · have := cs.two_mul_natDegree_pPolynomial_lt h hxw
      omega
  rw [klCoeff, map_mul, invert_toLaurent_expand hdeg 2, invert_T, T_pow,
    mul_comm (toLaurent _), ← mul_assoc, ← T_add]
  congr 2
  push_cast [Nat.cast_sub h.length_le]
  ring

variable (cs) in
/-- The coordinates `v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2)` vanish outside the Bruhat interval
below `w`, which is finite. -/
private noncomputable def klFinsupp (w : W) : W →₀ ℤ[T;T⁻¹] :=
  Finsupp.onFinset (cs.interval_finite 1 w).toFinset (klCoeff cs · w) fun x hx ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨cs.one_bruhatLE x, ?_⟩
    by_contra h
    exact hx (by simp [klCoeff, cs.pPolynomial_eq_zero_of_not_bruhatLE h])

/-- The coordinate of `Σ_(x ≤ w) v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2) T_x` at `T_x` is
`v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2)`. -/
private theorem basisTw_repr_symm_klFinsupp (x w : W) :
    (𝒯 cs).repr ((𝒯 cs).repr.symm (klFinsupp cs w)) x = klCoeff cs x w := by
  rw [LinearEquiv.apply_symm_apply, klFinsupp, Finsupp.onFinset_apply]

/-- The sum `Σ_(x ≤ w) v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2) T_x` is fixed by the bar involution: after
inverting `v`, both sides of the reciprocal identity of `P(u, w)` appear as coordinates. -/
private theorem bar_klFinsupp (w : W) :
    barKL ((𝒯 cs).repr.symm (klFinsupp cs w)) = (𝒯 cs).repr.symm (klFinsupp cs w) := by
  classical
  have hrepr := fun x ↦ basisTw_repr_symm_klFinsupp (cs := cs) x w
  refine (𝒯 cs).repr.injective (Finsupp.ext fun u ↦ ?_)
  rw [hrepr]
  by_cases huw : cs.BruhatLE u w
  · apply involutive_invert.injective
    rw [basisTw_repr_bar, LinearEquiv.apply_symm_apply, klFinsupp,
      Finsupp.onFinset_sum _ fun a ↦ by simp, map_sum, invert_klCoeff huw,
      cs.reflect_pPolynomial huw, map_sum, map_sum, Finset.mul_sum]
    symm
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
      (Finset.sum_subset (fun a ha ↦ ?_) (fun a ha hua ↦ ?_))
    · rw [map_mul invert, involutive_invert, invert_signed_rPolynomial, klCoeff,
        show (T ((cs.length u : ℤ) - cs.length w) : ℤ[T;T⁻¹]) =
          T ((cs.length a : ℤ) - cs.length w) * T ((cs.length u : ℤ) - cs.length a) by
            rw [← T_add]; congr 1; ring]
      simp only [map_mul]
      ring
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha ⊢
      exact ⟨cs.one_bruhatLE a, ha.2⟩
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha hua
      have hua' : ¬cs.BruhatLE u a := fun h ↦ hua ⟨h, ha.2⟩
      simp [rPolynomial_eq_zero_iff.mpr hua']
  · rw [basisTw_repr_bar_eq_zero_of_not_bruhatLE (fun z hz ↦ ?_) huw, klCoeff,
      cs.pPolynomial_eq_zero_of_not_bruhatLE huw]
    · simp
    · rw [hrepr, klCoeff, cs.pPolynomial_eq_zero_of_not_bruhatLE hz]
      simp

/-- The sum `Σ_(x ≤ w) v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2) T_x` satisfies the conditions
characterizing the Kazhdan–Lusztig basis element `C_w`. -/
private theorem isKazhdanLusztigElement_klFinsupp (w : W) :
    cs.IsKazhdanLusztigElement w ((𝒯 cs).repr.symm (klFinsupp cs w)) := by
  have hrepr := fun x ↦ basisTw_repr_symm_klFinsupp (cs := cs) x w
  refine ⟨bar_klFinsupp w, ?_, fun x hx ↦ ?_, fun x hx n hn ↦ ?_⟩
  · rw [hrepr, klCoeff, cs.pPolynomial_self]
    simp
  · rw [hrepr, klCoeff, cs.pPolynomial_eq_zero_of_not_bruhatLE hx]
    simp
  · -- Off the diagonal every exponent is at most `ℓ(x) - ℓ(w) + 2 deg P(x, w) < 0`.
    rw [hrepr, klCoeff, mul_comm, coeff_mul_T]
    by_cases hxw : cs.BruhatLE x w
    · have hdeg := cs.two_mul_natDegree_pPolynomial_lt hxw hx
      have hlen := hxw.length_le
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n - ((cs.length x : ℤ) - cs.length w) = k :=
        ⟨(n - ((cs.length x : ℤ) - cs.length w)).toNat, by omega⟩
      rw [hk, coeff_toLaurent_natCast]
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_expand]
      omega
    · simp [cs.pPolynomial_eq_zero_of_not_bruhatLE hxw]

/-- **The coordinates of the Kazhdan–Lusztig basis**: the coordinate of `C_w` at `T_x` is
`v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2)`, where `P(x, w)` is the Kazhdan–Lusztig polynomial. -/
theorem basisTw_repr_kazhdanLusztigBasis (x w : W) :
    (𝒯 cs).repr (cs.kazhdanLusztigBasis w) x =
      T ((cs.length x : ℤ) - cs.length w) * toLaurent (expand ℤ 2 (cs.pPolynomial x w)) := by
  rw [← (isKazhdanLusztigElement_klFinsupp w).eq_kazhdanLusztigBasis,
    basisTw_repr_symm_klFinsupp, klCoeff]

/-- **The Kazhdan–Lusztig basis in the standard basis**:
`C_w = Σ_(x ≤ w) v ^ (ℓ(x) - ℓ(w)) P(x, w)(v ^ 2) T_x`. -/
theorem kazhdanLusztigBasis_eq_sum (w : W) :
    cs.kazhdanLusztigBasis w = ∑ x ∈ (cs.interval_finite 1 w).toFinset,
      (T ((cs.length x : ℤ) - cs.length w) * toLaurent (expand ℤ 2 (cs.pPolynomial x w))) •
        Tw (T 1 - T (-1) : ℤ[T;T⁻¹]) cs x := by
  rw [← (isKazhdanLusztigElement_klFinsupp w).eq_kazhdanLusztigBasis,
    ← (𝒯 cs).linearCombination_repr ((𝒯 cs).repr.symm _), LinearEquiv.apply_symm_apply,
    klFinsupp, Finsupp.linearCombination_onFinset]
  simp [coe_basisTw, klCoeff]

/-- The coefficient of `q ^ i` in the Kazhdan–Lusztig polynomial `P(x, w)` is the coefficient of
`v ^ (ℓ(x) - ℓ(w) + 2 i)` in the coordinate of `C_w` at `T_x`. -/
theorem coeff_basisTw_repr_kazhdanLusztigBasis (x w : W) (i : ℕ) :
    ((𝒯 cs).repr (cs.kazhdanLusztigBasis w) x).coeff
        ((cs.length x : ℤ) - cs.length w + 2 * i) = (cs.pPolynomial x w).coeff i := by
  rw [basisTw_repr_kazhdanLusztigBasis, mul_comm, coeff_mul_T, add_sub_cancel_left,
    show (2 * i : ℤ) = ((2 * i : ℕ) : ℤ) by push_cast; ring, coeff_toLaurent_natCast,
    mul_comm, coeff_expand_mul two_pos]


/-- **`μ` as a coefficient of the Kazhdan–Lusztig basis**: `μ(x, w)` is the coefficient of `v⁻¹`
in the coordinate of `C_w` at `T_x`. -/
theorem coeff_neg_one_basisTw_repr_kazhdanLusztigBasis (x w : W) :
    ((𝒯 cs).repr (cs.kazhdanLusztigBasis w) x).coeff (-1) = cs.kazhdanLusztigMu x w := by
  rw [basisTw_repr_kazhdanLusztigBasis, mul_comm, coeff_mul_T]
  rcases le_or_gt (cs.length w) (cs.length x) with h | h
  · rw [coeff_toLaurent_eq_zero_of_neg _ (by omega),
      kazhdanLusztigMu_of_even (by simp [Nat.sub_eq_zero_of_le h])]
  · rw [show (-1 - ((cs.length x : ℤ) - cs.length w)) =
        ((cs.length w - cs.length x - 1 : ℕ) : ℤ) by omega,
      coeff_toLaurent_natCast, coeff_expand two_pos, kazhdanLusztigMu_def]
    by_cases hd : 2 ∣ cs.length w - cs.length x - 1
    · rw [ite_eq_left hd, ite_eq_left (Nat.odd_iff.mpr (by omega))]
      congr 1
      omega
    · rw [ite_eq_right hd, ite_eq_right fun h' ↦ hd (by have := Nat.odd_iff.mp h'; omega)]

end CoxeterSystem
