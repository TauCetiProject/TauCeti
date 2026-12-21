/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Reciprocity
public import TauCeti.GroupTheory.Coxeter.Hecke.Bar
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The inversion formula for R-polynomials

Over `ℤ[v, v⁻¹]` with `c = v - v⁻¹`, the inversion `v ↦ v⁻¹` sends `c` to `-c`, so it defines
the bar involution `CoxeterMatrix.HeckeAlgebra.bar` of the Hecke algebra. It sends `T_w` to
`T_(w⁻¹)⁻¹`, whose coordinates are signed Laurent monomial multiples of the R-polynomials evaluated
at `v ^ 2` (`CoxeterSystem.basisTw_repr_bar_Tw`):

`bar (T_w) = Σ_u (-1) ^ (ℓ(u) + ℓ(w)) v ^ (ℓ(u) - ℓ(w)) R(u, w)(v ^ 2) T_u`.

Applying the bar map twice gives back `T_w`. Comparing coordinates, and using the reciprocal
symmetry `q ^ d R(1/q) = (-1) ^ d R(q)` to remove the inverted powers of `v`, gives the inversion
formula `Σ_(u ≤ a ≤ v) (-1) ^ (ℓ(a) - ℓ(u)) R(u, a) R(a, v) = δ(u, v)`
(`CoxeterSystem.sum_rPolynomial_mul_rPolynomial`).

At `q = 0` every R-polynomial on a Bruhat interval has constant coefficient
`(-1) ^ (ℓ(v) - ℓ(u))`, so the inversion formula becomes the Eulerian identity
`Σ_(u ≤ a ≤ v) (-1) ^ ℓ(a) = 0` for `u ≠ v` (`CoxeterSystem.sum_neg_one_pow_length_eq_zero`).
For `ℓ(v) = ℓ(u) + 2` it says that exactly two elements lie strictly between `u` and `v`
(`CoxeterSystem.BruhatLE.ncard_middle_eq_two`).
The recursion defining the Möbius function of a locally finite order then shows that the Möbius
function of Bruhat order is `μ(u, v) = (-1) ^ (ℓ(v) - ℓ(u))` for `u ≤ v`
(`CoxeterSystem.mu_eq_neg_one_pow`).

## Main results

* `CoxeterSystem.basisTw_repr_bar_Tw`: the coordinates of `bar (T_w)` are signed Laurent monomial
  multiples of R-polynomials evaluated at `v ^ 2`.
* `CoxeterSystem.basisTw_repr_bar`: the coordinates of the bar image of an arbitrary element.
* `CoxeterSystem.invert_basisTw_repr_bar_Tw`: inverting `v` in a coordinate of `bar (T_w)` removes
  its sign.
* `CoxeterSystem.sum_rPolynomial_mul_rPolynomial`: the inversion formula for R-polynomials.
* `CoxeterSystem.sum_neg_one_pow_length_eq_zero`: nontrivial Bruhat intervals are Eulerian.
* `CoxeterSystem.BruhatLE.ncard_middle_eq_two` and
  `CoxeterSystem.BruhatLE.eq_or_eq_of_length_eq_add_one`: Bruhat intervals of length two are
  diamonds, that is, they have two middle elements and no third one.
* `CoxeterSystem.mu_eq_neg_one_pow`: the Möbius function of Bruhat order.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), §5.1
  for the R-polynomials and their inversion formula, Lemma 2.7.3 for the intervals of length two,
  and Corollaries 2.7.10 (with `J = ∅`) and 2.7.11 for the Eulerian property and the Möbius function
  of Bruhat order.
* D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. 53 (1979), 165–184, §2, for the derivation from the bar involution.
-/

public section

open Polynomial

namespace CoxeterSystem

open CoxeterMatrix.HeckeAlgebra LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **The bar involution in R-polynomials.** Over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`, the
coefficient of `T_u` in `bar (T_w)` is `(-1) ^ (ℓ(u) + ℓ(w)) v ^ (ℓ(u) - ℓ(w)) R(u, w)(v ^ 2)`. -/
theorem basisTw_repr_bar_Tw (u w : W) :
    (basisTw (T 1 - T (-1)) cs).repr
        (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one
          (Tw (T 1 - T (-1)) cs w)) u =
      (-1) ^ (cs.length u + cs.length w) * T ((cs.length u : ℤ) - cs.length w) *
        toLaurent (expand ℤ 2 (rPolynomial cs u w)) := by
  rw [bar_Tw, basisTw_repr_inverse_Tw_inv]

variable (cs) in
/-- The coefficient of `T_x` in `bar (T_y)`, namely
`(-1) ^ (ℓ(x) + ℓ(y)) v ^ (ℓ(x) - ℓ(y)) R(x, y)(v ^ 2)`. -/
private noncomputable def barCoeff (x y : W) : ℤ[T;T⁻¹] :=
  (-1) ^ (cs.length x + cs.length y) * T ((cs.length x : ℤ) - cs.length y) *
    toLaurent (expand ℤ 2 (rPolynomial cs x y))

/-- Inverting `v` in the coordinate of `T_a` in `bar (T_v)` removes its sign and preserves its
Laurent monomial factor, by reciprocal symmetry of the R-polynomial. -/
private theorem invert_barCoeff {a v : W} (h : cs.BruhatLE a v) :
    invert (barCoeff cs a v) =
      T ((cs.length a : ℤ) - cs.length v) * toLaurent (expand ℤ 2 (rPolynomial cs a v)) := by
  have hdeg : (rPolynomial cs a v).natDegree ≤ cs.length v - cs.length a :=
    ((rConditions_rPolynomial cs).natDegree h).le
  rw [barCoeff, map_mul, map_mul, invert_toLaurent_expand hdeg 2, reflect_rPolynomial]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.length_le
  rw [hd, Nat.add_sub_cancel_left]
  generalize cs.length a = k
  have hsign : (-1 : ℤ[T;T⁻¹]) ^ (k + (k + d)) * (-1) ^ d = 1 := by
    rw [TauCeti.neg_one_pow_add_eq_sub (k.le_add_right d), Nat.add_sub_cancel_left,
      TauCeti.neg_one_pow_mul_neg_one_pow]
  have hT : T (-((k : ℤ) - (k + d : ℕ))) * T (-2) ^ d = (T ((k : ℤ) - (k + d : ℕ)) :
      ℤ[T;T⁻¹]) := by
    rw [T_pow, ← T_add]; congr 1; push_cast; ring
  simp only [map_pow, map_neg, map_one, invert_T, map_mul, Nat.cast_ofNat]
  calc _ = ((-1) ^ (k + (k + d)) * (-1) ^ d) * (T (-((k : ℤ) - (k + d : ℕ))) * T (-2) ^ d) *
        toLaurent (expand ℤ 2 (rPolynomial cs a v)) := by ring
    _ = _ := by rw [hsign, hT, one_mul]

/-- Inverting `v` in the coefficient `(-1) ^ (ℓ(u) + ℓ(w)) v ^ (ℓ(u) - ℓ(w)) R(u, w)(v ^ 2)` of
`T_u` in `bar (T_w)` removes its sign, by reciprocal symmetry of the R-polynomial. -/
theorem invert_basisTw_repr_bar_Tw {u w : W} (h : cs.BruhatLE u w) :
    invert ((basisTw (T 1 - T (-1)) cs).repr
        (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one
          (Tw (T 1 - T (-1)) cs w)) u) =
      T ((cs.length u : ℤ) - cs.length w) * toLaurent (expand ℤ 2 (rPolynomial cs u w)) := by
  rw [basisTw_repr_bar_Tw]
  exact invert_barCoeff h

/-- **The bar map in coordinates.** Over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`, the coefficient of
`T_u` in `bar x` is `Σ_a inv(x_a) (-1) ^ (ℓ(u) + ℓ(a)) v ^ (ℓ(u) - ℓ(a)) R(u, a)(v ^ 2)`, where
`x_a` is the coefficient of `T_a` in `x` and `inv` is the inversion `v ↦ v⁻¹`. -/
theorem basisTw_repr_bar (x : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) (u : W) :
    (basisTw (T 1 - T (-1)) cs).repr
        (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) invert_T_one_sub_T_neg_one x) u =
      ((basisTw (T 1 - T (-1)) cs).repr x).sum fun a r ↦ invert r *
        ((-1) ^ (cs.length u + cs.length a) * T ((cs.length u : ℤ) - cs.length a) *
          toLaurent (expand ℤ 2 (rPolynomial cs u a))) := by
  conv_lhs => rw [← (basisTw (T 1 - T (-1)) cs).linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
  simp [Finsupp.sum, coe_basisTw, basisTw_repr_bar_Tw]

/-- The coordinate of `T_u` in `bar (bar (T_v)) = T_v`, as a sum over the Bruhat interval. -/
private theorem sum_invert_barCoeff_mul [DecidableEq W] (u v : W) :
    ∑ a ∈ (cs.interval_finite u v).toFinset, invert (barCoeff cs a v) * barCoeff cs u a =
      if v = u then 1 else 0 := by
  have h := basisTw_repr_bar (cs := cs) (bar (invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])
    invert_T_one_sub_T_neg_one (Tw (T 1 - T (-1)) cs v)) u
  rw [bar_bar _ involutive_invert, ← coe_basisTw, Module.Basis.repr_self_apply, coe_basisTw,
    Finsupp.sum] at h
  rw [h]
  -- The summands vanish off the interval and off the support respectively.
  refine Finset.sum_congr_of_eq_on_inter (fun a _ ha ↦ ?_) (fun a _ ha ↦ ?_) fun a _ _ ↦ ?_
  · rw [Finsupp.notMem_support_iff] at ha
    rw [basisTw_repr_bar_Tw] at ha
    simp [barCoeff, ha]
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and_or] at ha
    rw [basisTw_repr_bar_Tw]
    rcases ha with ha | ha <;> simp [rPolynomial_eq_zero_iff.mpr ha]
  · simp only [basisTw_repr_bar_Tw, barCoeff]

variable [DecidableEq W] in
/-- **The inversion formula for R-polynomials**:
`Σ_(u ≤ a ≤ v) (-1) ^ (ℓ(a) - ℓ(u)) R(u, a) R(a, v) = δ(u, v)`. It is the coefficient form of the
involutivity of the bar map of the Hecke algebra. -/
theorem sum_rPolynomial_mul_rPolynomial (u v : W) :
    ∑ a ∈ (cs.interval_finite u v).toFinset,
        (-1 : ℤ[X]) ^ (cs.length a - cs.length u) * rPolynomial cs u a * rPolynomial cs a v =
      if u = v then 1 else 0 := by
  have h := sum_invert_barCoeff_mul (cs := cs) u v
  -- On the interval, each term is `v ^ (ℓ(u) - ℓ(v))` times a term of the inversion formula.
  have hterm : ∀ a ∈ (cs.interval_finite u v).toFinset,
      invert (barCoeff cs a v) * barCoeff cs u a = T ((cs.length u : ℤ) - cs.length v) *
        toLaurent (expand ℤ 2 ((-1 : ℤ[X]) ^ (cs.length a - cs.length u) * rPolynomial cs u a *
          rPolynomial cs a v)) := fun a ha ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
    rw [invert_barCoeff ha.2, barCoeff, TauCeti.neg_one_pow_add_eq_sub ha.1.length_le]
    have hT : T ((cs.length a : ℤ) - cs.length v) * T ((cs.length u : ℤ) - cs.length a) =
        (T ((cs.length u : ℤ) - cs.length v) : ℤ[T;T⁻¹]) := by
      rw [← T_add, sub_add_sub_cancel']
    simp only [map_mul, map_pow, map_neg, map_one, ← hT]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← map_sum] at h
  -- Cancel the power of `v` and the substitution `q ↦ v ^ 2`.
  apply (toLaurent_injective.comp (expand_injective two_pos))
  by_cases huv : u = v
  · subst huv
    simpa using h
  · simp only [Ne.symm huv, ↓reduceIte] at h
    simpa [huv] using (LaurentPolynomial.isUnit_T _).mul_right_eq_zero.mp h

/-- **Bruhat intervals are Eulerian**: on a Bruhat interval with distinct endpoints there are as
many elements of even length as of odd length. -/
theorem sum_neg_one_pow_length_eq_zero {u v : W} (huv : u ≠ v) :
    ∑ a ∈ (cs.interval_finite u v).toFinset, (-1 : ℤ) ^ cs.length a = 0 := by
  classical
  have h := congrArg (eval 0) (sum_rPolynomial_mul_rPolynomial (cs := cs) u v)
  simp only [huv, ↓reduceIte, eval_finsetSum, eval_mul, eval_pow, eval_neg, eval_one,
    eval_zero, ← coeff_zero_eq_eval_zero] at h
  have hterm : ∀ a ∈ (cs.interval_finite u v).toFinset,
      (-1 : ℤ) ^ (cs.length a - cs.length u) * (rPolynomial cs u a).coeff 0 *
          (rPolynomial cs a v).coeff 0 = (-1) ^ cs.length v * (-1) ^ cs.length a := by
    intro a ha
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
    rw [(rConditions_rPolynomial cs).coeff_zero ha.1, (rConditions_rPolynomial cs).coeff_zero ha.2]
    rw [TauCeti.neg_one_pow_mul_neg_one_pow, one_mul, ← pow_add, add_comm,
      TauCeti.neg_one_pow_add_eq_sub ha.2.length_le]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h
  exact neg_one_pow_mul_eq_zero_iff.mp h

/-- The alternating sum of the numbers of elements at each rank, measured from the lower
endpoint of a nontrivial Bruhat interval, vanishes. -/
theorem sum_neg_one_pow_length_sub_eq_zero {u v : W} (hne : u ≠ v) :
    ∑ a ∈ (cs.interval_finite u v).toFinset,
      (-1 : ℤ) ^ (cs.length a - cs.length u) = 0 := by
  classical
  rw [← mul_zero ((-1 : ℤ) ^ cs.length u),
    ← cs.sum_neg_one_pow_length_eq_zero hne, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
  rw [← pow_add, TauCeti.neg_one_pow_add_eq_sub ha.1.length_le]

variable [DecidableEq W] in
/-- Removing the lower endpoint from the shifted alternating sum of a nontrivial Bruhat
interval gives minus one. -/
theorem sum_neg_one_pow_length_sub_erase_eq_neg_one {u v : W}
    (huv : cs.BruhatLE u v) (hne : u ≠ v) :
    ∑ a ∈ (cs.interval_finite u v).toFinset.erase u,
      (-1 : ℤ) ^ (cs.length a - cs.length u) = -1 := by
  rw [Finset.sum_erase_eq_sub (cs.left_mem_interval_toFinset huv),
    cs.sum_neg_one_pow_length_sub_eq_zero hne, Nat.sub_self, pow_zero, zero_sub]

/-- **Bruhat intervals of length two are diamonds.** If `u ≤ w` and `ℓ(w) = ℓ(u) + 2`, then exactly
two elements `v` with `u ≤ v ≤ w` have length `ℓ(u) + 1`. -/
theorem BruhatLE.ncard_middle_eq_two {u w : W} (h : cs.BruhatLE u w)
    (hlen : cs.length w = cs.length u + 2) :
    {v | cs.BruhatLE u v ∧ cs.BruhatLE v w ∧ cs.length v = cs.length u + 1}.ncard = 2 := by
  classical
  have hne : u ≠ w := by rintro rfl; omega
  have hset : {v | cs.BruhatLE u v ∧ cs.BruhatLE v w ∧ cs.length v = cs.length u + 1} =
      (((cs.interval_finite u w).toFinset.erase u).erase w : Finset W) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_erase, Set.Finite.coe_toFinset, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨huv, hvw, hv⟩
      exact ⟨⟨⟨huv, hvw⟩, by rintro rfl; omega⟩, by rintro rfl; omega⟩
    · rintro ⟨⟨⟨huv, hvw⟩, hvu⟩, hv⟩
      have := huv.length_lt_of_ne (Ne.symm hvu)
      have := hvw.length_lt_of_ne hv
      exact ⟨huv, hvw, by omega⟩
  -- The top contributes `1` to the Eulerian identity and every middle element contributes `-1`.
  have hmid : ∀ v ∈ ((cs.interval_finite u w).toFinset.erase u).erase w,
      (-1 : ℤ) ^ (cs.length v - cs.length u) = -1 := fun v hv ↦ by
    have hv' : v ∈ {v | cs.BruhatLE u v ∧ cs.BruhatLE v w ∧ cs.length v = cs.length u + 1} :=
      hset ▸ Finset.mem_coe.mpr hv
    rw [hv'.2.2, Nat.add_sub_cancel_left, pow_one]
  have hw : w ∈ (cs.interval_finite u w).toFinset.erase u := by
    simp [hne.symm, h, cs.bruhatLE_refl w]
  have hsum := cs.sum_neg_one_pow_length_sub_erase_eq_neg_one h hne
  rw [← Finset.add_sum_erase _ _ hw, Finset.sum_congr rfl hmid, hlen, Nat.add_sub_cancel_left,
    Finset.sum_const, neg_one_sq, nsmul_eq_mul, mul_neg_one] at hsum
  rw [hset, Set.ncard_coe_finset]
  omega

/-- **A Bruhat interval of length two has no third middle element.** Suppose that
`ℓ(w) = ℓ(u) + 2`, and that `a ≠ b` lie between `u` and `w` and have length `ℓ(u) + 1`. Then every
`c` between `u` and `w` of length `ℓ(u) + 1` is equal to `a` or to `b`. -/
theorem BruhatLE.eq_or_eq_of_length_eq_add_one {u w a b c : W} (hua : cs.BruhatLE u a)
    (haw : cs.BruhatLE a w) (ha : cs.length a = cs.length u + 1) (hub : cs.BruhatLE u b)
    (hbw : cs.BruhatLE b w) (hb : cs.length b = cs.length u + 1) (huc : cs.BruhatLE u c)
    (hcw : cs.BruhatLE c w) (hc : cs.length c = cs.length u + 1)
    (hw : cs.length w = cs.length u + 2) (hab : a ≠ b) : c = a ∨ c = b := by
  have htwo := (hua.trans haw).ncard_middle_eq_two hw
  by_contra! hcab
  exact absurd htwo ((Set.two_lt_ncard_iff
    (Set.finite_of_ncard_ne_zero (htwo.trans_ne two_ne_zero))).mpr ⟨a, b, c, ⟨hua, haw, ha⟩,
      ⟨hub, hbw, hb⟩, ⟨huc, hcw, hc⟩, hab, hcab.1.symm, hcab.2.symm⟩).ne'

variable [DecidableEq W] in
/-- The Möbius function of Bruhat order with integer coefficients. -/
private theorem mu_int_eq_neg_one_pow {u v : W} (huv : cs.BruhatLE u v) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    IncidenceAlgebra.mu ℤ u v = (-1) ^ (cs.length v - cs.length u) := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  induction h : cs.length v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    subst h
    rw [IncidenceAlgebra.mu_apply]
    split_ifs with huv'
    · simp [huv']
    · have hmu : ∀ x ∈ Finset.Ico u v, IncidenceAlgebra.mu ℤ u x =
          (-1) ^ cs.length u * (-1) ^ cs.length x := fun x hx ↦ by
        obtain ⟨hux, hxv⟩ := Finset.mem_Ico.mp hx
        rw [cs.bruhatPartialOrder_le] at hux
        rw [ih _ ((cs.bruhatPartialOrder_lt.mp hxv).1.length_lt_of_ne (ne_of_lt hxv)) hux rfl,
          ← pow_add, TauCeti.neg_one_pow_add_eq_sub hux.length_le]
      have heuler := sum_neg_one_pow_length_eq_zero (cs := cs) huv'
      rw [← cs.bruhatLocallyFiniteOrder_Icc, ← Finset.add_sum_Ico_eq_sum_Icc
        (by rwa [cs.bruhatPartialOrder_le]), add_eq_zero_iff_eq_neg'] at heuler
      rw [Finset.sum_congr rfl hmu, ← Finset.mul_sum, heuler]
      rw [mul_neg, neg_neg, ← pow_add, TauCeti.neg_one_pow_add_eq_sub huv.length_le]

variable [DecidableEq W] in
/-- **The Möbius function of Bruhat order**: `μ(u, v) = (-1) ^ (ℓ(v) - ℓ(u))` for `u ≤ v`, with
coefficients in any ring. -/
theorem mu_eq_neg_one_pow {R : Type*} [Ring R] {u v : W} (huv : cs.BruhatLE u v) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    IncidenceAlgebra.mu R u v = (-1) ^ (cs.length v - cs.length u) := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [← IncidenceAlgebra.map_mu (Int.castRingHom R) (map_one _), mu_int_eq_neg_one_pow huv]
  simp

end CoxeterSystem
