/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.UnitaryStar
public import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Ring.Units
import TauCeti.Algebra.TypeAHeckeAlgebra.BalancedProjection.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Symmetrizer
import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.RootOfUnity
import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.SineFactor
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.StarAlgebra.GNS.Basic

/-!
# Positive Markov traces at unit-circle parameters: necessity

Let `q` be a complex number of modulus one with `Q = q ^ 2 ≠ ±1`, and give the infinite type-A
Hecke algebra over `ℂ` the unit-circle involution, for which the generators are unitary. This file
proves the necessity half of Wenzl's classification: if the Ocneanu trace with parameter `z` is
positive, then its projection parameter `η = (z + q⁻¹) / (q + q⁻¹)` is `0` or `1`, or
`Q = exp (± 2 π i / l)` for some `l ≥ 3` and `η` is one of the discrete values `a_k(Q)`,
`1 ≤ k ≤ l - 1` (`TauCeti.wenzlParam`).

The values `η = 0, 1` are the sign and the index character, which are positive at every unitary
parameter. So the classification is complete at every `Q ≠ ±1` that is not `exp (± 2 π i / l)` with
`l ≥ 4`, in particular at the other primitive roots of unity and at the `Q` of infinite order: there
the two characters are the only positive Markov traces. The positivity of the traces with
`η = a_k(Q)`, `2 ≤ k ≤ l - 2`, at `Q = exp (± 2 π i / l)` is not proved here.

## The argument

Write `Q = exp (± 2 φ i)` with `0 < φ < π / 2` and let `l ≥ 3` be the least integer with `π ≤ l φ`.
Up to a positive scalar the values of the trace on `star x * x`, for `x` the index symmetrizer on
`n` strands, are the products over `k < n` of

`sin ((k + 1) φ) * (2 * cos φ * sin (k φ) * η - sin ((k - 1) φ))`.

* If `l φ = π`, then `Q = exp (± 2 π i / l)` and the symmetrizer on `l` strands is a null vector,
  so the product of the second factors over `k < l` vanishes, and `η = a_(-k)(Q) = a_(l - k)(Q)`.
* If `l φ > π` and `l ≥ 4`, the same products for `η` and, by the complement automorphism, for
  `1 - η` are nonnegative. As `sin (l φ) < 0`, this leaves only `η = 0, 1`.
* If `l φ > π` and `l = 3`, this proof instead uses `(q + q⁻¹) ^ 2 < 1` and the fact that the
  difference `d` of the first two eigenprojections satisfies `d ^ 3 = (1 - τ) d` with
  `τ = (q + q⁻¹)⁻² > 1`. A positive trace then vanishes on `d ^ 2`, which forces `η = η ^ 2`.

## Main results

* `UnitCircle.eq_zero_or_eq_one_or_exists_wenzlParam_of_ocneanuTrace_nonneg`: the necessity half
  of Wenzl's classification at unit-circle parameters.
* `UnitCircle.exists_wenzlParam_of_ocneanuTrace_nonneg`: when `Q` is a primitive `l`-th root of
  unity with `l ≥ 3`, the projection parameter of a positive trace is one of the values `a_k(Q)`.
* `UnitCircle.ocneanuTrace_complement_nonneg_iff`: positivity is equivalent at the two
  complementary parameters for the unit-circle involution.
* `UnitCircle.ocneanuTrace_star_mul_self_nonneg_of_eq_q_or_eq_neg_inv`: the traces with `z = q` and
  `z = -q⁻¹` are positive at every unitary parameter.
* `UnitCircle.ocneanuTrace_nonneg_iff_of_forall_ne`: if `Q ≠ ±1` is not `exp (± 2 π i / l)` for an
  `l ≥ 4`, the positive Markov traces are exactly those with `η = 0` or `η = 1`.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Theorem 3.6(b) and Proposition 2.9.
-/

public section

open Finset

namespace TauCeti.InfiniteTypeAHeckeAlgebra.UnitCircle

/-! ### Positivity of the scalar and complementary traces -/

/-- The Ocneanu traces with parameters `z = q` and `z = -q⁻¹`, the index and the sign character,
are positive for the unit-circle involution. -/
theorem ocneanuTrace_star_mul_self_nonneg_of_eq_q_or_eq_neg_inv {R : Type*} [CommRing R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] {q : Rˣ} [Fact ((q : R) ∈ unitary R)] {z : R}
    (hz : z = q ∨ z = -↑q⁻¹) (x : InfiniteTypeAHeckeAlgebra R q) :
    0 ≤ ocneanuTrace R q z (star x * x) := by
  rcases hz with rfl | rfl
  · rw [ocneanuTrace_eq_indexCharacter, AlgHom.toLinearMap_apply, map_mul, indexCharacter_star]
    exact star_mul_self_nonneg _
  · rw [ocneanuTrace_eq_signCharacter, AlgHom.toLinearMap_apply, map_mul, signCharacter_star]
    exact star_mul_self_nonneg _

private theorem ocneanuTrace_complement_nonneg {R : Type*} [CommRing R]
    [PartialOrder R] [StarRing R] {q : Rˣ} [Fact ((q : R) ∈ unitary R)] {z : R}
    (h : ∀ x : InfiniteTypeAHeckeAlgebra R q, 0 ≤ ocneanuTrace R q z (star x * x))
    (x : InfiniteTypeAHeckeAlgebra R q) :
    0 ≤ ocneanuTrace R q ((q : R) - ↑q⁻¹ - z) (star x * x) := by
  rw [← (isMarkovTrace_ocneanuTrace z).comp_complementEquiv.eq_ocneanuTrace,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, complementEquiv_star]
  exact h _

/-- The Ocneanu traces at complementary parameters `z` and `q - q⁻¹ - z` are positive
simultaneously for the unit-circle involution. -/
theorem ocneanuTrace_complement_nonneg_iff {R : Type*} [CommRing R]
    [PartialOrder R] [StarRing R] {q : Rˣ} [Fact ((q : R) ∈ unitary R)] {z : R} :
    (∀ x : InfiniteTypeAHeckeAlgebra R q,
      0 ≤ ocneanuTrace R q ((q : R) - ↑q⁻¹ - z) (star x * x)) ↔
      (∀ x : InfiniteTypeAHeckeAlgebra R q, 0 ≤ ocneanuTrace R q z (star x * x)) :=
  ⟨fun h ↦ by simpa only [sub_sub_cancel] using ocneanuTrace_complement_nonneg h,
    ocneanuTrace_complement_nonneg⟩

/-! ### Necessity -/

section Necessity

open scoped ComplexOrder

variable {q : ℂˣ} [hq : Fact ((q : ℂ) ∈ unitary ℂ)] {z : ℂ}

/-- If `0 < (q + q⁻¹) ^ 2 ≤ 1`, a positive Ocneanu trace is the index or the sign character. The
difference `d` of the first two eigenprojections satisfies `d ^ 3 = (1 - τ) • d` with
`τ = (q + q⁻¹)⁻² ≥ 1`, so a positive trace vanishes on `d ^ 4` and hence on `d ^ 2`. -/
private theorem eq_q_or_eq_neg_inv_of_sq_le_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (hr : ((q : ℂ) + ↑q⁻¹) ^ 2 = r)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    z = q ∨ z = -↑q⁻¹ := by
  have hτ : ((r⁻¹ : ℝ) : ℂ) * ((q : ℂ) + ↑q⁻¹) ^ 2 = 1 := by
    rw [hr, ← Complex.ofReal_mul, inv_mul_cancel₀ hr₀.ne', Complex.ofReal_one]
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ) * ((q : ℂ) + ↑q⁻¹)
  set d : InfiniteTypeAHeckeAlgebra ℂ q := c • (T q 0 - T q 1)
  have hc₀ : c ≠ 0 := left_ne_zero_of_mul (b := (q : ℂ) + ↑q⁻¹) <| by
    rw [mul_assoc, ← sq, hτ]
    exact one_ne_zero
  have hstar : star (q : ℂ) = ↑q⁻¹ := Units.mem_unitary_iff_star_eq_inv.1 hq.out
  have hc : star c = c := by
    simp only [c, star_mul', star_add, hstar, Units.star_inv_eq_of_mem_unitary hq.out,
      Complex.star_def, Complex.conj_ofReal]
    ring
  have hd : star d = d := by
    simp only [d, star_smul, hc, star_sub, star_T, val_inv_unitT, sub_sub_sub_cancel_right]
  have hd₃ : d ^ 3 = (1 - ((r⁻¹ : ℝ) : ℂ)) • d := by
    have he := congrArg (BalancedProjectionAlgebra.heckeEquiv q hτ)
      (BalancedProjectionAlgebra.e_sub_e_succ_pow_three (τ := ((r⁻¹ : ℝ) : ℂ)) 0)
    simpa only [map_pow, map_sub, map_smul, BalancedProjectionAlgebra.heckeEquiv_e, ← smul_sub,
      add_sub_add_right_eq_sub, zero_add] using he
  have h₂ : 0 ≤ ocneanuTrace ℂ q z (d ^ 2) := by simpa only [hd, ← sq] using h d
  have h₄ : ocneanuTrace ℂ q z (star (d ^ 2) * d ^ 2) =
      (1 - ((r⁻¹ : ℝ) : ℂ)) * ocneanuTrace ℂ q z (d ^ 2) := by
    have hpow : star (d ^ 2) * d ^ 2 = d ^ 3 * d := by
      rw [star_pow, hd, ← pow_add, ← pow_succ]
    rw [hpow, hd₃, smul_mul_assoc, ← sq, map_smul, smul_eq_mul]
  have h₄' : ocneanuTrace ℂ q z (star (d ^ 2) * d ^ 2) = 0 := by
    refine le_antisymm ?_ (h _)
    rw [h₄]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ h₂
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_zero, Complex.real_le_real]
    exact sub_nonpos.2 ((one_le_inv₀ hr₀).2 hr₁)
  let τ : StarPositiveFunctional (InfiniteTypeAHeckeAlgebra ℂ q) := ⟨ocneanuTrace ℂ q z, h⟩
  have hd₂ : ocneanuTrace ℂ q z (d ^ 2) = 0 := by
    simpa only [τ, StarPositiveFunctional.mk_apply, star_one, one_mul] using
      (τ.apply_star_mul_self_eq_zero_iff _).mp h₄' 1
  rw [smul_pow, map_smul, ocneanuTrace_T_sub_T_sq _ zero_ne_one, smul_eq_mul] at hd₂
  have hz : (z - q) * (z + ↑q⁻¹) = 0 := by simpa [hc₀] using hd₂
  exact (mul_eq_zero.1 hz).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

/-- The products of sines attached to a positive trace with real projection parameter. -/
private theorem prod_sinFactor_nonneg {θ φ x : ℝ} (hθ : θ = φ ∨ θ = -φ)
    (hQ : (q : ℂ) ^ 2 = Complex.exp (2 * Complex.I * θ))
    (hx : 1 + (q : ℂ) * z = (1 + (q : ℂ) ^ 2) * x)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) (n : ℕ) :
    0 ≤ ∏ k ∈ range n, Real.sin ((k + 1 : ℕ) * φ) * sinFactor φ x k := by
  -- The products do not depend on the sign of the angle.
  have heven (k : ℕ) : Real.sin ((k + 1 : ℕ) * θ) * sinFactor θ x k =
      Real.sin ((k + 1 : ℕ) * φ) * sinFactor φ x k := by
    rcases hθ with rfl | rfl
    · rfl
    · simp only [sinFactor_def, mul_neg, Real.sin_neg, Real.cos_neg]
      ring
  have hP := mul_nonneg (prod_star_mul_nonneg_of_ocneanuTrace_nonneg h n)
    (Complex.zero_le_real.2 (pow_nonneg (mul_self_nonneg (Real.sin θ)) n))
  rw [hQ] at hP hx
  have hpow : (((Real.sin θ * Real.sin θ) ^ n : ℝ) : ℂ) =
      ∏ _k ∈ range n, (Complex.sin θ * Complex.sin θ) := by simp
  rw [hpow, ← prod_mul_distrib,
    prod_congr rfl fun k _ ↦ star_geom_sum_mul_one_add_mul_sin_mul_sin θ x hx k,
    ← Complex.ofReal_prod, Complex.zero_le_real] at hP
  simpa only [heven] using hP

/-- The projection parameter of a positive trace is real. -/
private theorem exists_eq_ofReal_of_ocneanuTrace_nonneg (hQ : 1 + (q : ℂ) ^ 2 ≠ 0) {η : ℂ}
    (hη : 1 + (q : ℂ) * z = (1 + (q : ℂ) ^ 2) * η)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    ∃ x : ℝ, η = x := by
  have h2 := prod_star_mul_nonneg_of_ocneanuTrace_nonneg h 2
  simp only [prod_range_succ, prod_range_zero, sum_range_succ, sum_range_zero, zero_add, pow_zero,
    pow_one, star_one, mul_zero, add_zero, one_mul, mul_one, hη] at h2
  have hpos : 0 < star (1 + (q : ℂ) ^ 2) * (1 + (q : ℂ) ^ 2) :=
    (star_mul_self_nonneg _).lt_of_ne' (mul_ne_zero (star_ne_zero.2 hQ) hQ)
  rw [← mul_assoc] at h2
  have h0 : 0 ≤ η := le_of_mul_le_mul_left (by rwa [mul_zero]) hpos
  exact ⟨η.re, Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 h0).2.symm)⟩

/-- If `Q = q ^ 2` is a primitive `l`-th root of unity with `l ≥ 3`, a positive Ocneanu trace
has projection parameter `a_k(Q)` for some `1 ≤ k ≤ l - 1`. -/
theorem exists_wenzlParam_of_ocneanuTrace_nonneg {l : ℕ} (hl : 3 ≤ l)
    (hprim : IsPrimitiveRoot ((q : ℂ) ^ 2) l)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ l - 1 ∧
      (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = wenzlParam (k : ℤ) ((q : ℂ) ^ 2) := by
  have hQ₁ := hprim.ne_one (by omega : 1 < l)
  have hQ : 1 + (q : ℂ) ^ 2 ≠ 0 := by
    intro hz
    have hneg : (q : ℂ) ^ 2 = -1 := eq_neg_of_add_eq_zero_right hz
    exact hprim.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega) (by rw [hneg]; norm_num)
  have hpow := hprim.pow_eq_one
  have hsum := hprim.geom_sum_eq_zero (by omega : 1 < l)
  obtain ⟨k, hkl, hk⟩ := exists_one_add_mul_eq_zero_of_ocneanuTrace_nonneg h (by omega) hsum
  obtain ⟨hk₀, hk⟩ := eq_wenzlParam_neg_of_one_add_mul_sum_eq_zero hQ
    ((div_eq_iff hQ).mp (q.add_val_inv_div_add_val_inv z).symm |>.trans (mul_comm _ _)) hk
  refine ⟨l - k, by omega, by omega, hk.trans ?_⟩
  rw [Nat.cast_sub hkl.le, sub_eq_neg_add, wenzlParam_add_of_pow_eq_one hQ₁ hpow]

/-- **Necessity in Wenzl's classification of the positive Markov traces at unit-circle
parameters** (Wenzl, Theorem 3.6(b), with Proposition 2.9 for the other unit-circle parameters).
Let `|q| = 1` with `Q = q ^ 2 ≠ ±1`, and give the infinite type-A Hecke algebra over `ℂ` the
involution sending every generator to its inverse and conjugating scalars. If the Ocneanu trace
with parameter `z` is positive, `0 ≤ τ (x* x)` for every `x`, then its projection parameter
`η = (z + q⁻¹) / (q + q⁻¹)` is `0` or `1`, or `Q = exp (± 2 π i / l)` for some `l ≥ 3` and
`η = a_k(Q)` for some `1 ≤ k ≤ l - 1`. -/
theorem eq_zero_or_eq_one_or_exists_wenzlParam_of_ocneanuTrace_nonneg
    (hQ₁ : (q : ℂ) ^ 2 ≠ 1) (hQ₂ : (q : ℂ) ^ 2 ≠ -1)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = 0 ∨ (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = 1 ∨
      ∃ l : ℕ, 3 ≤ l ∧ ((q : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / l) ∨
          (q : ℂ) ^ 2 = Complex.exp (-(2 * Real.pi * Complex.I / l))) ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ l - 1 ∧
          (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = wenzlParam (k : ℤ) ((q : ℂ) ^ 2) := by
  have hQ : 1 + (q : ℂ) ^ 2 ≠ 0 := fun h0 ↦ hQ₂ (eq_neg_of_add_eq_zero_right h0)
  have hη := ((div_eq_iff hQ).mp (q.add_val_inv_div_add_val_inv z).symm).trans (mul_comm _ _)
  obtain ⟨x, hx⟩ := exists_eq_ofReal_of_ocneanuTrace_nonneg hQ hη h
  obtain ⟨φ, θ, hφ₀, hφ, hθ, hexp⟩ := Complex.exists_eq_exp_two_mul_I_of_norm_eq_one
    (by rw [norm_pow, CStarRing.norm_of_mem_unitary hq.out, one_pow]) hQ₁ hQ₂
  obtain ⟨l, hl, hπl, hlπ, hpos⟩ := exists_nat_mul_ge_pi hφ₀ hφ
  have hl₀ : (l : ℝ) ≠ 0 := by positivity
  rcases hπl.eq_or_lt with hlφ | hlφ
  · -- `Q = exp (± 2 π i / l)`.
    right; right
    obtain rfl : φ = Real.pi / l := by rw [eq_div_iff hl₀, mul_comm, hlφ]
    have hQl : (q : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / l) ∨
        (q : ℂ) ^ 2 = Complex.exp (-(2 * Real.pi * Complex.I / l)) := by
      rw [hexp]
      refine hθ.imp ?_ ?_ <;> rintro rfl <;> congr 1 <;> push_cast <;> ring
    have hprim : IsPrimitiveRoot ((q : ℂ) ^ 2) l := by
      have hroot := Complex.isPrimitiveRoot_exp l (by omega)
      rcases hQl with he | he
      · simpa only [he] using hroot
      · simpa only [he, Complex.exp_neg] using hroot.inv
    exact ⟨l, hl, hQl, exists_wenzlParam_of_ocneanuTrace_nonneg hl hprim h⟩
  · -- `Q` is not one of these roots of unity, and `sin (l φ) < 0`.
    have hneg := sin_neg_of_pi_lt_of_lt_two_pi hlφ (by linarith)
    have hd : (q : ℂ) + ↑q⁻¹ ≠ 0 :=
      right_ne_zero_of_mul (q.val_mul_val_add_val_inv.symm ▸ hQ)
    rw [← or_assoc]
    left
    obtain rfl | hl : l = 3 ∨ 4 ≤ l := by omega
    · -- `π / 3 < φ < π / 2`, so `(q + q⁻¹) ^ 2 = (2 cos φ) ^ 2 ≤ 1`.
      have hcos₀ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ⟩
      have hcos : Real.cos φ ≤ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        push_cast at hlφ
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
      have hsq : ((q : ℂ) + ↑q⁻¹) ^ 2 = (((2 * Real.cos φ) ^ 2 : ℝ) : ℂ) := by
        rw [add_inv_sq_eq_of_sq_eq_exp_two_mul_I hexp]
        rcases hθ with rfl | rfl <;> simp
      rcases eq_q_or_eq_neg_inv_of_sq_le_one (by positivity)
        (pow_le_one₀ (by positivity) (by linarith)) hsq h with rfl | rfl
      · exact .inr (div_self hd)
      · exact .inl (by rw [neg_add_cancel, zero_div])
    · rw [hx, Complex.ofReal_eq_zero, Complex.ofReal_eq_one]
      refine eq_zero_or_eq_one_of_prod_sinFactor_nonneg hl hpos hneg
        (prod_sinFactor_nonneg hθ hexp (by rw [hη, hx]) h)
        (prod_sinFactor_nonneg hθ hexp ?_ (ocneanuTrace_complement_nonneg_iff.mpr h))
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hx]
      linear_combination -hη - q.mul_inv

/-- **Positive Markov traces away from the roots `exp (± 2 π i / l)`, `l ≥ 4`.** Let `|q| = 1` with
`Q = q ^ 2 ≠ ±1`, and suppose that `Q` is not `exp (± 2 π i / l)` for any `l ≥ 4`. For the
unit-circle involution the Ocneanu trace with parameter `z` is positive exactly when its
projection parameter `η = (z + q⁻¹) / (q + q⁻¹)` is `0` or `1`, that is, when it is the sign or the
index character. -/
theorem ocneanuTrace_nonneg_iff_of_forall_ne (hQ₁ : (q : ℂ) ^ 2 ≠ 1) (hQ₂ : (q : ℂ) ^ 2 ≠ -1)
    (hQ : ∀ l : ℕ, 4 ≤ l → (q : ℂ) ^ 2 ≠ Complex.exp (2 * Real.pi * Complex.I / l) ∧
      (q : ℂ) ^ 2 ≠ Complex.exp (-(2 * Real.pi * Complex.I / l))) :
    (∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) ↔
      (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = 0 ∨ (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = 1 := by
  have hd : (q : ℂ) + ↑q⁻¹ ≠ 0 := right_ne_zero_of_mul (q.val_mul_val_add_val_inv.symm ▸
    fun h0 ↦ hQ₂ (eq_neg_of_add_eq_zero_right h0))
  refine ⟨fun h ↦ ?_, fun h ↦ ocneanuTrace_star_mul_self_nonneg_of_eq_q_or_eq_neg_inv ?_⟩
  · obtain h | h | ⟨l, hl, hQl, k, hk, hkl, h⟩ :=
      eq_zero_or_eq_one_or_exists_wenzlParam_of_ocneanuTrace_nonneg hQ₁ hQ₂ h
    · exact .inl h
    · exact .inr h
    · -- Only `l = 3` is left, where `a_1(Q) = 1` and `a_2(Q) = 0`.
      obtain rfl : l = 3 := by
        by_contra hl3
        exact hQl.elim (hQ l (by omega)).1 (hQ l (by omega)).2
      have hmem := (wenzlParam_exp_two_pi_mul_I_div_mem_pair_iff (l := 3) (k := k) le_rfl
        (by omega) (by omega)).2 (by omega)
      rw [h]
      rcases hQl with hQl | hQl
      · rwa [hQl]
      · rwa [hQl, wenzlParam_exp_neg]
  · rw [div_eq_zero_iff, or_iff_left hd, div_eq_one_iff_eq hd, add_left_inj] at h
    exact h.symm.imp_right eq_neg_of_add_eq_zero_left

end Necessity

end TauCeti.InfiniteTypeAHeckeAlgebra.UnitCircle
