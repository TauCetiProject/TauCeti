/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.DividedPower

/-!
# Products of divided powers in the modified form

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra, `U_R` the specialization of Lusztig's integral form,
and `⨁_μ U_R 1_μ` its modified form. This file computes the product of `u 1_λ` and `u' 1_κ` for
homogeneous `u'`: it is `(u u') 1_κ` if `u'` maps weight `κ` to weight `λ`, and `0` otherwise. With
the commutation formulas in `U_R` this gives the relations between the divided powers. In these,
`Eᵢ^(a) 1_λ Fⱼ^(b)` is the product of `Eᵢ^(a) 1_λ` and `Fⱼ^(b) 1_(λ+bαⱼ)`, the only summand of the
right factor that `1_λ` does not annihilate.
* `Eᵢ^(n) 1_λ = 1_(λ+nαᵢ) Eᵢ^(n) 1_λ` and `Fᵢ^(n) 1_λ = 1_(λ-nαᵢ) Fᵢ^(n) 1_λ`;
* `Eᵢ^(a) 1_λ Fⱼ^(b) = Fⱼ^(b) 1_(λ+aαᵢ+bαⱼ) Eᵢ^(a)` for `i ≠ j`;
* `Eᵢ^(a) 1_λ Fᵢ^(b) = ∑_t [⟨λ, hᵢ⟩ + a + b choose t] Fᵢ^(b-t) 1_(λ+(a+b-t)αᵢ) Eᵢ^(a-t)`;
* `Fᵢ^(a) 1_λ Eᵢ^(b) = ∑_t [-⟨λ, hᵢ⟩ + a + b choose t] Eᵢ^(b-t) 1_(λ-(a+b-t)αᵢ) Fᵢ^(a-t)`.

The coefficients are the images in `R` of the signed Gaussian binomials in `vᵢ = v^(dᵢ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.smul_idem_mul_smul_idem`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.smul_idem_mul_smul_idem_of_ne`: the products of
  the `u 1_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.idem_mul_specializedDividedE_smul_idem`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.idem_mul_specializedDividedF_smul_idem`: the
  left weights of `Eᵢ^(n) 1_λ` and `Fᵢ^(n) 1_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.dividedE_idem_mul_dividedF_idem_of_ne`: the
  relation for `i ≠ j`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.dividedE_idem_mul_dividedF_idem`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.dividedF_idem_mul_dividedE_idem`: the two
  commutation formulas for `i = j`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §23.1.
-/

public section

open LaurentPolynomial Finset

namespace TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-! ### Products of the `u 1_μ` -/

variable (D R) in
/-- `1_μ` is a vector of weight `μ` for the action of `U_R` on the modified form. -/
theorem idem_mem_toralWeightSpace (μ : X) :
    idem D R μ ∈ toralWeightSpace D R (ModifiedForm D R) μ :=
  (isWeightGrading_grading D R).piece_le μ (idem_mem_grading μ)

/-- If `u` has degree `ν`, then `u 1_μ` has left weight `μ + ν`. -/
theorem smul_idem_mem_grading {u : IntegralFormBaseChange D R} {ν : X}
    (hu : u ∈ (specializedGrading D R).piece ν) (μ : X) :
    u • idem D R μ ∈ (grading D R).piece (μ + ν) :=
  add_comm ν μ ▸ (isWeightGrading_grading D R).smul_mem hu (idem_mem_grading μ)

/-- `(u 1_μ) x = u x` if `x` has left weight `μ`. -/
theorem smul_idem_mul_of_mem_grading (u : IntegralFormBaseChange D R) {μ : X}
    {x : ModifiedForm D R} (hx : x ∈ (grading D R).piece μ) : (u • idem D R μ) * x = u • x := by
  rw [smul_mul_assoc, mem_grading_piece_iff_idem_mul.1 hx]

/-- **The product of the modified form on homogeneous elements.** If `u'` has degree `ν`, then
`(u 1_(κ+ν)) (u' 1_κ) = (u u') 1_κ`. -/
theorem smul_idem_mul_smul_idem (u : IntegralFormBaseChange D R) {u' : IntegralFormBaseChange D R}
    {ν : X} (hu' : u' ∈ (specializedGrading D R).piece ν) (κ : X) :
    (u • idem D R (κ + ν)) * (u' • idem D R κ) = (u * u') • idem D R κ := by
  rw [smul_idem_mul_of_mem_grading u (smul_idem_mem_grading hu' κ), mul_smul]

/-- If `u'` has degree `ν` and `μ ≠ κ + ν`, then `(u 1_μ) (u' 1_κ) = 0`. -/
theorem smul_idem_mul_smul_idem_of_ne (u : IntegralFormBaseChange D R)
    {u' : IntegralFormBaseChange D R} {ν : X} (hu' : u' ∈ (specializedGrading D R).piece ν)
    {μ κ : X} (h : μ ≠ κ + ν) : (u • idem D R μ) * (u' • idem D R κ) = 0 := by
  rw [← mem_grading_piece_iff_idem_mul.1 (smul_idem_mem_grading hu' κ), smul_mul_assoc,
    ← mul_assoc, idem_mul_idem_of_ne h, zero_mul, smul_zero]

/-! ### Divided powers -/

theorem specializedDividedE_smul_idem_mem_grading (i : ι) (n : ℕ) (μ : X) :
    specializedDividedE D R i n • idem D R μ ∈ (grading D R).piece (μ + n • D.root i) :=
  smul_idem_mem_grading (specializedDividedE_mem_specializedGrading i n) μ

theorem specializedDividedF_smul_idem_mem_grading (i : ι) (n : ℕ) (μ : X) :
    specializedDividedF D R i n • idem D R μ ∈ (grading D R).piece (μ - n • D.root i) :=
  sub_eq_add_neg μ (n • D.root i) ▸
    smul_idem_mem_grading (specializedDividedF_mem_specializedGrading i n) μ

/-- `1_(μ+nαᵢ) Eᵢ^(n) 1_μ = Eᵢ^(n) 1_μ`. -/
@[simp]
theorem idem_mul_specializedDividedE_smul_idem (i : ι) (n : ℕ) (μ : X) :
    idem D R (μ + n • D.root i) * (specializedDividedE D R i n • idem D R μ) =
      specializedDividedE D R i n • idem D R μ :=
  mem_grading_piece_iff_idem_mul.1 (specializedDividedE_smul_idem_mem_grading i n μ)

/-- `1_(μ-nαᵢ) Fᵢ^(n) 1_μ = Fᵢ^(n) 1_μ`. -/
@[simp]
theorem idem_mul_specializedDividedF_smul_idem (i : ι) (n : ℕ) (μ : X) :
    idem D R (μ - n • D.root i) * (specializedDividedF D R i n • idem D R μ) =
      specializedDividedF D R i n • idem D R μ :=
  mem_grading_piece_iff_idem_mul.1 (specializedDividedF_smul_idem_mem_grading i n μ)

/-- For `i ≠ j`, `Eᵢ^(a) 1_μ Fⱼ^(b) = Fⱼ^(b) 1_(μ+aαᵢ+bαⱼ) Eᵢ^(a)`, as an equality of elements of
`U_R 1_(μ+bαⱼ)`. Since `μ` is arbitrary, this is also the relation for the products
`Fⱼ^(b) 1_μ Eᵢ^(a)`. -/
theorem dividedE_idem_mul_dividedF_idem_of_ne {i j : ι} (hij : i ≠ j) (a b : ℕ)
    (μ : X) :
    (specializedDividedE D R i a • idem D R μ) *
        (specializedDividedF D R j b • idem D R (μ + b • D.root j)) =
      (specializedDividedF D R j b • idem D R (μ + a • D.root i + b • D.root j)) *
        (specializedDividedE D R i a • idem D R (μ + b • D.root j)) := by
  have hF := specializedDividedF_smul_idem_mem_grading (D := D) (R := R) j b (μ + b • D.root j)
  have hE := specializedDividedE_smul_idem_mem_grading (D := D) (R := R) i a (μ + b • D.root j)
  rw [add_sub_cancel_right] at hF
  rw [add_right_comm] at hE
  rw [smul_idem_mul_of_mem_grading _ hF, smul_idem_mul_of_mem_grading _ hE, ← mul_smul, ← mul_smul,
    (commute_specializedDividedE_specializedDividedF hij a b).eq]

/-- **Commutation of divided powers in the modified form.**
`Eᵢ^(a) 1_μ Fᵢ^(b) = ∑_{t ≤ min a b} [⟨μ, hᵢ⟩ + a + b choose t] Fᵢ^(b-t) 1_(μ+(a+b-t)αᵢ) Eᵢ^(a-t)`,
with Gaussian binomials in `vᵢ`, as an equality of elements of `U_R 1_(μ+bαᵢ)`. -/
theorem dividedE_idem_mul_dividedF_idem (i : ι) (a b : ℕ) (μ : X) :
    (specializedDividedE D R i a • idem D R μ) *
        (specializedDividedF D R i b • idem D R (μ + b • D.root i)) =
      ∑ t ∈ range (min a b + 1), algebraMap ℤ[T;T⁻¹] R
        (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
          (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i) + a + b) t)) •
            ((specializedDividedF D R i (b - t) • idem D R (μ + (a + b - t) • D.root i)) *
              (specializedDividedE D R i (a - t) • idem D R (μ + b • D.root i))) := by
  have hF := specializedDividedF_smul_idem_mem_grading (D := D) (R := R) i b (μ + b • D.root i)
  rw [add_sub_cancel_right] at hF
  rw [smul_idem_mul_of_mem_grading _ hF, specializedDividedE_smul_specializedDividedF_smul
    (idem_mem_toralWeightSpace D R _)]
  refine sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := by rw [mem_range] at ht; omega
  have hE := specializedDividedE_smul_idem_mem_grading (D := D) (R := R) i (a - t)
    (μ + b • D.root i)
  rw [add_assoc, ← add_nsmul, show b + (a - t) = a + b - t by omega] at hE
  have harg : D.pairing (μ + b • D.root i) (D.coroot i) + a - b =
      D.pairing μ (D.coroot i) + a + b := by
    rw [D.pairing_add_nsmul_root_coroot_self]
    ring
  rw [smul_idem_mul_of_mem_grading _ hE, harg]

/-- **Commutation of divided powers in the modified form**, in the other order.
`Fᵢ^(a) 1_μ Eᵢ^(b) = ∑_{t ≤ min a b} [-⟨μ, hᵢ⟩ + a + b choose t] Eᵢ^(b-t) 1_(μ-(a+b-t)αᵢ) Fᵢ^(a-t)`,
with Gaussian binomials in `vᵢ`, as an equality of elements of `U_R 1_(μ-bαᵢ)`. -/
theorem dividedF_idem_mul_dividedE_idem (i : ι) (a b : ℕ) (μ : X) :
    (specializedDividedF D R i a • idem D R μ) *
        (specializedDividedE D R i b • idem D R (μ - b • D.root i)) =
      ∑ t ∈ range (min a b + 1), algebraMap ℤ[T;T⁻¹] R
        (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
          (signedLaurentQuantumBinomial (-D.pairing μ (D.coroot i) + a + b) t)) •
            ((specializedDividedE D R i (b - t) • idem D R (μ - (a + b - t) • D.root i)) *
              (specializedDividedF D R i (a - t) • idem D R (μ - b • D.root i))) := by
  have hE := specializedDividedE_smul_idem_mem_grading (D := D) (R := R) i b (μ - b • D.root i)
  rw [sub_add_cancel] at hE
  rw [smul_idem_mul_of_mem_grading _ hE, specializedDividedF_smul_specializedDividedE_smul
    (idem_mem_toralWeightSpace D R _)]
  refine sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := by rw [mem_range] at ht; omega
  have hF := specializedDividedF_smul_idem_mem_grading (D := D) (R := R) i (a - t)
    (μ - b • D.root i)
  rw [sub_sub, ← add_nsmul, show b + (a - t) = a + b - t by omega] at hF
  have harg : -D.pairing (μ - b • D.root i) (D.coroot i) + a - b =
      -D.pairing μ (D.coroot i) + a + b := by
    rw [D.pairing_sub_nsmul_root_coroot_self]
    ring
  rw [smul_idem_mul_of_mem_grading _ hF, harg]

end TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm
