/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.HalfGrading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.Relations

import TauCeti.Algebra.Module.GradedModule.WeightIdempotent

/-!
# The relations of the modified form for the generators `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`

Let `D` be a Cartan datum and `R` a commutative `ℤ[v, v⁻¹]`-algebra. McGerty describes the modified
form `⨁_μ U_R 1_μ` by relations between the elements `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`, with `u^±` in the
halves `R ⊗ U_A^±`. This file states these relations and proves that in every associative algebra
such elements are the same as elements `u⁺ 1_μ` and `u⁻ 1_μ` with the relations
`ModifiedFormRelations`. This needs no hypothesis on `R` or `D`. That the relations present the
modified form is a separate result, in `ModifiedForm/Presentation.lean`.

The relations of a module over the halves are required on both sides. So `(u Eᵢ^(n)) 1_μ` is the
product of `u 1_(μ+nαᵢ)` and `Eᵢ^(n) 1_μ`, and `1_μ (Fᵢ^(n) u)` is the product of `1_μ Fᵢ^(n)` and
`1_(μ+nαᵢ) u`, and the same with the halves exchanged. The first kind alone says nothing about the
elements `1_μ Fᵢ Fⱼ` with `i ≠ j`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormTriangularRelations`: a family of elements of an
  algebra, not necessarily with a unit, that satisfies the relations.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormTriangularRelations.equiv`: such families are the
  same as families with `ModifiedFormRelations`.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormTriangularRelations.map`: the image of such a
  family under a homomorphism.
* `TauCeti.QuantizedEnvelopingAlgebra.modifiedFormTriangularRelations`: the elements of the modified
  form.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormRelations.positive_mul_of_mem`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormRelations.negative_mul_of_mem`: if `v` has degree
  `ν`, then `(u v) 1_μ` is the product of `u 1_(μ+ν)` and `v 1_μ`, in one half.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormTriangularRelations.equiv_symm_posNeg_of_mem`,
  `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormTriangularRelations.equiv_symm_negPos_of_mem`:
  if `v` has degree `ν`, then `u 1_μ v` is the product of `u 1_μ` and `v 1_(μ-ν)`.

## References

* K. McGerty, *Hall algebras and quantum Frobenius*, Duke Math. J. 154 (2010), Lemma 2.2.
* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §31.1.3.
-/

public section

noncomputable section

open Finset LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  (B : Type*) [NonUnitalNonAssocSemiring B] [Module R B]

/-- The value in `R` of the Gaussian binomial `[c choose t]` in `vᵢ = v^(dᵢ)`. -/
local notation "⟦" c ", " t "⟧[" i "]" => algebraMap ℤ[T;T⁻¹] R
  (laurentEval (genericUnit ℤ ^ CartanDatum.symmetrizer D i) (signedLaurentQuantumBinomial c t))

/-- The relations of the modified form for elements `posNeg μ u⁺ u⁻` and `negPos μ u⁻ u⁺` of an
algebra `B`, not necessarily with a unit, which stand for `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`, with
`u^± ∈ R ⊗ U_A^±`. -/
@[ext]
structure ModifiedFormTriangularRelations where
  /-- The elements for `u⁺ 1_μ u⁻`. -/
  posNeg : X → PositiveBaseChange D R →ₗ[R] NegativeBaseChange D R →ₗ[R] B
  /-- The elements for `u⁻ 1_μ u⁺`. -/
  negPos : X → NegativeBaseChange D R →ₗ[R] PositiveBaseChange D R →ₗ[R] B
  /-- Both families contain the same `1_μ`. -/
  posNeg_one_one (μ : X) : posNeg μ 1 1 = negPos μ 1 1
  posNeg_mul_posNeg_self (μ : X) (u : PositiveBaseChange D R) (u' : NegativeBaseChange D R) :
    posNeg μ u 1 * posNeg μ 1 u' = posNeg μ u u'
  posNeg_mul_posNeg_of_ne {μ ν : X} (h : μ ≠ ν) (u : PositiveBaseChange D R)
    (u' : NegativeBaseChange D R) : posNeg μ u 1 * posNeg ν 1 u' = 0
  negPos_mul_negPos_self (μ : X) (u : NegativeBaseChange D R) (u' : PositiveBaseChange D R) :
    negPos μ u 1 * negPos μ 1 u' = negPos μ u u'
  negPos_mul_negPos_of_ne {μ ν : X} (h : μ ≠ ν) (u : NegativeBaseChange D R)
    (u' : PositiveBaseChange D R) : negPos μ u 1 * negPos ν 1 u' = 0
  /-- `(u Eᵢ^(n)) 1_μ = (u 1_(μ+nαᵢ)) (Eᵢ^(n) 1_μ)`. -/
  posNeg_mul_dividedE (μ : X) (u : PositiveBaseChange D R) (i : ι) (n : ℕ) :
    posNeg μ (u * positiveDividedE D R i n) 1 =
      posNeg (μ + n • D.root i) u 1 * posNeg μ (positiveDividedE D R i n) 1
  /-- `1_μ (Fᵢ^(n) u) = (1_μ Fᵢ^(n)) (1_(μ+nαᵢ) u)`. -/
  posNeg_dividedF_mul (μ : X) (i : ι) (n : ℕ) (u : NegativeBaseChange D R) :
    posNeg μ 1 (negativeDividedF D R i n * u) =
      posNeg μ 1 (negativeDividedF D R i n) * posNeg (μ + n • D.root i) 1 u
  /-- `(u Fᵢ^(n)) 1_μ = (u 1_(μ-nαᵢ)) (Fᵢ^(n) 1_μ)`. -/
  negPos_mul_dividedF (μ : X) (u : NegativeBaseChange D R) (i : ι) (n : ℕ) :
    negPos μ (u * negativeDividedF D R i n) 1 =
      negPos (μ - n • D.root i) u 1 * negPos μ (negativeDividedF D R i n) 1
  /-- `1_μ (Eᵢ^(n) u) = (1_μ Eᵢ^(n)) (1_(μ-nαᵢ) u)`. -/
  negPos_dividedE_mul (μ : X) (i : ι) (n : ℕ) (u : PositiveBaseChange D R) :
    negPos μ 1 (positiveDividedE D R i n * u) =
      negPos μ 1 (positiveDividedE D R i n) * negPos (μ - n • D.root i) 1 u
  /-- `Eᵢ^(a) 1_μ Fⱼ^(b) = Fⱼ^(b) 1_(μ+aαᵢ+bαⱼ) Eᵢ^(a)` for `i ≠ j`. -/
  posNeg_dividedE_dividedF_of_ne {i j : ι} (h : i ≠ j) (a b : ℕ) (μ : X) :
    posNeg μ (positiveDividedE D R i a) (negativeDividedF D R j b) =
      negPos (μ + a • D.root i + b • D.root j) (negativeDividedF D R j b) (positiveDividedE D R i a)
  /-- `Eᵢ^(a) 1_μ Fᵢ^(b) = ∑ₜ [⟨μ, hᵢ⟩ + a + b choose t] Fᵢ^(b-t) 1_(μ+(a+b-t)αᵢ) Eᵢ^(a-t)`, with
  the binomial in `vᵢ`. -/
  posNeg_dividedE_dividedF (i : ι) (a b : ℕ) (μ : X) :
    posNeg μ (positiveDividedE D R i a) (negativeDividedF D R i b) =
      ∑ t ∈ range (min a b + 1), ⟦D.pairing μ (D.coroot i) + a + b, t⟧[i] •
        negPos (μ + (a + b - t) • D.root i) (negativeDividedF D R i (b - t))
          (positiveDividedE D R i (a - t))
  /-- `Fᵢ^(a) 1_μ Eᵢ^(b) = ∑ₜ [-⟨μ, hᵢ⟩ + a + b choose t] Eᵢ^(b-t) 1_(μ-(a+b-t)αᵢ) Fᵢ^(a-t)`, with
  the binomial in `vᵢ`. -/
  negPos_dividedF_dividedE (i : ι) (a b : ℕ) (μ : X) :
    negPos μ (negativeDividedF D R i a) (positiveDividedE D R i b) =
      ∑ t ∈ range (min a b + 1), ⟦-D.pairing μ (D.coroot i) + a + b, t⟧[i] •
        posNeg (μ - (a + b - t) • D.root i) (positiveDividedE D R i (b - t))
          (negativeDividedF D R i (a - t))

variable {D R B}

namespace ModifiedFormTriangularRelations

attribute [simp] posNeg_mul_posNeg_self negPos_mul_negPos_self

/-! ### From two-sided to one-sided generators -/

section ToModifiedFormRelations

variable (rel : ModifiedFormTriangularRelations D R B)

/-- `Eᵢ^(n) 1_μ = 1_(μ+nαᵢ) Eᵢ^(n)`. -/
theorem posNeg_dividedE_one (μ : X) (i : ι) (n : ℕ) :
    rel.posNeg μ (positiveDividedE D R i n) 1 =
      rel.negPos (μ + n • D.root i) 1 (positiveDividedE D R i n) := by
  simpa using rel.posNeg_dividedE_dividedF i n 0 μ

/-- `Fᵢ^(n) 1_μ = 1_(μ-nαᵢ) Fᵢ^(n)`. -/
theorem negPos_dividedF_one (μ : X) (i : ι) (n : ℕ) :
    rel.negPos μ (negativeDividedF D R i n) 1 =
      rel.posNeg (μ - n • D.root i) 1 (negativeDividedF D R i n) := by
  simpa using rel.negPos_dividedF_dividedE i n 0 μ

/-- `(u⁺ 1_(μ-bαⱼ)) (Fⱼ^(b) 1_μ) = u⁺ 1_(μ-bαⱼ) Fⱼ^(b)`. -/
private theorem posNeg_mul_negPos_dividedF (μ : X) (u : PositiveBaseChange D R) (j : ι) (b : ℕ) :
    rel.posNeg (μ - b • D.root j) u 1 * rel.negPos μ (negativeDividedF D R j b) 1 =
      rel.posNeg (μ - b • D.root j) u (negativeDividedF D R j b) := by
  rw [negPos_dividedF_one, posNeg_mul_posNeg_self]

/-- `(u⁻ 1_(μ+aαᵢ)) (Eᵢ^(a) 1_μ) = u⁻ 1_(μ+aαᵢ) Eᵢ^(a)`. -/
private theorem negPos_mul_posNeg_dividedE (μ : X) (u : NegativeBaseChange D R) (i : ι) (a : ℕ) :
    rel.negPos (μ + a • D.root i) u 1 * rel.posNeg μ (positiveDividedE D R i a) 1 =
      rel.negPos (μ + a • D.root i) u (positiveDividedE D R i a) := by
  rw [posNeg_dividedE_one, negPos_mul_negPos_self]

/-- The elements `u 1_μ` in a family of elements `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`. -/
def toModifiedFormRelations : ModifiedFormRelations D R B where
  idem μ := rel.posNeg μ 1 1
  positive μ := (rel.posNeg μ).flip 1
  negative μ := (rel.negPos μ).flip 1
  idem_mul_idem_self μ := rel.posNeg_mul_posNeg_self μ 1 1
  idem_mul_idem_of_ne h := rel.posNeg_mul_posNeg_of_ne h 1 1
  positive_one μ := LinearMap.flip_apply ..
  negative_one μ := by rw [LinearMap.flip_apply, posNeg_one_one]
  positive_mul μ u i n := by
    simp only [LinearMap.flip_apply]
    exact rel.posNeg_mul_dividedE μ u i n
  negative_mul μ u i n := by
    simp only [LinearMap.flip_apply]
    exact rel.negPos_mul_dividedF μ u i n
  positive_mul_negative_of_ne {i j} h a b μ := by
    simp only [LinearMap.flip_apply]
    rw [posNeg_mul_negPos_dividedF, negPos_mul_posNeg_dividedE, posNeg_dividedE_dividedF_of_ne _ h,
      show μ - b • D.root j + a • D.root i + b • D.root j = μ + a • D.root i by abel]
  positive_mul_negative i a b μ := by
    simp only [LinearMap.flip_apply]
    rw [posNeg_mul_negPos_dividedF, posNeg_dividedE_dividedF]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hta : t ≤ a := (Nat.lt_succ_iff.1 (mem_range.1 ht)).trans (min_le_left a b)
    have hμ : μ - b • D.root i + (a + b - t) • D.root i = μ + (a - t) • D.root i := by
      rw [show a + b - t = b + (a - t) by omega, add_smul]
      abel
    have hc : D.pairing (μ - b • D.root i) (D.coroot i) + a + b =
        D.pairing μ (D.coroot i) + a - b := by
      rw [D.pairing_sub_nsmul_root_coroot_self]
      ring
    rw [negPos_mul_posNeg_dividedE, hμ, hc]

@[simp]
theorem toModifiedFormRelations_idem (μ : X) :
    rel.toModifiedFormRelations.idem μ = rel.posNeg μ 1 1 := (rfl)

@[simp]
theorem toModifiedFormRelations_positive (μ : X) (u : PositiveBaseChange D R) :
    rel.toModifiedFormRelations.positive μ u = rel.posNeg μ u 1 := (rfl)

@[simp]
theorem toModifiedFormRelations_negative (μ : X) (u : NegativeBaseChange D R) :
    rel.toModifiedFormRelations.negative μ u = rel.negPos μ u 1 := (rfl)

end ToModifiedFormRelations

/-! ### The equivalence -/

/-- The elements `u⁺ 1_μ` and `u⁻ 1_μ` determine the elements `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺`. -/
theorem toModifiedFormRelations_injective :
    Function.Injective (toModifiedFormRelations : ModifiedFormTriangularRelations D R B → _) := by
  intro rel rel' h
  have hP (μ : X) (u : PositiveBaseChange D R) : rel.posNeg μ u 1 = rel'.posNeg μ u 1 := by
    simpa using congrArg (fun r => r.positive μ u) h
  have hN (μ : X) (u : NegativeBaseChange D R) : rel.negPos μ u 1 = rel'.negPos μ u 1 := by
    simpa using congrArg (fun r => r.negative μ u) h
  have hP' : (fun μ => rel.negPos μ 1) = fun μ => rel'.negPos μ 1 := by
    refine eq_of_apply_one_of_apply_generator (fun p : ι × ℕ => p.2 • D.root p.1)
      (adjoin_range_positiveDividedE D R) (fun μ => hN μ 1) (fun μ p => ?_)
      (fun μ p u => rel.negPos_dividedE_mul μ p.1 p.2 u)
      fun μ p u => rel'.negPos_dividedE_mul μ p.1 p.2 u
    have h := hP (μ - p.2 • D.root p.1) (positiveDividedE D R p.1 p.2)
    rwa [posNeg_dividedE_one, posNeg_dividedE_one, sub_add_cancel] at h
  have hN' : (fun μ => rel.posNeg μ 1) = fun μ => rel'.posNeg μ 1 := by
    refine eq_of_apply_one_of_apply_generator (fun p : ι × ℕ => -(p.2 • D.root p.1))
      (adjoin_range_negativeDividedF D R) (fun μ => hP μ 1) (fun μ p => ?_)
      (fun μ p u => by simpa using rel.posNeg_dividedF_mul μ p.1 p.2 u)
      fun μ p u => by simpa using rel'.posNeg_dividedF_mul μ p.1 p.2 u
    have h := hN (μ + p.2 • D.root p.1) (negativeDividedF D R p.1 p.2)
    rwa [negPos_dividedF_one, negPos_dividedF_one, add_sub_cancel_right] at h
  ext μ u u'
  · rw [← posNeg_mul_posNeg_self, hP, congrFun hN' μ, posNeg_mul_posNeg_self]
  · rw [← negPos_mul_negPos_self, hN, congrFun hP' μ, negPos_mul_negPos_self]

end ModifiedFormTriangularRelations

namespace ModifiedFormRelations

/-! ### Homogeneous elements of the halves -/

section Homogeneous

variable {B : Type*} [NonUnitalSemiring B] [Module R B] [SMulCommClass R B B] [DecidableEq X]
  (rel : ModifiedFormRelations D R B)

private theorem positive_mul_of_mem_aux {u : PositiveBaseChange D R}
    (hu : ∀ μ, rel.positive μ u * rel.idem μ = rel.positive μ u) (μ : X) {ν : X}
    {v : PositiveBaseChange D R} (hv : v ∈ (positiveGrading D R).piece ν) :
    rel.positive μ (u * v) = rel.positive (μ + ν) u * rel.positive μ v :=
  apply_mul_eq_mul_of_mem (P := rel.positive) (fun p : ι × ℕ => p.2 • D.root p.1)
    (adjoin_range_positiveDividedE D R) (positiveGrading D R)
    (fun p => positiveDividedE_mem_positiveGrading p.1 p.2)
    (fun μ u p => rel.positive_mul μ u p.1 p.2) (fun μ => by rw [positive_one, hu]) μ hv

private theorem negative_mul_of_mem_aux {u : NegativeBaseChange D R}
    (hu : ∀ μ, rel.negative μ u * rel.idem μ = rel.negative μ u) (μ : X) {ν : X}
    {v : NegativeBaseChange D R} (hv : v ∈ (negativeGrading D R).piece ν) :
    rel.negative μ (u * v) = rel.negative (μ + ν) u * rel.negative μ v :=
  apply_mul_eq_mul_of_mem (P := rel.negative) (fun p : ι × ℕ => -(p.2 • D.root p.1))
    (adjoin_range_negativeDividedF D R) (negativeGrading D R)
    (fun p => negativeDividedF_mem_negativeGrading p.1 p.2)
    (fun μ u p => by rw [← sub_eq_add_neg]; exact rel.negative_mul μ u p.1 p.2)
    (fun μ => by rw [negative_one, hu]) μ hv

/-- `(u v) 1_μ = (u 1_(μ+ν)) (v 1_μ)` for `u` and `v` in the positive half, `v` of degree `ν`. -/
theorem positive_mul_of_mem [IsScalarTower R B B] (μ : X) (u : PositiveBaseChange D R) {ν : X}
    {v : PositiveBaseChange D R} (hv : v ∈ (positiveGrading D R).piece ν) :
    rel.positive μ (u * v) = rel.positive (μ + ν) u * rel.positive μ v :=
  rel.positive_mul_of_mem_aux (fun μ => rel.positive_mul_idem μ u) μ hv

/-- `(u v) 1_μ = (u 1_(μ+ν)) (v 1_μ)` for `u` and `v` in the negative half, `v` of degree `ν`. For
example, `Fᵢ^(n)` has degree `-nαᵢ`. -/
theorem negative_mul_of_mem [IsScalarTower R B B] (μ : X) (u : NegativeBaseChange D R) {ν : X}
    {v : NegativeBaseChange D R} (hv : v ∈ (negativeGrading D R).piece ν) :
    rel.negative μ (u * v) = rel.negative (μ + ν) u * rel.negative μ v :=
  rel.negative_mul_of_mem_aux (fun μ => rel.negative_mul_idem μ u) μ hv

/-- `v 1_μ` has left weight `μ + ν`, for `v` of degree `ν` in the positive half. -/
theorem idem_mul_positive_of_mem (μ : X) {ν : X} {v : PositiveBaseChange D R}
    (hv : v ∈ (positiveGrading D R).piece ν) :
    rel.idem (μ + ν) * rel.positive μ v = rel.positive μ v := by
  rw [← rel.positive_one, ← rel.positive_mul_of_mem_aux (u := 1) (fun μ => by simp) μ hv, one_mul]

/-- `v 1_μ` has left weight `μ + ν`, for `v` of degree `ν` in the negative half. -/
theorem idem_mul_negative_of_mem (μ : X) {ν : X} {v : NegativeBaseChange D R}
    (hv : v ∈ (negativeGrading D R).piece ν) :
    rel.idem (μ + ν) * rel.negative μ v = rel.negative μ v := by
  rw [← rel.negative_one, ← rel.negative_mul_of_mem_aux (u := 1) (fun μ => by simp) μ hv, one_mul]

/-- The product of `u 1_κ` and `v 1_μ` for `u` and `v` in the positive half, `v` of degree `ν`. -/
theorem positive_mul_positive_of_mem [IsScalarTower R B B] (κ μ : X) (u : PositiveBaseChange D R)
    {ν : X} {v : PositiveBaseChange D R} (hv : v ∈ (positiveGrading D R).piece ν) :
    rel.positive κ u * rel.positive μ v = if κ = μ + ν then rel.positive μ (u * v) else 0 := by
  split_ifs with h
  · rw [h, ← rel.positive_mul_of_mem μ u hv]
  · rw [← rel.idem_mul_positive_of_mem μ hv, ← mul_assoc, rel.positive_mul_idem_of_ne h, zero_mul]

/-- The product of `u 1_κ` and `v 1_μ` for `u` and `v` in the negative half, `v` of degree `ν`. -/
theorem negative_mul_negative_of_mem [IsScalarTower R B B] (κ μ : X) (u : NegativeBaseChange D R)
    {ν : X} {v : NegativeBaseChange D R} (hv : v ∈ (negativeGrading D R).piece ν) :
    rel.negative κ u * rel.negative μ v = if κ = μ + ν then rel.negative μ (u * v) else 0 := by
  split_ifs with h
  · rw [h, ← rel.negative_mul_of_mem μ u hv]
  · rw [← rel.idem_mul_negative_of_mem μ hv, ← mul_assoc, rel.negative_mul_idem_of_ne h, zero_mul]

/-- The product of `u 1_κ` and `v 1_μ` is `0` for `u` in the positive half and `v` of degree `ν` in
the negative half, if `κ ≠ μ + ν`. -/
theorem positive_mul_negative_of_ne_of_mem [IsScalarTower R B B] {κ μ ν : X} (h : κ ≠ μ + ν)
    (u : PositiveBaseChange D R) {v : NegativeBaseChange D R}
    (hv : v ∈ (negativeGrading D R).piece ν) : rel.positive κ u * rel.negative μ v = 0 := by
  rw [← rel.idem_mul_negative_of_mem μ hv, ← mul_assoc, rel.positive_mul_idem_of_ne h, zero_mul]

/-- The product of `u 1_κ` and `v 1_μ` is `0` for `u` in the negative half and `v` of degree `ν` in
the positive half, if `κ ≠ μ + ν`. -/
theorem negative_mul_positive_of_ne_of_mem [IsScalarTower R B B] {κ μ ν : X} (h : κ ≠ μ + ν)
    (u : NegativeBaseChange D R) {v : PositiveBaseChange D R}
    (hv : v ∈ (positiveGrading D R).piece ν) : rel.negative κ u * rel.positive μ v = 0 := by
  rw [← rel.idem_mul_positive_of_mem μ hv, ← mul_assoc, rel.negative_mul_idem_of_ne h, zero_mul]

end Homogeneous

/-! ### From one-sided to two-sided generators -/

section Shift

variable (rel : ModifiedFormRelations D R B)

/-- `(Eᵢ^(a) 1_μ) (Fᵢ^(b) 1_(μ+bαᵢ))` as a sum of products in the other order. -/
private theorem positive_mul_negative_add (i : ι) (a b : ℕ) (μ : X) :
    rel.positive μ (positiveDividedE D R i a) *
        rel.negative (μ + b • D.root i) (negativeDividedF D R i b) =
      ∑ t ∈ range (min a b + 1), ⟦D.pairing μ (D.coroot i) + a + b, t⟧[i] •
        (rel.negative (μ + (a + b - t) • D.root i) (negativeDividedF D R i (b - t)) *
          rel.positive (μ + (a + b - t) • D.root i - (a - t) • D.root i)
            (positiveDividedE D R i (a - t))) := by
  have h := rel.positive_mul_negative i a b (μ + b • D.root i)
  rw [add_sub_cancel_right] at h
  rw [h]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := (Nat.lt_succ_iff.1 (mem_range.1 ht)).trans (min_le_left a b)
  have hμ : μ + (a + b - t) • D.root i = μ + b • D.root i + (a - t) • D.root i := by
    rw [show a + b - t = b + (a - t) by omega, add_smul, add_assoc]
  have hc : D.pairing (μ + b • D.root i) (D.coroot i) + a - b =
      D.pairing μ (D.coroot i) + a + b := by
    rw [D.pairing_add_nsmul_root_coroot_self]
    ring
  rw [hμ, add_sub_cancel_right, hc]

/-- `(Fᵢ^(a) 1_μ) (Eᵢ^(b) 1_(μ-bαᵢ))` as a sum of products in the other order. -/
private theorem negative_mul_positive_sub (i : ι) (a b : ℕ) (μ : X) :
    rel.negative μ (negativeDividedF D R i a) *
        rel.positive (μ - b • D.root i) (positiveDividedE D R i b) =
      ∑ t ∈ range (min a b + 1), ⟦-D.pairing μ (D.coroot i) + a + b, t⟧[i] •
        (rel.positive (μ - (a + b - t) • D.root i) (positiveDividedE D R i (b - t)) *
          rel.negative (μ - (a + b - t) • D.root i + (a - t) • D.root i)
            (negativeDividedF D R i (a - t))) := by
  have h := rel.negative_mul_positive i a b (μ - b • D.root i)
  rw [sub_add_cancel] at h
  rw [h]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := (Nat.lt_succ_iff.1 (mem_range.1 ht)).trans (min_le_left a b)
  have hμ : μ - (a + b - t) • D.root i = μ - b • D.root i - (a - t) • D.root i := by
    rw [show a + b - t = b + (a - t) by omega, add_smul, sub_sub]
  have hc : -D.pairing (μ - b • D.root i) (D.coroot i) + a - b =
      -D.pairing μ (D.coroot i) + a + b := by
    rw [D.pairing_sub_nsmul_root_coroot_self]
    ring
  rw [hμ, sub_add_cancel, hc]

end Shift

variable {B : Type*} [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [DecidableEq X] (rel : ModifiedFormRelations D R B)

/-- The elements `1_μ u` for `u` in the negative half. -/
private theorem exists_idem_mul_negative : ∃ L : X → NegativeBaseChange D R →ₗ[R] B,
    (∀ μ, L μ 1 = rel.idem μ) ∧
    (∀ μ ν, ∀ u ∈ (negativeGrading D R).piece ν, L μ u = rel.negative (μ - ν) u) ∧
    (∀ μ i n, L μ (negativeDividedF D R i n) =
      rel.negative (μ + n • D.root i) (negativeDividedF D R i n)) ∧
    ∀ μ i n u, L μ (negativeDividedF D R i n * u) =
      L μ (negativeDividedF D R i n) * L (μ + n • D.root i) u := by
  obtain ⟨L, hL, hmul⟩ := exists_apply_mul_eq_mul (fun p : ι × ℕ => -(p.2 • D.root p.1))
    (adjoin_range_negativeDividedF D R) (negativeGrading D R)
    (fun p => negativeDividedF_mem_negativeGrading p.1 p.2) (P := rel.negative)
    (fun μ p => by rw [negative_one, negative_mul_idem])
    fun μ u p => by rw [← sub_eq_add_neg]; exact rel.negative_mul μ u p.1 p.2
  refine ⟨L, fun μ => ?_, hL, fun μ i n => ?_, fun μ i n u => by simpa using hmul μ (i, n) u⟩
  · rw [hL μ 0 1 (SetLike.one_mem_graded _), sub_zero, negative_one]
  · rw [hL μ _ _ (negativeDividedF_mem_negativeGrading i n), sub_neg_eq_add]

/-- The elements `1_μ u` for `u` in the positive half. -/
private theorem exists_idem_mul_positive : ∃ L : X → PositiveBaseChange D R →ₗ[R] B,
    (∀ μ, L μ 1 = rel.idem μ) ∧
    (∀ μ ν, ∀ u ∈ (positiveGrading D R).piece ν, L μ u = rel.positive (μ - ν) u) ∧
    (∀ μ i n, L μ (positiveDividedE D R i n) =
      rel.positive (μ - n • D.root i) (positiveDividedE D R i n)) ∧
    ∀ μ i n u, L μ (positiveDividedE D R i n * u) =
      L μ (positiveDividedE D R i n) * L (μ - n • D.root i) u := by
  obtain ⟨L, hL, hmul⟩ := exists_apply_mul_eq_mul (fun p : ι × ℕ => p.2 • D.root p.1)
    (adjoin_range_positiveDividedE D R) (positiveGrading D R)
    (fun p => positiveDividedE_mem_positiveGrading p.1 p.2) (P := rel.positive)
    (fun μ p => by rw [positive_one, positive_mul_idem])
    fun μ u p => rel.positive_mul μ u p.1 p.2
  refine ⟨L, fun μ => ?_, hL, fun μ i n => ?_, fun μ i n u => hmul μ (i, n) u⟩
  · rw [hL μ 0 1 (SetLike.one_mem_graded _), sub_zero, positive_one]
  · exact hL μ _ _ (positiveDividedE_mem_positiveGrading i n)

/-- Every family of elements `u⁺ 1_μ` and `u⁻ 1_μ` comes from a family of elements `u⁺ 1_μ u⁻` and
`u⁻ 1_μ u⁺`, whose values at a homogeneous right argument are products of the given elements. -/
private theorem exists_toModifiedFormRelations_eq :
    ∃ rel' : ModifiedFormTriangularRelations D R B, rel'.toModifiedFormRelations = rel ∧
      (∀ μ u ν, ∀ v ∈ (negativeGrading D R).piece ν,
        rel'.posNeg μ u v = rel.positive μ u * rel.negative (μ - ν) v) ∧
      ∀ μ u ν, ∀ v ∈ (positiveGrading D R).piece ν,
        rel'.negPos μ u v = rel.negative μ u * rel.positive (μ - ν) v := by
  obtain ⟨N, hN1, hN', hN, hNmul⟩ := rel.exists_idem_mul_negative
  obtain ⟨P, hP1, hP', hP, hPmul⟩ := rel.exists_idem_mul_positive
  let pn (μ : X) := (LinearMap.mul R B).compl₁₂ (rel.positive μ) (N μ)
  let np (μ : X) := (LinearMap.mul R B).compl₁₂ (rel.negative μ) (P μ)
  have hpn (μ : X) (u) (u') : pn μ u u' = rel.positive μ u * N μ u' := by simp [pn]
  have hnp (μ : X) (u) (u') : np μ u u' = rel.negative μ u * P μ u' := by simp [np]
  have hpn1 (μ : X) (u) : pn μ u 1 = rel.positive μ u := by rw [hpn, hN1, positive_mul_idem]
  have hnp1 (μ : X) (u) : np μ u 1 = rel.negative μ u := by rw [hnp, hP1, negative_mul_idem]
  refine ⟨{
    posNeg := pn
    negPos := np
    posNeg_one_one := fun μ => by rw [hpn1, hnp1, positive_one, negative_one]
    posNeg_mul_posNeg_self := fun μ u u' => by
      simp only [hpn1, hpn, positive_one, ← mul_assoc, positive_mul_idem]
    posNeg_mul_posNeg_of_ne := fun {μ ν} h u u' => by
      simp only [hpn1, hpn, positive_one, ← mul_assoc, rel.positive_mul_idem_of_ne h, zero_mul]
    negPos_mul_negPos_self := fun μ u u' => by
      simp only [hnp1, hnp, negative_one, ← mul_assoc, negative_mul_idem]
    negPos_mul_negPos_of_ne := fun {μ ν} h u u' => by
      simp only [hnp1, hnp, negative_one, ← mul_assoc, rel.negative_mul_idem_of_ne h, zero_mul]
    posNeg_mul_dividedE := fun μ u i n => by simp only [hpn1, positive_mul]
    posNeg_dividedF_mul := fun μ i n u => by
      simp only [hpn, positive_one, hNmul, hN]
      rw [mul_assoc, ← mul_assoc _ (rel.idem _), negative_mul_idem]
    negPos_mul_dividedF := fun μ u i n => by simp only [hnp1, negative_mul]
    negPos_dividedE_mul := fun μ i n u => by
      simp only [hnp, negative_one, hPmul, hP]
      rw [mul_assoc, ← mul_assoc _ (rel.idem _), positive_mul_idem]
    posNeg_dividedE_dividedF_of_ne := fun {i j} h a b μ => by
      have h' := rel.positive_mul_negative_of_ne h a b (μ + b • D.root j)
      rw [add_sub_cancel_right] at h'
      rw [hpn, hnp, hN, hP, h', show μ + a • D.root i + b • D.root j - a • D.root i =
        μ + b • D.root j by abel, add_right_comm]
    posNeg_dividedE_dividedF := fun i a b μ => by
      simpa only [hpn, hnp, hN, hP] using rel.positive_mul_negative_add i a b μ
    negPos_dividedF_dividedE := fun i a b μ => by
      simpa only [hpn, hnp, hN, hP] using rel.negative_mul_positive_sub i a b μ },
    ?_, fun μ u ν v hv => (hpn μ u v).trans (by rw [hN' μ ν v hv]),
    fun μ u ν v hv => (hnp μ u v).trans (by rw [hP' μ ν v hv])⟩
  ext μ
  · exact (hpn1 μ 1).trans (rel.positive_one μ)
  · exact hpn1 μ _
  · exact hnp1 μ _

end ModifiedFormRelations

namespace ModifiedFormTriangularRelations

section Equiv

variable (D R) (B : Type*) [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B]

/-- Families of elements `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺` that satisfy the relations of the modified form
are the same as families of elements `u⁺ 1_μ` and `u⁻ 1_μ` that satisfy them. -/
def equiv : ModifiedFormTriangularRelations D R B ≃ ModifiedFormRelations D R B :=
  .ofBijective toModifiedFormRelations
    ⟨toModifiedFormRelations_injective, fun rel => by
      classical
      obtain ⟨rel', h, -⟩ := rel.exists_toModifiedFormRelations_eq
      exact ⟨rel', h⟩⟩

variable {D R B}

@[simp]
theorem equiv_apply (rel : ModifiedFormTriangularRelations D R B) :
    equiv D R B rel = rel.toModifiedFormRelations := (rfl)

@[simp]
theorem toModifiedFormRelations_equiv_symm (rel : ModifiedFormRelations D R B) :
    ((equiv D R B).symm rel).toModifiedFormRelations = rel :=
  (equiv D R B).apply_symm_apply rel

@[simp]
theorem equiv_symm_toModifiedFormRelations (rel : ModifiedFormTriangularRelations D R B) :
    (equiv D R B).symm rel.toModifiedFormRelations = rel :=
  (equiv D R B).symm_apply_apply rel

@[simp]
theorem equiv_symm_posNeg_one (rel : ModifiedFormRelations D R B) (μ : X)
    (u : PositiveBaseChange D R) : ((equiv D R B).symm rel).posNeg μ u 1 = rel.positive μ u := by
  rw [← toModifiedFormRelations_positive, toModifiedFormRelations_equiv_symm]

@[simp]
theorem equiv_symm_negPos_one (rel : ModifiedFormRelations D R B) (μ : X)
    (u : NegativeBaseChange D R) : ((equiv D R B).symm rel).negPos μ u 1 = rel.negative μ u := by
  rw [← toModifiedFormRelations_negative, toModifiedFormRelations_equiv_symm]

/-- `u 1_μ Fᵢ^(n)` is the product of `u 1_μ` and `Fᵢ^(n) 1_(μ+nαᵢ)`. -/
@[simp]
theorem equiv_symm_posNeg_dividedF (rel : ModifiedFormRelations D R B) (μ : X)
    (u : PositiveBaseChange D R) (i : ι) (n : ℕ) :
    ((equiv D R B).symm rel).posNeg μ u (negativeDividedF D R i n) =
      rel.positive μ u * rel.negative (μ + n • D.root i) (negativeDividedF D R i n) := by
  simpa using (((equiv D R B).symm rel).posNeg_mul_negPos_dividedF (μ + n • D.root i) u i n).symm

/-- `u 1_μ Eᵢ^(n)` is the product of `u 1_μ` and `Eᵢ^(n) 1_(μ-nαᵢ)`. -/
@[simp]
theorem equiv_symm_negPos_dividedE (rel : ModifiedFormRelations D R B) (μ : X)
    (u : NegativeBaseChange D R) (i : ι) (n : ℕ) :
    ((equiv D R B).symm rel).negPos μ u (positiveDividedE D R i n) =
      rel.negative μ u * rel.positive (μ - n • D.root i) (positiveDividedE D R i n) := by
  simpa using (((equiv D R B).symm rel).negPos_mul_posNeg_dividedE (μ - n • D.root i) u i n).symm

variable [DecidableEq X]

private theorem equiv_symm_apply_of_mem (rel : ModifiedFormRelations D R B) :
    (∀ μ u ν, ∀ v ∈ (negativeGrading D R).piece ν,
      ((equiv D R B).symm rel).posNeg μ u v = rel.positive μ u * rel.negative (μ - ν) v) ∧
    ∀ μ u ν, ∀ v ∈ (positiveGrading D R).piece ν,
      ((equiv D R B).symm rel).negPos μ u v = rel.negative μ u * rel.positive (μ - ν) v := by
  obtain ⟨rel', rfl, h⟩ := rel.exists_toModifiedFormRelations_eq
  rwa [← equiv_apply, Equiv.symm_apply_apply]

/-- If `v` has degree `ν`, then `u 1_μ v` is the product of `u 1_μ` and `v 1_(μ-ν)`. Here `u` is in
the positive half and `v` in the negative half. -/
theorem equiv_symm_posNeg_of_mem (rel : ModifiedFormRelations D R B) (μ : X)
    (u : PositiveBaseChange D R) {ν : X} {v : NegativeBaseChange D R}
    (hv : v ∈ (negativeGrading D R).piece ν) :
    ((equiv D R B).symm rel).posNeg μ u v = rel.positive μ u * rel.negative (μ - ν) v :=
  (equiv_symm_apply_of_mem rel).1 μ u ν v hv

/-- If `v` has degree `ν`, then `u 1_μ v` is the product of `u 1_μ` and `v 1_(μ-ν)`. Here `u` is in
the negative half and `v` in the positive half. -/
theorem equiv_symm_negPos_of_mem (rel : ModifiedFormRelations D R B) (μ : X)
    (u : NegativeBaseChange D R) {ν : X} {v : PositiveBaseChange D R}
    (hv : v ∈ (positiveGrading D R).piece ν) :
    ((equiv D R B).symm rel).negPos μ u v = rel.negative μ u * rel.positive (μ - ν) v :=
  (equiv_symm_apply_of_mem rel).2 μ u ν v hv

end Equiv

section Map

variable {B' : Type*} [NonUnitalNonAssocSemiring B'] [Module R B'] (f : B →ₙₐ[R] B')
  (rel : ModifiedFormTriangularRelations D R B)

/-- The image of a family under a homomorphism. -/
def map : ModifiedFormTriangularRelations D R B' where
  posNeg μ := (rel.posNeg μ).compr₂ (f : B →ₗ[R] B')
  negPos μ := (rel.negPos μ).compr₂ (f : B →ₗ[R] B')
  posNeg_one_one μ := by simp [rel.posNeg_one_one μ]
  posNeg_mul_posNeg_self μ u u' := by simp [← map_mul, rel.posNeg_mul_posNeg_self]
  posNeg_mul_posNeg_of_ne h u u' := by simp [← map_mul, rel.posNeg_mul_posNeg_of_ne h]
  negPos_mul_negPos_self μ u u' := by simp [← map_mul, rel.negPos_mul_negPos_self]
  negPos_mul_negPos_of_ne h u u' := by simp [← map_mul, rel.negPos_mul_negPos_of_ne h]
  posNeg_mul_dividedE μ u i n := by simp [← map_mul, rel.posNeg_mul_dividedE]
  posNeg_dividedF_mul μ i n u := by simp [← map_mul, rel.posNeg_dividedF_mul]
  negPos_mul_dividedF μ u i n := by simp [← map_mul, rel.negPos_mul_dividedF]
  negPos_dividedE_mul μ i n u := by simp [← map_mul, rel.negPos_dividedE_mul]
  posNeg_dividedE_dividedF_of_ne h a b μ := by simp [rel.posNeg_dividedE_dividedF_of_ne h]
  posNeg_dividedE_dividedF i a b μ := by simp [rel.posNeg_dividedE_dividedF]
  negPos_dividedF_dividedE i a b μ := by simp [rel.negPos_dividedF_dividedE]

@[simp]
theorem map_posNeg (μ : X) (u : PositiveBaseChange D R) (u' : NegativeBaseChange D R) :
    (rel.map f).posNeg μ u u' = f (rel.posNeg μ u u') := (rfl)

@[simp]
theorem map_negPos (μ : X) (u : NegativeBaseChange D R) (u' : PositiveBaseChange D R) :
    (rel.map f).negPos μ u u' = f (rel.negPos μ u u') := (rfl)

@[simp]
theorem map_id : rel.map (NonUnitalAlgHom.id R B) = rel := by
  ext <;> simp

@[simp]
theorem map_map {B'' : Type*} [NonUnitalNonAssocSemiring B''] [Module R B''] (g : B' →ₙₐ[R] B'') :
    (rel.map f).map g = rel.map (g.comp f) := by
  ext <;> simp

@[simp]
theorem toModifiedFormRelations_map :
    (rel.map f).toModifiedFormRelations = rel.toModifiedFormRelations.map f := by
  ext <;> simp

@[simp]
theorem equiv_symm_map {B B' : Type*} [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B]
    [SMulCommClass R B B] [NonUnitalSemiring B'] [Module R B'] [IsScalarTower R B' B']
    [SMulCommClass R B' B'] (f : B →ₙₐ[R] B') (rel : ModifiedFormRelations D R B) :
    (equiv D R B').symm (rel.map f) = ((equiv D R B).symm rel).map f := by
  simp [Equiv.symm_apply_eq]

end Map

end ModifiedFormTriangularRelations

/-! ### The modified form -/

variable [DecidableEq X]

variable (D R) in
/-- The elements `u⁺ 1_μ u⁻` and `u⁻ 1_μ u⁺` of the modified form. -/
def modifiedFormTriangularRelations : ModifiedFormTriangularRelations D R (ModifiedForm D R) :=
  (ModifiedFormTriangularRelations.equiv D R _).symm (modifiedFormRelations D R)

variable (D R) in
@[simp]
theorem toModifiedFormRelations_modifiedFormTriangularRelations :
    (modifiedFormTriangularRelations D R).toModifiedFormRelations = modifiedFormRelations D R :=
  ModifiedFormTriangularRelations.toModifiedFormRelations_equiv_symm _

@[simp]
theorem modifiedFormTriangularRelations_posNeg_one (μ : X) (u : PositiveBaseChange D R) :
    (modifiedFormTriangularRelations D R).posNeg μ u 1 =
      positiveToForm D R R u • ModifiedForm.idem D R μ := by
  simp [modifiedFormTriangularRelations]

@[simp]
theorem modifiedFormTriangularRelations_negPos_one (μ : X) (u : NegativeBaseChange D R) :
    (modifiedFormTriangularRelations D R).negPos μ u 1 =
      negativeToForm D R R u • ModifiedForm.idem D R μ := by
  simp [modifiedFormTriangularRelations]

/-- In the modified form, `u 1_μ v` is the product of `u 1_μ` and `v 1_(μ-ν)`, for `u` in the
positive half and `v` of degree `ν` in the negative half. -/
theorem modifiedFormTriangularRelations_posNeg_of_mem (μ : X) (u : PositiveBaseChange D R) {ν : X}
    {v : NegativeBaseChange D R} (hv : v ∈ (negativeGrading D R).piece ν) :
    (modifiedFormTriangularRelations D R).posNeg μ u v =
      (positiveToForm D R R u • ModifiedForm.idem D R μ) *
        (negativeToForm D R R v • ModifiedForm.idem D R (μ - ν)) := by
  rw [modifiedFormTriangularRelations,
    ModifiedFormTriangularRelations.equiv_symm_posNeg_of_mem _ μ u hv,
    modifiedFormRelations_positive, modifiedFormRelations_negative]

/-- In the modified form, `u 1_μ v` is the product of `u 1_μ` and `v 1_(μ-ν)`, for `u` in the
negative half and `v` of degree `ν` in the positive half. -/
theorem modifiedFormTriangularRelations_negPos_of_mem (μ : X) (u : NegativeBaseChange D R) {ν : X}
    {v : PositiveBaseChange D R} (hv : v ∈ (positiveGrading D R).piece ν) :
    (modifiedFormTriangularRelations D R).negPos μ u v =
      (negativeToForm D R R u • ModifiedForm.idem D R μ) *
        (positiveToForm D R R v • ModifiedForm.idem D R (μ - ν)) := by
  rw [modifiedFormTriangularRelations,
    ModifiedFormTriangularRelations.equiv_symm_negPos_of_mem _ μ u hv,
    modifiedFormRelations_positive, modifiedFormRelations_negative]

/-- In the modified form, `u 1_μ Fᵢ^(n)` is the product of `u 1_μ` and `Fᵢ^(n) 1_(μ+nαᵢ)`. -/
@[simp]
theorem modifiedFormTriangularRelations_posNeg_dividedF (μ : X) (u : PositiveBaseChange D R) (i : ι)
    (n : ℕ) : (modifiedFormTriangularRelations D R).posNeg μ u (negativeDividedF D R i n) =
      (positiveToForm D R R u • ModifiedForm.idem D R μ) *
        (specializedDividedF D R i n • ModifiedForm.idem D R (μ + n • D.root i)) := by
  simp [modifiedFormTriangularRelations]

/-- In the modified form, `u 1_μ Eᵢ^(n)` is the product of `u 1_μ` and `Eᵢ^(n) 1_(μ-nαᵢ)`. -/
@[simp]
theorem modifiedFormTriangularRelations_negPos_dividedE (μ : X) (u : NegativeBaseChange D R) (i : ι)
    (n : ℕ) : (modifiedFormTriangularRelations D R).negPos μ u (positiveDividedE D R i n) =
      (negativeToForm D R R u • ModifiedForm.idem D R μ) *
        (specializedDividedE D R i n • ModifiedForm.idem D R (μ - n • D.root i)) := by
  simp [modifiedFormTriangularRelations]

end TauCeti.QuantizedEnvelopingAlgebra
