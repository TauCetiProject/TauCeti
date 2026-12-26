/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Braiding
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf
public import TauCeti.QuantumGroups.HalfAlgebra.IntegralForm
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.DividedPower

import TauCeti.Algebra.HopfAlgebra.Form.LaurentPolynomial
import TauCeti.QuantumGroups.QuantumInteger.BraidedTensorProduct

/-!
# The braided coproduct of the specialized half

Let `K` be the field of fractions of `ℤ[v, v⁻¹]`, let `A` be Lusztig's integral half inside the half
algebra over `K` (`TauCeti.halfDividedForm`), and let `R` be a commutative `ℤ[v, v⁻¹]`-algebra. This
file constructs the braided coproduct of the specialized half `R ⊗ A`: a graded algebra homomorphism
`Δ` to its braided tensor square with
`Δ θᵢ^(n) = ∑ a + b = n, vᵢ^(a * b) • θᵢ^(a) ⊗ θᵢ^(b)`, where `vᵢ = v^(dᵢ)`. It is coassociative and
the augmentation is a two-sided counit.

The construction assumes that the kernel of the map from the tensor cube of `A` over `ℤ[v, v⁻¹]` to
that of the half algebra over `K` vanishes after base change to `R`
(`TauCeti.IsHalfDividedFormTensorSeparated`). This is proved for every Cartan datum if `R` is a
`ℚ`-algebra, in particular for every field of characteristic zero, at every value of `v`, including
all roots of unity. It also holds for every `R`, for instance for `R = ℤ[v, v⁻¹]`, if `A` is flat
over `ℤ[v, v⁻¹]`; flatness of `A` is not proved here.

## Main definitions

* `TauCeti.laurentBicharacter`: the bicharacter `v^(μ, ν)` with values in a `ℤ[v, v⁻¹]`-algebra.
* `TauCeti.IsHalfDividedFormTensorSeparated`: the condition on `R`.
* `TauCeti.specializedHalfDividedComul`: the coproduct of the specialized half.
* `TauCeti.specializedHalfDividedAugmentation`: its counit.

## Main results

* `TauCeti.halfComul_quantumDividedPower`: the coproduct of a divided power over `K`.
* `TauCeti.specializedHalfDividedComul_halfDividedGenerator`: the formula on divided powers.
* `TauCeti.specializedHalfDividedComul_coassoc`,
  `TauCeti.augmentLeft_comp_specializedHalfDividedComul`,
  `TauCeti.augmentRight_comp_specializedHalfDividedComul`: coassociativity and counits.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §1.4.2.
* S. D. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of
  unity*, Commun. Contemp. Math. 18 (2016), arXiv:1406.0865.
-/

public section

open LaurentPolynomial TauCeti.BraidedTensorProduct
open scoped TensorProduct nonZeroDivisors

noncomputable section

namespace TauCeti

section LaurentBicharacter

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The bicharacter `v^(μ, ν)` on multidegrees with values in a `ℤ[v, v⁻¹]`-algebra. -/
def laurentBicharacter (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R] :
    AddChar (ι →₀ ℕ) (AddChar (ι →₀ ℕ) R) :=
  cartanBicharacter D.toSymmetrizableDatum
    (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (isUnit_T 1).unit)

theorem laurentBicharacter_def (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R] :
    laurentBicharacter D R = cartanBicharacter D.toSymmetrizableDatum
      (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (isUnit_T 1).unit) := (rfl)

/-- The bicharacter with values in `R` is the image of the one with values in `ℤ[v, v⁻¹]`. -/
theorem laurentBicharacter_apply_eq_algebraMap (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R]
    (μ ν : ι →₀ ℕ) : laurentBicharacter D R μ ν =
      algebraMap ℤ[T;T⁻¹] R (laurentBicharacter D ℤ[T;T⁻¹] μ ν) := by
  rw [laurentBicharacter_def, laurentBicharacter_def, cartanBicharacter_map, cartanBicharacter_map]
  simp

/-- Over a field, the values on simple degrees are the Cartan braiding scalars. -/
theorem laurentBicharacter_single_single (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K] (i j : ι) :
    laurentBicharacter D K (Finsupp.single i 1) (Finsupp.single j 1) =
      cartanBraiding D (laurentParameter K) i j := by
  have h : Units.map (algebraMap ℤ[T;T⁻¹] K : ℤ[T;T⁻¹] →* K) (isUnit_T 1).unit =
      Units.mk0 (laurentParameter K) (laurentParameter_ne_zero K) :=
    Units.ext (laurentParameter_def K).symm
  rw [laurentBicharacter_def, h, cartanBicharacter_mk0_single_single]

end LaurentBicharacter

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "χD" => cartanBraiding D v
local notation "hD" => cartanBraiding_symm D v
local notation "θ" => halfGenerator χD hD

/-- The braided coproduct of a divided power of a simple generator:
`Δ θᵢ^(n) = ∑ a + b = n, vᵢ^(a * b) • θᵢ^(a) ⊗ θᵢ^(b)`, if `ℤ[v, v⁻¹]` embeds in `K`. -/
theorem halfComul_quantumDividedPower [FaithfulSMul ℤ[T;T⁻¹] K] (i : ι) (n : ℕ) :
    halfComul χD hD (laurentBicharacter D K) (laurentBicharacter_single_single D K)
        (quantumDividedPower (v ^ D.symmetrizer i) (θ i) n) =
      ∑ p ∈ Finset.antidiagonal n, (v ^ D.symmetrizer i) ^ (p.1 * p.2) •
        tmul _ _ _ (quantumDividedPower (v ^ D.symmetrizer i) (θ i) p.1)
          (quantumDividedPower (v ^ D.symmetrizer i) (θ i) p.2) := by
  have hi := (isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)
  rw [map_quantumDividedPower, halfComul_generator]
  refine quantumDividedPower_tmul_one_add_one_tmul _ _ _
    (halfGenerator_mem_halfGradedPiece χD hD i) (halfGenerator_mem_halfGradedPiece χD hD i) ?_
    (quantumFactorial_ne_zero hi n)
  rw [laurentBicharacter_single_single, cartanBraiding_apply, D.cartan_apply_self]
  exact zpow_natCast _ 2

section Specialization

/-- The multidegree components of the base change of the integral half to `R`. The type names the
module structure that comes from the algebra structure, because the instances on iterated braided
tensor products are found only for that form. -/
def specializedHalfDividedPiece (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R] :
    (ι →₀ ℕ) → @Submodule R (R ⊗[ℤ[T;T⁻¹]] halfDividedForm D K) _
      Semiring.toAddCommMonoid Algebra.toModule :=
  fun ν ↦ (halfDividedPiece D K ν).baseChange R

theorem specializedHalfDividedPiece_def (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R]
    (ν : ι →₀ ℕ) :
    specializedHalfDividedPiece D K R ν = (halfDividedPiece D K ν).baseChange R := (rfl)

instance instGradedAlgebraSpecializedHalfDividedPiece (R : Type*) [CommSemiring R]
    [Algebra ℤ[T;T⁻¹] R] : GradedAlgebra (specializedHalfDividedPiece D K R) :=
  inferInstanceAs (GradedAlgebra fun ν ↦ (halfDividedPiece D K ν).baseChange R)

/-- The divided powers of the simple generators generate the specialized half. -/
theorem adjoin_range_one_tmul_halfDividedGenerator (R : Type*) [CommSemiring R]
    [Algebra ℤ[T;T⁻¹] R] :
    Algebra.adjoin R (Set.range fun p : ι × ℕ ↦
      (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] halfDividedGenerator D K p.1 p.2) = ⊤ := by
  have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := R) _
    (adjoin_range_halfDividedGenerator D K)
  rwa [← Set.range_comp, Function.comp_def] at h

section Augmentation

variable [FaithfulSMul ℤ[T;T⁻¹] K] (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R]

/-- The augmentation of the specialized half: the base change of that of the integral half. -/
def specializedHalfDividedAugmentation : R ⊗[ℤ[T;T⁻¹]] halfDividedForm D K →ₐ[R] R :=
  (Algebra.TensorProduct.rid ℤ[T;T⁻¹] R R).toAlgHom.comp
    (Algebra.TensorProduct.map (.id R R) (halfDividedAugmentation D K))

@[simp]
theorem specializedHalfDividedAugmentation_tmul (r : R) (x : halfDividedForm D K) :
    specializedHalfDividedAugmentation D K R (r ⊗ₜ x) = halfDividedAugmentation D K x • r := by
  simp [specializedHalfDividedAugmentation]

/-- The augmentation of the specialized half vanishes in nonzero multidegrees. -/
theorem specializedHalfDividedAugmentation_of_mem ⦃ν : ι →₀ ℕ⦄
    ⦃x : R ⊗[ℤ[T;T⁻¹]] halfDividedForm D K⦄ (hν : ν ≠ 0)
    (hx : x ∈ specializedHalfDividedPiece D K R ν) :
    specializedHalfDividedAugmentation D K R x = 0 := by
  have h : specializedHalfDividedPiece D K R ν ≤
      (specializedHalfDividedAugmentation D K R).toLinearMap.ker := by
    rw [specializedHalfDividedPiece_def, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    simp [halfDividedAugmentation_of_mem D K hν hy]
  exact h hx

end Augmentation

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- The condition on `R` under which the coproduct of the half algebra over `K` descends to the
specialized half `R ⊗ A`, for `A` the integral half: the kernel of the map from
`A ⊗ (A ⊗ A)` over `ℤ[v, v⁻¹]` to the tensor cube over `K` of the half algebra vanishes after base
change to `R`. -/
abbrev IsHalfDividedFormTensorSeparated : Prop :=
  (halfDividedForm D K).IsTensorSeparated K R

section IsFractionRing

variable [IsFractionRing ℤ[T;T⁻¹] K]

/-- The condition holds for every `ℚ`-algebra `R` and every Cartan datum, so for every field of
characteristic zero and every value of `v` in it. -/
instance [Algebra ℚ R] : IsHalfDividedFormTensorSeparated D K R :=
  .of_rat_algebra (span_halfDividedForm_eq_top D K) R

/-- If the integral half is flat over `ℤ[v, v⁻¹]`, the condition holds for every `R`. -/
instance [Module.Flat ℤ[T;T⁻¹] (halfDividedForm D K)] :
    IsHalfDividedFormTensorSeparated D K R :=
  have : IsHalfDividedFormTensorSeparated D K ℤ[T;T⁻¹] :=
    .of_flat ℤ[T;T⁻¹]⁰ (span_halfDividedForm_eq_top D K) le_rfl
  .of_isScalarTower (S := ℤ[T;T⁻¹]) R

end IsFractionRing

variable [FaithfulSMul ℤ[T;T⁻¹] K] [IsHalfDividedFormTensorSeparated D K R]

private theorem exists_specializedHalfDividedComul :
    ∃ Δ : GradedAlgHom R (B := BraidedTensorProduct R (specializedHalfDividedPiece D K R)
          (specializedHalfDividedPiece D K R) (laurentBicharacter D R))
        (specializedHalfDividedPiece D K R)
        (grading (specializedHalfDividedPiece D K R) (specializedHalfDividedPiece D K R)
          (laurentBicharacter D R)),
      ∀ i n, Δ (1 ⊗ₜ halfDividedGenerator D K i n) = ∑ p ∈ Finset.antidiagonal n,
        algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i : ℤ)) ^ (p.1 * p.2) •
          tmul _ _ _ (1 ⊗ₜ halfDividedGenerator D K i p.1)
            (1 ⊗ₜ halfDividedGenerator D K i p.2) := by
  refine exists_dividedPower_of_isTensorSeparated
    (laurentBicharacter_apply_eq_algebraMap D K) (laurentBicharacter_apply_eq_algebraMap D R)
    (fun _ _ h ↦ mem_halfDividedPiece_iff.mp h)
    (halfComul χD hD _ (laurentBicharacter_single_single D K))
    (adjoin_range_halfDividedGenerator D K) fun i n ↦ ?_
  simpa using halfComul_quantumDividedPower D K i n

/-- **The braided coproduct of the specialized half** `R ⊗ A`, for `A` the integral half and `R` a
commutative `ℤ[v, v⁻¹]`-algebra with `IsHalfDividedFormTensorSeparated D K R`, for instance any
`ℚ`-algebra: the graded algebra homomorphism to the braided tensor square with
`θᵢ^(n) ↦ ∑ a + b = n, vᵢ^(a * b) • θᵢ^(a) ⊗ θᵢ^(b)`. -/
def specializedHalfDividedComul :
    GradedAlgHom R (B := BraidedTensorProduct R (specializedHalfDividedPiece D K R)
        (specializedHalfDividedPiece D K R) (laurentBicharacter D R))
      (specializedHalfDividedPiece D K R)
      (grading (specializedHalfDividedPiece D K R) (specializedHalfDividedPiece D K R)
        (laurentBicharacter D R)) :=
  (exists_specializedHalfDividedComul D K R).choose

/-- The coproduct of the specialized half on the divided powers. -/
theorem specializedHalfDividedComul_halfDividedGenerator (i : ι) (n : ℕ) :
    specializedHalfDividedComul D K R (1 ⊗ₜ halfDividedGenerator D K i n) =
      ∑ p ∈ Finset.antidiagonal n,
        algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i : ℤ)) ^ (p.1 * p.2) •
          tmul _ _ _ (1 ⊗ₜ halfDividedGenerator D K i p.1)
            (1 ⊗ₜ halfDividedGenerator D K i p.2) :=
  (exists_specializedHalfDividedComul D K R).choose_spec i n

/-- The coproduct of the specialized half is coassociative. -/
theorem specializedHalfDividedComul_coassoc :
    ((assocGraded (specializedHalfDividedPiece D K R) (specializedHalfDividedPiece D K R)
        (specializedHalfDividedPiece D K R) (laurentBicharacter D R)).comp
      (mapGraded _ (specializedHalfDividedComul D K R)
        (.id R (specializedHalfDividedPiece D K R)))).comp
          (specializedHalfDividedComul D K R) =
      (mapGraded _ (.id R (specializedHalfDividedPiece D K R))
        (specializedHalfDividedComul D K R)).comp (specializedHalfDividedComul D K R) :=
  coassoc_of_dividedPower (specializedHalfDividedComul_halfDividedGenerator D K R)
    (adjoin_range_one_tmul_halfDividedGenerator D K R)

/-- The augmentation is a left counit of the coproduct of the specialized half. -/
theorem augmentLeft_comp_specializedHalfDividedComul :
    (augmentLeft _ _ _ (specializedHalfDividedAugmentation D K R)
        (specializedHalfDividedAugmentation_of_mem D K R)).comp
      (specializedHalfDividedComul D K R).toAlgHom =
        AlgHom.id R (R ⊗[ℤ[T;T⁻¹]] halfDividedForm D K) :=
  augmentLeft_comp_of_dividedPower (specializedHalfDividedComul_halfDividedGenerator D K R)
    (adjoin_range_one_tmul_halfDividedGenerator D K R) _
    (fun i ↦ by rw [halfDividedGenerator_zero, Algebra.TensorProduct.one_def])
    fun i _ hn ↦ by simp [hn]

/-- The augmentation is a right counit of the coproduct of the specialized half. -/
theorem augmentRight_comp_specializedHalfDividedComul :
    (augmentRight _ _ _ (specializedHalfDividedAugmentation D K R)
        (specializedHalfDividedAugmentation_of_mem D K R)).comp
      (specializedHalfDividedComul D K R).toAlgHom =
        AlgHom.id R (R ⊗[ℤ[T;T⁻¹]] halfDividedForm D K) :=
  augmentRight_comp_of_dividedPower (specializedHalfDividedComul_halfDividedGenerator D K R)
    (adjoin_range_one_tmul_halfDividedGenerator D K R) _
    (fun i ↦ by rw [halfDividedGenerator_zero, Algebra.TensorProduct.one_def])
    fun i _ hn ↦ by simp [hn]

end Specialization

end TauCeti
