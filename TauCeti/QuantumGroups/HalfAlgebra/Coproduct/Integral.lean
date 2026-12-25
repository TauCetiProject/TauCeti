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

import TauCeti.QuantumGroups.QuantumInteger.BraidedTensorProduct

/-!
# The braided coproduct of Lusztig's integral half

Let `K` be the field of fractions of `ℤ[v, v⁻¹]`. The braided coproduct of the half algebra over `K`
restricts to Lusztig's integral half: if the integral half is flat over `ℤ[v, v⁻¹]`, then it has a
graded algebra homomorphism `Δ` to its braided tensor square with
`Δ θᵢ^(n) = ∑ a + b = n, vᵢ^(a * b) • θᵢ^(a) ⊗ θᵢ^(b)`, where `vᵢ = v^(dᵢ)`. It is coassociative and
the augmentation is a two-sided counit. The base change of `Δ` to a commutative `ℤ[v, v⁻¹]`-algebra
`R`, for instance to a field in which `v` is a root of unity, is given by the same formula.

## Main definitions

* `TauCeti.laurentBicharacter`: the bicharacter `v^(μ, ν)` with values in a `ℤ[v, v⁻¹]`-algebra.
* `TauCeti.halfDividedComul`: the coproduct of the integral half.
* `TauCeti.specializedHalfDividedComul`: its base change.

## Main results

* `TauCeti.halfDividedComul_halfDividedGenerator`,
  `TauCeti.specializedHalfDividedComul_halfDividedGenerator`: the formulas on divided powers.
* `TauCeti.halfDividedComul_coassoc`, `TauCeti.augmentLeft_comp_halfDividedComul`,
  `TauCeti.augmentRight_comp_halfDividedComul`: coassociativity and counits.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §1.4.2.
* S. D. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of
  unity*, Commun. Contemp. Math. 18 (2016), arXiv:1406.0865.
-/

public section

open LaurentPolynomial TauCeti.BraidedTensorProduct
open scoped TensorProduct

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

variable [IsFractionRing ℤ[T;T⁻¹] K] [Module.Flat ℤ[T;T⁻¹] (halfDividedForm D K)]

private theorem exists_halfDividedComul :
    ∃ Δ : halfDividedPiece D K →ₐᵍ[ℤ[T;T⁻¹]]
        grading (halfDividedPiece D K) (halfDividedPiece D K) (laurentBicharacter D ℤ[T;T⁻¹]),
      ∀ i n, Δ (halfDividedGenerator D K i n) = ∑ p ∈ Finset.antidiagonal n,
        (T (D.symmetrizer i : ℤ) : ℤ[T;T⁻¹]) ^ (p.1 * p.2) •
          tmul _ _ _ (halfDividedGenerator D K i p.1) (halfDividedGenerator D K i p.2) := by
  refine exists_dividedPower_of_isBaseChange (laurentBicharacter_apply_eq_algebraMap D K)
    (IsFractionRing.injective _ K) (halfDividedForm D K).val (isBaseChange_halfDividedForm D K)
    (fun _ _ h ↦ mem_halfDividedPiece_iff.mp h)
    (halfComul χD hD _ (laurentBicharacter_single_single D K))
    (adjoin_range_halfDividedGenerator D K) fun i n ↦ ?_
  simpa using halfComul_quantumDividedPower D K i n

/-- **The braided coproduct of the integral half**, for `K` the field of fractions of `ℤ[v, v⁻¹]`
and the integral half flat over `ℤ[v, v⁻¹]`: the graded algebra homomorphism to the braided tensor
square with `θᵢ^(n) ↦ ∑ a + b = n, vᵢ^(a * b) • θᵢ^(a) ⊗ θᵢ^(b)`. -/
def halfDividedComul : halfDividedPiece D K →ₐᵍ[ℤ[T;T⁻¹]]
    grading (halfDividedPiece D K) (halfDividedPiece D K) (laurentBicharacter D ℤ[T;T⁻¹]) :=
  (exists_halfDividedComul D K).choose

/-- The coproduct of the integral half on the divided powers. -/
theorem halfDividedComul_halfDividedGenerator (i : ι) (n : ℕ) :
    halfDividedComul D K (halfDividedGenerator D K i n) = ∑ p ∈ Finset.antidiagonal n,
      (T (D.symmetrizer i : ℤ) : ℤ[T;T⁻¹]) ^ (p.1 * p.2) •
        tmul _ _ _ (halfDividedGenerator D K i p.1) (halfDividedGenerator D K i p.2) :=
  (exists_halfDividedComul D K).choose_spec i n

/-- The coproduct of the integral half is coassociative. -/
theorem halfDividedComul_coassoc :
    ((assocGraded (halfDividedPiece D K) (halfDividedPiece D K) (halfDividedPiece D K)
        (laurentBicharacter D ℤ[T;T⁻¹])).comp
      (mapGraded _ (halfDividedComul D K) (.id ℤ[T;T⁻¹] (halfDividedPiece D K)))).comp
        (halfDividedComul D K) =
      (mapGraded _ (.id ℤ[T;T⁻¹] (halfDividedPiece D K)) (halfDividedComul D K)).comp
        (halfDividedComul D K) :=
  coassoc_of_dividedPower (halfDividedComul_halfDividedGenerator D K)
    (adjoin_range_halfDividedGenerator D K)

/-- The augmentation is a left counit of the coproduct of the integral half. -/
theorem augmentLeft_comp_halfDividedComul :
    (augmentLeft _ _ _ (halfDividedAugmentation D K) (halfDividedAugmentation_of_mem D K)).comp
      (halfDividedComul D K).toAlgHom = AlgHom.id ℤ[T;T⁻¹] (halfDividedForm D K) :=
  augmentLeft_comp_of_dividedPower (halfDividedComul_halfDividedGenerator D K)
    (adjoin_range_halfDividedGenerator D K) _ (halfDividedGenerator_zero D K)
    fun i _ hn ↦ halfDividedAugmentation_halfDividedGenerator D K i hn

/-- The augmentation is a right counit of the coproduct of the integral half. -/
theorem augmentRight_comp_halfDividedComul :
    (augmentRight _ _ _ (halfDividedAugmentation D K) (halfDividedAugmentation_of_mem D K)).comp
      (halfDividedComul D K).toAlgHom = AlgHom.id ℤ[T;T⁻¹] (halfDividedForm D K) :=
  augmentRight_comp_of_dividedPower (halfDividedComul_halfDividedGenerator D K)
    (adjoin_range_halfDividedGenerator D K) _ (halfDividedGenerator_zero D K)
    fun i _ hn ↦ halfDividedAugmentation_halfDividedGenerator D K i hn

variable (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R]

omit [IsFractionRing ℤ[T;T⁻¹] K] [Module.Flat ℤ[T;T⁻¹] (halfDividedForm D K)] in
/-- The multidegree components of the base change of the integral half to `R`. -/
abbrev specializedHalfDividedPiece :
    (ι →₀ ℕ) → Submodule R (R ⊗[ℤ[T;T⁻¹]] halfDividedForm D K) :=
  fun ν ↦ (halfDividedPiece D K ν).baseChange R

/-- **The braided coproduct of the specialized half**: the base change of the coproduct of the
integral half to a commutative `ℤ[v, v⁻¹]`-algebra `R`, for instance to a field in which `v` is a
root of unity. -/
def specializedHalfDividedComul :
    GradedAlgHom R (B := BraidedTensorProduct R (specializedHalfDividedPiece D K R)
        (specializedHalfDividedPiece D K R) (laurentBicharacter D R))
      (specializedHalfDividedPiece D K R)
      (grading (specializedHalfDividedPiece D K R) (specializedHalfDividedPiece D K R)
        (laurentBicharacter D R)) :=
  baseChangeHom (laurentBicharacter_apply_eq_algebraMap D R) (halfDividedComul D K)

theorem specializedHalfDividedComul_def : specializedHalfDividedComul D K R =
    baseChangeHom (laurentBicharacter_apply_eq_algebraMap D R) (halfDividedComul D K) := (rfl)

/-- The coproduct of the specialized half on the divided powers. -/
theorem specializedHalfDividedComul_halfDividedGenerator (i : ι) (n : ℕ) :
    specializedHalfDividedComul D K R (1 ⊗ₜ halfDividedGenerator D K i n) =
      ∑ p ∈ Finset.antidiagonal n,
        algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i : ℤ)) ^ (p.1 * p.2) •
          tmul _ _ _ (1 ⊗ₜ halfDividedGenerator D K i p.1)
            (1 ⊗ₜ halfDividedGenerator D K i p.2) := by
  rw [specializedHalfDividedComul_def]
  exact baseChangeHom_dividedPower _ (halfDividedComul_halfDividedGenerator D K i n)

omit [IsFractionRing ℤ[T;T⁻¹] K] [Module.Flat ℤ[T;T⁻¹] (halfDividedForm D K)] in
/-- The divided powers of the simple generators generate the specialized half. -/
theorem adjoin_range_one_tmul_halfDividedGenerator :
    Algebra.adjoin R (Set.range fun p : ι × ℕ ↦
      (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] halfDividedGenerator D K p.1 p.2) = ⊤ := by
  have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := R) _
    (adjoin_range_halfDividedGenerator D K)
  rwa [← Set.range_comp, Function.comp_def] at h

end TauCeti
