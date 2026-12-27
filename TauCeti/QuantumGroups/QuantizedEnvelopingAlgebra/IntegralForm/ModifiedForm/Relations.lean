/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.PositiveBaseChange
import TauCeti.Algebra.Algebra.Subalgebra.Generators
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.Commutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.DividedPower
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Vandermonde

/-!
# The relations of the modified form

Let `D` be a Cartan datum, `R` a commutative `ℤ[v, v⁻¹]`-algebra and `U_R` the specialization of
Lusztig's integral form. This file states relations between the elements `1_μ` and `u 1_μ` of the
modified form `⨁_μ U_R 1_μ`, with `u` in one of the halves `R ⊗ U_A⁺` and `R ⊗ U_A⁻`, and proves
that they hold there. They are the relations of the halves, the weights of the `Eᵢ^(n) 1_μ` and
`Fᵢ^(n) 1_μ`, the orthogonality of the idempotents `1_μ`, and the commutation of the `Eᵢ^(a)` with
the `Fⱼ^(b)`. This file does not prove that they present the modified form.

The formula for `Fᵢ^(a) Eᵢ^(b) 1_μ` is not among the relations. It follows from them
(`ModifiedFormRelations.negative_mul_positive`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormRelations`: a family of elements of an algebra,
  not necessarily with a unit, that satisfies the relations.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormRelations.map`: the image of such a family under
  a homomorphism.
* `TauCeti.QuantizedEnvelopingAlgebra.modifiedFormRelations`: the elements of the modified form.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedFormRelations.negative_mul_positive`: the formula for
  `Fᵢ^(a) Eᵢ^(b) 1_μ`.

## References

* K. McGerty, *Hall algebras and quantum Frobenius*, Duke Math. J. 154 (2010), Lemma 2.2.
* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §§23.1, 31.1.3.
-/

public section

open Finset LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  (B : Type*) [NonUnitalNonAssocSemiring B] [Module R B]

/-- The value in `R` of the Gaussian binomial `[c choose t]` in `vᵢ = v^(dᵢ)`. -/
local notation "⟦" c ", " t "⟧[" i "]" => algebraMap ℤ[T;T⁻¹] R
  (laurentEval (genericUnit ℤ ^ CartanDatum.symmetrizer D i) (signedLaurentQuantumBinomial c t))

/-- The relations of the modified form, for elements `idem μ`, `positive μ u` and `negative μ u` of
an algebra `B`, not necessarily with a unit, which stand for `1_μ`, `u 1_μ` with `u ∈ R ⊗ U_A⁺` and
`u 1_μ` with `u ∈ R ⊗ U_A⁻`. -/
@[ext]
structure ModifiedFormRelations where
  /-- The element for `1_μ`. -/
  idem : X → B
  /-- The elements for `u 1_μ`, `u ∈ R ⊗ U_A⁺`. -/
  positive : X → PositiveBaseChange D R →ₗ[R] B
  /-- The elements for `u 1_μ`, `u ∈ R ⊗ U_A⁻`. -/
  negative : X → NegativeBaseChange D R →ₗ[R] B
  idem_mul_idem_self (μ : X) : idem μ * idem μ = idem μ
  idem_mul_idem_of_ne {μ ν : X} (h : μ ≠ ν) : idem μ * idem ν = 0
  positive_one (μ : X) : positive μ 1 = idem μ
  negative_one (μ : X) : negative μ 1 = idem μ
  /-- `u Eᵢ^(n) 1_μ = (u 1_(μ+nαᵢ)) (Eᵢ^(n) 1_μ)`. -/
  positive_mul (μ : X) (u : PositiveBaseChange D R) (i : ι) (n : ℕ) :
    positive μ (u * positiveDividedE D R i n) =
      positive (μ + n • D.root i) u * positive μ (positiveDividedE D R i n)
  /-- `u Fᵢ^(n) 1_μ = (u 1_(μ-nαᵢ)) (Fᵢ^(n) 1_μ)`. -/
  negative_mul (μ : X) (u : NegativeBaseChange D R) (i : ι) (n : ℕ) :
    negative μ (u * negativeDividedF D R i n) =
      negative (μ - n • D.root i) u * negative μ (negativeDividedF D R i n)
  /-- `Eᵢ^(a) Fⱼ^(b) 1_μ = Fⱼ^(b) Eᵢ^(a) 1_μ` for `i ≠ j`. -/
  positive_mul_negative_of_ne {i j : ι} (h : i ≠ j) (a b : ℕ) (μ : X) :
    positive (μ - b • D.root j) (positiveDividedE D R i a) *
        negative μ (negativeDividedF D R j b) =
      negative (μ + a • D.root i) (negativeDividedF D R j b) *
        positive μ (positiveDividedE D R i a)
  /-- `Eᵢ^(a) Fᵢ^(b) 1_μ = ∑ₜ [⟨μ, hᵢ⟩ + a - b choose t] Fᵢ^(b-t) Eᵢ^(a-t) 1_μ`, with the binomial
  in `vᵢ`. -/
  positive_mul_negative (i : ι) (a b : ℕ) (μ : X) :
    positive (μ - b • D.root i) (positiveDividedE D R i a) *
        negative μ (negativeDividedF D R i b) =
      ∑ t ∈ range (min a b + 1),
        ⟦D.pairing μ (D.coroot i) + a - b, t⟧[i] •
        (negative (μ + (a - t) • D.root i) (negativeDividedF D R i (b - t)) *
          positive μ (positiveDividedE D R i (a - t)))

namespace ModifiedFormRelations

/-- If `L 1` is idempotent, then `L u * L 1 = L u` for all `u`. This has to be checked only if the
algebra has a generator; otherwise it consists of the multiples of `1`. -/
private theorem apply_mul_apply_one {S A M κ : Type*} [CommSemiring S] [Semiring A] [Algebra S A]
    [NonUnitalNonAssocSemiring M] [Module S M] [IsScalarTower S M M] {a : κ → A}
    (ha : Algebra.adjoin S (Set.range a) = ⊤) {L : A →ₗ[S] M} (h1 : L 1 * L 1 = L 1)
    (h : κ → ∀ u, L u * L 1 = L u) (u : A) : L u * L 1 = L u := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
  · obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 (show u ∈ (⊥ : Subalgebra S A) by
      rw [← Algebra.adjoin_range_of_isEmpty S a, ha]
      exact Algebra.mem_top)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_mul_assoc, h1]
  · exact h k u

attribute [simp] idem_mul_idem_self positive_one negative_one

variable {D R B} (rel : ModifiedFormRelations D R B)

/-- `Eᵢ^(n) 1_μ` has left weight `μ + nαᵢ`. -/
@[simp]
theorem idem_mul_positive (μ : X) (i : ι) (n : ℕ) :
    rel.idem (μ + n • D.root i) * rel.positive μ (positiveDividedE D R i n) =
      rel.positive μ (positiveDividedE D R i n) := by
  rw [← rel.positive_one, ← rel.positive_mul, one_mul]

/-- `Fᵢ^(n) 1_μ` has left weight `μ - nαᵢ`. -/
@[simp]
theorem idem_mul_negative (μ : X) (i : ι) (n : ℕ) :
    rel.idem (μ - n • D.root i) * rel.negative μ (negativeDividedF D R i n) =
      rel.negative μ (negativeDividedF D R i n) := by
  rw [← rel.negative_one, ← rel.negative_mul, one_mul]

/-- `u 1_μ` has right weight `μ`, for `u` in the positive half. -/
@[simp]
theorem positive_mul_idem [IsScalarTower R B B] (μ : X) (u : PositiveBaseChange D R) :
    rel.positive μ u * rel.idem μ = rel.positive μ u := by
  rw [← rel.positive_one]
  refine apply_mul_apply_one (adjoin_range_positiveDividedE D R) (by simp) (fun p u => ?_) u
  simpa using (rel.positive_mul μ u p.1 0).symm

/-- `u 1_μ` has right weight `μ`, for `u` in the negative half. -/
@[simp]
theorem negative_mul_idem [IsScalarTower R B B] (μ : X) (u : NegativeBaseChange D R) :
    rel.negative μ u * rel.idem μ = rel.negative μ u := by
  rw [← rel.negative_one]
  refine apply_mul_apply_one (adjoin_range_negativeDividedF D R) (by simp) (fun p u => ?_) u
  simpa using (rel.negative_mul μ u p.1 0).symm

section Orthogonal

variable {B : Type*} [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B]
  (rel : ModifiedFormRelations D R B)

/-- `(u 1_μ) 1_ν = 0` for `μ ≠ ν` and `u` in the positive half. -/
theorem positive_mul_idem_of_ne {μ ν : X} (h : μ ≠ ν) (u : PositiveBaseChange D R) :
    rel.positive μ u * rel.idem ν = 0 := by
  rw [← rel.positive_mul_idem, mul_assoc, rel.idem_mul_idem_of_ne h, mul_zero]

/-- `(u 1_μ) 1_ν = 0` for `μ ≠ ν` and `u` in the negative half. -/
theorem negative_mul_idem_of_ne {μ ν : X} (h : μ ≠ ν) (u : NegativeBaseChange D R) :
    rel.negative μ u * rel.idem ν = 0 := by
  rw [← rel.negative_mul_idem, mul_assoc, rel.idem_mul_idem_of_ne h, mul_zero]

end Orthogonal

/-- `Fᵢ^(a) Eᵢ^(b) 1_μ = ∑_{t ≤ min a b} [-⟨μ, hᵢ⟩ + a - b choose t] Eᵢ^(b-t) Fᵢ^(a-t) 1_μ`, with
the binomial in `vᵢ`, for every family that satisfies the relations of the modified form. The
relations for the products `Eᵢ^(b-s) Fᵢ^(a-s) 1_μ` form a unitriangular system, whose coefficients
depend on `⟨μ, hᵢ⟩ + b - a` only. -/
theorem negative_mul_positive (i : ι) (a b : ℕ) (μ : X) :
    rel.negative (μ + b • D.root i) (negativeDividedF D R i a) *
        rel.positive μ (positiveDividedE D R i b) =
      ∑ t ∈ range (min a b + 1), ⟦-D.pairing μ (D.coroot i) + a - b, t⟧[i] •
        (rel.positive (μ - (a - t) • D.root i) (positiveDividedE D R i (b - t)) *
          rel.negative μ (negativeDividedF D R i (a - t))) := by
  let f : ℤ[T;T⁻¹] →+* R := (algebraMap ℤ[T;T⁻¹] R).comp
    (laurentEval (R := ℤ) (genericUnit ℤ ^ D.symmetrizer i)).toRingHom
  have hc : -D.pairing μ (D.coroot i) + a - b = -(D.pairing μ (D.coroot i) + b - a) := by ring
  rw [hc]
  refine f.eq_sum_signedLaurentQuantumBinomial_neg_smul (N := min a b)
    (x := fun s => rel.positive (μ - (a - s) • D.root i) (positiveDividedE D R i (b - s)) *
      rel.negative μ (negativeDividedF D R i (a - s)))
    (y := fun s => rel.negative (μ + (b - s) • D.root i) (negativeDividedF D R i (a - s)) *
      rel.positive μ (positiveDividedE D R i (b - s))) (D.pairing μ (D.coroot i) + b - a)
    fun s hs => ?_
  have hN : min (b - s) (a - s) + 1 = min a b + 1 - s := by omega
  have hc' : D.pairing μ (D.coroot i) + (b - s : ℕ) - (a - s : ℕ) =
      D.pairing μ (D.coroot i) + b - a := by
    rw [Nat.cast_sub (hs.trans (min_le_left a b)), Nat.cast_sub (hs.trans (min_le_right a b))]
    ring
  have h := rel.positive_mul_negative i (b - s) (a - s) μ
  simp only [hN, hc', Nat.sub_sub] at h
  exact h

section Map

variable {B' : Type*} [NonUnitalNonAssocSemiring B'] [Module R B'] (f : B →ₙₐ[R] B')

/-- The image of a family under a homomorphism. -/
noncomputable def map : ModifiedFormRelations D R B' where
  idem μ := f (rel.idem μ)
  positive μ := (f : B →ₗ[R] B').comp (rel.positive μ)
  negative μ := (f : B →ₗ[R] B').comp (rel.negative μ)
  idem_mul_idem_self μ := by rw [← map_mul, rel.idem_mul_idem_self]
  idem_mul_idem_of_ne h := by rw [← map_mul, rel.idem_mul_idem_of_ne h, map_zero]
  positive_one μ := by simp [rel.positive_one]
  negative_one μ := by simp [rel.negative_one]
  positive_mul μ u i n := by simp [← map_mul, rel.positive_mul]
  negative_mul μ u i n := by simp [← map_mul, rel.negative_mul]
  positive_mul_negative_of_ne h a b μ := by simp [← map_mul, rel.positive_mul_negative_of_ne h]
  positive_mul_negative i a b μ := by simp [← map_mul, rel.positive_mul_negative]

@[simp]
theorem map_idem (μ : X) : (rel.map f).idem μ = f (rel.idem μ) := (rfl)

@[simp]
theorem map_positive (μ : X) (u : PositiveBaseChange D R) :
    (rel.map f).positive μ u = f (rel.positive μ u) := (rfl)

@[simp]
theorem map_negative (μ : X) (u : NegativeBaseChange D R) :
    (rel.map f).negative μ u = f (rel.negative μ u) := (rfl)

end Map

end ModifiedFormRelations

/-! ### The relations in the modified form -/

section ModifiedForm

variable [DecidableEq X]

open ModifiedForm in
/-- The elements `1_μ` and `u 1_μ` of the modified form, with `u` in one of the halves, satisfy the
relations. -/
noncomputable def modifiedFormRelations : ModifiedFormRelations D R (ModifiedForm D R) where
  idem := idem D R
  positive μ := ((LinearMap.toSpanSingleton (IntegralFormBaseChange D R) (ModifiedForm D R)
    (idem D R μ)).restrictScalars R).comp (positiveToForm D R R).toLinearMap
  negative μ := ((LinearMap.toSpanSingleton (IntegralFormBaseChange D R) (ModifiedForm D R)
    (idem D R μ)).restrictScalars R).comp (negativeToForm D R R).toLinearMap
  idem_mul_idem_self := idem_mul_idem_self
  idem_mul_idem_of_ne := idem_mul_idem_of_ne
  positive_one μ := by simp
  negative_one μ := by simp
  positive_mul μ u i n := by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, AlgHom.toLinearMap_apply, map_mul,
      positiveToForm_positiveDividedE]
    rw [smul_idem_mul_smul_idem _ (specializedDividedE_mem_specializedGrading i n)]
  negative_mul μ u i n := by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, AlgHom.toLinearMap_apply, map_mul,
      negativeToForm_negativeDividedF]
    rw [sub_eq_add_neg, smul_idem_mul_smul_idem _ (specializedDividedF_mem_specializedGrading i n)]
  positive_mul_negative_of_ne {i j} h a b μ := by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, AlgHom.toLinearMap_apply, positiveToForm_positiveDividedE,
      negativeToForm_negativeDividedF]
    simpa only [sub_add_eq_add_sub, add_sub_cancel_right] using
      specializedDividedE_smul_idem_mul_specializedDividedF_smul_idem_of_ne (D := D) (R := R) h a b
        (μ - b • D.root j)
  positive_mul_negative i a b μ := by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, AlgHom.toLinearMap_apply, positiveToForm_positiveDividedE,
      negativeToForm_negativeDividedF]
    rw [sub_eq_add_neg μ, smul_idem_mul_smul_idem _
        (specializedDividedF_mem_specializedGrading i b), mul_smul,
      specializedDividedE_smul_specializedDividedF_smul (idem_mem_toralWeightSpace D R μ)]
    refine sum_congr rfl fun t _ => ?_
    rw [smul_idem_mul_smul_idem _ (specializedDividedE_mem_specializedGrading i (a - t)), mul_smul]

variable {D R}

@[simp]
theorem modifiedFormRelations_idem (μ : X) :
    (modifiedFormRelations D R).idem μ = ModifiedForm.idem D R μ := (rfl)

@[simp]
theorem modifiedFormRelations_positive (μ : X) (u : PositiveBaseChange D R) :
    (modifiedFormRelations D R).positive μ u =
      positiveToForm D R R u • ModifiedForm.idem D R μ := (rfl)

@[simp]
theorem modifiedFormRelations_negative (μ : X) (u : NegativeBaseChange D R) :
    (modifiedFormRelations D R).negative μ u =
      negativeToForm D R R u • ModifiedForm.idem D R μ := (rfl)

end ModifiedForm

end TauCeti.QuantizedEnvelopingAlgebra
