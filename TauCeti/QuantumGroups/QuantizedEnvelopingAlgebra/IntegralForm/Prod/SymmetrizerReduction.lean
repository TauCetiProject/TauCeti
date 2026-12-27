/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Restrict
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Prod.Halves
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.SymmetrizerReduction

/-!
# Rescaling the symmetrizer componentwise in the halves of the integral form

Let `A = ℤ[v, v⁻¹]`, and let `D` be a Cartan datum whose simple roots fall into two parts that are
orthogonal to each other. Let `D₁` and `D₂` be Cartan data with the Cartan matrices of the two
parts, and suppose the symmetrizer of `D` is `c₁ · d₁` on the first part and `c₂ · d₂` on the
second, where `d₁` and `d₂` are the symmetrizers of `D₁` and `D₂` and `c₁, c₂ ≠ 0`. Let `R` be a
commutative `A`-algebra in which `v` acts by `ζ`. This file proves that `R ⊗ U_A⁺(D)` is the tensor
product over `R` of the specialization of `U_A⁺(D₁)` at `v = ζ^c₁` and that of `U_A⁺(D₂)` at
`v = ζ^c₂`, and the same for the negative halves. The isomorphism preserves the divided powers of
the generators.

In general there is no reduction with one factor `c` for all simple roots: the greatest common
divisors of the symmetrizers of the two parts can differ. The lattices of `D`, `D₁` and `D₂` are
arbitrary. The case of interest is that `D₁` and `D₂` are the restrictions of `D` to the two parts,
with the symmetrizers divided by their greatest common divisors
(`TauCeti.CartanDatum.normalizeSymmetrizer`). For more than two parts, apply the result repeatedly.

The specializations at `ζ^c₁` and `ζ^c₂` are taken in `A`-algebras `R₁` and `R₂` with isomorphisms
to `R` that send `v` to `v^c₁` and `v^c₂`. This keeps the actions of `A` on one ring apart.

The integral forms of `D₁` and `D₂` are taken over a field of fractions `K₀` of `A`, and that of `D`
over any field `K` in which `A` embeds. The half for the first part of `D`, taken over `K₀`, has to
be flat over `A`. This holds if the first part is one simple root (`IntegralForm/RankOne.lean`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormPositiveProdRescaleEquiv`,
  `TauCeti.QuantizedEnvelopingAlgebra.integralFormNegativeProdRescaleEquiv`: the isomorphisms.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §1.2
  and §3.1.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

/-! ### Composition of the isomorphisms -/

section Generic

variable {A R R₁ R₂ P P₁ P₂ Q Q₁ Q₂ : Type*} [CommRing A] [CommRing R] [Algebra A R]
  [CommRing R₁] [Algebra A R₁] [Algebra R R₁]
  [CommRing R₂] [Algebra A R₂] [Algebra R R₂]
  [Ring P] [Algebra A P] [Ring P₁] [Algebra A P₁] [Ring P₂] [Algebra A P₂]
  [Ring Q] [Algebra A Q] [Ring Q₁] [Algebra A Q₁] [Ring Q₂] [Algebra A Q₂]

/-- The composition of `a₁ ⊗ a₂`, `b` and `a`, for ring isomorphisms `a₁`, `a₂` and `a` that are
linear over `R`. -/
private noncomputable def tensorTrans (e₁ : R₁ ≃ₐ[R] R) (e₂ : R₂ ≃ₐ[R] R)
    (a₁ : R₁ ⊗[A] P₁ ≃+* R ⊗[A] Q₁) (h₁ : ∀ r, a₁ (r ⊗ₜ 1) = e₁ r ⊗ₜ 1)
    (a₂ : R₂ ⊗[A] P₂ ≃+* R ⊗[A] Q₂) (h₂ : ∀ r, a₂ (r ⊗ₜ 1) = e₂ r ⊗ₜ 1)
    (b : (R ⊗[A] Q₁) ⊗[R] (R ⊗[A] Q₂) ≃ₐ[R] R ⊗[A] Q)
    (a : R ⊗[A] Q ≃+* R ⊗[A] P) (h : ∀ r, a (r ⊗ₜ 1) = r ⊗ₜ 1) :
    (R₁ ⊗[A] P₁) ⊗[R] (R₂ ⊗[A] P₂) ≃ₐ[R] R ⊗[A] P :=
  ((Algebra.TensorProduct.congr
    (.ofCommutes a₁ fun r => by simp [Algebra.TensorProduct.algebraMap_apply, h₁])
    (.ofCommutes a₂ fun r => by simp [Algebra.TensorProduct.algebraMap_apply, h₂])).trans
      b).trans (.ofCommutes a fun r => by simp [Algebra.TensorProduct.algebraMap_apply, h])

private theorem tensorTrans_tmul (e₁ : R₁ ≃ₐ[R] R) (e₂ : R₂ ≃ₐ[R] R)
    (a₁ : R₁ ⊗[A] P₁ ≃+* R ⊗[A] Q₁) (h₁ : ∀ r, a₁ (r ⊗ₜ 1) = e₁ r ⊗ₜ 1)
    (a₂ : R₂ ⊗[A] P₂ ≃+* R ⊗[A] Q₂) (h₂ : ∀ r, a₂ (r ⊗ₜ 1) = e₂ r ⊗ₜ 1)
    (b : (R ⊗[A] Q₁) ⊗[R] (R ⊗[A] Q₂) ≃ₐ[R] R ⊗[A] Q)
    (a : R ⊗[A] Q ≃+* R ⊗[A] P) (h : ∀ r, a (r ⊗ₜ 1) = r ⊗ₜ 1) (x : R₁ ⊗[A] P₁)
    (y : R₂ ⊗[A] P₂) :
    tensorTrans e₁ e₂ a₁ h₁ a₂ h₂ b a h (x ⊗ₜ y) = a (b (a₁ x ⊗ₜ a₂ y)) := by
  simp [tensorTrans]

end Generic

namespace QuantizedEnvelopingAlgebra

variable {ι κ X Y X₁ Y₁ X₂ Y₂ K₀ K R R₁ R₂ : Type*} [DecidableEq ι] [DecidableEq κ]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂]
  [AddCommGroup Y₂] {D : CartanDatum (ι ⊕ κ) X Y} {D₁ : CartanDatum ι X₁ Y₁}
  {D₂ : CartanDatum κ X₂ Y₂} {c₁ c₂ : ℕ}

section Datum

omit [DecidableEq ι] [DecidableEq κ]

private theorem cartan_restrict_inl (hcartan : D.cartan = (D₁.prod D₂).cartan) :
    (D.restrict .inl).cartan = D₁.cartan := by
  ext i j
  simp [hcartan]

private theorem cartan_restrict_inr (hcartan : D.cartan = (D₁.prod D₂).cartan) :
    (D.restrict .inr).cartan = D₂.cartan := by
  ext i j
  simp [hcartan]

private theorem symmetrizer_restrict_inl
    (h : ∀ i, D.symmetrizer (.inl i) = c₁ * D₁.symmetrizer i) (i : ι) :
    (D.restrict .inl).symmetrizer i = c₁ * D₁.symmetrizer i := by
  simpa using h i

private theorem symmetrizer_restrict_inr
    (h : ∀ j, D.symmetrizer (.inr j) = c₂ * D₂.symmetrizer j) (j : κ) :
    (D.restrict .inr).symmetrizer j = c₂ * D₂.symmetrizer j := by
  simpa using h j

private theorem cartan_eq_prod_restrict (hcartan : D.cartan = (D₁.prod D₂).cartan) :
    D.cartan = ((D.restrict .inl).prod (D.restrict .inr)).cartan := by
  rw [CartanDatum.prod_cartan, cartan_restrict_inl hcartan, cartan_restrict_inr hcartan, hcartan,
    CartanDatum.prod_cartan]

variable (D) in
private theorem symmetrizer_eq_prod_restrict (i : ι ⊕ κ) : D.symmetrizer i =
    (1 : ℕ) * ((D.restrict .inl).prod (D.restrict .inr)).symmetrizer i := by
  rcases i with i | i <;> simp

end Datum

variable [NeZero c₁] [NeZero c₂] [Field K₀] [Algebra ℤ[T;T⁻¹] K₀] [IsFractionRing ℤ[T;T⁻¹] K₀]
  [Field K] [Algebra ℤ[T;T⁻¹] K] [FaithfulSMul ℤ[T;T⁻¹] K] [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  [CommRing R₁] [Algebra ℤ[T;T⁻¹] R₁] [Algebra R R₁]
  [CommRing R₂] [Algebra ℤ[T;T⁻¹] R₂] [Algebra R R₂]

/-! ### The positive half -/

section Positive

variable [Module.Flat ℤ[T;T⁻¹] (integralFormPositive (D.restrict .inl) K₀)]
  (hcartan : D.cartan = (D₁.prod D₂).cartan)
  (h₁ : ∀ i, D.symmetrizer (.inl i) = c₁ * D₁.symmetrizer i)
  (h₂ : ∀ j, D.symmetrizer (.inr j) = c₂ * D₂.symmetrizer j)
  (e₁ : R₁ ≃ₐ[R] R) (he₁ : e₁ (algebraMap ℤ[T;T⁻¹] R₁ (T 1)) = algebraMap ℤ[T;T⁻¹] R (T c₁))
  (e₂ : R₂ ≃ₐ[R] R) (he₂ : e₂ (algebraMap ℤ[T;T⁻¹] R₂ (T 1)) = algebraMap ℤ[T;T⁻¹] R (T c₂))

variable (K₀ K) in
/-- **Componentwise reduction of the symmetrizer for `U_A⁺`.** Let the simple roots of `D` fall into
two orthogonal parts with the Cartan matrices of `D₁` and `D₂`, on which the symmetrizer of `D` is
`c₁ · d₁` and `c₂ · d₂`, with `c₁, c₂ ≠ 0`. If `v` acts on `R` by `ζ`, on `R₁ ≃ R` by `ζ^c₁` and on
`R₂ ≃ R` by `ζ^c₂`, and the positive half for the first part of `D`, taken over `K₀`, is flat over
`A`, then `R ⊗ U_A⁺(D)` is the tensor product over `R` of `R₁ ⊗ U_A⁺(D₁)` and `R₂ ⊗ U_A⁺(D₂)`. Here
`U_A⁺(D₁)` and `U_A⁺(D₂)` are taken over a field of fractions `K₀` of `A`, and `U_A⁺(D)` over a
field `K` in which `A` embeds. -/
noncomputable def integralFormPositiveProdRescaleEquiv :
    (R₁ ⊗[ℤ[T;T⁻¹]] integralFormPositive D₁ K₀) ⊗[R]
      (R₂ ⊗[ℤ[T;T⁻¹]] integralFormPositive D₂ K₀) ≃ₐ[R] R ⊗[ℤ[T;T⁻¹]] integralFormPositive D K :=
  tensorTrans e₁ e₂
    (integralFormPositiveRescaleEquiv K₀ K₀ (cartan_restrict_inl hcartan)
      (symmetrizer_restrict_inl h₁) e₁.toRingEquiv he₁)
    (fun r => by simp)
    (integralFormPositiveRescaleEquiv K₀ K₀ (cartan_restrict_inr hcartan)
      (symmetrizer_restrict_inr h₂) e₂.toRingEquiv he₂)
    (fun r => by simp)
    (baseChangeIntegralFormPositiveProdEquiv (D.restrict .inl) (D.restrict .inr) K₀ R)
    (integralFormPositiveRescaleEquiv K₀ K (cartan_eq_prod_restrict hcartan)
      (symmetrizer_eq_prod_restrict D) (.refl R)
      (by rw [RingEquiv.refl_apply, Nat.cast_one]))
    (fun r => by simp)

private theorem integralFormPositiveProdRescaleEquiv_tmul_tmul (r : R₁)
    (x : integralFormPositive D₁ K₀) (s : R₂) (y : integralFormPositive D₂ K₀) :
    integralFormPositiveProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂
        ((r ⊗ₜ x) ⊗ₜ (s ⊗ₜ y)) =
      (e₁ r * e₂ s) ⊗ₜ integralFormPositiveRescale K₀ K (cartan_eq_prod_restrict hcartan)
        (symmetrizer_eq_prod_restrict D) (integralFormPositiveProdHom _ _ K₀
          (integralFormPositiveRescale K₀ K₀ (cartan_restrict_inl hcartan)
              (symmetrizer_restrict_inl h₁) x ⊗ₜ
            integralFormPositiveRescale K₀ K₀ (cartan_restrict_inr hcartan)
              (symmetrizer_restrict_inr h₂) y)) := by
  simp [integralFormPositiveProdRescaleEquiv, tensorTrans_tmul]

/-- The isomorphism sends `r ⊗ Eᵢ^(n)` in the first factor to `e₁(r) ⊗ Eᵢ^(n)`. -/
@[simp]
theorem integralFormPositiveProdRescaleEquiv_quantumDividedPower_tmul_one (r : R₁) (i : ι) (n : ℕ) :
    integralFormPositiveProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂
        ((r ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralFormPositive i n⟩) ⊗ₜ 1) =
      e₁ r ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralFormPositive (.inl i) n⟩ := by
  rw [Algebra.TensorProduct.one_def]
  simp only [integralFormPositiveProdRescaleEquiv_tmul_tmul, map_one, mul_one,
    integralFormPositiveRescale_quantumDividedPower,
    integralFormPositiveProdHom_quantumDividedPower_tmul_one]

/-- The isomorphism sends `r ⊗ Eⱼ^(n)` in the second factor to `e₂(r) ⊗ Eⱼ^(n)`. -/
@[simp]
theorem integralFormPositiveProdRescaleEquiv_one_tmul_quantumDividedPower (r : R₂) (j : κ) (n : ℕ) :
    integralFormPositiveProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂
        (1 ⊗ₜ (r ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralFormPositive j n⟩)) =
      e₂ r ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralFormPositive (.inr j) n⟩ := by
  rw [Algebra.TensorProduct.one_def]
  simp only [integralFormPositiveProdRescaleEquiv_tmul_tmul, map_one, one_mul,
    integralFormPositiveRescale_quantumDividedPower,
    integralFormPositiveProdHom_one_tmul_quantumDividedPower]

/-- The inverse sends `r ⊗ Eᵢ^(n)`, for `i` in the first part, to `e₁⁻¹(r) ⊗ Eᵢ^(n)` in the first
factor. -/
theorem integralFormPositiveProdRescaleEquiv_symm_tmul_quantumDividedPower_inl (r : R) (i : ι)
    (n : ℕ) :
    (integralFormPositiveProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂).symm
        (r ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralFormPositive (.inl i) n⟩) =
      (e₁.symm r ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralFormPositive i n⟩) ⊗ₜ 1 := by
  rw [AlgEquiv.symm_apply_eq, integralFormPositiveProdRescaleEquiv_quantumDividedPower_tmul_one,
    AlgEquiv.apply_symm_apply]

/-- The inverse sends `r ⊗ Eⱼ^(n)`, for `j` in the second part, to `e₂⁻¹(r) ⊗ Eⱼ^(n)` in the second
factor. -/
theorem integralFormPositiveProdRescaleEquiv_symm_tmul_quantumDividedPower_inr (r : R) (j : κ)
    (n : ℕ) :
    (integralFormPositiveProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂).symm
        (r ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralFormPositive (.inr j) n⟩) =
      1 ⊗ₜ (e₂.symm r ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralFormPositive j n⟩) := by
  rw [AlgEquiv.symm_apply_eq, integralFormPositiveProdRescaleEquiv_one_tmul_quantumDividedPower,
    AlgEquiv.apply_symm_apply]

end Positive

/-! ### The negative half -/

section Negative

variable [Module.Flat ℤ[T;T⁻¹] (integralFormNegative (D.restrict .inl) K₀)]
  (hcartan : D.cartan = (D₁.prod D₂).cartan)
  (h₁ : ∀ i, D.symmetrizer (.inl i) = c₁ * D₁.symmetrizer i)
  (h₂ : ∀ j, D.symmetrizer (.inr j) = c₂ * D₂.symmetrizer j)
  (e₁ : R₁ ≃ₐ[R] R) (he₁ : e₁ (algebraMap ℤ[T;T⁻¹] R₁ (T 1)) = algebraMap ℤ[T;T⁻¹] R (T c₁))
  (e₂ : R₂ ≃ₐ[R] R) (he₂ : e₂ (algebraMap ℤ[T;T⁻¹] R₂ (T 1)) = algebraMap ℤ[T;T⁻¹] R (T c₂))

variable (K₀ K) in
/-- **Componentwise reduction of the symmetrizer for `U_A⁻`.** Let the simple roots of `D` fall into
two orthogonal parts with the Cartan matrices of `D₁` and `D₂`, on which the symmetrizer of `D` is
`c₁ · d₁` and `c₂ · d₂`, with `c₁, c₂ ≠ 0`. If `v` acts on `R` by `ζ`, on `R₁ ≃ R` by `ζ^c₁` and on
`R₂ ≃ R` by `ζ^c₂`, and the negative half for the first part of `D`, taken over `K₀`, is flat over
`A`, then `R ⊗ U_A⁻(D)` is the tensor product over `R` of `R₁ ⊗ U_A⁻(D₁)` and `R₂ ⊗ U_A⁻(D₂)`. Here
`U_A⁻(D₁)` and `U_A⁻(D₂)` are taken over a field of fractions `K₀` of `A`, and `U_A⁻(D)` over a
field `K` in which `A` embeds. -/
noncomputable def integralFormNegativeProdRescaleEquiv :
    (R₁ ⊗[ℤ[T;T⁻¹]] integralFormNegative D₁ K₀) ⊗[R]
      (R₂ ⊗[ℤ[T;T⁻¹]] integralFormNegative D₂ K₀) ≃ₐ[R] R ⊗[ℤ[T;T⁻¹]] integralFormNegative D K :=
  tensorTrans e₁ e₂
    (integralFormNegativeRescaleEquiv K₀ K₀ (cartan_restrict_inl hcartan)
      (symmetrizer_restrict_inl h₁) e₁.toRingEquiv he₁)
    (fun r => by simp)
    (integralFormNegativeRescaleEquiv K₀ K₀ (cartan_restrict_inr hcartan)
      (symmetrizer_restrict_inr h₂) e₂.toRingEquiv he₂)
    (fun r => by simp)
    (baseChangeIntegralFormNegativeProdEquiv (D.restrict .inl) (D.restrict .inr) K₀ R)
    (integralFormNegativeRescaleEquiv K₀ K (cartan_eq_prod_restrict hcartan)
      (symmetrizer_eq_prod_restrict D) (.refl R)
      (by rw [RingEquiv.refl_apply, Nat.cast_one]))
    (fun r => by simp)

private theorem integralFormNegativeProdRescaleEquiv_tmul_tmul (r : R₁)
    (x : integralFormNegative D₁ K₀) (s : R₂) (y : integralFormNegative D₂ K₀) :
    integralFormNegativeProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂
        ((r ⊗ₜ x) ⊗ₜ (s ⊗ₜ y)) =
      (e₁ r * e₂ s) ⊗ₜ integralFormNegativeRescale K₀ K (cartan_eq_prod_restrict hcartan)
        (symmetrizer_eq_prod_restrict D) (integralFormNegativeProdHom _ _ K₀
          (integralFormNegativeRescale K₀ K₀ (cartan_restrict_inl hcartan)
              (symmetrizer_restrict_inl h₁) x ⊗ₜ
            integralFormNegativeRescale K₀ K₀ (cartan_restrict_inr hcartan)
              (symmetrizer_restrict_inr h₂) y)) := by
  simp [integralFormNegativeProdRescaleEquiv, tensorTrans_tmul]

/-- The isomorphism sends `r ⊗ Fᵢ^(n)` in the first factor to `e₁(r) ⊗ Fᵢ^(n)`. -/
@[simp]
theorem integralFormNegativeProdRescaleEquiv_quantumDividedPower_tmul_one (r : R₁) (i : ι) (n : ℕ) :
    integralFormNegativeProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂
        ((r ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralFormNegative i n⟩) ⊗ₜ 1) =
      e₁ r ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralFormNegative (.inl i) n⟩ := by
  rw [Algebra.TensorProduct.one_def]
  simp only [integralFormNegativeProdRescaleEquiv_tmul_tmul, map_one, mul_one,
    integralFormNegativeRescale_quantumDividedPower,
    integralFormNegativeProdHom_quantumDividedPower_tmul_one]

/-- The isomorphism sends `r ⊗ Fⱼ^(n)` in the second factor to `e₂(r) ⊗ Fⱼ^(n)`. -/
@[simp]
theorem integralFormNegativeProdRescaleEquiv_one_tmul_quantumDividedPower (r : R₂) (j : κ) (n : ℕ) :
    integralFormNegativeProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂
        (1 ⊗ₜ (r ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralFormNegative j n⟩)) =
      e₂ r ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralFormNegative (.inr j) n⟩ := by
  rw [Algebra.TensorProduct.one_def]
  simp only [integralFormNegativeProdRescaleEquiv_tmul_tmul, map_one, one_mul,
    integralFormNegativeRescale_quantumDividedPower,
    integralFormNegativeProdHom_one_tmul_quantumDividedPower]

/-- The inverse sends `r ⊗ Fᵢ^(n)`, for `i` in the first part, to `e₁⁻¹(r) ⊗ Fᵢ^(n)` in the first
factor. -/
theorem integralFormNegativeProdRescaleEquiv_symm_tmul_quantumDividedPower_inl (r : R) (i : ι)
    (n : ℕ) :
    (integralFormNegativeProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂).symm
        (r ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralFormNegative (.inl i) n⟩) =
      (e₁.symm r ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralFormNegative i n⟩) ⊗ₜ 1 := by
  rw [AlgEquiv.symm_apply_eq, integralFormNegativeProdRescaleEquiv_quantumDividedPower_tmul_one,
    AlgEquiv.apply_symm_apply]

/-- The inverse sends `r ⊗ Fⱼ^(n)`, for `j` in the second part, to `e₂⁻¹(r) ⊗ Fⱼ^(n)` in the second
factor. -/
theorem integralFormNegativeProdRescaleEquiv_symm_tmul_quantumDividedPower_inr (r : R) (j : κ)
    (n : ℕ) :
    (integralFormNegativeProdRescaleEquiv K₀ K hcartan h₁ h₂ e₁ he₁ e₂ he₂).symm
        (r ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralFormNegative (.inr j) n⟩) =
      1 ⊗ₜ (e₂.symm r ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralFormNegative j n⟩) := by
  rw [AlgEquiv.symm_apply_eq, integralFormNegativeProdRescaleEquiv_one_tmul_quantumDividedPower,
    AlgEquiv.apply_symm_apply]

end Negative

end QuantizedEnvelopingAlgebra

end TauCeti
