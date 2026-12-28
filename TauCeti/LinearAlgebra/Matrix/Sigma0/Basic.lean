/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Jacobson.Ideal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The monoids `Σ₀(I)` and `Σ₁(I)` of `2 × 2` matrices with lower left entry in `I`

Let `O` be a commutative ring and `I` an ideal of `O`. For `Σ₀(I)` we assume that `I` lies inside
the Jacobson radical (for instance the integers `𝒪_v` of a local field and a power `𝔭_vᵗ` of its
maximal ideal); `Σ₁(I)` needs no such hypothesis. The matrices `!![a, b; c, d]` over `O` with
`c ∈ I` and `d` a unit form a monoid `Σ₀(I)`: in a product, the new lower right entry
`c b' + d d'` is a unit because `c b'` lies in the Jacobson radical. Over `ℤ_p` with
`I = pᵗ ℤ_p`, its matrices of nonzero determinant form Jacobs's monoid `Σ_t`.

Since `c ∈ I`, the lower right entry of `γ δ` is `d d'` modulo `I`, so `γ ↦ d mod I` is a monoid
homomorphism `Σ₀(I) →* (O ⧸ I)ˣ` (`TauCeti.Matrix.sigma0LowerRightChar`). Its kernel is the
submonoid `Σ₁(I)` of matrices with `c ∈ I` and `d ≡ 1 mod I`
(`TauCeti.Matrix.sigma1Submonoid`), which is a monoid for every ideal `I`. These are the monoids
acting on the coefficients of forms of level `U₀(𝔭_vᵗ)` and `U₁(𝔭_vᵗ)` respectively: their
invertible elements are the congruence levels `K₀(I)` and `K₁(I)` of `GL₂(O)`, see
`TauCeti.LinearAlgebra.Matrix.Sigma0.Level`.

## Main definitions

* `TauCeti.Matrix.sigma0Submonoid I hI`: the monoid `Σ₀(I)`.
* `TauCeti.Matrix.sigma0LowerRightUnit`: the lower right entry of an element of `Σ₀(I)`, as a unit.
* `TauCeti.Matrix.sigma0LowerRightChar I hI`: the lower right entry modulo `I`, a character
  `Σ₀(I) →* (O ⧸ I)ˣ`.
* `TauCeti.Matrix.sigma1Submonoid I`: the monoid `Σ₁(I)`.

## Main results

* `TauCeti.Matrix.sigma1Submonoid_le_sigma0Submonoid`: `Σ₁(I) ⊆ Σ₀(I)`.
* `TauCeti.Matrix.mker_sigma0LowerRightChar`: inside `Σ₀(I)`, the monoid `Σ₁(I)` is the kernel
  of the lower right character.

## References

* D. Jacobs, *Slopes of compact Hecke operators*, PhD thesis, Imperial College London (2003),
  §1.5.
-/

public section

namespace TauCeti.Matrix

variable {O : Type*} [CommRing O]

/-- The monoid **`Σ₀(I)`** of `2 × 2` matrices `!![a, b; c, d]` over `O` with `c ∈ I` and `d` a
unit, for an ideal `I` in the Jacobson radical of `O`. For `O = 𝒪_v` and `I = 𝔭_v` these are
exactly the matrices over `𝒪_v` whose denominator `c z + d` is a unit for every `z ∈ 𝒪_v`, so that
their Möbius transformations preserve `𝒪_v`; for `I = 𝔭_vᵗ` one additionally has
`c ≡ 0 mod 𝔭_vᵗ`. -/
def sigma0Submonoid (I : Ideal O) (hI : I ≤ Ring.jacobson O) :
    Submonoid (Matrix (Fin 2) (Fin 2) O) where
  carrier := {γ | γ 1 0 ∈ I ∧ IsUnit (γ 1 1)}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' {γ δ} hγ hδ := by
    obtain ⟨hc, hd⟩ := hγ
    obtain ⟨hc', hd'⟩ := hδ
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨I.add_mem (I.mul_mem_right _ hc) (I.mul_mem_left _ hc'), ?_⟩
    -- `c b' + d d' = (c b' (d d')⁻¹ + 1) d d'`, and `c b' (d d')⁻¹` is in the Jacobson radical
    obtain ⟨u, hu⟩ := hd.mul hd'
    convert (Ring.mem_jacobson_iff.mp (hI (I.mul_mem_right (δ 0 1) hc)) ↑u⁻¹).mul u.isUnit
      using 1
    rw [add_mul, mul_assoc, Units.inv_mul, mul_one, one_mul, hu]

variable {I : Ideal O} {hI : I ≤ Ring.jacobson O} {γ : Matrix (Fin 2) (Fin 2) O}

@[simp]
theorem mem_sigma0Submonoid_iff : γ ∈ sigma0Submonoid I hI ↔ γ 1 0 ∈ I ∧ IsUnit (γ 1 1) :=
  Iff.rfl

/-- The lower left entry of an element of `Σ₀(I)` lies in `I`. -/
theorem lowerLeft_mem_of_mem_sigma0Submonoid (hγ : γ ∈ sigma0Submonoid I hI) : γ 1 0 ∈ I :=
  hγ.1

/-- The lower right entry of an element of `Σ₀(I)` is a unit. -/
theorem isUnit_lowerRight_of_mem_sigma0Submonoid (hγ : γ ∈ sigma0Submonoid I hI) :
    IsUnit (γ 1 1) :=
  hγ.2

/-- The denominator `c x + d` of an element of `Σ₀(I)` is a unit at every `x ∈ O`. -/
theorem isUnit_lowerLeft_mul_add_lowerRight_of_mem_sigma0Submonoid
    (hγ : γ ∈ sigma0Submonoid I hI) (x : O) : IsUnit (γ 1 0 * x + γ 1 1) := by
  rw [add_comm]
  exact (Ring.isUnit_add_iff_of_mem_jacobson
    (hI (I.mul_mem_right x (lowerLeft_mem_of_mem_sigma0Submonoid hγ)))).2
    (isUnit_lowerRight_of_mem_sigma0Submonoid hγ)

/-- The lower right entry `d` of an element of `Σ₀(I)`, as a unit of `O`. -/
noncomputable def sigma0LowerRightUnit (γ : sigma0Submonoid I hI) : Oˣ :=
  (isUnit_lowerRight_of_mem_sigma0Submonoid γ.property).unit

@[simp]
theorem coe_sigma0LowerRightUnit (γ : sigma0Submonoid I hI) :
    (sigma0LowerRightUnit γ : O) = (γ : Matrix (Fin 2) (Fin 2) O) 1 1 :=
  IsUnit.unit_spec _

@[simp]
theorem sigma0LowerRightUnit_one : sigma0LowerRightUnit (1 : sigma0Submonoid I hI) = 1 :=
  Units.ext (by simp)

/-- The lower right entry of a product `γ δ` in `Σ₀(I)` is `c b' + d d'`. -/
theorem coe_sigma0LowerRightUnit_mul (γ δ : sigma0Submonoid I hI) :
    (sigma0LowerRightUnit (γ * δ) : O) =
      (γ : Matrix (Fin 2) (Fin 2) O) 1 0 * (δ : Matrix (Fin 2) (Fin 2) O) 0 1 +
        (γ : Matrix (Fin 2) (Fin 2) O) 1 1 * (δ : Matrix (Fin 2) (Fin 2) O) 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `Σ₀(I)` grows with the ideal `I`. -/
theorem sigma0Submonoid_mono {J : Ideal O} (hIJ : I ≤ J) (hJ : J ≤ Ring.jacobson O) :
    sigma0Submonoid I hI ≤ sigma0Submonoid J hJ :=
  fun _ hγ ↦ ⟨hIJ hγ.1, hγ.2⟩

/-! ### The lower right character and the monoid `Σ₁(I)` -/

variable (I hI) in
/-- The **lower right character** of `Σ₀(I)`: the lower right entry `d` modulo `I`, a unit of
`O ⧸ I`. It is multiplicative because the lower right entry `c b' + d d'` of a product is
`d d'` modulo `I`. -/
noncomputable def sigma0LowerRightChar : sigma0Submonoid I hI →* (O ⧸ I)ˣ where
  toFun γ := Units.map (Ideal.Quotient.mk I : O →* O ⧸ I) (sigma0LowerRightUnit γ)
  map_one' := by rw [sigma0LowerRightUnit_one, map_one]
  map_mul' γ δ := Units.ext <| by
    have hc : Ideal.Quotient.mk I ((γ : Matrix (Fin 2) (Fin 2) O) 1 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (lowerLeft_mem_of_mem_sigma0Submonoid γ.property)
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc]

@[simp]
theorem val_sigma0LowerRightChar (γ : sigma0Submonoid I hI) :
    (sigma0LowerRightChar I hI γ : O ⧸ I) =
      Ideal.Quotient.mk I ((γ : Matrix (Fin 2) (Fin 2) O) 1 1) := by
  simp [sigma0LowerRightChar]

variable (I) in
/-- The monoid **`Σ₁(I)`** of `2 × 2` matrices `!![a, b; c, d]` over `O` with `c ∈ I` and
`d ≡ 1 mod I`. Unlike `Σ₀(I)` it is a monoid for every ideal `I`: the lower right entry of a product
is `c b' + d d' ≡ d d' mod I`. When `I` lies in the Jacobson radical it is the kernel of the lower
right character of `Σ₀(I)` (`TauCeti.Matrix.mker_sigma0LowerRightChar`). -/
def sigma1Submonoid : Submonoid (Matrix (Fin 2) (Fin 2) O) where
  carrier := {γ | γ 1 0 ∈ I ∧ γ 1 1 - 1 ∈ I}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' {γ δ} hγ hδ := by
    obtain ⟨hc, hd⟩ := hγ
    obtain ⟨hc', hd'⟩ := hδ
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨I.add_mem (I.mul_mem_right _ hc) (I.mul_mem_left _ hc'), ?_⟩
    -- `c b' + d d' - 1 = c b' + (d - 1) d' + (d' - 1)`
    have key : γ 1 0 * δ 0 1 + γ 1 1 * δ 1 1 - 1 =
        γ 1 0 * δ 0 1 + (γ 1 1 - 1) * δ 1 1 + (δ 1 1 - 1) := by ring
    rw [key]
    exact I.add_mem (I.add_mem (I.mul_mem_right _ hc) (I.mul_mem_right _ hd)) hd'

@[simp]
theorem mem_sigma1Submonoid_iff : γ ∈ sigma1Submonoid I ↔ γ 1 0 ∈ I ∧ γ 1 1 - 1 ∈ I :=
  Iff.rfl

/-- `Σ₁(I)` grows with the ideal `I`. -/
theorem sigma1Submonoid_monotone : Monotone (sigma1Submonoid (O := O)) :=
  fun _ _ hIJ _ hγ ↦ ⟨hIJ hγ.1, hIJ hγ.2⟩

variable (I hI) in
/-- `Σ₁(I) ⊆ Σ₀(I)`: the lower right entry `d = 1 + (d - 1)` of an element of `Σ₁(I)` is a unit,
since `d - 1` lies in the Jacobson radical. -/
theorem sigma1Submonoid_le_sigma0Submonoid : sigma1Submonoid I ≤ sigma0Submonoid I hI :=
  fun _ ⟨hc, hd⟩ ↦ ⟨hc, Ideal.isUnit_of_sub_one_mem_jacobson _ (hI hd)⟩

/-- An element of `Σ₀(I)` lies in `Σ₁(I)` exactly when its lower right character is trivial. -/
theorem sigma0LowerRightChar_eq_one_iff {γ : sigma0Submonoid I hI} :
    sigma0LowerRightChar I hI γ = 1 ↔ (γ : Matrix (Fin 2) (Fin 2) O) ∈ sigma1Submonoid I := by
  rw [Units.ext_iff, val_sigma0LowerRightChar, Units.val_one, ← map_one (Ideal.Quotient.mk I),
    Ideal.Quotient.eq, mem_sigma1Submonoid_iff]
  exact and_iff_right (lowerLeft_mem_of_mem_sigma0Submonoid γ.property) |>.symm

variable (I hI) in
/-- Inside `Σ₀(I)`, the monoid `Σ₁(I)` is the kernel of the lower right character. -/
theorem mker_sigma0LowerRightChar :
    MonoidHom.mker (sigma0LowerRightChar I hI) =
      (sigma1Submonoid I).comap (sigma0Submonoid I hI).subtype :=
  Submonoid.ext fun _ ↦ sigma0LowerRightChar_eq_one_iff

end TauCeti.Matrix
