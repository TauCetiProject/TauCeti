/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.Algebra.Quaternion.SymbolEquiv

import Mathlib.Tactic.LinearCombination

/-!
# The quadratic subalgebra of a quaternion algebra

Let `E = QuadraticAlgebra R a b`, with `ω² = a + b ω`, and `B = ℍ[R,a,b,c]`, with `i² = a + b i`
and `j² = c`. Sending `ω` to `i` embeds `E` in `B`. The embedding is injective, commutes with the
conjugations, carries the norm of `E` to the reduced norm of `B`, and satisfies `j α = σ(α) j` for
`α ∈ E`, where `σ` is the conjugation of `E`. Every element of `B` is uniquely `p + j q` with
`p, q ∈ E`.

## Main definitions

* `TauCeti.QuaternionAlgebra.ofQuadraticAlgebra`: the embedding `E →ₐ[R] B`, `ω ↦ i`.

## Main results

* `TauCeti.QuaternionAlgebra.ofQuadraticAlgebra_injective`: the embedding is injective.
* `TauCeti.QuaternionAlgebra.star_ofQuadraticAlgebra`: it commutes with the conjugations.
* `TauCeti.QuaternionAlgebra.normForm_ofQuadraticAlgebra`: the reduced norm restricts to the norm
  of `E`.
* `TauCeti.QuaternionAlgebra.j_mul_ofQuadraticAlgebra`: `j α = σ(α) j`.
* `TauCeti.QuaternionAlgebra.eq_ofQuadraticAlgebra_add_j_mul`,
  `TauCeti.QuaternionAlgebra.ofQuadraticAlgebra_add_j_mul_eq_zero_iff`: `B = E ⊕ j E`.
* `TauCeti.QuaternionAlgebra.ofQuadraticAlgebra_mul_comm_of_star_eq`: an element of `E` fixed by
  `σ` is central in `B`.
* `TauCeti.QuaternionAlgebra.ofQuadraticAlgebra_mul_sub_mul_ofQuadraticAlgebra`: the commutator of
  `e ∈ E` with `p + j q` is `j (σ(e) - e) q`.
* `TauCeti.QuaternionAlgebra.normMulEquiv_ofQuadraticAlgebra`,
  `TauCeti.QuaternionAlgebra.normMulEquiv_apply_j_eq_ofQuadraticAlgebra_mul`,
  `TauCeti.QuaternionAlgebra.normMulEquiv_j_mul_ofQuadraticAlgebra`: the norm-rescaling
  equivalence `ℍ[R,a,b,N(z) c] ≃ₐ[R] ℍ[R,a,b,c]` is the identity on `E`, sends `j` to `z j` and
  `j w` to `j σ(z) w`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Chapter 2.
-/

public section

open scoped Quaternion

namespace TauCeti

namespace QuaternionAlgebra

open _root_.QuaternionAlgebra

variable {R : Type*} [CommRing R] {a b : R} (c : R)

/-- The embedding of the quadratic algebra `R[ω]`, `ω² = a + b ω`, into `ℍ[R,a,b,c]` sending `ω`
to `i`. -/
def ofQuadraticAlgebra : QuadraticAlgebra R a b →ₐ[R] ℍ[R,a,b,c] :=
  QuadraticAlgebra.lift ⟨⟨0, 1, 0, 0⟩, by ext <;> simp⟩

theorem ofQuadraticAlgebra_apply (z : QuadraticAlgebra R a b) :
    ofQuadraticAlgebra c z = ⟨z.re, z.im, 0, 0⟩ := by
  ext <;> simp [ofQuadraticAlgebra, QuadraticAlgebra.lift_apply_apply]

@[simp]
theorem re_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).re = z.re := by
  rw [ofQuadraticAlgebra_apply]

@[simp]
theorem imI_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).imI = z.im := by
  rw [ofQuadraticAlgebra_apply]

@[simp]
theorem imJ_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).imJ = 0 := by
  rw [ofQuadraticAlgebra_apply]

@[simp]
theorem imK_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).imK = 0 := by
  rw [ofQuadraticAlgebra_apply]

/-- The embedding of `R[ω]` into `ℍ[R,a,b,c]` is injective. -/
theorem ofQuadraticAlgebra_injective :
    Function.Injective (ofQuadraticAlgebra (a := a) (b := b) c) := fun z w h => by
  have hre := congrArg re h
  have him := congrArg imI h
  simp only [re_ofQuadraticAlgebra, imI_ofQuadraticAlgebra] at hre him
  ext <;> assumption

/-- The embedding commutes with the conjugations of `R[ω]` and `ℍ[R,a,b,c]`. -/
@[simp]
theorem star_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    star (ofQuadraticAlgebra c z) = ofQuadraticAlgebra c (star z) := by
  ext <;> simp

/-- The reduced norm of `ℍ[R,a,b,c]` restricts to the norm of `R[ω]`. -/
@[simp]
theorem normForm_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    normForm a b c (ofQuadraticAlgebra c z) = z.norm := by
  simp only [normForm_apply_coordinates, QuadraticAlgebra.norm_def, re_ofQuadraticAlgebra,
    imI_ofQuadraticAlgebra, imJ_ofQuadraticAlgebra, imK_ofQuadraticAlgebra]
  ring

/-- `j α = σ(α) j` for `α` in the quadratic subalgebra. -/
theorem j_mul_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c z =
      ofQuadraticAlgebra c (star z) * ⟨0, 0, 1, 0⟩ := by
  ext <;> simp

/-- Every quaternion is `p + j q` with `p = re + imI i` and `q = (imJ + b imK) - imK i` in the
quadratic subalgebra. -/
theorem eq_ofQuadraticAlgebra_add_j_mul (x : ℍ[R,a,b,c]) :
    x = ofQuadraticAlgebra c ⟨x.re, x.imI⟩ +
      (⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c ⟨x.imJ + b * x.imK, -x.imK⟩ := by
  ext <;> simp [ofQuadraticAlgebra_apply]

/-- `p + j q = 0` only for `p = q = 0`, for `p` and `q` in the quadratic subalgebra. -/
theorem ofQuadraticAlgebra_add_j_mul_eq_zero_iff (p q : QuadraticAlgebra R a b) :
    ofQuadraticAlgebra c p + (⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c q = 0 ↔
      p = 0 ∧ q = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hq⟩ ↦ by simp [hp, hq]⟩
  have h₁ := congrArg QuaternionAlgebra.re h
  have h₂ := congrArg QuaternionAlgebra.imI h
  have h₃ := congrArg QuaternionAlgebra.imJ h
  have h₄ := congrArg QuaternionAlgebra.imK h
  simp only [re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul, imK_mul,
    ofQuadraticAlgebra_apply, re_zero, imI_zero, imJ_zero, imK_zero] at h₁ h₂ h₃ h₄
  refine ⟨QuadraticAlgebra.ext ?_ ?_, QuadraticAlgebra.ext ?_ ?_⟩ <;>
    simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃ + b * h₄
  · linear_combination -h₄

/-- `α j = j σ(α)` for `α` in the quadratic subalgebra. -/
theorem ofQuadraticAlgebra_mul_j (z : QuadraticAlgebra R a b) :
    ofQuadraticAlgebra c z * ⟨0, 0, 1, 0⟩ =
      (⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c (star z) := by
  rw [j_mul_ofQuadraticAlgebra, star_star]

/-- `j α j = c σ(α)` for `α` in the quadratic subalgebra. -/
theorem j_mul_ofQuadraticAlgebra_mul_j (z : QuadraticAlgebra R a b) :
    (⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c z * ⟨0, 0, 1, 0⟩ =
      c • ofQuadraticAlgebra c (star z) := by
  ext <;> simp [ofQuadraticAlgebra_apply]

/-- The conjugate of `j q` is `-j q`, for `q` in the quadratic subalgebra. -/
theorem star_j_mul_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    star ((⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c z) =
      -((⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c z) := by
  ext <;> simp [ofQuadraticAlgebra_apply]

/-- An element of `R[ω]` fixed by the conjugation is central in `ℍ[R,a,b,c]`. -/
theorem ofQuadraticAlgebra_mul_comm_of_star_eq {z : QuadraticAlgebra R a b} (hz : star z = z)
    (x : ℍ[R,a,b,c]) : ofQuadraticAlgebra c z * x = x * ofQuadraticAlgebra c z := by
  have h1 := congrArg QuadraticAlgebra.re hz
  have h2 := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at h1 h2
  ext <;>
    simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_ofQuadraticAlgebra, imI_ofQuadraticAlgebra,
      imJ_ofQuadraticAlgebra, imK_ofQuadraticAlgebra]
  · ring
  · ring
  · linear_combination (-x.imJ) * h1 - a * x.imK * h2
  · linear_combination x.imK * h1 - x.imJ * h2

/-- The commutator of `e` with `p + j q` is `j (σ(e) - e) q`, for `e`, `p` and `q` in the quadratic
subalgebra. -/
theorem ofQuadraticAlgebra_mul_sub_mul_ofQuadraticAlgebra (e p q : QuadraticAlgebra R a b) :
    ofQuadraticAlgebra c e * (ofQuadraticAlgebra c p + ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c q) -
        (ofQuadraticAlgebra c p + ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c q) * ofQuadraticAlgebra c e =
      (⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c ((star e - e) * q) := by
  ext <;> simp [ofQuadraticAlgebra_apply] <;> ring

/-- The images of a unit of `R[ω]` and of its inverse cancel in `ℍ[R,a,b,c]`. -/
@[simp]
theorem ofQuadraticAlgebra_units_mul_inv (u : (QuadraticAlgebra R a b)ˣ) :
    ofQuadraticAlgebra c (u : QuadraticAlgebra R a b) * ofQuadraticAlgebra c ↑u⁻¹ = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

/-- The images of the inverse of a unit of `R[ω]` and of the unit cancel in `ℍ[R,a,b,c]`. -/
@[simp]
theorem ofQuadraticAlgebra_units_inv_mul (u : (QuadraticAlgebra R a b)ˣ) :
    ofQuadraticAlgebra c ↑u⁻¹ * ofQuadraticAlgebra c (u : QuadraticAlgebra R a b) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

/-- The norm-rescaling equivalence `ℍ[R,a,b,N(z) c] ≃ₐ[R] ℍ[R,a,b,c]` is the identity on the
quadratic subalgebra. -/
@[simp]
theorem normMulEquiv_ofQuadraticAlgebra (z : (QuadraticAlgebra R a b)ˣ)
    (w : QuadraticAlgebra R a b) :
    normMulEquiv a b c z (ofQuadraticAlgebra _ w) = ofQuadraticAlgebra c w := by
  have h (d : R) : ofQuadraticAlgebra d w =
      algebraMap R ℍ[R,a,b,d] w.re + w.im • (⟨0, 1, 0, 0⟩ : ℍ[R,a,b,d]) := by
    ext <;> simp [ofQuadraticAlgebra_apply]
  rw [h, h, map_add, AlgEquiv.commutes, map_smul, normMulEquiv_apply_i]

/-- The norm-rescaling equivalence `ℍ[R,a,b,N(z) c] ≃ₐ[R] ℍ[R,a,b,c]` sends `j` to `z j`, for
`z` in the quadratic subalgebra. -/
theorem normMulEquiv_apply_j_eq_ofQuadraticAlgebra_mul (z : (QuadraticAlgebra R a b)ˣ) :
    normMulEquiv a b c z ⟨0, 0, 1, 0⟩ =
      ofQuadraticAlgebra c (z : QuadraticAlgebra R a b) * ⟨0, 0, 1, 0⟩ := by
  rw [normMulEquiv_apply_j]
  ext <;> simp [ofQuadraticAlgebra_apply]

/-- The norm-rescaling equivalence `ℍ[R,a,b,N(z) c] ≃ₐ[R] ℍ[R,a,b,c]` sends `j w` to `j σ(z) w`,
for `z` and `w` in the quadratic subalgebra. -/
theorem normMulEquiv_j_mul_ofQuadraticAlgebra (z : (QuadraticAlgebra R a b)ˣ)
    (w : QuadraticAlgebra R a b) :
    normMulEquiv a b c z (⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra _ w) =
      ⟨0, 0, 1, 0⟩ * ofQuadraticAlgebra c (star (z : QuadraticAlgebra R a b) * w) := by
  rw [map_mul, normMulEquiv_ofQuadraticAlgebra, normMulEquiv_apply_j_eq_ofQuadraticAlgebra_mul,
    ofQuadraticAlgebra_mul_j, mul_assoc, ← map_mul]

end QuaternionAlgebra

end TauCeti
