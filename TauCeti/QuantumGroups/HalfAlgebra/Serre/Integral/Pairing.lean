/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Normalization
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Integral.Comparison
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.PerfectPairing.Fiber

/-!
# The pairing on the localized integral form is perfect

Let `R = ℤ[v, v⁻¹, (vⁿ − 1)⁻¹ : n > 0]` be the Serre coefficient ring, and let `f_R` be the
localized integral form of Lusztig's half, with multidegree pieces `f_(R,ν)`, which are free of
finite rank. This file proves that the form on `f_R` with generator norms `1` is a perfect pairing
on every `f_(R,ν)`; in other words its Gram matrix in any basis of `f_(R,ν)` has unit determinant.

For every field `K` under `R`, the specialization `K ⊗_R f_R ≅ f_K` identifies the two forms and
restricts to an isomorphism `K ⊗_R f_(R,ν) ≅ f_(K,ν)` in each multidegree. The form on `f_(K,ν)` is
nondegenerate, since `f_K` is the quotient by the radical. For the residue fields `K` of `R` this
says that the form on `f_(R,ν)` is perfect on every fibre, so it is perfect.

Changing the norms of the generators by units keeps the form perfect. Lusztig's norms
`(1 - vᵢ⁻²)⁻¹` are units of `R`, so Lusztig's form is perfect as well.

## Main results

* `TauCeti.SerreCoefficientRing.halfPairing_halfIntegralFormBaseChangeEquiv`: the specialization
  `K ⊗_R f_R ≅ f_K` preserves the pairing.
* `TauCeti.SerreCoefficientRing.isPerfPair_halfIntegralPairing_restrict`: the pairing on `f_(R,ν)`
  is perfect.
* `TauCeti.SerreCoefficientRing.isUnit_det_halfIntegralPairing`: its Gram determinant is a unit.
* `TauCeti.SerreCoefficientRing.isPerfPair_halfPairing_restrict`: the same for the form on the
  radical quotient over `R`.
* `TauCeti.SerreCoefficientRing.isPerfPair_halfPairingWithNorms_restrict_ringInverse`: the same for
  Lusztig's norms `(1 - vᵢ⁻²)⁻¹`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2 and Theorem 33.1.3.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SerreCoefficientRing

open QuantizedEnvelopingAlgebra

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum I X Y) [DecidableEq I]

local notation "𝓡" => SerreCoefficientRing
local notation "χ₀" => braiding D
local notation "h₀" => braiding_symm D

section BaseChange

variable {K : Type*} [Field K] [Algebra 𝓡 K]

local notation "v" => algebraMap 𝓡 K (parameter : 𝓡)

/-- The specialization `K ⊗_R f_R ≅ f_K` of the localized integral form preserves the pairing. -/
@[simp]
theorem halfPairing_halfIntegralFormBaseChangeEquiv (a b : K) (x y : halfIntegralForm D) :
    halfPairing (cartanBraiding D v) (cartanBraiding_symm D v)
        (halfIntegralFormBaseChangeEquiv D (a ⊗ₜ[𝓡] x))
        (halfIntegralFormBaseChangeEquiv D (b ⊗ₜ[𝓡] y)) =
      a * b * algebraMap 𝓡 K (halfIntegralPairing D x y) := by
  obtain ⟨x, rfl⟩ := (halfIntegralFormEquiv D).surjective x
  obtain ⟨y, rfl⟩ := (halfIntegralFormEquiv D).surjective y
  have key (c : K) (z : Half χ₀ h₀) :
      halfIntegralFormBaseChangeEquiv D (c ⊗ₜ[𝓡] halfIntegralFormEquiv D z) =
        c • halfEquivCartanHalf D (algebraMap 𝓡 K) (halfMap K χ₀ h₀ z) := by
    rw [← halfIntegralFormBaseChangeEquiv_one_tmul_halfIntegralFormEquiv, ← map_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [key, key]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, halfPairing_halfEquivCartanHalf,
    halfIntegralPairing_halfIntegralFormEquiv]
  rw [halfPairing_halfMap, mul_left_comm, mul_assoc]

end BaseChange

/-- **The pairing on the localized integral form is perfect** in every multidegree. The generators
have norm `1`. -/
instance isPerfPair_halfIntegralPairing_restrict (ν : I →₀ ℕ) :
    ((halfIntegralPairing D).restrict (halfIntegralGradedPiece D ν)).IsPerfPair := by
  refine (LinearMap.isPerfPair_iff_forall_residueField (R := 𝓡)
    (M := halfIntegralGradedPiece D ν) (N := halfIntegralGradedPiece D ν)
    ((halfIntegralPairing D).restrict (halfIntegralGradedPiece D ν))).mpr fun p => ?_
  let κ := p.asIdeal.ResidueField
  let e := halfIntegralGradedPieceBaseChangeEquiv (K := κ) D ν
  have h : LinearMap.baseChangePairing κ
        ((halfIntegralPairing D).restrict (halfIntegralGradedPiece D ν)) =
      ((halfPairing (cartanBraiding D (algebraMap 𝓡 κ parameter))
        (cartanBraiding_symm D (algebraMap 𝓡 κ parameter))).restrict
          (halfGradedPiece _ _ ν)).compl₁₂ e.toLinearMap e.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    refine TensorProduct.AlgebraTensorModule.ext fun b y => ?_
    simp [e]
  rw [h]
  infer_instance

/-- **The Gram determinant of the localized integral form is a unit** in every multidegree. -/
theorem isUnit_det_halfIntegralPairing {ν : I →₀ ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝓡 (halfIntegralGradedPiece D ν)) :
    IsUnit (Matrix.of fun i j => halfIntegralPairing D (b i) (b j)).det := by
  have h := Module.Basis.isUnit_det_of_isPerfPair (R := 𝓡) (M := halfIntegralGradedPiece D ν)
    (N := halfIntegralGradedPiece D ν) b b
    ((halfIntegralPairing D).restrict (halfIntegralGradedPiece D ν))
    (isPerfPair_halfIntegralPairing_restrict D ν)
  convert h using 2
  ext i j
  simp [LinearMap.toMatrix₂_apply]

/-! ### The form on the radical quotient -/

/-- The comparison of the radical quotient over the coefficient ring with the integral form,
restricted to a multidegree. -/
private def pieceEquiv (ν : I →₀ ℕ) :
    halfGradedPiece χ₀ h₀ ν ≃ₗ[𝓡] halfIntegralGradedPiece D ν :=
  (halfIntegralFormEquiv D).toLinearEquiv.ofSubmodules _ _ <| by
    rw [halfGradedPiece_eq_wordSpan, ← AlgEquiv.toAlgHom_toLinearMap, AlgHom.map_wordSpan]
    simp only [Function.comp_def, AlgEquiv.toAlgHom_apply, halfIntegralFormEquiv_generator]

private theorem coe_pieceEquiv (ν : I →₀ ℕ) (x : halfGradedPiece χ₀ h₀ ν) :
    (pieceEquiv D ν x : halfIntegralForm D) = halfIntegralFormEquiv D x :=
  (rfl)

/-- **The form with generator norms `1` over the coefficient ring is perfect** in every
multidegree. -/
instance isPerfPair_halfPairing_restrict (ν : I →₀ ℕ) :
    ((halfPairing χ₀ h₀).restrict (halfGradedPiece χ₀ h₀ ν)).IsPerfPair := by
  have h : (halfPairing χ₀ h₀).restrict (halfGradedPiece χ₀ h₀ ν) =
      ((halfIntegralPairing D).restrict (halfIntegralGradedPiece D ν)).compl₁₂
        (pieceEquiv D ν).toLinearMap (pieceEquiv D ν).toLinearMap := by
    refine LinearMap.ext₂ fun x y => ?_
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
      coe_pieceEquiv, halfIntegralPairing_halfIntegralFormEquiv]
  rw [h]
  infer_instance

/-- **Lusztig's form is perfect** in every multidegree: the form over the coefficient ring whose
generators have the norms `(1 - vᵢ⁻²)⁻¹`. -/
theorem isPerfPair_halfPairingWithNorms_restrict_ringInverse (ν : I →₀ ℕ) :
    ((halfPairingWithNorms χ₀ h₀ fun i =>
        Ring.inverse (1 - (((parameter ^ D.symmetrizer i) ^ 2)⁻¹ : 𝓡ˣ) : 𝓡)).restrict
      (halfGradedPiece χ₀ h₀ ν)).IsPerfPair := by
  refine isPerfPair_halfPairingWithNorms_restrict χ₀ h₀ (fun i => ?_) ν
  rw [← pow_mul]
  exact (isUnit_one_sub_parameter_pow_inv (by have := D.symmetrizer_pos i; lia)).ringInverse

end TauCeti.SerreCoefficientRing
