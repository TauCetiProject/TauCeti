/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Normalization
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Integral.Comparison
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.PerfectPairing.Fiber
import TauCeti.RingTheory.GradedAlgebra.Generators.BaseChange

/-!
# The pairing on the localized integral form is perfect

Let `R = ℤ[v, v⁻¹, (vⁿ − 1)⁻¹ : n > 0]` be the Serre coefficient ring, and let `f_R` be the
localized integral form of Lusztig's half, with multidegree pieces `f_(R,ν)`, which are free of
finite rank. This file proves that Lusztig's form is a perfect pairing on every `f_(R,ν)`; in other
words its Gram matrix in any basis of `f_(R,ν)` has unit determinant.

For every field `K` under `R`, the specialization `K ⊗_R f_R ≅ f_K` identifies the two forms and
restricts to an isomorphism `K ⊗_R f_(R,ν) ≅ f_(K,ν)` in each multidegree. The form on `f_(K,ν)` is
nondegenerate, since `f_K` is the quotient by the radical. For the residue fields `K` of `R` this
says that the form on `f_(R,ν)` is perfect on every fibre, so it is perfect.

Changing the norms of the generators by units keeps the form perfect. This applies to Lusztig's
norms `(1 - vᵢ⁻²)⁻¹`, which are units of `R` (`isUnit_one_sub_parameter_pow_inv`).

## Main definitions

* `TauCeti.SerreCoefficientRing.halfIntegralGradedPieceBaseChangeEquiv`: the isomorphism
  `K ⊗_R f_(R,ν) ≅ f_(K,ν)`.

## Main results

* `TauCeti.SerreCoefficientRing.halfPairing_halfIntegralFormBaseChangeEquiv`: the specialization
  `K ⊗_R f_R ≅ f_K` preserves the pairing.
* `TauCeti.SerreCoefficientRing.isPerfPair_halfIntegralPairing_restrict`: the pairing on `f_(R,ν)`
  is perfect.
* `TauCeti.SerreCoefficientRing.isUnit_det_halfIntegralPairing`: its Gram determinant is a unit.
* `TauCeti.SerreCoefficientRing.isPerfPair_halfPairingWithNorms_restrict`: the same for the form
  with any generator norms that are units.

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

/-- The specialization of the integral form is the coefficient map of the radical quotients. -/
theorem halfIntegralFormBaseChangeEquiv_one_tmul_halfIntegralFormEquiv (z : Half χ₀ h₀) :
    halfIntegralFormBaseChangeEquiv (K := K) D (1 ⊗ₜ[𝓡] halfIntegralFormEquiv D z) =
      halfEquivCartanHalf D (algebraMap 𝓡 K) (halfMap K χ₀ h₀ z) := by
  let f : Half χ₀ h₀ →ₐ[𝓡] Half (cartanBraiding D v) (cartanBraiding_symm D v) :=
    ((halfIntegralFormBaseChangeEquiv (K := K) D).toAlgHom.restrictScalars 𝓡).comp
      (Algebra.TensorProduct.includeRight.comp (halfIntegralFormEquiv D).toAlgHom)
  let g : Half χ₀ h₀ →ₐ[𝓡] Half (cartanBraiding D v) (cartanBraiding_symm D v) :=
    ((halfEquivCartanHalf D (algebraMap 𝓡 K)).toAlgHom.restrictScalars 𝓡).comp (halfMap K χ₀ h₀)
  have h : f = g := AlgHom.ext_of_adjoin_eq_top (adjoin_range_halfGenerator χ₀ h₀) <| by
    rintro _ ⟨i, rfl⟩
    simp [f, g]
  exact DFunLike.congr_fun h z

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

/-- The specialization carries the scalar extension of each integral multidegree piece onto the
piece of the same multidegree over the field. -/
theorem map_baseChange_halfIntegralGradedPiece (ν : I →₀ ℕ) :
    ((halfIntegralGradedPiece D ν).baseChange K).map
        (halfIntegralFormBaseChangeEquiv (K := K) D).toLinearEquiv.toLinearMap =
      halfGradedPiece (cartanBraiding D v) (cartanBraiding_symm D v) ν := by
  rw [halfGradedPiece_eq_wordSpan, ← AlgEquiv.toAlgHom_toLinearMap,
    GradedAlgebra.map_baseChange_wordSpan]
  simp

/-- **Specialization in each multidegree.** `K ⊗_R f_(R,ν) ≅ f_(K,ν)` for every field `K` under the
coefficient ring. -/
def halfIntegralGradedPieceBaseChangeEquiv (ν : I →₀ ℕ) :
    K ⊗[𝓡] halfIntegralGradedPiece D ν ≃ₗ[K]
      halfGradedPiece (cartanBraiding D v) (cartanBraiding_symm D v) ν :=
  (LinearEquiv.ofBijective ((halfIntegralGradedPiece D ν).toBaseChange K)
    (DirectSum.IsInternal.toBaseChange_bijective (halfIntegralGradedPiece D)
      (isInternal_halfIntegralGradedPiece D) ν)).trans
    ((halfIntegralFormBaseChangeEquiv (K := K) D).toLinearEquiv.ofSubmodules _ _
      (map_baseChange_halfIntegralGradedPiece D ν))

/-- The specialization of a multidegree piece is the restriction of the specialization of the
integral form. -/
@[simp]
theorem coe_halfIntegralGradedPieceBaseChangeEquiv_tmul {ν : I →₀ ℕ} (a : K)
    (x : halfIntegralGradedPiece D ν) :
    (halfIntegralGradedPieceBaseChangeEquiv D ν (a ⊗ₜ[𝓡] x) :
        Half (cartanBraiding D v) (cartanBraiding_symm D v)) =
      halfIntegralFormBaseChangeEquiv D (a ⊗ₜ[𝓡] (x : halfIntegralForm D)) := by
  simp only [halfIntegralGradedPieceBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, LinearEquiv.ofSubmodules_apply,
    Submodule.coe_toBaseChange_tmul, AlgEquiv.toLinearEquiv_apply]

end BaseChange

/-- The integral multidegree pieces are finite modules over the coefficient ring. -/
instance (ν : I →₀ ℕ) : Module.Finite 𝓡 (halfIntegralGradedPiece D ν) :=
  GradedAlgebra.finite_wordSpan_single 𝓡 (halfIntegralGenerator D) ν

/-- The multidegree pieces of the integral form, inside the form and inside the generic half. -/
def halfIntegralGradedPieceEquiv (ν : I →₀ ℕ) :
    halfIntegralGradedPiece D ν ≃ₗ[𝓡] halfIntegralPiece D ν :=
  ((halfIntegralGradedPiece D ν).equivMapOfInjective (halfIntegralForm D).val.toLinearMap
    Subtype.val_injective).trans (LinearEquiv.ofEq _ _ (map_halfIntegralGradedPiece D ν))

/-- The two descriptions of an integral multidegree piece have the same underlying elements. -/
@[simp]
theorem coe_halfIntegralGradedPieceEquiv (ν : I →₀ ℕ) (x : halfIntegralGradedPiece D ν) :
    (halfIntegralGradedPieceEquiv D ν x : GenericHalf D) = (x : halfIntegralForm D) :=
  (rfl)

/-- The integral multidegree pieces are free modules over the coefficient ring. -/
instance (ν : I →₀ ℕ) : Module.Free 𝓡 (halfIntegralGradedPiece D ν) :=
  .of_equiv (halfIntegralGradedPieceEquiv D ν).symm

/-- **The pairing on the localized integral form is perfect** in every multidegree. -/
instance isPerfPair_halfIntegralPairing_restrict (ν : I →₀ ℕ) :
    ((halfIntegralPairing D).restrict (halfIntegralGradedPiece D ν)).IsPerfPair := by
  let _ : AddCommGroup (halfIntegralGradedPiece D ν) := Module.addCommMonoidToAddCommGroup 𝓡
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
  let _ : AddCommGroup (halfIntegralGradedPiece D ν) := Module.addCommMonoidToAddCommGroup 𝓡
  have h := Module.Basis.isUnit_det_of_isPerfPair (R := 𝓡) (M := halfIntegralGradedPiece D ν)
    (N := halfIntegralGradedPiece D ν) b b
    ((halfIntegralPairing D).restrict (halfIntegralGradedPiece D ν))
    (isPerfPair_halfIntegralPairing_restrict D ν)
  convert h using 2
  ext i j
  simp [LinearMap.toMatrix₂_apply]

/-! ### Other norms of the generators -/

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

/-- Diagonal scaling by units is an automorphism of each multidegree piece. -/
private def scaleEquiv (c : I → 𝓡ˣ) (ν : I →₀ ℕ) :
    halfGradedPiece χ₀ h₀ ν ≃ₗ[𝓡] halfGradedPiece χ₀ h₀ ν :=
  let g (c : I → 𝓡ˣ) : halfGradedPiece χ₀ h₀ ν →ₗ[𝓡] halfGradedPiece χ₀ h₀ ν :=
    (halfScale χ₀ h₀ fun i => (c i : 𝓡)).toLinearMap.restrict fun _ hx =>
      halfScale_mem_halfGradedPiece χ₀ h₀ _ hx
  have hg (c d : I → 𝓡ˣ) (hcd : c * d = 1) : g c ∘ₗ g d = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h := DFunLike.congr_fun
      (halfScale_comp_halfScale χ₀ h₀ (fun i => (c i : 𝓡)) fun i => (d i : 𝓡)) (x : Half χ₀ h₀)
    have h1 : ((fun i => (c i : 𝓡)) * fun i => (d i : 𝓡)) = 1 :=
      funext fun i => by simpa using congrArg Units.val (congrFun hcd i)
    rw [h1, halfScale_one] at h
    exact h
  LinearEquiv.ofLinearMap (g c) (g c⁻¹) (hg _ _ (mul_inv_cancel c)) (hg _ _ (inv_mul_cancel c))

private theorem coe_scaleEquiv (c : I → 𝓡ˣ) (ν : I →₀ ℕ) (x : halfGradedPiece χ₀ h₀ ν) :
    (scaleEquiv D c ν x : Half χ₀ h₀) = halfScale χ₀ h₀ (fun i => (c i : 𝓡)) x :=
  (rfl)

/-- **Lusztig's form over the coefficient ring is perfect** in every multidegree, for any generator
norms that are units. -/
theorem isPerfPair_halfPairingWithNorms_restrict {c : I → 𝓡} (hc : ∀ i, IsUnit (c i))
    (ν : I →₀ ℕ) :
    ((halfPairingWithNorms χ₀ h₀ c).restrict (halfGradedPiece χ₀ h₀ ν)).IsPerfPair := by
  choose u hu using hc
  obtain rfl : (fun i => (u i : 𝓡)) = c := funext hu
  have h : (halfPairingWithNorms χ₀ h₀ fun i => (u i : 𝓡)).restrict (halfGradedPiece χ₀ h₀ ν) =
      ((halfIntegralPairing D).restrict (halfIntegralGradedPiece D ν)).compl₁₂
        ((scaleEquiv D u ν).trans (pieceEquiv D ν)).toLinearMap (pieceEquiv D ν).toLinearMap := by
    refine LinearMap.ext₂ fun x y => ?_
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      coe_pieceEquiv, halfIntegralPairing_halfIntegralFormEquiv, halfPairingWithNorms_apply,
      coe_scaleEquiv]
  rw [h]
  infer_instance

omit [DecidableEq I] in
/-- The inverses `1 - vᵢ⁻²` of the norms of Lusztig's form are units of the coefficient ring. -/
theorem isUnit_one_sub_parameter_pow_inv (i : I) :
    IsUnit (1 - (((parameter ^ D.symmetrizer i) ^ 2)⁻¹ : 𝓡ˣ) : 𝓡) := by
  have hd := D.symmetrizer_pos i
  have h := isUnit_parameter_pow_sub_one (n := D.symmetrizer i * 2) (by lia)
  have he : (1 - (((parameter ^ D.symmetrizer i) ^ 2)⁻¹ : 𝓡ˣ) : 𝓡) =
      (((parameter ^ D.symmetrizer i) ^ 2)⁻¹ : 𝓡ˣ) *
        ((parameter : 𝓡) ^ (D.symmetrizer i * 2) - 1) := by
    rw [mul_sub, mul_one, pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      Units.inv_mul]
  rw [he]
  exact (Units.isUnit _).mul h

end TauCeti.SerreCoefficientRing
