/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.Algebra.Star.Unitary.Basic

/-!
# Evaluation vectors for determinant-twisted Weyl coefficients

The Schur action on bideterminant evaluations can be twisted by any integer power of the
determinant. To produce integral vectors in a moved unitary frame, scale the evaluation at `Y * Z`
by a power of `det Y` or of its conjugate, according to the sign of the twist. The conjugate
allows the same construction at negative weights without inverting an integral determinant.

This is the determinant correction used for short coefficients in `New.span_isShort_eq_top` in
[lsernau/grh-lean, New/UpperBound/Size/ShortColumns.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean).
We use `DualWeylModule.schurMatrix_mulVec_evalVector` in standard bideterminant coordinates.
-/

public noncomputable section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] [StarRing R] {N n : ℕ} (μ : YoungDiagram)

/-- An evaluation vector in the column frame `Y`, with determinant twist `e`. Positive twists
use `det Y`, and negative twists use `star (det Y)` rather than the inverse determinant. -/
def detTwistEvalVector (e : ℤ) (hμ : μ.colLen 0 ≤ n) (Y : Matrix (Fin N) (Fin N) R)
    (Z : Matrix (Fin N) (Fin n) R) : BoundedSSYT N μ → R :=
  (Y.det ^ e.toNat * star Y.det ^ (-e).toNat) • evalVector μ hμ (Y * Z)

/-- The determinant-corrected vector is the evaluation at the moved array times the two
nonnegative powers of the determinant and its conjugate. -/
theorem detTwistEvalVector_eq_smul (e : ℤ) (hμ : μ.colLen 0 ≤ n)
    (Y : Matrix (Fin N) (Fin N) R) (Z : Matrix (Fin N) (Fin n) R) :
    detTwistEvalVector μ e hμ Y Z =
      (Y.det ^ e.toNat * star Y.det ^ (-e).toNat) • evalVector μ hμ (Y * Z) := (rfl)

/-- The standard frame adds no determinant correction. -/
@[simp]
theorem detTwistEvalVector_one (e : ℤ) (hμ : μ.colLen 0 ≤ n) (Z : Matrix (Fin N) (Fin n) R) :
    detTwistEvalVector μ e hμ 1 Z = evalVector μ hμ Z := by
  simp [detTwistEvalVector_eq_smul]

/-- Changing coefficients commutes with the determinant correction when the two involutions
agree on the determinant of the frame. -/
theorem detTwistEvalVector_map {A : Type*} [CommRing A] [StarRing A]
    (f : R →+* A) (e : ℤ) (hμ : μ.colLen 0 ≤ n) (Y : Matrix (Fin N) (Fin N) R)
    (Z : Matrix (Fin N) (Fin n) R) (hf : f (star Y.det) = star (f Y.det)) :
    detTwistEvalVector μ e hμ (Y.map f) (Z.map f) = f ∘ detTwistEvalVector μ e hμ Y Z := by
  have hdet : (Y.map f).det = f Y.det := by rw [← f.mapMatrix_apply, ← f.map_det]
  ext T
  simp only [detTwistEvalVector_eq_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    ← Matrix.map_mul (f := f), hdet, map_mul, map_pow, hf, evalVector_apply,
    MvPolynomial.map_eval, map_bideterminant, Function.comp_def, Matrix.map_apply]

/-- For a row transformation of unitary determinant, the determinant-twisted Schur action on
these vectors is left multiplication of their column frame. -/
theorem schurRep_mulVec_detTwistEvalVector [DecidableEq (BoundedSSYT N μ)]
    (e : ℤ) (hμ : μ.colLen 0 ≤ n)
    (g : GL (Fin N) R) (hg : (g : Matrix (Fin N) (Fin N) R).det ∈ unitary R)
    (Y : Matrix (Fin N) (Fin N) R) (Z : Matrix (Fin N) (Fin n) R) :
    (schurRep μ e g : Matrix _ _ R) *ᵥ detTwistEvalVector μ e hμ Y Z =
      detTwistEvalVector μ e hμ ((g : Matrix _ _ R) * Y) Z := by
  have hstar : star (↑(GeneralLinearGroup.det g) : R) = ↑((GeneralLinearGroup.det g)⁻¹) :=
    Units.mem_unitary_iff_star_eq_inv.mp hg
  rw [coe_schurRep_apply, detTwistEvalVector_eq_smul, smul_mulVec, mulVec_smul,
    schurMatrix_mulVec_evalVector, detTwistEvalVector_eq_smul, Matrix.mul_assoc, smul_smul]
  congr 1
  rw [det_mul, star_mul, ← GeneralLinearGroup.val_det_apply, hstar]
  cases e <;> simp [mul_pow, mul_comm]

/-- In a frame of unitary determinant, determinant-corrected evaluations have integral
coordinates as soon as the columns of `Y` are integral in that frame and the array `Z` is
integral. The coefficient ring need only be a star-stable subring of the ambient ring. -/
theorem schurRep_inv_mulVec_detTwistEvalVector_mem [DecidableEq (BoundedSSYT N μ)]
    {S : Type*} [SetLike S R] [SubringClass S R] (O : S) (hO : ∀ ⦃r : R⦄, r ∈ O → star r ∈ O)
    (e : ℤ) (hμ : μ.colLen 0 ≤ n)
    (g : GL (Fin N) R) (hg : (g : Matrix (Fin N) (Fin N) R).det ∈ unitary R)
    {Y : Matrix (Fin N) (Fin N) R} {Z : Matrix (Fin N) (Fin n) R}
    (hY : ∀ i j, ((↑g⁻¹ : Matrix (Fin N) (Fin N) R) * Y) i j ∈ O)
    (hZ : ∀ i j, Z i j ∈ O) (T : BoundedSSYT N μ) :
    ((schurRep μ e g⁻¹ : Matrix _ _ R) *ᵥ detTwistEvalVector μ e hμ Y Z) T ∈ O := by
  have hg' : (↑g⁻¹ : Matrix (Fin N) (Fin N) R).det ∈ unitary R := by
    change (↑(GeneralLinearGroup.det g⁻¹) : R) ∈ unitary R
    rw [map_inv, ← Units.mem_unitary_iff_star_eq_inv.mp
      (show (↑(GeneralLinearGroup.det g) : R) ∈ unitary R from hg)]
    exact Unitary.star_mem hg
  rw [schurRep_mulVec_detTwistEvalVector μ e hμ g⁻¹ hg', detTwistEvalVector_eq_smul,
    Pi.smul_apply, smul_eq_mul, evalVector_apply]
  let C : Matrix (Fin N) (Fin N) O := fun i j ↦ ⟨_, hY i j⟩
  let W : Matrix (Fin N) (Fin n) O := fun i j ↦ ⟨_, hZ i j⟩
  let f : O →+* R := SubringClass.subtype O
  -- The subring inclusion `f` is definitionally `Subtype.val`, so mapping the lifted
  -- matrices back to `R` recovers their original entries by reduction.
  have hC : C.map f = (↑g⁻¹ : Matrix (Fin N) (Fin N) R) * Y := rfl
  have hW : W.map f = Z := rfl
  have hd : ((↑g⁻¹ : Matrix (Fin N) (Fin N) R) * Y).det ∈ O := by
    rw [← hC, ← f.mapMatrix_apply, ← RingHom.map_det f]
    exact (C.det : O).property
  refine mul_mem (mul_mem (pow_mem hd _) (pow_mem (hO hd) _)) ?_
  rw [← hC, ← hW, ← Matrix.map_mul (f := f)]
  let value := eval (fun p : Fin N × Fin n ↦ (C * W) p.1 p.2)
    (bideterminant O μ hμ (ssytFilling T))
  -- For the same reason, the image of the evaluation over `O` has its membership proof.
  have hv : f value ∈ O := value.property
  simpa only [value, MvPolynomial.map_eval, map_bideterminant, Function.comp_def,
    Matrix.map_apply] using hv

/-- Moving a spanning family of evaluations into an invertible frame and correcting its
determinants still spans the entire coefficient module. The frame itself need not be unitary. -/
theorem span_range_detTwistEvalVector_eq_top {ι : Type*} (e : ℤ) (hμ : μ.colLen 0 ≤ n)
    (Y : GL (Fin N) R) (Z : ι → Matrix (Fin N) (Fin n) R)
    (hZ : Submodule.span R (Set.range fun i ↦ evalVector μ hμ (Z i)) = ⊤) :
    Submodule.span R
      (Set.range fun i ↦ detTwistEvalVector μ e hμ (Y : Matrix _ _ R) (Z i)) = ⊤ := by
  classical
  let A : GL (BoundedSSYT N μ) R := (schurRep μ 0) Y
  let F := (GeneralLinearGroup.toLin A).toLinearEquiv
  have hF (v : BoundedSSYT N μ → R) : F v = schurMatrix μ (Y : Matrix _ _ R) *ᵥ v := by
    simp [F, A, LinearMap.GeneralLinearGroup.toLinearEquiv]
  let d := (Y : Matrix (Fin N) (Fin N) R).det
  let c : R := d ^ e.toNat * star d ^ (-e).toNat
  have hdet : IsUnit d := (GeneralLinearGroup.det Y).isUnit
  have hc : IsUnit c := (hdet.pow _).mul (hdet.star.pow _)
  have he (i : ι) : detTwistEvalVector μ e hμ (Y : Matrix _ _ R) (Z i) =
      c • F (evalVector μ hμ (Z i)) := by
    rw [detTwistEvalVector_eq_smul, hF, schurMatrix_mulVec_evalVector]
  simp_rw [he]
  rw [← Set.smul_set_range, Submodule.span_smul_eq_of_isUnit _ _ hc, Set.range_comp',
    Submodule.span_image_linearEquiv, hZ, Submodule.map_top, LinearEquiv.range]

end TauCeti.DualWeylModule
