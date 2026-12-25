/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.Polynomial.Module.Localization
import Mathlib.Algebra.Polynomial.Div

/-!
# Local cokernel of a split characteristic matrix

Suppose independent changes of source and target basis reduce a polynomial matrix to
diagonal entries `X - C (a i)`. At a point `a j` separated from the others, meaning that
`a j - a i` is a unit whenever `i ≠ j`, localize at polynomials whose value at `a j`
is a unit. The cokernel becomes the evaluation line given by coordinate `j` in the
target basis. For a characteristic matrix the same eigenbasis works on both sides.
At a nonzero eigenvalue over a field, multiplying by `X⁻¹` is a unit change, so this
also describes the lattice quotient for the gauge `I - X⁻¹ B`.
-/

public section

open Polynomial Module Module.AEval
open scoped Matrix Pointwise
noncomputable section
namespace Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι R[X]} {a : ι → R} (U V : (Matrix ι ι R[X])ˣ)
  (h : A * V.val = U.val * diagonal (fun i ↦ X - C (a i)))

/-- Evaluate one coordinate after changing to the diagonalizing frame. -/
def spectralEval (a : ι → R) (j : ι) :
    (ι → R[X]) →ₗ[R[X]] AEval R R (a j) where
  toFun x := Module.AEval.of R R (a j) (((↑U⁻¹ : Matrix ι ι R[X]) *ᵥ x) j |>.eval (a j))
  map_add' x y := by simp [mulVec_add]
  map_smul' p x := by
    rw [RingHom.id_apply, smul_eq_eval_smul, ← map_smul, mulVec_smul]
    simp [smul_eq_mul]

@[simp] theorem spectralEval_apply (a : ι → R) (j : ι) (x : ι → R[X]) :
    spectralEval U a j x =
      Module.AEval.of R R (a j) ((((↑U⁻¹ : Matrix ι ι R[X]) *ᵥ x) j).eval (a j)) := by rfl

include h in
/-- The kernel of simultaneous evaluation consists exactly of the columns spanned by `A`. -/
theorem ker_pi_spectralEval :
    LinearMap.ker (LinearMap.pi (spectralEval U a)) = LinearMap.range A.mulVecLin := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have hd (i : ι) : X - C (a i) ∣ ((↑U⁻¹ : Matrix ι ι R[X]) *ᵥ x) i := by
      rw [dvd_iff_isRoot, IsRoot.def]
      apply (Module.AEval.of R R (a i)).injective
      rw [map_zero]
      simpa only [LinearMap.pi_apply, spectralEval_apply, Pi.zero_apply] using congrFun hx i
    choose y hy using hd
    refine ⟨V.val *ᵥ y, ?_⟩
    have he : diagonal (fun i ↦ X - C (a i)) *ᵥ y = (↑U⁻¹ : Matrix ι ι R[X]) *ᵥ x := by
      ext i : 1
      rw [mulVec_diagonal, hy]
    rw [mulVecLin_apply, mulVec_mulVec, h, ← mulVec_mulVec, he, mulVec_mulVec,
        Units.mul_inv, one_mulVec]
  · rintro ⟨y, rfl⟩
    have he : (↑U⁻¹ : Matrix ι ι R[X]) * A =
        diagonal (fun i ↦ X - C (a i)) * (↑V⁻¹ : Matrix ι ι R[X]) := by
      rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_assoc, Units.mul_inv, mul_one]
    funext j
    rw [LinearMap.pi_apply, spectralEval_apply, mulVecLin_apply]
    rw [mulVec_mulVec, he, ← mulVec_mulVec, mulVec_diagonal]
    simp

/-- Coordinate evaluation on the cokernel of the split matrix. -/
def spectralResidue (h : A * V.val = U.val * diagonal (fun i ↦ X - C (a i))) (j : ι) :
    ((ι → R[X]) ⧸ LinearMap.range A.mulVecLin) →ₗ[R[X]] AEval R R (a j) :=
  (LinearMap.range A.mulVecLin).liftQ (spectralEval U a j) (by
    rw [← ker_pi_spectralEval U V h]
    intro x hx
    rw [LinearMap.mem_ker]
    simpa only [LinearMap.pi_apply, Pi.zero_apply] using congrFun (LinearMap.mem_ker.mp hx) j)

include h in
@[simp] theorem spectralResidue_mk (j : ι) (x : ι → R[X]) :
    spectralResidue U V h j (Submodule.Quotient.mk x) = spectralEval U a j x :=
  Submodule.liftQ_apply _ _ _

private theorem mem_eval_units_iff (r : R) (p : R[X]) :
    p ∈ (IsUnit.submonoid R).comap (evalRingHom r).toMonoidHom ↔ IsUnit (p.eval r) := by
  simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, RingHom.coe_toMonoidHom,
    coe_evalRingHom]

include h in
/-- If each difference `a j - a i` for `i ≠ j` is a unit, the residue realizes
localization of the cokernel at polynomials evaluating to units at `a j`. -/
theorem isLocalizedModule_spectralResidue (j : ι)
    (ha : ∀ i, i ≠ j → IsUnit (a j - a i)) :
    IsLocalizedModule ((IsUnit.submonoid R).comap (evalRingHom (a j)).toMonoidHom)
      (spectralResidue U V h j) := by
  apply isLocalizedModule_of_X_sub_C_mem (spectralResidue U V h) _ _ j _
    (fun p ↦ (mem_eval_units_iff _ p).mp)
  · intro i hi
    rw [mem_eval_units_iff]
    simpa using ha i hi
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨y, rfl⟩ := (LinearMap.range A.mulVecLin).mkQ_surjective x
    intro hy
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, ← ker_pi_spectralEval U V h]
    apply LinearMap.mem_ker.mpr
    funext i
    simpa only [LinearMap.pi_apply, Submodule.mkQ_apply, spectralResidue_mk, Pi.zero_apply]
      using congrFun hy i
  · intro x
    obtain ⟨r, rfl⟩ := (Module.AEval.of R R (a j)).surjective x
    refine ⟨(LinearMap.range A.mulVecLin).mkQ (U.val *ᵥ fun _ ↦ C r), ?_⟩
    simp [mulVec_mulVec]

/-- The localized cokernel of the characteristic matrix at `a j` is the evaluation line
when every difference `a j - a i` for `i ≠ j` is a unit. The map evaluates the coordinate
in the given eigenbasis, with kernel the multiples of the linear factor. -/
theorem exists_isLocalizedModule_charmatrix {B : Matrix ι ι R}
    (P : (Matrix ι ι R)ˣ) (hb : B * P.val = P.val * diagonal a)
    (j : ι) (ha : ∀ i, i ≠ j → IsUnit (a j - a i)) :
    ∃ f : ((ι → R[X]) ⧸ LinearMap.range B.charmatrix.mulVecLin) →ₗ[R[X]] AEval R R (a j),
      IsLocalizedModule ((IsUnit.submonoid R).comap (evalRingHom (a j)).toMonoidHom) f ∧
        LinearMap.ker f = (X - C (a j)) • (⊤ : Submodule R[X]
          ((ι → R[X]) ⧸ LinearMap.range B.charmatrix.mulVecLin)) ∧
        ∀ x, f ((LinearMap.range B.charmatrix.mulVecLin).mkQ x) =
          Module.AEval.of R R (a j) ((((↑P⁻¹ : Matrix ι ι R).map C *ᵥ x) j).eval (a j)) := by
  let W := Units.map (C.mapMatrix : Matrix ι ι R →+* Matrix ι ι R[X]).toMonoidHom P
  have he : B.charmatrix * W.val = W.val * diagonal (fun i ↦ X - C (a i)) := by
    rw [← charmatrix_diagonal]
    exact charmatrix_mul_map_C_of_mul_eq_mul hb
  have hl := isLocalizedModule_spectralResidue W W he j ha
  refine ⟨spectralResidue W W he j, hl, ?_, fun x ↦ ?_⟩
  · exact ker_eq_X_sub_C_smul_top
      ((IsUnit.submonoid R).comap (evalRingHom (a j)).toMonoidHom) _
      (fun p ↦ (mem_eval_units_iff _ p).mp)
  · rw [Submodule.mkQ_apply, spectralResidue_mk, spectralEval_apply]
    simp [W]

end Matrix
