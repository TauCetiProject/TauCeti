/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Polynomial.Module.Localization
import Mathlib.Algebra.Polynomial.Div

/-!
# Local cokernel of a split characteristic matrix

For a matrix `B` with an eigenbasis, the cokernel of `X I - B` at a separated eigenvalue
is a single evaluation module. In the eigenbasis the quotient map evaluates exactly the
corresponding coordinate. At a nonzero eigenvalue over a field, multiplying by `X⁻¹` is
a unit change, so this also describes the lattice quotient for the gauge `I - X⁻¹ B`.
-/

public section

open Polynomial Module Module.AEval
open scoped Matrix Pointwise
noncomputable section
namespace Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι R[X]} {a : ι → R} (V : (Matrix ι ι R[X])ˣ)
  (h : A * V.val = V.val * diagonal (fun i ↦ X - C (a i)))

/-- Evaluate one coordinate after changing to the diagonalizing frame. -/
def spectralEval (a : ι → R) (j : ι) :
    (ι → R[X]) →ₗ[R[X]] AEval R R (a j) where
  toFun x := Module.AEval.of R R (a j) (((↑V⁻¹ : Matrix ι ι R[X]) *ᵥ x) j |>.eval (a j))
  map_add' x y := by simp [mulVec_add]
  map_smul' p x := by
    rw [RingHom.id_apply, smul_eq_eval_smul, ← map_smul, mulVec_smul]
    simp [smul_eq_mul]

include h in
/-- The kernel of simultaneous evaluation consists exactly of the columns spanned by `A`. -/
theorem spectralEval_ker :
    LinearMap.ker (LinearMap.pi (spectralEval V a)) = LinearMap.range A.mulVecLin := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have hd (i : ι) : X - C (a i) ∣ ((↑V⁻¹ : Matrix ι ι R[X]) *ᵥ x) i := by
      rw [dvd_iff_isRoot, IsRoot.def]
      apply (Module.AEval.of R R (a i)).injective
      rw [map_zero]
      exact congrFun hx i
    choose y hy using hd
    refine ⟨V.val *ᵥ y, ?_⟩
    have he : diagonal (fun i ↦ X - C (a i)) *ᵥ y = (↑V⁻¹ : Matrix ι ι R[X]) *ᵥ x := by
      ext i : 1
      rw [mulVec_diagonal, hy]
    rw [mulVecLin_apply, mulVec_mulVec, h, ← mulVec_mulVec, he, mulVec_mulVec,
        Units.mul_inv, one_mulVec]
  · rintro ⟨y, rfl⟩
    have he : (↑V⁻¹ : Matrix ι ι R[X]) * A =
        diagonal (fun i ↦ X - C (a i)) * (↑V⁻¹ : Matrix ι ι R[X]) := by
      calc
        _ = (↑V⁻¹ : Matrix ι ι R[X]) * (A * V.val) * ↑V⁻¹ := by
          rw [← mul_assoc, mul_assoc _ V.val, Units.mul_inv, mul_one]
        _ = _ := by rw [h, ← mul_assoc, Units.inv_mul, one_mul]
    funext j
    simp only [LinearMap.pi_apply, spectralEval, LinearMap.coe_mk, AddHom.coe_mk, mulVecLin_apply]
    rw [mulVec_mulVec, he, ← mulVec_mulVec, mulVec_diagonal]
    simp

/-- Coordinate evaluation on the cokernel of the split matrix. -/
def spectralResidue (h : A * V.val = V.val * diagonal (fun i ↦ X - C (a i))) (j : ι) :
    ((ι → R[X]) ⧸ LinearMap.range A.mulVecLin) →ₗ[R[X]] AEval R R (a j) :=
  (LinearMap.range A.mulVecLin).liftQ (spectralEval V a j) (by
    rw [← spectralEval_ker V h]
    intro x hx
    exact congrFun (LinearMap.mem_ker.mp hx) j)

include h in
/-- The residue at a separated point realizes localization of the entire cokernel. -/
theorem isLocalizedModule_spectralResidue (j : ι)
    (ha : ∀ i, i ≠ j → IsUnit (a j - a i)) :
    IsLocalizedModule ((IsUnit.submonoid R).comap (evalRingHom (a j)).toMonoidHom)
      (spectralResidue V h j) := by
  apply isLocalizedModule_of_X_sub_C_mem (spectralResidue V h) _ _ j _ (fun _ hp ↦ hp)
  · intro i hi
    change IsUnit ((X - C (a i)).eval (a j))
    simpa using ha i hi
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨y, rfl⟩ := (LinearMap.range A.mulVecLin).mkQ_surjective x
    intro hy
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, ← spectralEval_ker V h]
    exact LinearMap.mem_ker.mpr hy
  · intro x
    obtain ⟨r, rfl⟩ := (Module.AEval.of R R (a j)).surjective x
    refine ⟨(LinearMap.range A.mulVecLin).mkQ (V.val *ᵥ fun _ ↦ C r), ?_⟩
    simp [spectralResidue, spectralEval, mulVec_mulVec]

/-- The localized cokernel of the characteristic matrix at a separated eigenvalue is
the corresponding evaluation line. The localization map evaluates the coordinate in
the given eigenbasis, with kernel the multiples of the linear factor. -/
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
  have hl := isLocalizedModule_spectralResidue W he j ha
  refine ⟨spectralResidue W he j, hl, ?_, fun _ ↦ rfl⟩
  exact ker_eq_X_sub_C_smul_top
    ((IsUnit.submonoid R).comap (evalRingHom (a j)).toMonoidHom) _ (fun _ hp ↦ hp)

end Matrix
