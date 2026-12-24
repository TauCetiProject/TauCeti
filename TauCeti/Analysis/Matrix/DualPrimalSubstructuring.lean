/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.ComplementaryIdempotents
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# The BDDC and FETI-DP preconditioned matrices

Dual-primal substructuring methods work with the interface unknowns `m` that are shared between
subdomains only at the primal constraints. Let `S` be the positive definite Schur complement on
these partially assembled unknowns, `R` the matrix that copies the assembled unknowns `n` into
them, `E` a matrix of averages with `E R = 1`, `B` a matrix of jumps with values in the multipliers
`l`, and `Cᴴ` the scaled jump matrix, so that `B C = 1` and `R E + C B = 1`.

* The BDDC preconditioned matrix is `(E S⁻¹ Eᴴ) (Rᴴ S R)`, with `Rᴴ S R` the assembled Schur
  complement.
* The FETI-DP preconditioned matrix is `(Cᴴ S C) (B S⁻¹ Bᴴ)`, with `B S⁻¹ Bᴴ` the matrix of the
  dual problem for the multipliers.

They have the same eigenvalues with the same multiplicities, except possibly for the eigenvalue
`1`. The averages and the scaled jumps are usually built from one positive definite scaling matrix
`D`, as `E = (Rᴴ D R)⁻¹ Rᴴ D` and `Cᴴ = (B D⁻¹ Bᴴ)⁻¹ B D⁻¹`; for a diagonal `D` the first is a
weighted average of the copies of each unknown. This choice satisfies the three identities as soon
as the rows of `B` are independent and the kernel of `B` is the range of `R`.

The operator form, on Hilbert spaces with their energy inner products, is in
`TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.FETIDP`.

## Main results

* `Matrix.PosDef.spectrum_fetiDP_sdiff_one`: the spectra agree away from `1`.
* `Matrix.PosDef.finrank_eigenspace_fetiDP`: the multiplicities agree away from `1`.
* `Matrix.PosDef.scaled_averaging_jump_splitting`: the identities for the averages and jumps
  scaled by a positive definite matrix.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Remark 7.8.20, p. 210.
* A. Klawonn and O. B. Widlund, *FETI and Neumann–Neumann iterative substructuring methods:
  connections and new results*, Comm. Pure Appl. Math. 54 (2001), 57–90, for the scaled jump
  operator.
* J. Mandel, C. R. Dohrmann and R. Tezaur, *An algebraic theory for primal and dual substructuring
  methods by constraints*, Appl. Numer. Math. 54 (2005), 167–193.
* J. Li and O. B. Widlund, *FETI-DP, BDDC, and block Cholesky methods*, Internat. J. Numer. Methods
  Engrg. 66 (2006), 250–271.
-/

public section

open Matrix Module Module.End

namespace Matrix.PosDef

variable {K m n l : Type*} [Field K] [PartialOrder K] [StarRing K]
  [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq n] [DecidableEq l]
  {S D : Matrix m m K} {R : Matrix m n K} {E : Matrix n m K} {B : Matrix l m K} {C : Matrix m l K}

omit [Fintype n] in
/-- For `E R = 1`, both factors of the preconditioned matrix `(E S⁻¹ Eᴴ) (Rᴴ S R)` are positive
definite. -/
private theorem mul_inv_mul_and_mul_mul [Finite n] (hS : S.PosDef) (hER : E * R = 1) :
    (E * S⁻¹ * Eᴴ).PosDef ∧ (Rᴴ * S * R).PosDef :=
  have := Fintype.ofFinite n
  ⟨hS.inv.mul_mul_conjTranspose_same <|
      Function.LeftInverse.injective (g := R.vecMul) fun x ↦ by simp [vecMul_vecMul, hER],
    hS.conjTranspose_mul_mul_same <|
      Function.LeftInverse.injective (g := E.mulVec) fun x ↦ by simp [mulVec_mulVec, hER]⟩

omit [DecidableEq l] in
/-- The splitting `R E + C B = 1` and its `S`-adjoint, as identities of linear maps. -/
private theorem mulVecLin_splitting (hS : S.PosDef) (hER : E * R = 1) (h : R * E + C * B = 1) :
    E.mulVecLin ∘ₗ R.mulVecLin = .id ∧ (Rᴴ * S).mulVecLin ∘ₗ (S⁻¹ * Eᴴ).mulVecLin = .id ∧
      R.mulVecLin ∘ₗ E.mulVecLin + C.mulVecLin ∘ₗ B.mulVecLin = .id ∧
      (S⁻¹ * Eᴴ).mulVecLin ∘ₗ (Rᴴ * S).mulVecLin +
        (S⁻¹ * Bᴴ).mulVecLin ∘ₗ (Cᴴ * S).mulVecLin = .id := by
  have hdet := (isUnit_iff_isUnit_det S).1 hS.isUnit
  have h₂ : Rᴴ * S * (S⁻¹ * Eᴴ) = 1 := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hdet, ← conjTranspose_mul, hER,
      conjTranspose_one]
  have h₄ : S⁻¹ * Eᴴ * (Rᴴ * S) + S⁻¹ * Bᴴ * (Cᴴ * S) = 1 := calc
    _ = S⁻¹ * (R * E + C * B)ᴴ * S := by
      simp only [conjTranspose_add, conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]
    _ = 1 := by rw [h, conjTranspose_one, Matrix.mul_one, nonsing_inv_mul _ hdet]
  simp only [← mulVecLin_mul, ← mulVecLin_add, hER, h₂, h, h₄, mulVecLin_one, and_self]

/-- **BDDC and FETI-DP have the same spectrum** away from `1` (Brenner–Scott, Remark 7.8.20), in
matrix form. Let `S` be positive definite, let `E` be a matrix of averages with right inverse `R`
and `B` a matrix of jumps with right inverse `C`, and let `R E + C B = 1`. Then the preconditioned
FETI-DP matrix `(Cᴴ S C) (B S⁻¹ Bᴴ)` and the preconditioned BDDC matrix `(E S⁻¹ Eᴴ) (Rᴴ S R)` have
the same spectrum, except possibly for `1`. -/
theorem spectrum_fetiDP_sdiff_one (hS : S.PosDef) (hER : E * R = 1) (hBC : B * C = 1)
    (h : R * E + C * B = 1) :
    spectrum K (Cᴴ * S * C * (B * S⁻¹ * Bᴴ)) \ {1} =
      spectrum K (E * S⁻¹ * Eᴴ * (Rᴴ * S * R)) \ {1} := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mulVecLin_splitting hS hER h
  have key := LinearMap.spectrum_comp_sdiff_zero_one_of_splittings h₁ h₂ h₃ h₄
  simp only [← mulVecLin_mul, spectrum_mulVecLin, ← Matrix.mul_assoc] at key
  obtain ⟨hE, hR⟩ := hS.mul_inv_mul_and_mul_mul hER
  obtain ⟨hB, hC⟩ := hS.mul_inv_mul_and_mul_mul hBC
  rw [← Set.sdiff_singleton_eq_self (spectrum.zero_notMem K (hC.isUnit.mul hB.isUnit)),
    ← Set.sdiff_singleton_eq_self (spectrum.zero_notMem K (hE.isUnit.mul hR.isUnit)),
    Set.sdiff_sdiff, Set.sdiff_sdiff, ← Set.insert_eq]
  simpa only [← Matrix.mul_assoc] using key.symm

/-- **BDDC and FETI-DP have the same eigenvalue multiplicities** away from `1`: in the setting of
`Matrix.PosDef.spectrum_fetiDP_sdiff_one`, the eigenspaces of the two preconditioned matrices at
`μ ≠ 1` have the same dimension. -/
theorem finrank_eigenspace_fetiDP (hS : S.PosDef) (hER : E * R = 1) (hBC : B * C = 1)
    (h : R * E + C * B = 1) {μ : K} (hμ : μ ≠ 1) :
    finrank K (eigenspace (Cᴴ * S * C * (B * S⁻¹ * Bᴴ)).mulVecLin μ) =
      finrank K (eigenspace (E * S⁻¹ * Eᴴ * (Rᴴ * S * R)).mulVecLin μ) := by
  obtain rfl | h₀ := eq_or_ne μ 0
  · obtain ⟨hE, hR⟩ := hS.mul_inv_mul_and_mul_mul hER
    obtain ⟨hB, hC⟩ := hS.mul_inv_mul_and_mul_mul hBC
    rw [← toLin'_apply', ← toLin'_apply',
      finrank_eigenspace_toLin'_eq_zero (by simpa using hC.isUnit.mul hB.isUnit),
      finrank_eigenspace_toLin'_eq_zero (by simpa using hE.isUnit.mul hR.isUnit)]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := mulVecLin_splitting hS hER h
    convert (LinearMap.finrank_eigenspace_comp_of_splittings h₁ h₂ h₃ h₄ (.mk0 μ h₀)
      (.mk0 _ (sub_ne_zero.2 hμ.symm))).symm using 4 <;>
      simp only [← mulVecLin_mul, Matrix.mul_assoc]

/-- **Averages and jumps with a common scaling.** Let `D` be positive definite, let `R` have
independent columns and `B` independent rows, and let the kernel of `B` be the range of `R`. Then
the averages `E = (Rᴴ D R)⁻¹ Rᴴ D` and the scaled jumps `Cᴴ = (B D⁻¹ Bᴴ)⁻¹ B D⁻¹` satisfy
`E R = 1`, `B C = 1` and `R E + C B = 1`, the hypotheses of
`Matrix.PosDef.spectrum_fetiDP_sdiff_one`. -/
theorem scaled_averaging_jump_splitting (hD : D.PosDef) (hR : Function.Injective R.mulVec)
    (hB : Function.Injective B.vecMul) (hRB : Function.Exact R.mulVec B.mulVec) :
    (Rᴴ * D * R)⁻¹ * Rᴴ * D * R = 1 ∧ B * (D⁻¹ * Bᴴ * (B * D⁻¹ * Bᴴ)⁻¹) = 1 ∧
      R * ((Rᴴ * D * R)⁻¹ * Rᴴ * D) + D⁻¹ * Bᴴ * (B * D⁻¹ * Bᴴ)⁻¹ * B = 1 := by
  have hn := (isUnit_iff_isUnit_det _).1 (hD.conjTranspose_mul_mul_same hR).isUnit
  have hl := (isUnit_iff_isUnit_det _).1 (hD.inv.mul_mul_conjTranspose_same hB).isUnit
  have hd := (isUnit_iff_isUnit_det _).1 hD.isUnit
  have hE : (Rᴴ * D * R)⁻¹ * Rᴴ * D * R = 1 := by
    simpa only [Matrix.mul_assoc] using nonsing_inv_mul _ hn
  have hC : B * (D⁻¹ * Bᴴ * (B * D⁻¹ * Bᴴ)⁻¹) = 1 := by
    simpa only [Matrix.mul_assoc] using mul_nonsing_inv _ hl
  have hBR : B * R = 0 := ext_of_mulVec_single fun i ↦ by
    rw [← mulVec_mulVec, zero_mulVec, hRB.apply_apply_eq_zero]
  refine ⟨hE, hC, ?_⟩
  -- The defect `Z` of the last identity is annihilated by `B` and by `Rᴴ D`, so it vanishes.
  set Z := 1 - (R * ((Rᴴ * D * R)⁻¹ * Rᴴ * D) + D⁻¹ * Bᴴ * (B * D⁻¹ * Bᴴ)⁻¹ * B) with hZ
  have hBZ : B * Z = 0 := by
    rw [hZ, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc B R, hBR, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc B, hC, Matrix.one_mul, Matrix.mul_one, sub_self]
  have hRZ : Rᴴ * D * Z = 0 := by
    have h₁ : Rᴴ * D * (R * ((Rᴴ * D * R)⁻¹ * Rᴴ * D)) = Rᴴ * D := by
      simpa only [Matrix.mul_assoc] using mul_nonsing_inv_cancel_left _ (Rᴴ * D) hn
    have h₂ : Rᴴ * D * (D⁻¹ * Bᴴ * (B * D⁻¹ * Bᴴ)⁻¹ * B) = 0 := by
      rw [Matrix.mul_assoc D⁻¹, Matrix.mul_assoc D⁻¹, Matrix.mul_assoc Rᴴ,
        mul_nonsing_inv_cancel_left _ _ hd, Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Rᴴ,
        ← conjTranspose_mul, hBR, conjTranspose_zero, Matrix.zero_mul]
    rw [hZ, Matrix.mul_sub, Matrix.mul_add, h₁, h₂, add_zero, Matrix.mul_one, sub_self]
  refine (sub_eq_zero.1 (ext_of_mulVec_single fun i ↦ ?_)).symm
  rw [← hZ, zero_mulVec]
  obtain ⟨u, hu⟩ := (hRB (Z *ᵥ Pi.single i 1)).1 (by rw [mulVec_mulVec, hBZ, zero_mulVec])
  have hu₀ : u = 0 := (hD.conjTranspose_mul_mul_same hR).mulVec_injective <| by
    rw [mulVec_zero, ← mulVec_mulVec, hu, mulVec_mulVec, hRZ, zero_mulVec]
  rw [← hu, hu₀, mulVec_zero]

end Matrix.PosDef
