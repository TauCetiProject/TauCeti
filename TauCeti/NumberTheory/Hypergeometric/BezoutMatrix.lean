/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.CyclotomicData
public import TauCeti.RingTheory.Polynomial.Resultant.Bezout.Basic
public import TauCeti.LinearAlgebra.FreeModule.Int
public import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# The Bézout matrix and Bézout module of a cyclotomic datum

For a cyclotomic datum `D` of degree `d`, this file studies the Bézout matrix of the cyclotomic
products `Φ_A = ∏_{a ∈ A} Φ_a` and `Φ_B = ∏_{b ∈ B} Φ_b`:

* `CyclotomicData.bezoutMatrix D := Polynomial.bezout (D.phiA ℤ) (D.phiB ℤ) D.degree`;
* `CyclotomicData.bezoutDeterminant D := (D.bezoutMatrix).det`;
* `CyclotomicData.BezoutModule D := (Fin D.degree → ℤ) ⧸
  LinearMap.range (Matrix.toLin' D.bezoutMatrix)`.

The general Bézout matrix theory is that of
`TauCeti.RingTheory.Polynomial.Resultant.Bezout.Basic`. The determinant formula is
`Polynomial.det_bezout`, `det B = (-1)^{d(d-1)/2} Res(Φ_A, Φ_B)`. Nonvanishing follows by scalar
extension to `ℚ`, where `Φ_A` and `Φ_B` are coprime (`CyclotomicData.isCoprime_phiA_phiB`), and
`Polynomial.det_bezout_ne_zero`; over `ℤ` the two products need not be coprime. Consequently
the cyclotomic Bézout cokernel `BezoutModule` is finite of order `|Res(Φ_A, Φ_B)|`, and its
invariant factors are `CyclotomicData.bezoutInvariantFactors`.

The cyclotomic datum `(A, B)` and its cyclotomic parameters are those of the hypergeometric
motives of Roberts and Rodriguez-Villegas; the Bézout matrix, determinant and module are the
LMFDB invariants `hgm.bezout_matrix`, `hgm.bezout_determinant` and `hgm.bezout_module`.

## References

* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc.
  69 (2022), 914–929, §2 (cyclotomic parameters `(A, B)` and cyclotomic polynomials).
* The LMFDB knowls `hgm.bezout_matrix`, `hgm.bezout_determinant` and `hgm.bezout_module`.
-/

public section

namespace TauCeti.Hypergeometric

namespace CyclotomicData

variable (D : CyclotomicData)

/-- The Bézout matrix of a cyclotomic datum: the Bézout matrix of `Φ_A` and `Φ_B` at size
`D.degree` (LMFDB knowl `hgm.bezout_matrix`). -/
noncomputable def bezoutMatrix : Matrix (Fin D.degree) (Fin D.degree) ℤ :=
  Polynomial.bezout (D.phiA ℤ) (D.phiB ℤ) D.degree

/-- The Bézout matrix is the general Bézout matrix of `Φ_A` and `Φ_B` at size `D.degree`. -/
theorem bezoutMatrix_def :
    D.bezoutMatrix = Polynomial.bezout (D.phiA ℤ) (D.phiB ℤ) D.degree := (rfl)

/-- The Bézout determinant `det (bezout (Φ_A) (Φ_B) d)` (LMFDB knowl
`hgm.bezout_determinant`). -/
noncomputable def bezoutDeterminant : ℤ := D.bezoutMatrix.det

/-- The Bézout determinant is the determinant of the Bézout matrix. -/
theorem bezoutDeterminant_def : D.bezoutDeterminant = D.bezoutMatrix.det := (rfl)

theorem bezoutMatrix_apply (i j : Fin D.degree) :
    D.bezoutMatrix i j =
      ∑ k ∈ Finset.range (min (i : ℕ) j + 1),
        ((D.phiA ℤ).coeff (i + j + 1 - k) * (D.phiB ℤ).coeff k -
          (D.phiA ℤ).coeff k * (D.phiB ℤ).coeff (i + j + 1 - k)) :=
  Polynomial.bezout_apply _ _ _ i j

/-- The transpose of the cyclotomic Bézout matrix is itself. -/
@[simp]
theorem bezoutMatrix_transpose : D.bezoutMatrix.transpose = D.bezoutMatrix :=
  (Polynomial.isSymm_bezout (D.phiA ℤ) (D.phiB ℤ) D.degree).eq

/-- Exchanging `A` and `B` negates the cyclotomic Bézout matrix, after identifying the two
index types along `D.degree_swap`. -/
theorem bezoutMatrix_swap :
    D.swap.bezoutMatrix =
      -(D.bezoutMatrix.submatrix (finCongr D.degree_swap) (finCongr D.degree_swap)) := by
  dsimp [CyclotomicData.bezoutMatrix]
  rw [CyclotomicData.phiA_swap, CyclotomicData.phiB_swap, Polynomial.bezout_comm]
  congr 1
  ext i j
  simp [Polynomial.bezout_apply]

/-- Base change of the integral cyclotomic Bézout matrix. -/
theorem bezoutMatrix_map {R : Type*} [CommRing R] (φ : ℤ →+* R) :
    D.bezoutMatrix.map φ = Polynomial.bezout (D.phiA R) (D.phiB R) D.degree := by
  have h := Polynomial.bezout_map φ (D.phiA ℤ) (D.phiB ℤ) D.degree
  rw [D.map_phiA ℤ φ, D.map_phiB ℤ φ] at h
  exact h.symm

/-- The determinant of the cyclotomic Bézout matrix equals the resultant up to the sign
`(-1)^{d(d-1)/2}`. -/
theorem det_bezoutMatrix :
    D.bezoutMatrix.det =
      (-1) ^ (D.degree * (D.degree - 1) / 2) *
        Polynomial.resultant (D.phiA ℤ) (D.phiB ℤ) D.degree D.degree := by
  dsimp [CyclotomicData.bezoutMatrix]
  exact Polynomial.det_bezout (D.natDegree_phiA ℤ).le (D.natDegree_phiB ℤ).le

/-- The Bézout determinant equals the resultant up to the sign `(-1)^{d(d-1)/2}`. -/
theorem bezoutDeterminant_eq_neg_one_pow_mul_resultant :
    D.bezoutDeterminant =
      (-1) ^ (D.degree * (D.degree - 1) / 2) *
        Polynomial.resultant (D.phiA ℤ) (D.phiB ℤ) D.degree D.degree := by
  rw [CyclotomicData.bezoutDeterminant, D.det_bezoutMatrix]

/-- The cyclotomic Bézout determinant is nonzero, by coprimality of `Φ_A` and `Φ_B` over `ℚ`. -/
theorem bezoutDeterminant_ne_zero : D.bezoutDeterminant ≠ 0 := by
  have hQ : (Polynomial.bezout (D.phiA ℚ) (D.phiB ℚ) D.degree).det ≠ 0 :=
    Polynomial.det_bezout_ne_zero (R := ℚ) (f := D.phiA ℚ) (g := D.phiB ℚ) (d := D.degree)
      (by simp) (by rw [D.natDegree_phiB ℚ])
      (D.isCoprime_phiA_phiB ℚ)
  rw [← D.bezoutMatrix_map (Int.castRingHom ℚ)] at hQ
  exact Int.cast_ne_zero.mp
    (show (D.bezoutMatrix.det : ℚ) ≠ 0 by rw [Int.cast_det]; exact hQ)

/-- The Bézout module `ℤ^d / B ℤ^d` of a cyclotomic datum (LMFDB knowl `hgm.bezout_module`). -/
noncomputable abbrev BezoutModule : Type :=
  (Fin D.degree → ℤ) ⧸ LinearMap.range (Matrix.toLin' D.bezoutMatrix)

/-- The additive group on the integral Bézout cokernel. -/
noncomputable instance instBezoutModuleAddCommGroup : AddCommGroup D.BezoutModule :=
  inferInstanceAs
    (AddCommGroup ((Fin D.degree → ℤ) ⧸ LinearMap.range (Matrix.toLin' D.bezoutMatrix)))

/-- The quotient projection `ℤ^d → BezoutModule`. -/
noncomputable def bezoutModuleMkQ : (Fin D.degree → ℤ) →+ D.BezoutModule :=
  (LinearMap.range (Matrix.toLin' D.bezoutMatrix)).mkQ.toAddMonoidHom

@[simp]
theorem bezoutModuleMkQ_apply (x : Fin D.degree → ℤ) :
    D.bezoutModuleMkQ x = (LinearMap.range (Matrix.toLin' D.bezoutMatrix)).mkQ x := (rfl)

/-- The quotient projection is surjective. -/
theorem bezoutModuleMkQ_surjective : Function.Surjective D.bezoutModuleMkQ :=
  Submodule.mkQ_surjective _

/-- The kernel of the quotient projection is the image of the Bézout matrix. -/
theorem bezoutModuleMkQ_ker :
    AddMonoidHom.ker D.bezoutModuleMkQ =
      (LinearMap.range (Matrix.toLin' D.bezoutMatrix)).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, bezoutModuleMkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  rfl

/-- Two vectors represent the same class of the Bézout module exactly when their difference
lies in the image of the Bézout matrix. -/
theorem bezoutModuleMkQ_eq_iff (x y : Fin D.degree → ℤ) :
    D.bezoutModuleMkQ x = D.bezoutModuleMkQ y ↔
      x - y ∈ LinearMap.range (Matrix.toLin' D.bezoutMatrix) := by
  rw [bezoutModuleMkQ_apply, bezoutModuleMkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply]
  exact Submodule.Quotient.eq _

/-- Descend an additive homomorphism `ℤ^d →+ A` vanishing on the image of the Bézout matrix
to the Bézout module. -/
noncomputable def bezoutModuleLift {A : Type*} [AddCommGroup A]
    (f : (Fin D.degree → ℤ) →+ A)
    (hf : ∀ x ∈ LinearMap.range (Matrix.toLin' D.bezoutMatrix), f x = 0) :
    D.BezoutModule →+ A :=
  QuotientAddGroup.lift (LinearMap.range (Matrix.toLin' D.bezoutMatrix)).toAddSubgroup f
    (fun x hx ↦ hf x hx)

/-- The descended map agrees with `f` after the quotient projection. -/
@[simp]
theorem bezoutModuleLift_apply {A : Type*} [AddCommGroup A]
    (f : (Fin D.degree → ℤ) →+ A)
    (hf : ∀ x ∈ LinearMap.range (Matrix.toLin' D.bezoutMatrix), f x = 0)
    (x : Fin D.degree → ℤ) :
    D.bezoutModuleLift f hf (D.bezoutMatrix.mulVecLin.range.mkQ x) = f x := by
  exact QuotientAddGroup.lift_mk _ _ x

/-- The Bézout module has cardinality `|D.bezoutDeterminant|`. -/
theorem card_bezoutModule : Nat.card D.BezoutModule = D.bezoutDeterminant.natAbs := by
  dsimp [CyclotomicData.BezoutModule, CyclotomicData.bezoutDeterminant]
  exact Matrix.natCard_quotient_range_mulVecLin_eq_natAbs_det D.bezoutMatrix

/-- The Bézout module is finite, since its cardinality `|D.bezoutDeterminant|` is nonzero
(`bezoutDeterminant_ne_zero`); see `card_bezoutModule_pos` for positivity of its order. -/
instance finite_bezoutModule : Finite D.BezoutModule :=
  Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero (A := D.bezoutMatrix)
    D.bezoutDeterminant_ne_zero

/-- The Bézout module has nonzero order (see `card_bezoutModule`). -/
theorem card_bezoutModule_pos : 0 < Nat.card D.BezoutModule :=
  Nat.card_pos

/-- The Bézout module has cardinality `|resultant (Φ_A) (Φ_B)|`. -/
theorem card_bezoutModule_eq_natAbs_resultant :
    Nat.card D.BezoutModule =
      (Polynomial.resultant (D.phiA ℤ) (D.phiB ℤ) D.degree D.degree).natAbs := by
  rw [D.card_bezoutModule, CyclotomicData.bezoutDeterminant, D.det_bezoutMatrix]
  simp [Int.natAbs_mul, Int.natAbs_pow]

/-- The invariant factors of the Bézout module, in the sense of
`TauCeti.AddCommGroup.invariantFactors`: the divisibility chain `d₁ ∣ d₂ ∣ ⋯` with
`BezoutModule ≃+ ∏ ZMod dᵢ`. -/
noncomputable abbrev bezoutInvariantFactors : List ℕ :=
  TauCeti.AddCommGroup.invariantFactors D.BezoutModule

/-- The invariant factors of the Bézout module multiply to `|D.bezoutDeterminant|`. -/
theorem prod_bezoutInvariantFactors :
    D.bezoutInvariantFactors.prod = D.bezoutDeterminant.natAbs := by
  rw [bezoutInvariantFactors, TauCeti.AddCommGroup.prod_invariantFactors, D.card_bezoutModule]

end CyclotomicData

end TauCeti.Hypergeometric
