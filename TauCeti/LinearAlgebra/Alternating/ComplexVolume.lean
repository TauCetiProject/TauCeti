/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Data.Fin.Sum
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars
import TauCeti.LinearAlgebra.Alternating.Determinant
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplexVolume

/-!
# Normalized wedge of complex top forms

On `ℂⁿ`, the normalized wedge of `dz₁ ∧ ⋯ ∧ dzₙ` and its conjugate is the real
coordinate volume form for the interleaved complex orientation. We use
Mathlib's shuffle wedge `AlternatingMap.domCoprod` followed by multiplication
of the complex coefficients. The normalization `I ^ (n * n) / 2 ^ n` is the
one used to make the Faltings metric positive.
-/

public section

noncomputable section

open Complex Module
open TensorProduct
open scoped ComplexConjugate

namespace AlternatingMap

/-- For the coordinate holomorphic volume form and its conjugate, evaluate the shuffle wedge
on any real frame. With the Faltings factor the result is the determinant of its real and
imaginary coordinates in interleaved order. -/
private theorem normalized_wedge_complex_volume_apply {n : ℕ} (v : Fin (n + n) → Fin n → ℂ) :
    let ω := ((Pi.basisFun ℂ (Fin n)).det).restrictScalars ℝ
    let ωConj := conjAe.toLinearMap.compAlternatingMap ω
    I ^ (n * n) / (2 : ℂ) ^ n *
      ((Algebra.TensorProduct.lmul' ℝ).toLinearMap.compAlternatingMap
        (ω.domCoprod ωConj)) (v ∘ finSumFinEquiv) =
    ((Matrix.of fun i j ↦ Sum.elim (fun k ↦ (v j k).re) (fun k ↦ (v j k).im)
        ((TauCeti.finSumFinEquivInterleave n).symm i)).det : ℂ) := by
  dsimp only
  let l (i : Fin n) : (Fin n → ℂ) →ₗ[ℝ] ℂ :=
    (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ).restrictScalars ℝ
  let r (i : Fin n) : (Fin n → ℂ) →ₗ[ℝ] ℂ := conjAe.toLinearMap.comp (l i)
  let L := (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compLinearMap l
  let R := (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compLinearMap r
  have hL : L.alternatization = ((Pi.basisFun ℂ (Fin n)).det).restrictScalars ℝ := by
    ext w
    rw [MultilinearMap.alternatization_compLinearMap_mkPiAlgebra_apply,
      AlternatingMap.restrictScalars_apply, Pi.basisFun_det_apply, ← Matrix.det_transpose]
    rfl
  have hR : R.alternatization = conjAe.toLinearMap.compAlternatingMap L.alternatization := by
    ext w
    rw [LinearMap.compAlternatingMap_apply]
    simp only [R, L, MultilinearMap.alternatization_compLinearMap_mkPiAlgebra_apply]
    exact (starRingEnd ℂ).map_det _ |>.symm
  rw [← hL, ← hR, ← MultilinearMap.domCoprod_alternatization,
    ← LinearMap.compMultilinearMap_alternatization]
  let m := Sum.elim l r
  have hm : (Algebra.TensorProduct.lmul' ℝ (S := ℂ)).toLinearMap.compMultilinearMap
      (L.domCoprod R) =
      (MultilinearMap.mkPiAlgebra ℝ (Fin n ⊕ Fin n) ℂ).compLinearMap m := by
    ext w
    simp [L, R, m, MultilinearMap.domCoprod_apply, Fintype.prod_sum_type, Sum.elim]
  rw [hm, MultilinearMap.alternatization_compLinearMap_mkPiAlgebra_apply]
  let A : Matrix (Fin n) (Fin (n + n)) ℂ := Matrix.of fun i j ↦ v j i
  have ha : (Matrix.of fun i j ↦ m i ((v ∘ finSumFinEquiv) j)).reindex
      finSumFinEquiv finSumFinEquiv =
      Matrix.of fun i j ↦ Sum.elim A (A.map conj) (finSumFinEquiv.symm i) j := by
    ext i j
    rcases h : finSumFinEquiv.symm i with k | k <;>
      simp [m, l, r, A, h, Sum.elim]
  rw [← Matrix.det_reindex_self finSumFinEquiv, ha]
  convert Matrix.det_complex_conj_rows_normalized A using 2
  congr 1
  ext i j
  rcases h : (TauCeti.finSumFinEquivInterleave n).symm i with k | k <;>
    simp [A, h, Sum.elim]

/-- The normalized mixed wedge `β ∧ conj α` of two complex top forms is the real
coordinate volume scaled by the coordinate coefficient of `β` times the conjugate
of the coordinate coefficient of `α`. The order makes the formula conjugate-linear
in `α` and linear in `β`. -/
theorem faltings_wedge_apply {n : ℕ}
    (α β : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ) (v : Fin (n + n) → Fin n → ℂ) :
    let e := Pi.basisFun ℂ (Fin n)
    I ^ (n * n) / (2 : ℂ) ^ n *
      ((Algebra.TensorProduct.lmul' ℝ).toLinearMap.compAlternatingMap
        ((β.restrictScalars ℝ).domCoprod
          (conjAe.toLinearMap.compAlternatingMap (α.restrictScalars ℝ))))
          (v ∘ finSumFinEquiv) =
    conj (α e) * β e *
      ((Matrix.of fun i j ↦ Sum.elim (fun k ↦ (v j k).re) (fun k ↦ (v j k).im)
        ((TauCeti.finSumFinEquivInterleave n).symm i)).det : ℂ) := by
  dsimp only
  let e := Pi.basisFun ℂ (Fin n)
  set a : ℂ := α e
  set b : ℂ := β e
  have hα : α = a • e.det := α.eq_smul_basis_det e
  have hβ : β = b • e.det := β.eq_smul_basis_det e
  let ω := e.det.restrictScalars ℝ
  let ωConj := conjAe.toLinearMap.compAlternatingMap ω
  let μ := (Algebra.TensorProduct.lmul' ℝ (S := ℂ)).toLinearMap
  have hmul :
      μ.compAlternatingMap
          ((b • ω).domCoprod (conjAe.toLinearMap.compAlternatingMap (a • ω)))
          (v ∘ finSumFinEquiv) =
      (conj a * b) * μ.compAlternatingMap (ω.domCoprod ωConj) (v ∘ finSumFinEquiv) := by
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply,
      sum_apply, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    induction σ using Quotient.inductionOn
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
    simp [μ, ωConj, Units.smul_def, zsmul_eq_mul, mul_left_comm, mul_comm]
  conv_lhs => rw [hα, hβ, AlternatingMap.restrictScalars_smul, AlternatingMap.restrictScalars_smul]
  rw [hmul, mul_left_comm]
  exact congrArg (conj a * b * ·) (normalized_wedge_complex_volume_apply v)

end AlternatingMap
