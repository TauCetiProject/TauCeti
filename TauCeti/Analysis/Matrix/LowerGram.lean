/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralizedPower
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Calculus.Bilinear

/-!
# The derivative of the triangular Gram map

Let `𝕜` be `ℝ` or `ℂ`, of real dimension `d`. A self-adjoint matrix `A` codes the lower triangular
matrix `T = lowerPart A` with the same entries on and below the diagonal, and `lowerGram A` is
`T * Tᴴ`. This file computes the derivative of `lowerGram` and its determinant
`2 ^ m * ∏ i, (a i i) ^ (1 + d * (m - 1 - i))`, with `i` counted from `0`, in the real coordinates
`selfAdjointBasis`, where the derivative is triangular.

## Main definitions

* `TauCeti.SelfAdjointMatrix.lowerGramPolar`: the symmetric bilinear map
  `(A, B) ↦ T * Sᴴ + S * Tᴴ` for `T = lowerPart A` and `S = lowerPart B`, which is the derivative
  at `A` of `lowerGram`, applied to `B`.
* `TauCeti.SelfAdjointMatrix.lowerJacobian`: the Jacobian
  `2 ^ m * ∏ i, (a i i) ^ (1 + d * (m - 1 - i))`.

## Main results

* `TauCeti.SelfAdjointMatrix.hasFDerivAt_lowerGram`: the derivative of `lowerGram`.
* `TauCeti.SelfAdjointMatrix.det_lowerGramPolar`,
  `TauCeti.SelfAdjointMatrix.det_fderiv_lowerGram`: its determinant is `lowerJacobian`, at every
  self-adjoint matrix.

## References

The coordinate order and block-triangular determinant argument follow the real case in
Cholesky coordinates, formalized in `TauCeti.det_fderiv_choleskyReconstructionCoordinates`.

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem 2.1.9, p. 60.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, Theorems 1.6.7 and 1.6a.7, p. 47.
-/

public section

noncomputable section

open Matrix Module TauCeti.SelfAdjointCoordIndex

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- In independent coordinates the trace of the lower Gram matrix counts each squared diagonal
and squared strict upper coordinate norm exactly once. -/
theorem re_trace_lowerGram_selfAdjointCoordinates_symm (x : SelfAdjointCoordinates m 𝕜) :
    RCLike.re (lowerGram (selfAdjointCoordinates.symm x) : Matrix (Fin m) (Fin m) 𝕜).trace =
      (∑ i, x.1 i ^ 2) + ∑ ij, ‖x.2 ij‖ ^ 2 := by
  rw [coe_lowerGram, re_trace_mul_conjTranspose_self, ← Fintype.sum_prod_type',
    sum_univ_prod_eq_sum_diag_add_sum_lt_add_swap,
    Finset.sum_subtype (p := fun p : Fin m × Fin m ↦ p.1 < p.2)
      {p : Fin m × Fin m | p.1 < p.2} (by simp)]
  · congr 1
    · simp [lowerPart_apply]
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      simp [lowerPart_apply, ij.property.not_ge, ij.property.le,
        coe_selfAdjointCoordinates_symm_apply_of_gt _ ij.property]

/-! ### The derivative of the Gram map -/

/-- The symmetric bilinear map `(A, B) ↦ T * Sᴴ + S * Tᴴ` on self-adjoint matrices, where
`T = lowerPart A` and `S = lowerPart B`. It is the polar form of the quadratic map `lowerGram`. -/
def lowerGramPolar :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) →L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) →L[ℝ]
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
  have h (A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      IsSelfAdjoint (lowerPart A * (lowerPart B)ᴴ + lowerPart B * (lowerPart A)ᴴ) := by
    simpa only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] using
      IsSelfAdjoint.add_star_self (lowerPart A * (lowerPart B)ᴴ)
  (LinearMap.mk₂ ℝ
    (fun A B ↦ ⟨lowerPart A * (lowerPart B)ᴴ + lowerPart B * (lowerPart A)ᴴ, h A B⟩)
    (fun A B C ↦ Subtype.ext (by
      simp only [lowerPart_add, conjTranspose_add, add_mul, mul_add, Submodule.coe_add]; abel))
    (fun c A B ↦ Subtype.ext (by simp))
    (fun A B C ↦ Subtype.ext (by
      simp only [lowerPart_add, conjTranspose_add, add_mul, mul_add, Submodule.coe_add]; abel))
    (fun c A B ↦ Subtype.ext (by simp))).toContinuousBilinearMap

/-- The underlying matrix of `lowerGramPolar A B`. -/
@[simp]
theorem coe_lowerGramPolar_apply (A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (lowerGramPolar A B : Matrix (Fin m) (Fin m) 𝕜) =
      lowerPart A * (lowerPart B)ᴴ + lowerPart B * (lowerPart A)ᴴ := by
  simp [lowerGramPolar]

/-- `lowerGramPolar` is symmetric. -/
theorem lowerGramPolar_comm (A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    lowerGramPolar A B = lowerGramPolar B A := by
  ext1
  rw [coe_lowerGramPolar_apply, coe_lowerGramPolar_apply, add_comm]

/-- On the diagonal, `lowerGramPolar` is twice `lowerGram`. -/
@[simp]
theorem lowerGramPolar_self (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    lowerGramPolar A A = (2 : ℝ) • lowerGram A := by
  ext1
  rw [coe_lowerGramPolar_apply, Submodule.coe_smul, coe_lowerGram, two_smul]

/-- **The derivative of the Gram map.** At `A` the map `lowerGram`, which sends the code of a
triangular matrix `T` to `T * Tᴴ`, has the derivative `lowerGramPolar A`. -/
theorem hasFDerivAt_lowerGram (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    HasFDerivAt lowerGram (lowerGramPolar A) A := by
  simpa using lowerGramPolar.hasFDerivAt_inv_two_smul_apply_self_of_symm lowerGramPolar_comm A

/-- The Fréchet derivative of `lowerGram` at `A` is `lowerGramPolar A`. -/
@[simp]
theorem fderiv_lowerGram (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    fderiv ℝ lowerGram A = lowerGramPolar A :=
  (hasFDerivAt_lowerGram A).fderiv

/-! ### The determinant of the derivative -/

/-- The Jacobian `2 ^ m * ∏ i, (a i i) ^ (1 + d * (m - 1 - i))` of `lowerGram` at `A`, where the
`a i i` are the diagonal entries of `A`, `d` is the real dimension of `𝕜` and `i` is counted
from `0`. -/
def lowerJacobian (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ :=
  2 ^ m * ∏ i : Fin m, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ^
    (1 + finrank ℝ 𝕜 * (m - 1 - (i : ℕ)))

/-- The defining formula of `lowerJacobian`. -/
theorem lowerJacobian_def (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    lowerJacobian A = 2 ^ m * ∏ i : Fin m, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ^
      (1 + finrank ℝ 𝕜 * (m - 1 - (i : ℕ))) :=
  (rfl)

/-- The Jacobian is positive at the codes with positive diagonal. -/
theorem lowerJacobian_pos {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : A ∈ lowerChart 𝕜 m) : 0 < lowerJacobian A := by
  rw [lowerJacobian_def]
  exact mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ pow_pos (mem_lowerChart.1 hA i) _)

/-- The rank of a real coordinate: positions in lexicographic order, then the members of the basis
of `𝕜`. -/
private def coordKey (r : SelfAdjointCoordIndex m 𝕜) : Fin m ×ₗ Fin m ×ₗ ℕ :=
  toLex ((position r).1, toLex ((position r).2, r.elim (fun _ ↦ 0) fun s ↦ s.2))

private theorem coordKey_injective : Function.Injective (coordKey (𝕜 := 𝕜) (m := m)) := by
  rintro (i | ⟨⟨⟨i, j⟩, hij⟩, c⟩) (k | ⟨⟨⟨k, l⟩, hkl⟩, e⟩) h <;>
    simp only [coordKey, position_inl, position_inr, Sum.elim_inl, Sum.elim_inr, toLex_inj,
      Prod.mk.injEq] at h
  · rw [h.1]
  · exact absurd (h.1.symm.trans h.2.1) hkl.ne
  · exact absurd (h.1.trans h.2.1.symm) hij.ne
  · obtain ⟨rfl, rfl, h⟩ := h
    rw [Fin.ext h]

/-- If the entries of `B` at the positions before that of the coordinate `r` vanish, then the entry
of `lowerGramPolar A B` at the position of `r` is a real multiple of that of `B`. -/
private theorem lowerGramPolar_apply_of_eq_zero
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
    {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} (r : SelfAdjointCoordIndex m 𝕜)
    (hrow : ∀ k < (position r).1, ∀ l, k ≤ l → (B : Matrix (Fin m) (Fin m) 𝕜) k l = 0)
    (hdiag : (position r).1 < (position r).2 →
      (B : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).1 = 0) :
    (lowerGramPolar A B : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).2 =
      ((if (position r).1 = (position r).2 then 2 else 1) *
        RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).1)) •
        (B : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).2 := by
  have hij := position_le r
  generalize (position r).1 = i at *
  generalize (position r).2 = j at *
  have hB (k l : Fin m) (hk : k < i) (hkl : k ≤ l) : lowerPart B l k = 0 := by
    rw [lowerPart_apply, ite_eq_left hkl, ← selfAdjoint.conj_coe_apply, hrow k hk l hkl, map_zero]
  have hBj : star (lowerPart B j i) = (B : Matrix (Fin m) (Fin m) 𝕜) i j := by
    rw [lowerPart_apply, ite_eq_left hij]
    exact selfAdjoint.conj_coe_apply B i j
  have hAB : (lowerPart A * (lowerPart B)ᴴ) i j =
      lowerPart A i i * star (lowerPart B j i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), conjTranspose_apply]
    intro k _ hk
    rcases hk.lt_or_gt with hk | hk
    · rw [conjTranspose_apply, hB k j hk (hk.le.trans hij), star_zero, mul_zero]
    · rw [lowerPart_apply, ite_eq_right hk.not_ge, zero_mul]
  have hBA : (lowerPart B * (lowerPart A)ᴴ) i j =
      lowerPart B i i * star (lowerPart A j i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), conjTranspose_apply]
    intro k _ hk
    rcases hk.lt_or_gt with hk | hk
    · rw [hB k i hk hk.le, zero_mul]
    · rw [lowerPart_apply, ite_eq_right hk.not_ge, zero_mul]
  rw [coe_lowerGramPolar_apply, Matrix.add_apply, hAB, hBA, hBj, lowerPart_apply_self A]
  rcases hij.eq_or_lt with rfl | hlt
  · rw [lowerPart_apply_self, lowerPart_apply_self,
      ← RCLike.conj_eq_iff_re.1 (selfAdjoint.conj_coe_apply B i i)]
    simp [RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_ofNat]
    ring
  · simp [hlt.ne, lowerPart_apply, hdiag hlt, RCLike.real_smul_eq_coe_mul]

/-- The matrix of `lowerGramPolar A` in the basis of real coordinates, on and above the diagonal
for the order by rank. -/
private theorem toMatrix_lowerGramPolar_apply
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) {r s : SelfAdjointCoordIndex m 𝕜}
    (h : coordKey r ≤ coordKey s) :
    LinearMap.toMatrix selfAdjointBasis selfAdjointBasis (lowerGramPolar A).toLinearMap r s =
      if r = s then (if (position r).1 = (position r).2 then 2 else 1) *
        RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).1) else 0 := by
  have hpos : (position r).1 < (position s).1 ∨
      (position r).1 = (position s).1 ∧ (position r).2 ≤ (position s).2 := by
    rw [coordKey, coordKey, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex] at h
    exact h.imp_right fun h ↦ ⟨h.1, h.2.elim le_of_lt fun h ↦ h.1.le⟩
  have hrow : ∀ k < (position r).1, ∀ l, k ≤ l →
      (selfAdjointBasis s : Matrix (Fin m) (Fin m) 𝕜) k l = 0 := fun k hk l hkl ↦
    selfAdjointBasis_apply_eq_zero hkl fun hs ↦ by
      rw [hs] at hpos
      exact hpos.elim hk.not_gt fun h ↦ hk.ne' h.1
  have hdiag : (position r).1 < (position r).2 →
      (selfAdjointBasis s : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).1 = 0 := fun hr ↦
    selfAdjointBasis_apply_eq_zero le_rfl fun hs ↦ by
      rw [hs] at hpos
      exact hpos.elim (lt_irrefl _) fun h ↦ hr.not_ge h.2
  rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    selfAdjointBasis_repr_eq_mul (lowerGramPolar_apply_of_eq_zero A r hrow hdiag)]
  simp [Finsupp.single_apply]

/-- The determinant of `lowerGramPolar A` is `lowerJacobian A`. -/
@[simp]
theorem det_lowerGramPolar (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (lowerGramPolar A).det = lowerJacobian A := by
  have htri : (LinearMap.toMatrix selfAdjointBasis selfAdjointBasis
      (lowerGramPolar A).toLinearMap).BlockTriangular (OrderDual.toDual ∘ coordKey) := by
    intro r s h
    rw [Function.comp_apply, Function.comp_apply, OrderDual.toDual_lt_toDual] at h
    rw [toMatrix_lowerGramPolar_apply A h.le, ite_eq_right (ne_of_apply_ne coordKey h.ne)]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix selfAdjointBasis,
    htri.det_eq_prod_diag (OrderDual.toDual.injective.comp coordKey_injective),
    Finset.prod_congr rfl fun r _ ↦ toMatrix_lowerGramPolar_apply A (le_refl (coordKey r)),
    Fintype.prod_sum_type, Fintype.prod_sigma, lowerJacobian_def]
  have hne (p : FinStrictUpper m) : p.val.1 ≠ p.val.2 := p.property.ne
  simp only [position_inl, position_inr, ite_true, hne, ite_false, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, pow_add, pow_one,
    prod_finStrictUpper_fst (fun i ↦
      RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ^ finrank ℝ 𝕜), pow_mul]
  ring

/-- **The Jacobian determinant of the Gram map.** At every self-adjoint `A` the derivative of
`lowerGram` has the determinant `2 ^ m * ∏ i, (a i i) ^ (1 + d * (m - 1 - i))`, with `d` the real
dimension of `𝕜` and `i` counted from `0`. -/
theorem det_fderiv_lowerGram (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (fderiv ℝ lowerGram A).det = lowerJacobian A := by
  rw [fderiv_lowerGram, det_lowerGramPolar]

end TauCeti.SelfAdjointMatrix
