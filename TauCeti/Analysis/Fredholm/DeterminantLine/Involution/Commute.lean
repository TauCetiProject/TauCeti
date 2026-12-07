/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.Complex

/-!
# Complex orientations for two commuting almost complex structures

Let `J` and `K` be commuting almost complex structures on a real Banach space `E`, and `J'` and
`K'` commuting almost complex structures on `F`. An operator `A : E →L F` complex linear for both
pairs, `A ∘ J = J' ∘ A` and `A ∘ K = K' ∘ A`, has two complex orientations of its determinant line
`det A = det (ker A) ⊗ (det (coker A))^*`, one for each pair. This file compares them.

The composites `σE = J K` and `σF = J' K'` are involutions commuting with all four structures,
and `A` intertwines them. On the `-1`-eigenspace of `σE` the two structures agree, `K = J`, and
on the `1`-eigenspace they are opposite, `K = -J`; likewise on `F`. Splitting `A` along the
eigenspaces into `A₊ ⊕ A₋` (`ContinuousLinearMap.detLineEigenspaceEquiv`) splits both complex
orientations
(`TauCeti.IsComplexLinearMap.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul`).
They therefore agree on `det A₋`, while on `det A₊` they differ by the sign of the identity viewed
as a conjugate-linear map, `(-1) ^ (k₊ + c₊)` with `k₊` and `c₊` the complex dimensions of the
kernel and cokernel of `A₊`
(`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_neg_neg`). Hence a complex
positive element `z` of `det A` for `J` and `J'` gives the complex positive element
`(-1) ^ (k₊ + c₊) • z` for `K` and `K'`
(`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_of_commute`): the two
complex orientations differ by `(-1)` to the complex index of `A₊`.

This is the comparison needed to orient the determinant line of an operator invariant under a
circle action through its Fourier modes. On the sum of the `n`-th and `-n`-th Fourier modes,
`n ≠ 0`, of sections over `S¹ × Y`, the rescaled derivative `n⁻¹ ∂_s` is an almost complex
structure, and it commutes with every `s`-independent almost complex structure `J` of the fibres.
An `s`-independent operator complex linear for `J` is complex linear for both, so its restriction
to the paired modes carries the complex orientation of `J` and that of the mode rotation, and this
file computes the sign between them.

## Main results

* `TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_of_commute`: the complex
  orientations of `det A` for `(J, J')` and for `(K, K')` differ by `(-1) ^ (k₊ + c₊)`.

The algebra of the involutions, that `J K` is an involution commuting with `J` and `K` on whose
eigenspaces `K = ±J`, and that `A` intertwines `J K` and `J' K'`, is in
`TauCeti.Geometry.Symplectic.AlmostComplex`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (orientations of determinant lines through
  the complex-linear part).
-/

public section

noncomputable section

open Module Module.End ContinuousLinearMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J K : AlmostComplexStructure E} {J' K' : AlmostComplexStructure F}
  {σE : E →L[ℝ] E} {σF : F →L[ℝ] F}

/-- **The complex orientations of two commuting complex structures.** Let `A` be an operator
with finite-dimensional kernel and cokernel, complex linear for the almost complex structures `J`,
`J'` and for `K`, `K'`, where `J` commutes with `K` and `J'` with `K'`. It intertwines
`σE = J K` and `σF = J' K'` (`TauCeti.IsComplexLinearMap.comp_eq_comp_of_isComplexLinearMap`); let
`A₊` be its restriction to the `1`-eigenspaces, on whose domain and target `K = -J` and
`K' = -J'`. Then a complex positive element `z` of the determinant line of `A` for `J`, `J'` gives
the complex positive element `(-1) ^ (k₊ + c₊) • z` for `K`, `K'`, where `2 k₊` and `2 c₊` are the
real dimensions of the kernel and the cokernel of `A₊`: the two complex orientations differ by
`(-1)` to the complex index of `A₊`. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_of_commute {A : E →L[ℝ] F}
    {hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)} (hAK : IsComplexLinearMap K K' (A : E →ₗ[ℝ] F))
    [FiniteDimensional ℝ A.ker] [FiniteDimensional ℝ (F ⧸ A.range)] (hJK : ∀ x, J (K x) = K (J x))
    (hJK' : ∀ y, J' (K' y) = K' (J' y))
    (hσE : ∀ x, σE x = J (K x)) (hσF : ∀ y, σF y = J' (K' y)) {z : (A : E →ₗ[ℝ] F).detLine}
    (hz : hA.IsComplexPositiveDetLine z) :
    hAK.IsComplexPositiveDetLine ((-1 : ℝ) ^
      (finrank ℝ (A.restrictEigenspace (coe_injective
          (hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF)) 1).ker / 2 +
        finrank ℝ (eigenspace (σF : End ℝ F) 1 ⧸ (A.restrictEigenspace (coe_injective
          (hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF)) 1).range) / 2) • z) := by
  have hAσ : A.comp σE = σF.comp A :=
    coe_injective (hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF)
  have hσE' (x : E) : (σE : E →ₗ[ℝ] E) x = J (K x) := hσE x
  have hσF' (y : F) : (σF : F →ₗ[ℝ] F) y = J' (K' y) := hσF y
  have hJE := AlmostComplexStructure.apply_apply_comm_left_of_commute hJK hσE'
  have hKE := AlmostComplexStructure.apply_apply_comm_right_of_commute hJK hσE'
  have hJF := AlmostComplexStructure.apply_apply_comm_left_of_commute hJK' hσF'
  have hKF := AlmostComplexStructure.apply_apply_comm_right_of_commute hJK' hσF'
  have hσEi : Function.Involutive σE :=
    AlmostComplexStructure.involutive_comp_of_commute hJK hσE'
  have hσFi : Function.Involutive σF :=
    AlmostComplexStructure.involutive_comp_of_commute hJK' hσF'
  obtain ⟨_, _, _, _⟩ := A.finiteDimensional_restrictEigenspace hσEi hσFi hAσ
  -- Complex positive elements of `det A₊` and `det A₋` for `J` and `J'`, and their product in
  -- `det A`, of which `z` is a positive multiple.
  obtain ⟨zp, hzp, -⟩ := (hA.restrictEigenspace hJE hJF hAσ 1).exists_isComplexPositiveDetLine
  obtain ⟨zm, hzm, -⟩ := (hA.restrictEigenspace hJE hJF hAσ (-1)).exists_isComplexPositiveDetLine
  have hw := hA.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul hσEi hσFi hJE hJF hAσ
    hzp hzm
  obtain ⟨c, hc, rfl⟩ := hw.exists_pos_smul_eq hz
  -- On the `1`-eigenspaces `K = -J` and `K' = -J'`, so `zp` changes by the sign of the identity
  -- viewed as a conjugate-linear map.
  have hzpK := (IsComplexLinearMap.isComplexPositiveDetLine_congr _
    (hAK.restrictEigenspace hKE hKF hAσ 1)
    (AlmostComplexStructure.restrictEigenspace_one_eq_neg_of_commute hJK hσE').symm
    (AlmostComplexStructure.restrictEigenspace_one_eq_neg_of_commute hJK' hσF').symm).1
    hzp.neg_one_pow_smul_neg_neg
  -- On the `-1`-eigenspaces `K = J` and `K' = J'`, so `zm` is unchanged.
  have hzmK := (IsComplexLinearMap.isComplexPositiveDetLine_congr _
    (hAK.restrictEigenspace hKE hKF hAσ (-1))
    (AlmostComplexStructure.restrictEigenspace_neg_one_eq_of_commute hJK hσE').symm
    (AlmostComplexStructure.restrictEigenspace_neg_one_eq_of_commute hJK' hσF').symm).1 hzm
  have hK := hAK.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul hσEi hσFi hKE hKF hAσ
    hzpK hzmK
  rw [← TensorProduct.smul_tmul', map_smul] at hK
  rw [smul_comm]
  exact hK.smul hc

end TauCeti
