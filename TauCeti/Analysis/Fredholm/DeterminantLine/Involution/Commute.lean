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

The same comparison orients a compact perturbation `B` of `A` that is complex linear for `K`, `K'`
but not for `J`, `J'`: its canonical orientation, transported from the complex orientation of `A`
for `J`, `J'`, is `(-1) ^ (k₊ + c₊)` times its complex orientation for `K`, `K'`. This is the case
of the normal operator `∂bar + ν + μ conj` of a torus twisted by a sign character of a double cover
that is not pulled back from the base: with `σ` the deck translation, `∂bar + ν` commutes with `σ`
and `μ conj` anticommutes with it, so the operator is complex linear for `K = -i σ`. When `A₊`
has index `0` the determinant sign of `B` is then never `-1`.

## Main results

* `TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_of_commute`: the complex
  orientations of `det A` for `(J, J')` and for `(K, K')` differ by `(-1) ^ (k₊ + c₊)`.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_eq_neg_one_pow_smul_of_commute`: the
  canonical orientation of an operator complex linear for `(K, K')` is `(-1) ^ (k₊ + c₊)` times
  its complex orientation for `(K, K')`.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_ne_neg_one_of_comp_eq`: if
  `B (J (σE x)) = J' (σF (B x))` and the invariant part of `A` has index `0`, the determinant sign
  of `B` is not `-1`.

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

/-! ### Canonical orientations of operators complex linear for a second structure -/

section Canonical

variable [CompleteSpace E] [CompleteSpace F]

/-- **The canonical orientation through a second complex structure.** Let `A` be a Fredholm
operator complex linear for `J`, `J'` and for `K`, `K'`, where `J` commutes with `K` and `J'` with
`K'`, let `B` differ from `A` by a compact operator, and let `B` be complex linear for `K`, `K'`
but not necessarily for `J`, `J'`. Then the canonical orientation of `B`, the complex orientation
of `A` for `J`, `J'` transported along the segment from `A` to `B`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`), is `(-1) ^ (k₊ + c₊)` times the
complex orientation of `B` for `K`, `K'`, where `2 k₊` and `2 c₊` are the real dimensions of the
kernel and the cokernel of the restriction `A₊` of `A` to the `1`-eigenspaces of `σE = J K` and
`σF = J' K'`, the sign by which the two complex orientations of `A` differ
(`IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_of_commute`).

This orients an operator `∂bar + ν + μ conj` whose antilinear term anticommutes with an involution
commuting with `∂bar + ν`: with `J` multiplication by `i` and `σE`, `σF` the involutions, the
structures `K = -J σE` and `K' = -J' σF` make the whole operator complex linear. -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_eq_neg_one_pow_smul_of_commute
    (hKc : Continuous K) {A B : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hBA : IsCompactOperator ⇑(B - A))
    (hAK : IsComplexLinearMap K K' (A : E →ₗ[ℝ] F))
    (hBK : IsComplexLinearMap K K' (B : E →ₗ[ℝ] F)) (hJK : ∀ x, J (K x) = K (J x))
    (hJK' : ∀ y, J' (K' y) = K' (J' y)) (hσE : ∀ x, σE x = J (K x))
    (hσF : ∀ y, σF y = J' (K' y)) [FiniteDimensional ℝ (LinearMap.ker (B : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (B : E →ₗ[ℝ] F))] :
    hA.canonicalDetLineOrientation hAF hBA =
      (-1 : ℝˣ) ^ (finrank ℝ (A.restrictEigenspace (coe_injective
          (hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF)) 1).ker / 2 +
        finrank ℝ (eigenspace (σF : End ℝ F) 1 ⧸ (A.restrictEigenspace (coe_injective
          (hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF)) 1).range) / 2) •
        hBK.complexDetLineOrientation := by
  have := hAF.finite_ker
  have := hAF.finite_coker
  set n := finrank ℝ (A.restrictEigenspace (coe_injective
      (hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF)) 1).ker / 2 +
    finrank ℝ (eigenspace (σF : End ℝ F) 1 ⧸ (A.restrictEigenspace (coe_injective
      (hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF)) 1).range) / 2 with hn
  -- The complex orientations of `A` for the two pairs of structures differ by `(-1) ^ n`.
  obtain ⟨z, hz, hz0⟩ := hA.exists_isComplexPositiveDetLine
  have hzK := hz.neg_one_pow_smul_of_commute hAK hJK hJK' hσE hσF
  rw [← hn] at hzK
  have hcomplex : hA.complexDetLineOrientation =
      (-1 : ℝˣ) ^ n • hAK.complexDetLineOrientation := by
    rw [hA.complexDetLineOrientation_eq hz hz0, hAK.complexDetLineOrientation_eq hzK
      (smul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hz0), smul_rayOfNeZero]
    congr 1
    simp [Units.smul_def, smul_smul, ← mul_pow]
  -- For `K`, `K'` the segment from `A` to `B` is complex linear, so the canonical orientation
  -- built from `A` is the complex orientation of `B`.
  have hBF : B.IsFredholm := by simpa using hAF.add_of_isCompactOperator hBA
  have hcanK : hAK.canonicalDetLineOrientation hAF hBA = hBK.complexDetLineOrientation := by
    rw [canonicalDetLineOrientation_congr hKc hAK hAF hBA hBK hBF (by simpa using
      isCompactOperator_zero), canonicalDetLineOrientation_self]
  rw [← hcanK, canonicalDetLineOrientation_def, canonicalDetLineOrientation_def, hcomplex,
    Module.Ray.map_units_smul, detLineOrientationTransport_units_smul, Module.Ray.map_units_smul]

/-- **Operators whose antilinear part anticommutes with an involution have no negative sign.**
Let `σE`, `σF` be continuous involutions commuting with almost complex structures `J` (continuous)
and `J'`, let `A` be a Fredholm operator complex linear for `J`, `J'` and intertwining the
involutions, and let `B` differ from `A` by a compact operator and satisfy
`B (J (σE x)) = J' (σF (B x))`, as when the antilinear part of `B` anticommutes with the
involutions and its complex-linear part commutes with them. If the restriction `A₊` of `A` to the
`1`-eigenspaces of the involutions has kernel and cokernel of the same dimension, the determinant
sign of the canonical orientation of `B` (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`)
is not `-1`: it is `1` when `B` is bijective and `0` otherwise. Indeed `B` is complex linear for
the almost complex structures `-J σE` and `-J' σF`, and its canonical orientation is its complex
orientation for them
(`IsComplexLinearMap.canonicalDetLineOrientation_eq_neg_one_pow_smul_of_commute`). -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_ne_neg_one_of_comp_eq
    (hJc : Continuous J) (hσE : Function.Involutive σE) (hσF : Function.Involutive σF)
    (hJE : ∀ x, σE (J x) = J (σE x)) (hJF : ∀ y, σF (J' y) = J' (σF y)) {A B : E →L[ℝ] F}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hBA : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : ∀ x, B (J (σE x)) = J' (σF (B x)))
    (hind : finrank ℝ (A.restrictEigenspace hAσ 1).ker =
      finrank ℝ (eigenspace (σF : End ℝ F) 1 ⧸ (A.restrictEigenspace hAσ 1).range)) :
    (hA.canonicalDetLineOrientation hAF hBA).detLineSign ≠ -1 := by
  -- The almost complex structures `K = -J σE` and `K' = -J' σF`, with `J K = σE`, `J' K' = σF`.
  let K : AlmostComplexStructure E :=
    { toLinearMap := J.toLinearMap ∘ₗ (-(σE : E →ₗ[ℝ] E))
      square_neg := LinearMap.ext fun x ↦ by
        simp [hJE, hσE x, AlmostComplexStructure.apply_apply] }
  let K' : AlmostComplexStructure F :=
    { toLinearMap := J'.toLinearMap ∘ₗ (-(σF : F →ₗ[ℝ] F))
      square_neg := LinearMap.ext fun y ↦ by
        simp [hJF, hσF y, AlmostComplexStructure.apply_apply] }
  have hK (x : E) : K x = J (-σE x) := rfl
  have hK' (y : F) : K' y = J' (-σF y) := rfl
  have hBF : B.IsFredholm := by simpa using hAF.add_of_isCompactOperator hBA
  have := hBF.finite_ker
  have := hBF.finite_coker
  have hA' := (isComplexLinearMap_iff_apply _ _ _).1 hA
  have hAσ' (x : E) : A (σE x) = σF (A x) := congr($hAσ x)
  have hAK : IsComplexLinearMap K K' (A : E →ₗ[ℝ] F) :=
    (isComplexLinearMap_iff_apply _ _ _).2 fun x ↦ by
      simp only [ContinuousLinearMap.coe_coe, hK, hK', map_neg, hA', hAσ']
  have hBK : IsComplexLinearMap K K' (B : E →ₗ[ℝ] F) :=
    (isComplexLinearMap_iff_apply _ _ _).2 fun x ↦ by
      simp only [ContinuousLinearMap.coe_coe, hK, hK', map_neg, hBσ]
  -- The sign `(-1) ^ (k₊ + c₊)` is `1`, as `k₊ = c₊`.
  rw [hA.canonicalDetLineOrientation_eq_neg_one_pow_smul_of_commute (K := K) (K' := K') (σE := σE)
    (σF := σF) (hJc.comp σE.continuous.neg) hAF hBA hAK hBK
    (fun x ↦ by simp only [hK, map_neg, hJE])
    (fun y ↦ by simp only [hK', map_neg, hJF])
    (fun x ↦ by simp [hK, AlmostComplexStructure.apply_apply])
    (fun y ↦ by simp [hK', AlmostComplexStructure.apply_apply]), hind, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul]
  by_cases hb : Function.Bijective B
  · rw [hBK.detLineSign_complexDetLineOrientation_of_bijective hb]
    decide
  · rw [Module.Ray.detLineSign_of_not_bijective hb]
    decide

end Canonical

end TauCeti
