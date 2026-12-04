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

* `TauCeti.IsComplexLinearMap.comp_eq_comp_of_isComplexLinearMap`: `A` intertwines the
  involutions `J K` and `J' K'`.
* `TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_of_commute`: the complex
  orientations of `det A` for `(J, J')` and for `(K, K')` differ by `(-1) ^ (k₊ + c₊)`.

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

/-! ### The involution of two commuting almost complex structures -/

section Involution

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {J K : AlmostComplexStructure V}
  {σ : V →ₗ[ℝ] V}

/-- The composite `σ = J K` of commuting almost complex structures commutes with `J`. -/
private theorem apply_left_comm (hJK : ∀ x, J (K x) = K (J x)) (hσ : ∀ x, σ x = J (K x))
    (x : V) : σ (J x) = J (σ x) := by
  rw [hσ, hσ, ← hJK]

/-- The composite `σ = J K` of commuting almost complex structures commutes with `K`. -/
private theorem apply_right_comm (hJK : ∀ x, J (K x) = K (J x)) (hσ : ∀ x, σ x = J (K x))
    (x : V) : σ (K x) = K (σ x) := by
  rw [hσ, hσ, hJK (K x)]

/-- The composite `σ = J K` of commuting almost complex structures is an involution. -/
private theorem involutive (hJK : ∀ x, J (K x) = K (J x)) (hσ : ∀ x, σ x = J (K x)) :
    Function.Involutive σ := fun x ↦ by
  rw [hσ, hσ, ← hJK (K x), K.apply_apply, map_neg, map_neg, J.apply_apply, neg_neg]

/-- On the `-1`-eigenspace of `σ = J K`, the almost complex structure `K` is `J`. -/
private theorem restrictEigenspace_neg_one (hJK : ∀ x, J (K x) = K (J x))
    (hσ : ∀ x, σ x = J (K x)) :
    K.restrictEigenspace (apply_right_comm hJK hσ) (-1) =
      J.restrictEigenspace (apply_left_comm hJK hσ) (-1) := by
  ext x
  have hx : J (K x) = -x := by
    rw [← hσ, mem_eigenspace_iff.1 x.property, neg_one_smul]
  have h := congrArg J hx
  rw [J.apply_apply, map_neg, neg_inj] at h
  simpa using h

/-- On the `1`-eigenspace of `σ = J K`, the almost complex structure `K` is `-J`. -/
private theorem restrictEigenspace_one (hJK : ∀ x, J (K x) = K (J x))
    (hσ : ∀ x, σ x = J (K x)) :
    K.restrictEigenspace (apply_right_comm hJK hσ) 1 =
      -J.restrictEigenspace (apply_left_comm hJK hσ) 1 := by
  ext x
  have hx : J (K x) = x := by
    rw [← hσ, mem_eigenspace_iff.1 x.property, one_smul]
  have h := congrArg J hx
  rw [J.apply_apply, neg_eq_iff_eq_neg] at h
  simpa using h

end Involution

/-- Complex positivity in the determinant line of `F` depends only on the almost complex
structures, not on the proof that `F` intertwines them. -/
private theorem isComplexPositiveDetLine_congr {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {J₁ J₂ : AlmostComplexStructure V}
    {J₁' J₂' : AlmostComplexStructure W} {G : V →ₗ[ℝ] W} (h₁ : IsComplexLinearMap J₁ J₁' G)
    (h₂ : IsComplexLinearMap J₂ J₂' G) (hJ : J₁ = J₂) (hJ' : J₁' = J₂') {z : G.detLine} :
    h₁.IsComplexPositiveDetLine z ↔ h₂.IsComplexPositiveDetLine z := by
  subst hJ hJ'
  rfl

/-- An operator `A` complex linear for the almost complex structures `J`, `J'` and for `K`, `K'`
intertwines the composites `σE = J K` and `σF = J' K'`. -/
theorem IsComplexLinearMap.comp_eq_comp_of_isComplexLinearMap {A : E →L[ℝ] F}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAK : IsComplexLinearMap K K' (A : E →ₗ[ℝ] F))
    (hσE : ∀ x, σE x = J (K x)) (hσF : ∀ y, σF y = J' (K' y)) : A.comp σE = σF.comp A := by
  ext x
  rw [comp_apply, comp_apply, hσE, hσF]
  have hJ := (isComplexLinearMap_iff_apply _ _ _).1 hA (K x)
  have hK := (isComplexLinearMap_iff_apply _ _ _).1 hAK x
  simp only [ContinuousLinearMap.coe_coe] at hJ hK
  rw [hJ, hK]

/-- **The complex orientations of two commuting complex structures.** Let `A` be a Fredholm
operator complex linear for the almost complex structures `J`, `J'` and for `K`, `K'`, where `J`
commutes with `K` and `J'` with `K'`. It intertwines `σE = J K` and `σF = J' K'`
(`TauCeti.IsComplexLinearMap.comp_eq_comp_of_isComplexLinearMap`); let `A₊` be its restriction to
the `1`-eigenspaces, on whose domain and target `K = -J` and `K' = -J'`. Then a complex positive
element `z` of the determinant line of `A` for `J`, `J'` gives the complex positive element
`(-1) ^ (k₊ + c₊) • z` for `K`, `K'`, where `2 k₊` and `2 c₊` are the real dimensions of the kernel
and the cokernel of `A₊`: the two complex orientations differ by `(-1)` to the complex index of
`A₊`. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_of_commute {A : E →L[ℝ] F}
    {hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)} (hAK : IsComplexLinearMap K K' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hJK : ∀ x, J (K x) = K (J x)) (hJK' : ∀ y, J' (K' y) = K' (J' y))
    (hσE : ∀ x, σE x = J (K x)) (hσF : ∀ y, σF y = J' (K' y)) {z : (A : E →ₗ[ℝ] F).detLine}
    (hz : hA.IsComplexPositiveDetLine z) :
    hAK.IsComplexPositiveDetLine ((-1 : ℝ) ^
      (finrank ℝ (A.restrictEigenspace
          (hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF) 1).ker / 2 +
        finrank ℝ (eigenspace (σF : End ℝ F) 1 ⧸ (A.restrictEigenspace
          (hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF) 1).range) / 2) • z) := by
  set hAσ := hA.comp_eq_comp_of_isComplexLinearMap hAK hσE hσF
  have hσE' (x : E) : (σE : E →ₗ[ℝ] E) x = J (K x) := hσE x
  have hσF' (y : F) : (σF : F →ₗ[ℝ] F) y = J' (K' y) := hσF y
  have hJE := apply_left_comm hJK hσE'
  have hKE := apply_right_comm hJK hσE'
  have hJF := apply_left_comm hJK' hσF'
  have hKF := apply_right_comm hJK' hσF'
  have hσEi : Function.Involutive σE := involutive hJK hσE'
  have hσFi : Function.Involutive σF := involutive hJK' hσF'
  obtain ⟨_, _⟩ := And.intro hAF.finite_ker hAF.finite_coker
  obtain ⟨_, _, _, _⟩ := hAF.finiteDimensional_restrictEigenspace hσEi hσFi hAσ
  -- Complex positive elements of `det A₊` and `det A₋` for `J` and `J'`, and their product in
  -- `det A`, of which `z` is a positive multiple.
  obtain ⟨zp, hzp, -⟩ := (hA.restrictEigenspace hJE hJF hAσ 1).exists_isComplexPositiveDetLine
  obtain ⟨zm, hzm, -⟩ := (hA.restrictEigenspace hJE hJF hAσ (-1)).exists_isComplexPositiveDetLine
  have hw := hA.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul hσEi hσFi hJE hJF hAσ
    hzp hzm
  obtain ⟨c, hc, rfl⟩ := hw.exists_pos_smul_eq hz
  -- On the `1`-eigenspaces `K = -J` and `K' = -J'`, so `zp` changes by the sign of the identity
  -- viewed as a conjugate-linear map.
  have hzpK := (isComplexPositiveDetLine_congr _ (hAK.restrictEigenspace hKE hKF hAσ 1)
    (restrictEigenspace_one hJK hσE').symm (restrictEigenspace_one hJK' hσF').symm).1
    hzp.neg_one_pow_smul_neg_neg
  -- On the `-1`-eigenspaces `K = J` and `K' = J'`, so `zm` is unchanged.
  have hzmK := (isComplexPositiveDetLine_congr _ (hAK.restrictEigenspace hKE hKF hAσ (-1))
    (restrictEigenspace_neg_one hJK hσE').symm (restrictEigenspace_neg_one hJK' hσF').symm).1 hzm
  have hK := hAK.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul hσEi hσFi hKE hKF hAσ
    hzpK hzmK
  rw [← TensorProduct.smul_tmul', map_smul] at hK
  rw [smul_comm]
  exact hK.smul hc

end TauCeti
