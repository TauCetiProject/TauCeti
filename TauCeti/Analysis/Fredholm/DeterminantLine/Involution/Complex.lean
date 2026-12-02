/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex
public import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.Basic
public import TauCeti.LinearAlgebra.Determinant.Complex.Prod
public import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Canonical orientations of operators commuting with involutions

Let `σE` and `σF` be continuous linear involutions of real Banach spaces `E` and `F`, commuting
with almost complex structures `J` of `E` and `J'` of `F`. An operator `T : E →L F` intertwining
the involutions restricts to operators `T₊` and `T₋` between their `1`- and `-1`-eigenspaces, and
its determinant line splits as `det T ≃ det T₊ ⊗ det T₋`
(`ContinuousLinearMap.detLineEigenspaceEquiv`). This file shows that the complex and canonical
orientations split in the same way.

* **Eigenspaces are complex.** `J` preserves the eigenspaces of an endomorphism commuting with it,
  and restricts to an almost complex structure on each
  (`TauCeti.AlmostComplexStructure.restrictEigenspace`). An operator intertwining `J` and `J'`
  restricts to operators intertwining these
  (`TauCeti.IsComplexLinearMap.restrictEigenspace`).
* **Complex orientations split.** For an operator `A` intertwining `J` and `J'` whose
  restrictions have finite-dimensional kernels and cokernels, the element of `det A`
  corresponding to the tensor product of complex positive elements of `det A₊` and `det A₋` is
  complex positive
  (`TauCeti.IsComplexLinearMap.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul`): the
  splitting of the domain and target by the involutions commutes with `J`, the complex orientation
  of a direct sum is the direct sum of the complex orientations, and the sign
  `(-1) ^ (dim coker A₊ * dim coker A₋)` normalizing the splitting is `1` because complex cokernels
  are even-dimensional.
* **Canonical orientations split.** Let `B` differ from `A` by a compact operator and intertwine
  the involutions too. The canonical orientation of `det B`, the complex orientation of `A`
  transported along the segment `A + t (B - A)`
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`), corresponds to the tensor product of
  the canonical orientations of `det B₊` and `det B₋`, built from `A₊` and `A₋`
  (`IsComplexLinearMap.canonicalDetLineOrientation_eq_rayOfNeZero_detLineEigenspaceEquiv_symm`).
  The segment intertwines the involutions at every time and its restrictions are the segments
  from `A₊` to `B₊` and from `A₋` to `B₋`, so this follows from the splitting of complex
  orientations at time `0` and of orientation transport along the segment
  (`TauCeti.detLineOrientationTransport_detLineEigenspaceEquiv_symm`).
* **Determinant signs multiply.** Hence the determinant sign of the canonical orientation of `B` is
  the product of those of `B₊` and `B₋`
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`). If `B` is
  bijective, so are `B₊` and `B₋`, and the trivializations given by bijectivity multiply
  (`ContinuousLinearMap.detLineEquivOfBijective_detLineEigenspaceEquiv_symm_tmul`); if not, one of
  `B₊` and `B₋` is not bijective and both sides are `0`.

In Taubes's count of pseudoholomorphic curves a square-zero torus `C` is labelled by the
determinant signs of its normal operator twisted by the sign characters of `C`, each sign being
that of the canonical orientation, built from the complex-linear part of the operator. On the
double cover of `C` cut out by a sign character, the deck transformation is an involution
commuting with the normal operator of the cover and with multiplication by `i`, and its
eigenspaces are the sections twisted by two sign characters of `C`. With the deck transformation
as the involution, the last result is the algebraic input for comparing the determinant sign on
the cover with the product of the two twisted determinant signs on `C`.

## Main definitions

* `TauCeti.AlmostComplexStructure.restrictEigenspace`: an almost complex structure on an
  eigenspace of an endomorphism commuting with it.

## Main results

* `TauCeti.IsComplexLinearMap.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul`: complex
  orientations split along the eigenspaces.
* `IsComplexLinearMap.canonicalDetLineOrientation_eq_rayOfNeZero_detLineEigenspaceEquiv_symm`:
  canonical orientations split along the eigenspaces.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`: the determinant
  sign of the canonical orientation is the product of those of the restrictions.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1 and Appendix A.2 (orientations of determinant
  lines through the complex-linear part).
-/

public section

noncomputable section

open Module Module.End TensorProduct Set ContinuousLinearMap

namespace TauCeti

/-! ### Almost complex structures on eigenspaces -/

namespace AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An almost complex structure `J` commuting with an endomorphism `σ` preserves the eigenspaces of
`σ`; this is its restriction to the `μ`-eigenspace. -/
def restrictEigenspace (J : AlmostComplexStructure V) {σ : End ℝ V}
    (hσ : ∀ x, σ (J x) = J (σ x)) (μ : ℝ) : AlmostComplexStructure (eigenspace σ μ) :=
  J.restrict _ fun x hx ↦ by
    rw [mem_eigenspace_iff] at hx ⊢
    rw [hσ, hx, J.apply_smul]

/-- The restriction of `J` to an eigenspace acts as `J`. -/
@[simp]
theorem coe_restrictEigenspace_apply (J : AlmostComplexStructure V) {σ : End ℝ V}
    (hσ : ∀ x, σ (J x) = J (σ x)) (μ : ℝ) (x : eigenspace σ μ) :
    (J.restrictEigenspace hσ μ x : V) = J x :=
  J.coe_restrict_apply _ _ x

end AlmostComplexStructure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F}
  {σE : E →L[ℝ] E} {σF : F →L[ℝ] F}

/-- An operator `A` intertwining almost complex structures `J` and `J'`, and continuous linear
endomorphisms `σE` and `σF` commuting with them, restricts to an operator between the
`μ`-eigenspaces intertwining the restrictions of `J` and `J'`. -/
theorem IsComplexLinearMap.restrictEigenspace {A : E →L[ℝ] F}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hJE : ∀ x, σE (J x) = J (σE x))
    (hJF : ∀ y, σF (J' y) = J' (σF y)) (hAσ : A.comp σE = σF.comp A) (μ : ℝ) :
    IsComplexLinearMap (J.restrictEigenspace (σ := (σE : End ℝ E)) hJE μ)
      (J'.restrictEigenspace (σ := (σF : End ℝ F)) hJF μ)
      (A.restrictEigenspace hAσ μ : eigenspace (σE : End ℝ E) μ →ₗ[ℝ]
        eigenspace (σF : End ℝ F) μ) :=
  (isComplexLinearMap_iff_apply _ _ _).2 fun x ↦ Subtype.ext <| by
    simpa using (isComplexLinearMap_iff_apply _ _ _).1 hA x

/-! ### Complex orientations -/

section Complex

variable (hσE : Function.Involutive σE) (hσF : Function.Involutive σF)
  (hJE : ∀ x, σE (J x) = J (σE x)) (hJF : ∀ y, σF (J' y) = J' (σF y))

/-- **Complex orientations split along the eigenspaces.** Let `A` be an operator intertwining the
almost complex structures `J` and `J'` and the involutions `σE` and `σF`, which commute with `J`
and `J'`, such that the restrictions `A₊` and `A₋` of `A` to the `1`- and `-1`-eigenspaces have
finite-dimensional kernels and cokernels. If `z` and `z'` are complex positive elements of the
determinant lines of `A₊` and `A₋`, then the element of the determinant line of `A` corresponding
to `z ⊗ z'` (`ContinuousLinearMap.detLineEigenspaceEquiv`) is complex positive. -/
theorem IsComplexLinearMap.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul
    {A : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAσ : A.comp σE = σF.comp A)
    [FiniteDimensional ℝ (A.restrictEigenspace hAσ 1).ker]
    [FiniteDimensional ℝ (A.restrictEigenspace hAσ (-1)).ker]
    [FiniteDimensional ℝ (eigenspace (σF : End ℝ F) 1 ⧸ (A.restrictEigenspace hAσ 1).range)]
    [FiniteDimensional ℝ (eigenspace (σF : End ℝ F) (-1) ⧸ (A.restrictEigenspace hAσ (-1)).range)]
    {z : (A.restrictEigenspace hAσ 1 : eigenspace (σE : End ℝ E) 1 →ₗ[ℝ]
      eigenspace (σF : End ℝ F) 1).detLine}
    {z' : (A.restrictEigenspace hAσ (-1) : eigenspace (σE : End ℝ E) (-1) →ₗ[ℝ]
      eigenspace (σF : End ℝ F) (-1)).detLine}
    (hz : (hA.restrictEigenspace hJE hJF hAσ 1).IsComplexPositiveDetLine z)
    (hz' : (hA.restrictEigenspace hJE hJF hAσ (-1)).IsComplexPositiveDetLine z') :
    hA.IsComplexPositiveDetLine ((detLineEigenspaceEquiv A hσE hσF hAσ).symm (z ⊗ₜ z')) := by
  -- The complex structures, as complex module structures.
  let := J.complexModule
  let := J'.complexModule
  let := (J.restrictEigenspace (σ := (σE : End ℝ E)) hJE 1).complexModule
  let := (J.restrictEigenspace (σ := (σE : End ℝ E)) hJE (-1)).complexModule
  let := (J'.restrictEigenspace (σ := (σF : End ℝ F)) hJF 1).complexModule
  let := (J'.restrictEigenspace (σ := (σF : End ℝ F)) hJF (-1)).complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  let := (J.restrictEigenspace (σ := (σE : End ℝ E)) hJE 1).complexModule_isScalarTower
  let := (J.restrictEigenspace (σ := (σE : End ℝ E)) hJE (-1)).complexModule_isScalarTower
  let := (J'.restrictEigenspace (σ := (σF : End ℝ F)) hJF 1).complexModule_isScalarTower
  let := (J'.restrictEigenspace (σ := (σF : End ℝ F)) hJF (-1)).complexModule_isScalarTower
  let f := (hA.restrictEigenspace hJE hJF hAσ 1).toComplexLinearMap
  let g := (hA.restrictEigenspace hJE hJF hAσ (-1)).toComplexLinearMap
  -- The complex kernels and cokernels of `f` and `g` are finite-dimensional, as the real ones are.
  obtain ⟨_, _⟩ := (hA.restrictEigenspace hJE hJF hAσ 1).finiteDimensional_ker_coker
  obtain ⟨_, _⟩ := (hA.restrictEigenspace hJE hJF hAσ (-1)).finiteDimensional_ker_coker
  -- The direct sum of `z` and `z'` is complex positive for `A₊ ⊕ A₋`.
  have hsum := LinearMap.IsComplexPositiveDetLine.detLineCongrOfEq_detLineProdMapEquiv_symm_tmul
    (f := f) (g := g) (h := f.prodMap g) rfl
    (((hA.restrictEigenspace hJE hJF hAσ 1).isComplexPositiveDetLine_iff z).1 hz)
    (((hA.restrictEigenspace hJE hJF hAσ (-1)).isComplexPositiveDetLine_iff z').1 hz')
  -- The splittings of `E` and `F` by the involutions commute with `J` and `J'`, and conjugate
  -- `A₊ ⊕ A₋` to `A`.
  have hsq : hA.toComplexLinearMap.restrictScalars ℝ ∘ₗ
      (equivEigenspaceProd σE hσE).symm.toLinearEquiv.toLinearMap =
      (equivEigenspaceProd σF hσF).symm.toLinearEquiv.toLinearMap ∘ₗ
        (f.prodMap g).restrictScalars ℝ :=
    LinearMap.ext fun p ↦ by simp [f, g, equivEigenspaceProd_symm_apply]
  have hsplit := hsum.detLineCongr (f' := hA.toComplexLinearMap)
    (equivEigenspaceProd σE hσE).symm.toLinearEquiv (equivEigenspaceProd σF hσF).symm.toLinearEquiv
    hsq
    (fun p ↦ by simp)
    (fun p ↦ by simp)
  -- Read `A₊ ⊕ A₋` as the direct sum of the realifications of its complex-linear summands.
  have key := LinearMap.detLineCongrOfEq_detLineCongr
    (f := (f.restrictScalars ℝ).prodMap (g.restrictScalars ℝ))
    (f' := (f.prodMap g).restrictScalars ℝ) (hf := rfl)
    (hg := (rfl : hA.toComplexLinearMap.restrictScalars ℝ = _)) _ _ hsq hsq
    ((LinearMap.detLineProdMapEquiv (f.restrictScalars ℝ) (g.restrictScalars ℝ)).symm (z ⊗ₜ z'))
  rw [LinearMap.detLineCongrOfEq_rfl, LinearEquiv.refl_apply] at key
  rw [← key] at hsplit
  -- The normalizing sign is `1`, since the cokernel of `A₊` is a complex vector space.
  have heven : Even (finrank ℝ
      (eigenspace (σF : End ℝ F) 1 ⧸ (A.restrictEigenspace hAσ 1).range)) :=
    f.even_finrank_quotient_range_restrictScalars
  rw [hA.isComplexPositiveDetLine_iff, detLineEigenspaceEquiv_symm_tmul,
    (heven.mul_right _).neg_one_pow, one_smul, LinearMap.detLineCongr_symm]
  exact hsplit

/-! ### Canonical orientations -/

variable [CompleteSpace E] [CompleteSpace F]

include hσE hσF in
omit [CompleteSpace E] [CompleteSpace F] in
/-- The restrictions to the eigenspaces of a Fredholm operator intertwining the involutions have
finite-dimensional kernels and cokernels. -/
private theorem finiteDimensional_restrictEigenspace {T : E →L[ℝ] F} (hT : T.IsFredholm)
    (hTσ : T.comp σE = σF.comp T) :
    FiniteDimensional ℝ (T.restrictEigenspace hTσ 1).ker ∧
      FiniteDimensional ℝ (T.restrictEigenspace hTσ (-1)).ker ∧
      FiniteDimensional ℝ (eigenspace (σF : End ℝ F) 1 ⧸ (T.restrictEigenspace hTσ 1).range) ∧
      FiniteDimensional ℝ
        (eigenspace (σF : End ℝ F) (-1) ⧸ (T.restrictEigenspace hTσ (-1)).range) :=
  have h := (isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one T hσE hσF hTσ).1 hT
  ⟨h.1.finite_ker, h.2.finite_ker, h.1.finite_coker, h.2.finite_coker⟩

/-- **Canonical orientations split along the eigenspaces.** Let `A` be a Fredholm operator
intertwining the almost complex structures `J` and `J'`, and `B` an operator with `B - A`
compact, both intertwining the involutions `σE` and `σF`, which commute with `J` and `J'`. If `u`
and `u'` lie in the canonical orientations of the restrictions `B₊` and `B₋` of `B` to the `1`- and
`-1`-eigenspaces, built from the restrictions `A₊` and `A₋` of `A`, then the canonical orientation
of `B` is that of the element of `det B` corresponding to `u ⊗ u'`
(`ContinuousLinearMap.detLineEigenspaceEquiv`). -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_eq_rayOfNeZero_detLineEigenspaceEquiv_symm
    {A B : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B)
    [FiniteDimensional ℝ (B.restrictEigenspace hBσ 1).ker]
    [FiniteDimensional ℝ (B.restrictEigenspace hBσ (-1)).ker]
    [FiniteDimensional ℝ (eigenspace (σF : End ℝ F) 1 ⧸ (B.restrictEigenspace hBσ 1).range)]
    [FiniteDimensional ℝ (eigenspace (σF : End ℝ F) (-1) ⧸ (B.restrictEigenspace hBσ (-1)).range)]
    {u : (B.restrictEigenspace hBσ 1 : eigenspace (σE : End ℝ E) 1 →ₗ[ℝ]
      eigenspace (σF : End ℝ F) 1).detLine}
    {u' : (B.restrictEigenspace hBσ (-1) : eigenspace (σE : End ℝ E) (-1) →ₗ[ℝ]
      eigenspace (σF : End ℝ F) (-1)).detLine} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hou : rayOfNeZero ℝ u hu = (hA.restrictEigenspace hJE hJF hAσ 1).canonicalDetLineOrientation
      ((isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one A hσE hσF hAσ).1 hAF).1
      (hK.restrictEigenspace_sub hAσ hBσ 1))
    (hou' : rayOfNeZero ℝ u' hu' =
      (hA.restrictEigenspace hJE hJF hAσ (-1)).canonicalDetLineOrientation
        ((isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one A hσE hσF hAσ).1 hAF).2
        (hK.restrictEigenspace_sub hAσ hBσ (-1))) :
    hA.canonicalDetLineOrientation hAF hK =
      rayOfNeZero ℝ ((detLineEigenspaceEquiv B hσE hσF hBσ).symm (u ⊗ₜ u'))
        ((LinearEquiv.map_ne_zero_iff _).2 (tmul_ne_zero hu hu')) := by
  obtain ⟨hAFp, hAFm⟩ :=
    (isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one A hσE hσF hAσ).1 hAF
  obtain ⟨_, _⟩ := And.intro hAF.finite_ker hAF.finite_coker
  obtain ⟨_, _, _, _⟩ := finiteDimensional_restrictEigenspace hσE hσF hAF hAσ
  -- The segment `P t = A + t (B - A)` intertwines the involutions, and its restrictions to the
  -- eigenspaces are the segments from `A₊` to `B₊` and from `A₋` to `B₋`.
  set P : ℝ → E →L[ℝ] F := fun t ↦ A + t • (B - A) with hP
  have hPσ (t : ℝ) : (P t).comp σE = σF.comp (P t) := by
    simp only [hP, add_comp, comp_add, smul_comp, comp_smul, sub_comp, comp_sub, hAσ, hBσ]
  have hPc : ContinuousOn P (uIcc 0 1) := (by fun_prop : Continuous P).continuousOn
  have hPF (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) : (P t).IsFredholm :=
    hAF.add_of_isCompactOperator (by simpa using hK.smul t)
  have hPμ (μ t : ℝ) : (P t).restrictEigenspace (hPσ t) μ =
      A.restrictEigenspace hAσ μ + t • (B.restrictEigenspace hBσ μ - A.restrictEigenspace hAσ μ) :=
    ContinuousLinearMap.ext fun x ↦ Subtype.ext (by simp [hP])
  have hPFμ (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :=
    (isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one (P t) hσE hσF (hPσ t)).1
      (hPF t ht)
  -- Complex positive elements `z` and `z'` of the determinant lines of `A₊` and `A₋`.
  obtain ⟨z, hz, hz0⟩ := (hA.restrictEigenspace hJE hJF hAσ 1).exists_isComplexPositiveDetLine
  obtain ⟨z', hz', hz0'⟩ :=
    (hA.restrictEigenspace hJE hJF hAσ (-1)).exists_isComplexPositiveDetLine
  obtain ⟨_, _, _, _⟩ := finiteDimensional_restrictEigenspace hσE hσF (hPF 0 left_mem_uIcc) (hPσ 0)
  obtain ⟨_, _, _, _⟩ := finiteDimensional_restrictEigenspace hσE hσF (hPF 1 right_mem_uIcc) (hPσ 1)
  -- On each eigenspace, transport along the restricted segment carries `z` to `u` and `z'` to
  -- `u'`, by the definition of the canonical orientations of `B₊` and `B₋`.
  have htr := IsComplexLinearMap.detLineOrientationTransport_eq_of_canonicalDetLineOrientation
    (hA.restrictEigenspace hJE hJF hAσ 1) hAFp _ (hPμ 1) (hPc.restrictEigenspace hPσ 1)
    (fun t ht ↦ (hPFμ t ht).1) hz hz0 hu hou (by simp [hPμ]) (by simp [hPμ])
  have htr' := IsComplexLinearMap.detLineOrientationTransport_eq_of_canonicalDetLineOrientation
    (hA.restrictEigenspace hJE hJF hAσ (-1)) hAFm _ (hPμ (-1)) (hPc.restrictEigenspace hPσ (-1))
    (fun t ht ↦ (hPFμ t ht).2) hz' hz0' hu' hou' (by simp [hPμ]) (by simp [hPμ])
  -- So transport along the segment carries the split complex orientation of `A` to the split
  -- element of `u` and `u'`.
  have hsplit := detLineOrientationTransport_detLineEigenspaceEquiv_symm hσE hσF hPσ hPc hPF _ _ _ _
    htr htr'
  rw [hA.canonicalDetLineOrientation_eq_map hAF hK (P := P) (fun _ ↦ rfl) hPc hPF,
    hA.complexDetLineOrientation_eq (hA.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul
      hσE hσF hJE hJF hAσ hz hz') ((LinearEquiv.map_ne_zero_iff _).2 (tmul_ne_zero hz0 hz0')),
    map_detLineCongrOfEq_rayOfNeZero_detLineEigenspaceEquiv_symm_tmul hσE hσF
      (by simp [hP] : A = P 0) hAσ (hPσ 0) hz0 hz0' (by simp [hPμ]) (by simp [hPμ]), hsplit,
    map_detLineCongrOfEq_rayOfNeZero_detLineEigenspaceEquiv_symm_tmul hσE hσF
      (by simp [hP] : P 1 = B) (hPσ 1) hBσ
      ((LinearEquiv.map_ne_zero_iff _).2 hu) ((LinearEquiv.map_ne_zero_iff _).2 hu')
      (by simp [hPμ]) (by simp [hPμ])]
  -- Reading `u` and `u'` at `P 1` and back is the identity.
  congr 2
  rw [← LinearEquiv.trans_apply, LinearMap.detLineCongrOfEq_trans, LinearMap.detLineCongrOfEq_rfl,
    LinearEquiv.refl_apply, ← LinearEquiv.trans_apply, LinearMap.detLineCongrOfEq_trans,
    LinearMap.detLineCongrOfEq_rfl, LinearEquiv.refl_apply]

/-- **Determinant signs multiply along the eigenspaces.** Let `A` be a Fredholm operator
intertwining the almost complex structures `J` and `J'`, and `B` an operator with `B - A`
compact, both intertwining the involutions `σE` and `σF`, which commute with `J` and `J'`. The
determinant sign (`Module.Ray.detLineSign`) of the canonical orientation of `B` is the product of
the determinant signs of the canonical orientations of its restrictions `B₊` and `B₋` to the `1`-
and `-1`-eigenspaces, built from the restrictions of `A`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul
    {A B : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      ((hA.restrictEigenspace hJE hJF hAσ 1).canonicalDetLineOrientation
          ((isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one A hσE hσF hAσ).1 hAF).1
          (hK.restrictEigenspace_sub hAσ hBσ 1)).detLineSign *
        ((hA.restrictEigenspace hJE hJF hAσ (-1)).canonicalDetLineOrientation
          ((isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one A hσE hσF hAσ).1 hAF).2
          (hK.restrictEigenspace_sub hAσ hBσ (-1))).detLineSign := by
  have hBF : B.IsFredholm := by simpa using hAF.add_of_isCompactOperator hK
  obtain ⟨_, _, _, _⟩ := finiteDimensional_restrictEigenspace hσE hσF hBF hBσ
  -- Split the canonical orientation of `B` through vectors of the canonical orientations of
  -- `B₊` and `B₋`.
  set o := (hA.restrictEigenspace hJE hJF hAσ 1).canonicalDetLineOrientation
    ((isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one A hσE hσF hAσ).1 hAF).1
    (hK.restrictEigenspace_sub hAσ hBσ 1)
  set o' := (hA.restrictEigenspace hJE hJF hAσ (-1)).canonicalDetLineOrientation
    ((isFredholm_iff_isFredholm_restrictEigenspace_one_and_neg_one A hσE hσF hAσ).1 hAF).2
    (hK.restrictEigenspace_sub hAσ hBσ (-1))
  rw [hA.canonicalDetLineOrientation_eq_rayOfNeZero_detLineEigenspaceEquiv_symm hσE hσF hJE
    hJF hAF hK hAσ hBσ o.someVector_ne_zero o'.someVector_ne_zero o.someVector_ray
    o'.someVector_ray]
  by_cases hb : Function.Bijective B
  · -- The trivializations given by bijectivity multiply.
    have hp := Module.Ray.detLineSign_rayOfNeZero (restrictEigenspace_bijective hb hBσ 1)
      o.someVector_ne_zero
    have hm := Module.Ray.detLineSign_rayOfNeZero (restrictEigenspace_bijective hb hBσ (-1))
      o'.someVector_ne_zero
    rw [o.someVector_ray] at hp
    rw [o'.someVector_ray] at hm
    rw [Module.Ray.detLineSign_rayOfNeZero hb,
      detLineEquivOfBijective_detLineEigenspaceEquiv_symm_tmul, sign_mul, hp, hm]
  · -- If `B` is not bijective, neither is one of `B₊` and `B₋`, since `B` is conjugate to their
    -- direct sum.
    have hpm : ¬ (Function.Bijective (B.restrictEigenspace hBσ 1) ∧
        Function.Bijective (B.restrictEigenspace hBσ (-1))) := fun ⟨hp, hm⟩ ↦ hb <| by
      have h := (hp.prodMap hm).comp (equivEigenspaceProd σE hσE).bijective
      rw [← ContinuousLinearMap.coe_prodMap', ← ContinuousLinearEquiv.coe_coe,
        ← ContinuousLinearMap.coe_comp, ← equivEigenspaceProd_comp B hσE hσF hBσ,
        ContinuousLinearMap.coe_comp] at h
      exact ((equivEigenspaceProd σF hσF).bijective.of_comp_iff' _).1 h
    rw [Module.Ray.detLineSign_of_not_bijective hb]
    rcases not_and_or.1 hpm with h | h
    · rw [Module.Ray.detLineSign_of_not_bijective h, zero_mul]
    · rw [Module.Ray.detLineSign_of_not_bijective h, mul_zero]

end Complex

end TauCeti
