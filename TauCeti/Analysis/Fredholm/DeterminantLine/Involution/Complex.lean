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
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Range

/-!
# Canonical orientations of operators commuting with involutions

Let `σE` and `σF` be continuous linear involutions of real Banach spaces `E` and `F`, commuting
with almost complex structures `J` of `E` and `J'` of `F`. An operator `T : E →L F` intertwining
the involutions restricts to operators `T₊` and `T₋` between their `1`- and `-1`-eigenspaces, and
its determinant line splits as `det T ≃ det T₊ ⊗ det T₋`
(`ContinuousLinearMap.detLineEigenspaceEquiv`). This file shows that the complex and canonical
orientations split in the same way.

* **Eigenspaces are complex.** `J` restricts to an almost complex structure on each eigenspace of
  an endomorphism commuting with it (`TauCeti.AlmostComplexStructure.restrictEigenspace`). An
  operator intertwining `J` and `J'` restricts to operators intertwining these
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
* **Exchanging the eigenspaces.** Isomorphisms `g` and `g'` of the source and the target that
  commute with the almost complex structures, anticommute with the involutions and conjugate `A'`
  to `A` and `B'` to `B` map the `1`-eigenspaces onto the `-1`-eigenspaces
  (`ContinuousLinearEquiv.restrictEigenspaceNeg`) and conjugate `A'₊` to `A₋` and `B'₊` to `B₋`. By
  naturality of canonical orientations, the determinant sign of `B₋` is that of `B'₊`
  (`IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_neg_one_eq`).
  So the determinant sign of `B` is the product of the determinant signs of the invariant parts
  `B₊` and `B'₊` (`TauCeti.IsComplexLinearMap.restrictEigenspaceOneDetLineSign`,
  `IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul_of_anticomm`).
* **Identifying the invariant part.** Injective maps `P` and `Q` from other spaces onto the
  `1`-eigenspaces, commuting with the almost complex structures and conjugating `A₀` to `A` and
  `B₀` to `B`, are isomorphisms onto the eigenspaces by the open mapping theorem and identify
  `B₊` with `B₀`. By naturality of canonical orientations
  (`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`), the determinant
  sign of `B₊` is that of `B₀`
  (`IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq`). On a
  covering space the pullbacks of sections are such maps, onto the sections invariant under the
  deck transformations.

In Taubes's count of pseudoholomorphic curves a square-zero torus `C` is labelled by the
determinant signs of its normal operator twisted by the sign characters of `C`, each sign being
that of the canonical orientation, built from the complex-linear part of the operator. On the
double cover of `C` cut out by a sign character, the deck transformation is an involution
commuting with the normal operator of the cover and with multiplication by `i`, and its
eigenspaces are the sections twisted by two sign characters of `C`. With the deck transformation
as the involution, the product formula is the algebraic input for comparing the determinant sign
on the cover with the product of the two twisted determinant signs on `C`, and multiplication by
the phase frame of the covering sign character, which changes sign under the deck transformation,
exchanges the two eigenspaces.

## Main definitions

* `TauCeti.IsComplexLinearMap.restrictEigenspaceOneDetLineSign`: the determinant sign of the
  canonical orientation of the restriction of an operator to the `1`-eigenspaces.

## Main results

* `TauCeti.IsComplexLinearMap.isComplexPositiveDetLine_detLineEigenspaceEquiv_symm_tmul`: complex
  orientations split along the eigenspaces.
* `IsComplexLinearMap.canonicalDetLineOrientation_eq_rayOfNeZero_detLineEigenspaceEquiv_symm`:
  canonical orientations split along the eigenspaces.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`: the determinant
  sign of the canonical orientation is the product of those of the restrictions.
* `IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_neg_one_eq`:
  isomorphisms commuting with the complex structures and anticommuting with the involutions
  identify the sign on the `-1`-eigenspaces of one operator with the sign on the `1`-eigenspaces of
  the conjugate operator.
* `IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul_of_anticomm`: the determinant
  sign is the product of the signs of the invariant parts of the operator and of its conjugate.
* `IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq`: injective
  maps onto the `1`-eigenspaces identify the sign on them with the sign of the conjugate operator.
* `ContinuousLinearMap.finrank_ker_restrictEigenspace_one_eq_of_comp_eq`,
  `ContinuousLinearMap.finrank_coker_restrictEigenspace_one_eq_of_comp_eq`: such maps identify the
  kernel and the cokernel of the restriction to the `1`-eigenspaces with those of the conjugate
  operator.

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

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F}
  {σE : E →L[ℝ] E} {σF : F →L[ℝ] F}

/-! ### Operators between eigenspaces -/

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
  -- Read `A₊ ⊕ A₋` as the direct sum of the realifications of its complex-linear summands. These
  -- agree by `rfl`: `LinearMap.prodMap` acts componentwise and `LinearMap.restrictScalars` keeps
  -- the underlying function, so `hf` holds and `hsq` serves as the square for both. Both squares
  -- end at the same map, so `hg` is a syntactic `rfl`, removed by `LinearMap.detLineCongrOfEq_rfl`.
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
  -- The real maps underlying `f` and `hA.toComplexLinearMap` are `A₊` and `A` by definition (as in
  -- `TauCeti.IsComplexLinearMap.restrictScalars_toComplexLinearMap`), so `z ⊗ z'` and the goal
  -- live in the determinant lines that `hsplit` uses.
  exact hsplit

/-! ### Canonical orientations -/

variable [CompleteSpace E] [CompleteSpace F]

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
      (hAF.restrictEigenspace_one hσE hσF hAσ) (hK.restrictEigenspace_sub hAσ hBσ 1))
    (hou' : rayOfNeZero ℝ u' hu' =
      (hA.restrictEigenspace hJE hJF hAσ (-1)).canonicalDetLineOrientation
        (hAF.restrictEigenspace_neg_one hσE hσF hAσ) (hK.restrictEigenspace_sub hAσ hBσ (-1))) :
    hA.canonicalDetLineOrientation hAF hK =
      rayOfNeZero ℝ ((detLineEigenspaceEquiv B hσE hσF hBσ).symm (u ⊗ₜ u'))
        ((LinearEquiv.map_ne_zero_iff _).2 (tmul_ne_zero hu hu')) := by
  obtain ⟨_, _⟩ := And.intro hAF.finite_ker hAF.finite_coker
  obtain ⟨_, _, _, _⟩ := hAF.finiteDimensional_restrictEigenspace hσE hσF hAσ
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
  -- Complex positive elements `z` and `z'` of the determinant lines of `A₊` and `A₋`.
  obtain ⟨z, hz, hz0⟩ := (hA.restrictEigenspace hJE hJF hAσ 1).exists_isComplexPositiveDetLine
  obtain ⟨z', hz', hz0'⟩ :=
    (hA.restrictEigenspace hJE hJF hAσ (-1)).exists_isComplexPositiveDetLine
  obtain ⟨_, _, _, _⟩ :=
    (hPF 0 left_mem_uIcc).finiteDimensional_restrictEigenspace hσE hσF (hPσ 0)
  obtain ⟨_, _, _, _⟩ :=
    (hPF 1 right_mem_uIcc).finiteDimensional_restrictEigenspace hσE hσF (hPσ 1)
  -- On each eigenspace, transport along the restricted segment carries `z` to `u` and `z'` to
  -- `u'`, by the definition of the canonical orientations of `B₊` and `B₋`.
  have htr := IsComplexLinearMap.detLineOrientationTransport_eq_of_canonicalDetLineOrientation
    (hA.restrictEigenspace hJE hJF hAσ 1) (hAF.restrictEigenspace_one hσE hσF hAσ) _ (hPμ 1)
    (hPc.restrictEigenspace hPσ 1) (fun t ht ↦ (hPF t ht).restrictEigenspace_one hσE hσF (hPσ t))
    hz hz0 hu hou (by simp [hPμ]) (by simp [hPμ])
  have htr' := IsComplexLinearMap.detLineOrientationTransport_eq_of_canonicalDetLineOrientation
    (hA.restrictEigenspace hJE hJF hAσ (-1)) (hAF.restrictEigenspace_neg_one hσE hσF hAσ) _
    (hPμ (-1)) (hPc.restrictEigenspace hPσ (-1))
    (fun t ht ↦ (hPF t ht).restrictEigenspace_neg_one hσE hσF (hPσ t)) hz' hz0' hu' hou'
    (by simp [hPμ]) (by simp [hPμ])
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
  simp only [LinearMap.detLineCongrOfEq_apply_detLineCongrOfEq]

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
          (hAF.restrictEigenspace_one hσE hσF hAσ)
          (hK.restrictEigenspace_sub hAσ hBσ 1)).detLineSign *
        ((hA.restrictEigenspace hJE hJF hAσ (-1)).canonicalDetLineOrientation
          (hAF.restrictEigenspace_neg_one hσE hσF hAσ)
          (hK.restrictEigenspace_sub hAσ hBσ (-1))).detLineSign := by
  have hBF : B.IsFredholm := by simpa using hAF.add_of_isCompactOperator hK
  obtain ⟨_, _, _, _⟩ := hBF.finiteDimensional_restrictEigenspace hσE hσF hBσ
  -- Split the canonical orientation of `B` through vectors of the canonical orientations of
  -- `B₊` and `B₋`.
  set o := (hA.restrictEigenspace hJE hJF hAσ 1).canonicalDetLineOrientation
    (hAF.restrictEigenspace_one hσE hσF hAσ) (hK.restrictEigenspace_sub hAσ hBσ 1)
  set o' := (hA.restrictEigenspace hJE hJF hAσ (-1)).canonicalDetLineOrientation
    (hAF.restrictEigenspace_neg_one hσE hσF hAσ) (hK.restrictEigenspace_sub hAσ hBσ (-1))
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
    rw [Module.Ray.detLineSign_of_not_bijective hb]
    rcases not_and_or.1 <|
      (bijective_iff_bijective_restrictEigenspace_one_and_neg_one B hσE hσF hBσ).not.1 hb with h | h
    · rw [Module.Ray.detLineSign_of_not_bijective h, zero_mul]
    · rw [Module.Ray.detLineSign_of_not_bijective h, mul_zero]

/-- **The sign on the `-1`-eigenspaces as a sign on the `1`-eigenspaces.** Let `A` and `A'` be
Fredholm operators intertwining the almost complex structures `J` and `J'`, and `B`, `B'`
operators with `B - A` and `B' - A'` compact, all four intertwining the involutions `σE` and `σF`,
which commute with `J` and `J'`. Let `g` and `g'` be isomorphisms commuting with `J` and `J'` and
anticommuting with the involutions, `σE ∘ g = -(g ∘ σE)` and `σF ∘ g' = -(g' ∘ σF)`, which conjugate
`A'` to `A` and `B'` to `B`. Then the determinant sign of the canonical orientation of the
restriction of `B` to the `-1`-eigenspaces equals that of the restriction of `B'` to the
`1`-eigenspaces, both built from the restrictions of `A` and `A'`: `g` and `g'` map the
`1`-eigenspaces onto the `-1`-eigenspaces (`ContinuousLinearEquiv.restrictEigenspaceNeg`) and
conjugate the restrictions, and canonical orientations are natural
(`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`).

On the double cover of a torus, with the deck transformation as the involution and multiplication
by the phase frame of the covering sign character as `g` and `g'`, this identifies the sign of the
`-1`-eigenspace factor in
`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul` with the sign of the
`1`-eigenspace factor of the operator in that frame. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_neg_one_eq
    {A B A' B' : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B) (hA' : IsComplexLinearMap J J' (A' : E →ₗ[ℝ] F))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B' - A')) (hA'σ : A'.comp σE = σF.comp A')
    (hB'σ : B'.comp σE = σF.comp B') {g : E ≃L[ℝ] E} {g' : F ≃L[ℝ] F}
    (hg : σE.comp (g : E →L[ℝ] E) = -(g : E →L[ℝ] E).comp σE)
    (hg' : σF.comp (g' : F →L[ℝ] F) = -(g' : F →L[ℝ] F).comp σF)
    (hgJ : ∀ x, g (J x) = J (g x)) (hg'J : ∀ y, g' (J' y) = J' (g' y))
    (hAg : A.comp (g : E →L[ℝ] E) = (g' : F →L[ℝ] F).comp A')
    (hBg : B.comp (g : E →L[ℝ] E) = (g' : F →L[ℝ] F).comp B') :
    ((hA.restrictEigenspace hJE hJF hAσ (-1)).canonicalDetLineOrientation
        (hAF.restrictEigenspace_neg_one hσE hσF hAσ)
        (hK.restrictEigenspace_sub hAσ hBσ (-1))).detLineSign =
      ((hA'.restrictEigenspace hJE hJF hA'σ 1).canonicalDetLineOrientation
        (hA'F.restrictEigenspace_one hσE hσF hA'σ)
        (hK'.restrictEigenspace_sub hA'σ hB'σ 1)).detLineSign := by
  -- `g` and `g'` restrict to isomorphisms from the `1`-eigenspaces onto the `-1`-eigenspaces,
  -- which commute with the restrictions of `J` and `J'` and conjugate the restricted operators.
  have key := IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (hA'.restrictEigenspace hJE hJF hA'σ 1) (hA'F.restrictEigenspace_one hσE hσF hA'σ)
    (hK'.restrictEigenspace_sub hA'σ hB'σ 1) (hA.restrictEigenspace hJE hJF hAσ (-1))
    (hAF.restrictEigenspace_neg_one hσE hσF hAσ) (hK.restrictEigenspace_sub hAσ hBσ (-1))
    (g.restrictEigenspaceNeg hg 1) (g'.restrictEigenspaceNeg hg' 1)
    (fun x ↦ Subtype.ext (by simpa using hgJ x)) (fun y ↦ Subtype.ext (by simpa using hg'J y))
    (restrictEigenspace_comp_restrictEigenspaceNeg hA'σ hAσ hg hg' hAg 1)
    (restrictEigenspace_comp_restrictEigenspaceNeg hB'σ hBσ hg hg' hBg 1)
  rw [← key, Module.Ray.detLineSign_map_detLineCongr]

/-- The **determinant sign of the invariant part** of an operator commuting with involutions. Let
`A` be a Fredholm operator intertwining the almost complex structures `J` and `J'`, and `B` an
operator with `B - A` compact, both intertwining the involutions `σE` and `σF`, which commute with
`J` and `J'`. This is the determinant sign (`Module.Ray.detLineSign`) of the canonical orientation
of the restriction `B₊` of `B` to the `1`-eigenspaces, built from the restriction `A₊` of `A`. -/
def IsComplexLinearMap.restrictEigenspaceOneDetLineSign {A B : E →L[ℝ] F}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B) : SignType :=
  ((hA.restrictEigenspace hJE hJF hAσ 1).canonicalDetLineOrientation
    (hAF.restrictEigenspace_one hσE hσF hAσ) (hK.restrictEigenspace_sub hAσ hBσ 1)).detLineSign

theorem IsComplexLinearMap.restrictEigenspaceOneDetLineSign_def {A B : E →L[ℝ] F}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B) :
    hA.restrictEigenspaceOneDetLineSign hσE hσF hJE hJF hAF hK hAσ hBσ =
      ((hA.restrictEigenspace hJE hJF hAσ 1).canonicalDetLineOrientation
        (hAF.restrictEigenspace_one hσE hσF hAσ)
        (hK.restrictEigenspace_sub hAσ hBσ 1)).detLineSign :=
  (rfl)

/-- **Determinant signs on a double cover.** Let `A` and `A'` be Fredholm operators intertwining
the almost complex structures `J` and `J'`, and `B`, `B'` operators with `B - A` and `B' - A'`
compact, all four intertwining the involutions `σE` and `σF`, which commute with `J` and `J'`. Let
`g` and `g'` be isomorphisms commuting with `J` and `J'` and anticommuting with the involutions,
which conjugate `A'` to `A` and `B'` to `B`. Then the determinant sign of the canonical orientation
of `B` is the product of the determinant signs of the invariant parts `B₊` and `B'₊`
(`TauCeti.IsComplexLinearMap.restrictEigenspaceOneDetLineSign`).

This combines the splitting of the sign along the eigenspaces
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`) with the
identification of the `-1`-eigenspace factor of `B` with the `1`-eigenspace factor of `B'`
(`IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_neg_one_eq`). On a
double cover with deck involution `σ`, and `g`, `g'` multiplication by a frame that changes sign
under `σ`, the invariant parts are operators on the base. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul_of_anticomm
    {A B A' B' : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B) (hA' : IsComplexLinearMap J J' (A' : E →ₗ[ℝ] F))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B' - A')) (hA'σ : A'.comp σE = σF.comp A')
    (hB'σ : B'.comp σE = σF.comp B') {g : E ≃L[ℝ] E} {g' : F ≃L[ℝ] F}
    (hg : σE.comp (g : E →L[ℝ] E) = -(g : E →L[ℝ] E).comp σE)
    (hg' : σF.comp (g' : F →L[ℝ] F) = -(g' : F →L[ℝ] F).comp σF)
    (hgJ : ∀ x, g (J x) = J (g x)) (hg'J : ∀ y, g' (J' y) = J' (g' y))
    (hAg : A.comp (g : E →L[ℝ] E) = (g' : F →L[ℝ] F).comp A')
    (hBg : B.comp (g : E →L[ℝ] E) = (g' : F →L[ℝ] F).comp B') :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      hA.restrictEigenspaceOneDetLineSign hσE hσF hJE hJF hAF hK hAσ hBσ *
        hA'.restrictEigenspaceOneDetLineSign hσE hσF hJE hJF hA'F hK' hA'σ hB'σ := by
  rw [hA.restrictEigenspaceOneDetLineSign_def, hA'.restrictEigenspaceOneDetLineSign_def,
    hA.detLineSign_canonicalDetLineOrientation_eq_mul hσE hσF hJE hJF hAF hK hAσ hBσ,
    hA.detLineSign_canonicalDetLineOrientation_restrictEigenspace_neg_one_eq hσE hσF hJE hJF hAF
      hK hAσ hBσ hA' hA'F hK' hA'σ hB'σ hg hg' hgJ hg'J hAg hBg]

/-- An injective operator `P` onto the `1`-eigenspace of `σ`, as an isomorphism onto it (by the
open mapping theorem, as the eigenspace is closed). -/
private noncomputable def equivEigenspaceOne {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [CompleteSpace E₀] {σ : E →L[ℝ] E} {P : E₀ →L[ℝ] E}
    (hP : Function.Injective P)
    (hPr : LinearMap.range (P : E₀ →ₗ[ℝ] E) = eigenspace (σ : End ℝ E) 1) :
    E₀ ≃L[ℝ] eigenspace (σ : End ℝ E) 1 :=
  (P.equivRange hP (ContinuousLinearMap.isClosed_range_of_range_eq hPr)).trans
    (ContinuousLinearEquiv.ofEq _ _ hPr)

-- `equivRange` is the corestriction of `P` to its range and `ofEq` the identity on elements, both
-- by definition.
private theorem coe_equivEigenspaceOne_apply {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [CompleteSpace E₀] {σ : E →L[ℝ] E} {P : E₀ →L[ℝ] E}
    (hP : Function.Injective P)
    (hPr : LinearMap.range (P : E₀ →ₗ[ℝ] E) = eigenspace (σ : End ℝ E) 1) (x : E₀) :
    (equivEigenspaceOne hP hPr x : E) = P x :=
  rfl

/-- The isomorphisms onto the `1`-eigenspaces given by `P` and `Q` conjugate `A₀` to the
restriction of `A`. -/
private theorem comp_restrictEigenspace_one_eq {A : E →L[ℝ] F} (hAσ : A.comp σE = σF.comp A)
    {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] {A₀ : E₀ →L[ℝ] F₀}
    {P : E₀ →L[ℝ] E} {Q : F₀ →L[ℝ] F} (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPr : LinearMap.range (P : E₀ →ₗ[ℝ] E) = eigenspace (σE : End ℝ E) 1)
    (hQr : LinearMap.range (Q : F₀ →ₗ[ℝ] F) = eigenspace (σF : End ℝ F) 1)
    (hAP : A.comp P = Q.comp A₀) :
    ((equivEigenspaceOne hQ hQr).toLinearEquiv : F₀ →ₗ[ℝ] eigenspace (σF : End ℝ F) 1) ∘ₗ
        (A₀ : E₀ →ₗ[ℝ] F₀) =
      (A.restrictEigenspace hAσ 1 : eigenspace (σE : End ℝ E) 1 →ₗ[ℝ]
        eigenspace (σF : End ℝ F) 1) ∘ₗ (equivEigenspaceOne hP hPr).toLinearEquiv :=
  LinearMap.ext fun x ↦ Subtype.ext (by
    simpa [coe_equivEigenspaceOne_apply] using congr($hAP x).symm)

/-- **Kernels on the `1`-eigenspaces through a conjugate operator.** Let `A` intertwine `σE` and
`σF`, and let `P` and `Q` be injective operators onto the `1`-eigenspaces of `σE` and `σF` which
conjugate an operator `A₀` to `A`. Then the kernel of the restriction of `A` to the
`1`-eigenspaces has the dimension of the kernel of `A₀`. -/
theorem _root_.ContinuousLinearMap.finrank_ker_restrictEigenspace_one_eq_of_comp_eq
    {A : E →L[ℝ] F} (hAσ : A.comp σE = σF.comp A) {E₀ F₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [CompleteSpace F₀] {A₀ : E₀ →L[ℝ] F₀} {P : E₀ →L[ℝ] E} {Q : F₀ →L[ℝ] F}
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPr : LinearMap.range (P : E₀ →ₗ[ℝ] E) = eigenspace (σE : End ℝ E) 1)
    (hQr : LinearMap.range (Q : F₀ →ₗ[ℝ] F) = eigenspace (σF : End ℝ F) 1)
    (hAP : A.comp P = Q.comp A₀) :
    finrank ℝ (A.restrictEigenspace hAσ 1).ker = finrank ℝ A₀.ker :=
  (LinearMap.kerEquivOfComp _ _
    (comp_restrictEigenspace_one_eq hAσ hP hQ hPr hQr hAP)).finrank_eq.symm

/-- **Cokernels on the `1`-eigenspaces through a conjugate operator.** Let `A` intertwine `σE` and
`σF`, and let `P` and `Q` be injective operators onto the `1`-eigenspaces of `σE` and `σF` which
conjugate an operator `A₀` to `A`. Then the cokernel of the restriction of `A` to the
`1`-eigenspaces has the dimension of the cokernel of `A₀`. -/
theorem _root_.ContinuousLinearMap.finrank_coker_restrictEigenspace_one_eq_of_comp_eq
    {A : E →L[ℝ] F} (hAσ : A.comp σE = σF.comp A) {E₀ F₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [CompleteSpace F₀] {A₀ : E₀ →L[ℝ] F₀} {P : E₀ →L[ℝ] E} {Q : F₀ →L[ℝ] F}
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPr : LinearMap.range (P : E₀ →ₗ[ℝ] E) = eigenspace (σE : End ℝ E) 1)
    (hQr : LinearMap.range (Q : F₀ →ₗ[ℝ] F) = eigenspace (σF : End ℝ F) 1)
    (hAP : A.comp P = Q.comp A₀) :
    finrank ℝ (eigenspace (σF : End ℝ F) 1 ⧸ (A.restrictEigenspace hAσ 1).range) =
      finrank ℝ (F₀ ⧸ A₀.range) :=
  (LinearMap.cokerEquivOfComp _ _
    (comp_restrictEigenspace_one_eq hAσ hP hQ hPr hQr hAP)).finrank_eq.symm

/-- **The sign on the `1`-eigenspaces as the sign of a conjugate operator.** Let `A` be a Fredholm
operator intertwining the almost complex structures `J` and `J'`, and `B` an operator with `B - A`
compact, both intertwining the involutions `σE` and `σF`, which commute with `J` and `J'`. Let
`A₀` and `B₀` be operators between other spaces with the same properties for almost complex
structures `J₀` and `J₀'`, and let `P` and `Q` be injective maps onto the `1`-eigenspaces of `σE`
and `σF`, commuting with the almost complex structures, which conjugate `A₀` to `A` and `B₀` to
`B`. Then the determinant sign of the canonical orientation of the restriction of `B` to the
`1`-eigenspaces, built from the restriction of `A`, equals that of `B₀`.

On a finite cover with the deck transformation as the involution, the pullbacks of sections and
of forms are such maps, and this identifies the sign on the invariant sections with the sign of
the operator downstairs. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq
    {A B : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B) {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
    {J₀ : AlmostComplexStructure E₀} {J₀' : AlmostComplexStructure F₀} {A₀ B₀ : E₀ →L[ℝ] F₀}
    (hA₀ : IsComplexLinearMap J₀ J₀' (A₀ : E₀ →ₗ[ℝ] F₀)) (hA₀F : A₀.IsFredholm)
    (hK₀ : IsCompactOperator ⇑(B₀ - A₀)) {P : E₀ →L[ℝ] E} {Q : F₀ →L[ℝ] F}
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hPr : LinearMap.range (P : E₀ →ₗ[ℝ] E) = eigenspace (σE : End ℝ E) 1)
    (hQr : LinearMap.range (Q : F₀ →ₗ[ℝ] F) = eigenspace (σF : End ℝ F) 1)
    (hPJ : ∀ x, P (J₀ x) = J (P x))
    (hQJ : ∀ y, Q (J₀' y) = J' (Q y)) (hAP : A.comp P = Q.comp A₀) (hBP : B.comp P = Q.comp B₀) :
    ((hA.restrictEigenspace hJE hJF hAσ 1).canonicalDetLineOrientation
        (hAF.restrictEigenspace_one hσE hσF hAσ)
        (hK.restrictEigenspace_sub hAσ hBσ 1)).detLineSign =
      (hA₀.canonicalDetLineOrientation hA₀F hK₀).detLineSign := by
  -- `P` and `Q` are isomorphisms onto their ranges, the `1`-eigenspaces, which are closed.
  let e₁ := equivEigenspaceOne hP hPr
  let e₂ := equivEigenspaceOne hQ hQr
  have he₁ (x : E₀) : (e₁ x : E) = P x := coe_equivEigenspaceOne_apply hP hPr x
  have he₂ (y : F₀) : (e₂ y : F) = Q y := coe_equivEigenspaceOne_apply hQ hQr y
  have key := IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation hA₀ hA₀F hK₀
    (hA.restrictEigenspace hJE hJF hAσ 1) (hAF.restrictEigenspace_one hσE hσF hAσ)
    (hK.restrictEigenspace_sub hAσ hBσ 1) e₁ e₂
    (fun x ↦ Subtype.ext (by simpa [he₁] using hPJ x))
    (fun y ↦ Subtype.ext (by simpa [he₂] using hQJ y))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (by simpa [he₁, he₂] using congr($hAP x)))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (by simpa [he₁, he₂] using congr($hBP x)))
  rw [← key, Module.Ray.detLineSign_map_detLineCongr]

end Complex

end TauCeti
