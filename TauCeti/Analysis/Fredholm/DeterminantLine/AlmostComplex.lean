/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.DeterminantLine.Complex
public import TauCeti.Geometry.Symplectic.Complex.Module.DetLine
public import TauCeti.LinearAlgebra.Determinant.Sign

/-!
# Canonical orientations for complex structures without complex norms

A real Cauchy–Riemann operator `D = D₀ + K` on Sobolev sections of a complex vector bundle is the
sum of an operator `D₀` commuting with multiplication by `i` and a compact operator `K`. The
canonical orientation of its determinant line `det (ker D) ⊗ (det (coker D))^*` is the complex
orientation of `D₀` transported along the segment `D₀ + t K`, `0 ≤ t ≤ 1`, of Fredholm operators.
For complex Banach spaces this is `ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation`.
On Sobolev spaces the natural complex structures are pointwise multiplication by `i`, which are
continuous almost complex structures of the real Banach spaces but need not be isometries of the
chosen norms, so the spaces carry no complex norm. This file constructs the canonical orientation
in that setting, for an operator `A` intertwining almost complex structures `J` and `J'`
(`TauCeti.IsComplexLinearMap`), whose determinant line carries the complex orientation
`TauCeti.IsComplexLinearMap.complexDetLineOrientation`.

* **The canonical orientation.** For a Fredholm operator `A` intertwining `J` and `J'` and an
  operator `B` with `B - A` compact, the operators `A + t (B - A)` are Fredholm, and
  `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation` is the complex orientation of `A`
  transported along them (`TauCeti.detLineOrientationTransport`) to the determinant line of `B`.
* **The sign along invertible segments.** If every `A + t (B - A)`, `0 ≤ t ≤ 1`, is bijective,
  then the canonical orientation is the orientation given by bijectivity, so its sign
  (`Module.Ray.detLineSign`) is `1`
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective`):
  transport along invertible operators from a complex-linear operator carries its complex
  orientation to the orientation given by invertibility
  (`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine`).

## Main definitions

* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`: the canonical orientation of the
  determinant line of a compact perturbation `B` of `A`.

## Main results

* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective`: the
  canonical orientation has sign `1` along an invertible segment.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1 and Appendix A.2 (orientations of determinant
  lines through the complex-linear part).
-/

public section

noncomputable section

open Set Module

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F} {A B : E →L[ℝ] F}

/-- The **canonical orientation** of the determinant line of an operator `B` which differs by a
compact operator from a Fredholm operator `A` intertwining almost complex structures `J` and `J'`:
the complex orientation of `A` (`TauCeti.IsComplexLinearMap.complexDetLineOrientation`)
transported along the segment of Fredholm operators `A + t (B - A)`, `0 ≤ t ≤ 1`
(`TauCeti.detLineOrientationTransport`). For complex Banach spaces this is the construction of
`ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation`. -/
def IsComplexLinearMap.canonicalDetLineOrientation (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A)) :
    Module.Ray ℝ (B : E →ₗ[ℝ] F).detLine :=
  have := hAF.finite_ker
  have := hAF.finite_coker
  Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [one_smul, add_sub_cancel]))
    (detLineOrientationTransport (T := fun t : ℝ ↦ A + t • (B - A)) 0 1
      (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ hAF.add_of_isCompactOperator (by simpa using hK.smul t))
      (Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [zero_smul, add_zero]))
        hA.complexDetLineOrientation))

/-- The defining formula of `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`: the complex
orientation of `A`, carried to the determinant line of `A + 0 (B - A)`, transported along
`t ↦ A + t (B - A)` from `0` to `1`, and carried from `A + 1 (B - A)` to `B`. -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_def
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) [FiniteDimensional ℝ (LinearMap.ker (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (A : E →ₗ[ℝ] F))] :
    hA.canonicalDetLineOrientation hAF hK =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [one_smul, add_sub_cancel]))
        (detLineOrientationTransport (T := fun t : ℝ ↦ A + t • (B - A)) 0 1
          (Continuous.continuousOn (by fun_prop))
          (fun t _ ↦ hAF.add_of_isCompactOperator (by simpa using hK.smul t))
          (Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [zero_smul, add_zero]))
            hA.complexDetLineOrientation)) := by
  rw [canonicalDetLineOrientation]

/-- **The canonical orientation along an invertible segment.** If every operator
`A + t (B - A)`, `0 ≤ t ≤ 1`, is bijective, the canonical orientation of the determinant line of
`B` is the orientation given by bijectivity, so its sign is `1`: transport along invertible
operators carries the complex orientation of `A` to the orientation given by invertibility. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective ⇑(A + t • (B - A))) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign = 1 := by
  have := hAF.finite_ker
  have := hAF.finite_coker
  have hinv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : (A + t • (B - A)).IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.2
      ⟨hAF.add_of_isCompactOperator (by simpa using hK.smul t),
        hb t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)⟩
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  -- The complex orientation of `A` is that of a complex positive element `z`.
  obtain ⟨z, hz, hz0⟩ := hA.exists_isComplexPositiveDetLine
  have hf : hA.toComplexLinearMap.restrictScalars ℝ =
      ((A + (0 : ℝ) • (B - A) : E →L[ℝ] F) : E →ₗ[ℝ] F) := by
    rw [hA.restrictScalars_toComplexLinearMap, zero_smul, add_zero]
  have htr := detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine
    (T := fun t : ℝ ↦ A + t • (B - A)) (Continuous.continuousOn (by fun_prop)) hinv hf
    ((hA.isComplexPositiveDetLine_iff z).1 hz)
  have hb₁ : Function.Bijective ⇑B := by
    simpa using (hinv 1 right_mem_uIcc).bijective
  rw [canonicalDetLineOrientation_def, hA.complexDetLineOrientation_eq hz hz0,
    Module.Ray.map_apply]
  -- `htr` transports the same orientation, with `A` read as the real map underlying the
  -- complex-linear map of `hA`; the two readings agree by definition.
  refine (congrArg (fun o ↦ (Module.Ray.map (LinearMap.detLineCongrOfEq
    (by rw [one_smul, add_sub_cancel])) o).detLineSign) htr).trans ?_
  rw [Module.Ray.map_apply, Module.Ray.detLineSign_rayOfNeZero hb₁,
    LinearMap.detLineEquivOfBijective_detLineCongrOfEq, LinearEquiv.apply_symm_apply, sign_one]

end TauCeti
