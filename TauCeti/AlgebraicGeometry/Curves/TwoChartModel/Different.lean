/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Different
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Cohomology
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Divisor
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.FiniteMap
public import TauCeti.FieldTheory.FunctionField.Different.Tower
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv

/-!
# The Cartier ramification divisor and trace-dual different on two-chart models

Let `F' / F` be a finite separable extension of algebraic function fields over a field `k`, and let
`X = twoChartModel hF hx` and `X' = twoChartModel hF' hx'` be regular proper models of `F` and
`F'` built from arbitrary nonzero transcendental functions `x ∈ F` and `x' ∈ F'`. The inclusion
`F →ₐ[k] F'` induces a finite dominant `k`-morphism
`homOfAlgHom hF hF' hx hx' hxt hx't (IsScalarTower.toAlgHom k F F') : X' ⟶ X`, which agrees with the
glued chart morphism `twoChartModel.map` whenever `algebraMap F F' x = x'`.

Transporting `Place.differentExponent` across the function-field identifications
`twoChartModel.functionFieldEquiv` shows that for any dominant `k`-morphism `f : X' ⟶ X`
compatible with `F → F'` on the separable-residue branch (and in particular automatically for
`homOfAlgHom` whenever `k` is a perfect field, and hence for `twoChartModel.map` via
`map_eq_homOfAlgHom`), the Cartier ramification
divisor of `f` corresponds under `twoChartModel.equivDivisor` to the trace-dual different divisor
`Divisor.different k F' hF` (`equivDivisor_toWeilDivisor_ramificationCartierDivisor_homOfAlgHom`),
and the subscheme rank `dim_k Γ(R_f, 𝒪_{R_f})` of its ramification locus equals `deg Diff(F'/F)`
(`finrank_ramificationIdealSheaf_homOfAlgHom_eq_degree_different`).

## Main results

* `twoChartModel.mono_cotangentMap_of_eq`: monicity of `cotangentMap k f` from function-field
  compatibility with a separable extension `F' / F`.
* `twoChartModel.equivDivisor_toWeilDivisor_ramificationCartierDivisor_of_functionFieldMap`:
  `twoChartModel.equivDivisor hx't (ramificationCartierDivisor k f).toWeilDivisor =
    Divisor.different k F' hF` on models with invertible differentials and separable residue
  extensions.
* `twoChartModel.equivDivisor_toWeilDivisor_ramificationCartierDivisor_homOfAlgHom`: specialization
  to `homOfAlgHom`.
* `twoChartModel.finrank_ramificationIdealSheaf_homOfAlgHom_eq_degree_different`:
  `dim_k Γ(R_f, 𝒪_{R_f}) = deg Diff(F'/F)`.
* `twoChartModel.equivDivisor_toWeilDivisor_ramificationCartierDivisor_homOfAlgHom_of_perfectField`
  and `finrank_ramificationIdealSheaf_homOfAlgHom_eq_degree_different_of_perfectField`:
  automatic versions over a perfect base field `k`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F F' : Type u} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  (hF : IsFunctionField k F) (hF' : IsFunctionField k F') {x : F} (hx : x ≠ 0) {x' : F'}
  (hx' : x' ≠ 0)

section Extension

variable [Algebra F F']

private theorem isSeparable_residueField_toPlace_of_functionFieldMap
    [IsScalarTower k F F']
    {hxt : Transcendental k x} {hx't : Transcendental k x'}
    [Algebra (twoChartModel hF hx).functionField (twoChartModel hF' hx').functionField]
    [IsScalarTower k (twoChartModel hF hx).functionField (twoChartModel hF' hx').functionField]
    (f : twoChartModel hF' hx' ⟶ twoChartModel hF hx) [IsDominant f]
    (halg : ∀ a : (twoChartModel hF hx).functionField,
      algebraMap (twoChartModel hF hx).functionField
        (twoChartModel hF' hx').functionField a = f.functionFieldMap a)
    (hfmap : ∀ z : F,
      functionFieldEquiv hx't (f.functionFieldMap ((functionFieldEquiv hxt).symm z)) =
        algebraMap F F' z) :
    haveI : FiniteDimensional F F' := hF.finiteDimensional_of_isFunctionField hF'
    haveI := isCurveOver (hF := hF) (hx := hx) hxt
    haveI := isCurveOver (hF := hF') (hx := hx') hx't
    haveI : FiniteDimensional (twoChartModel hF hx).functionField
        (twoChartModel hF' hx').functionField :=
      (Scheme.IsCurveOver.isFunctionField (k := k)).finiteDimensional_of_isFunctionField
        (Scheme.IsCurveOver.isFunctionField (k := k))
    haveI : Algebra.IsIntegral (twoChartModel hF hx).functionField
        (twoChartModel hF' hx').functionField := Algebra.IsIntegral.of_finite _ _
    (∀ P' : Place k F', Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField) →
    ∀ p : CodimensionOnePoint (twoChartModel hF' hx'),
      Algebra.IsSeparable
        (((twoChartModel hF' hx').toPlace (k := k) (p : _)).restrict k
          (twoChartModel hF hx).functionField).ResidueField
        ((twoChartModel hF' hx').toPlace (k := k) (p : _)).ResidueField := fun hsep p ↦ by
  have := hF.finiteDimensional_of_isFunctionField hF'
  let P' := (twoChartModel hF' hx').toPlace (k := k) (p : _)
  have : Algebra.IsIntegral (twoChartModel hF hx).functionField
      (twoChartModel hF' hx').functionField := by
    have := isCurveOver (hF := hF) (hx := hx) hxt
    have := isCurveOver (hF := hF') (hx := hx') hx't
    have : FiniteDimensional (twoChartModel hF hx).functionField
        (twoChartModel hF' hx').functionField :=
      (Scheme.IsCurveOver.isFunctionField (k := k)).finiteDimensional_of_isFunctionField
        (Scheme.IsCurveOver.isFunctionField (k := k))
    exact Algebra.IsIntegral.of_finite _ _
  have hsepP' : Algebra.IsSeparable ((P'.map (functionFieldEquiv hx't)).restrict k F).ResidueField
      (P'.map (functionFieldEquiv hx't)).ResidueField := by
    rw [← equivPlace_apply hx't p]
    exact hsep (equivPlace hx't p)
  exact (Place.isSeparable_residueField_map (functionFieldEquiv hx't)
    (functionFieldEquiv hxt).toRingEquiv
    (fun a ↦ by
      rw [halg a]
      exact functionFieldEquiv_algebraMap_eq hF hF' hx hx' f hfmap a)
    P').mp hsepP'

variable [Algebra.IsSeparable F F']

/-- Monicity of `cotangentMap k f` for any dominant `k`-morphism of two-chart models realizing a
separable extension `F' / F` on function fields when `Ω_{X/k}` and `Ω_{X'/k}` are invertible. -/
theorem mono_cotangentMap_of_eq {hxt : Transcendental k x} {hx't : Transcendental k x'}
    [SheafOfModules.isInvertible (twoChartModel hF hx)
      ((twoChartModel hF hx).relativeDifferentials k)]
    [SheafOfModules.isInvertible (twoChartModel hF' hx')
      ((twoChartModel hF' hx').relativeDifferentials k)]
    (f : twoChartModel hF' hx' ⟶ twoChartModel hF hx) [f.IsOver (Spec (.of k))] [IsDominant f]
    (hfmap : ∀ z : F,
      functionFieldEquiv hx't (f.functionFieldMap ((functionFieldEquiv hxt).symm z)) =
        algebraMap F F' z) :
    Mono (cotangentMap k f) :=
  let _ : Algebra (twoChartModel hF hx).functionField (twoChartModel hF' hx').functionField :=
    f.functionFieldMap.hom.toAlgebra
  have := isSeparable_functionFieldMap_of_eq hF hF' hx hx' f hfmap
  _root_.TauCeti.AlgebraicGeometry.mono_cotangentMap_of_functionFieldMap k f (fun _ ↦ rfl)

variable [IsScalarTower k F F']

/-- **Cartier ramification divisor equals the trace-dual different on two-chart models** on the
separable-residue branch, for any dominant `k`-morphism `f : X' ⟶ X` realizing `F →ₐ[k] F'` on
function fields when `Ω_{X/k}` and `Ω_{X'/k}` are invertible. -/
theorem equivDivisor_toWeilDivisor_ramificationCartierDivisor_of_functionFieldMap
    (hxt : Transcendental k x) (hx't : Transcendental k x')
    [SheafOfModules.isInvertible (twoChartModel hF hx)
      ((twoChartModel hF hx).relativeDifferentials k)]
    [SheafOfModules.isInvertible (twoChartModel hF' hx')
      ((twoChartModel hF' hx').relativeDifferentials k)]
    (f : twoChartModel hF' hx' ⟶ twoChartModel hF hx)
    [f.IsOver (Spec (.of k))] [IsDominant f]
    (hfmap : ∀ z : F,
      functionFieldEquiv hx't (f.functionFieldMap ((functionFieldEquiv hxt).symm z)) =
        algebraMap F F' z) :
    haveI : FiniteDimensional F F' := hF.finiteDimensional_of_isFunctionField hF'
    (∀ P' : Place k F', Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField) →
    haveI := isCurveOver (hF := hF) (hx := hx) hxt
    haveI := isCurveOver (hF := hF') (hx := hx') hx't
    haveI : Mono (cotangentMap k f) := mono_cotangentMap_of_eq hF hF' hx hx' f hfmap
    equivDivisor hx't (ramificationCartierDivisor k f).toWeilDivisor =
      Divisor.different k F' hF := fun hsep ↦ by
  have := isCurveOver (hF := hF) (hx := hx) hxt
  have := isCurveOver (hF := hF') (hx := hx') hx't
  have := hF.finiteDimensional_of_isFunctionField hF'
  let _ : Algebra (twoChartModel hF hx).functionField (twoChartModel hF' hx').functionField :=
    f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower k (twoChartModel hF hx).functionField
      (twoChartModel hF' hx').functionField :=
    .of_algebraMap_eq fun c ↦ (f.functionFieldMap_algebraMap k c).symm
  have := finiteDimensional_functionFieldMap_of_eq hF hF' hx hx' f hfmap
  have := isSeparable_functionFieldMap_of_eq hF hF' hx hx' f hfmap
  have : Mono (cotangentMap k f) := mono_cotangentMap_of_eq hF hF' hx hx' f hfmap
  rw [equivDivisor_eq_trans hx't, AddEquiv.trans_apply,
    equivFunctionFieldDivisor_toWeilDivisor_ramificationCartierDivisor k f (fun _ ↦ rfl)
      (isSeparable_residueField_toPlace_of_functionFieldMap hF hF' hx hx' f
        (fun _ ↦ rfl) hfmap hsep),
    Divisor.domCongr_mapEquiv_different (Scheme.IsCurveOver.isFunctionField (k := k)) hF
      (functionFieldEquiv hxt) (functionFieldEquiv hx't)
      (fun a ↦ functionFieldEquiv_algebraMap_eq hF hF' hx hx' f hfmap a)]

/-- **Subscheme rank of the ramification locus equals the degree of the trace-dual different** on
two-chart models on the separable-residue branch, for any dominant `k`-morphism `f : X' ⟶ X`
realizing `F →ₐ[k] F'` on function fields when `Ω_{X/k}` and `Ω_{X'/k}` are invertible. -/
theorem finrank_ramificationIdealSheaf_of_functionFieldMap_eq_degree_different
    (hxt : Transcendental k x) (hx't : Transcendental k x')
    [SheafOfModules.isInvertible (twoChartModel hF hx)
      ((twoChartModel hF hx).relativeDifferentials k)]
    [SheafOfModules.isInvertible (twoChartModel hF' hx')
      ((twoChartModel hF' hx').relativeDifferentials k)]
    (f : twoChartModel hF' hx' ⟶ twoChartModel hF hx)
    [f.IsOver (Spec (.of k))] [IsDominant f]
    (hfmap : ∀ z : F,
      functionFieldEquiv hx't (f.functionFieldMap ((functionFieldEquiv hxt).symm z)) =
        algebraMap F F' z) :
    haveI : FiniteDimensional F F' := hF.finiteDimensional_of_isFunctionField hF'
    (∀ P' : Place k F', Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField) →
    haveI := isCurveOver (hF := hF) (hx := hx) hxt
    haveI := isCurveOver (hF := hF') (hx := hx') hx't
    haveI : (cokernel (cotangentMap k f)).IsFiniteType := by infer_instance
    (((ramificationIdealSheaf k f).subschemeι ≫
          twoChartModel hF' hx' ↘ Spec (.of k)).finrank default : ℤ) =
      Divisor.degree (Divisor.different k F' hF) := fun hsep ↦ by
  have := isCurveOver (hF := hF) (hx := hx) hxt
  have := isCurveOver (hF := hF') (hx := hx') hx't
  have := hF.finiteDimensional_of_isFunctionField hF'
  have : Mono (cotangentMap k f) := mono_cotangentMap_of_eq hF hF' hx hx' f hfmap
  rw [finrank_ramificationIdealSheaf_eq_relativeDegree k f, ← degree_equivDivisor hx't,
    equivDivisor_toWeilDivisor_ramificationCartierDivisor_of_functionFieldMap
      hF hF' hx hx' hxt hx't f hfmap hsep]

/-- **Cartier ramification divisor equals the trace-dual different on smooth two-chart models**
on the separable-residue branch, for `f = homOfAlgHom hF hF' hx hx' hxt hx't (toAlgHom k F F')`. -/
theorem equivDivisor_toWeilDivisor_ramificationCartierDivisor_homOfAlgHom
    (hxt : Transcendental k x) (hx't : Transcendental k x')
    [Smooth (twoChartModel hF hx ↘ Spec (.of k))]
    [Smooth (twoChartModel hF' hx' ↘ Spec (.of k))] :
    haveI : FiniteDimensional F F' := hF.finiteDimensional_of_isFunctionField hF'
    (∀ P' : Place k F', Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField) →
    haveI := isInvertible_relativeDifferentials (hF := hF) (hx := hx) hxt
    haveI := isInvertible_relativeDifferentials (hF := hF') (hx := hx') hx't
    haveI : Mono (cotangentMap k (homOfAlgHom hF hF' hx hx' hxt hx't
        (IsScalarTower.toAlgHom k F F'))) :=
      mono_cotangentMap_of_eq hF hF' hx hx' _
        (fun z ↦ functionFieldEquiv_functionFieldMap_homOfAlgHom hF hF' hx hx'
          (IsScalarTower.toAlgHom k F F') z)
    equivDivisor hx't (ramificationCartierDivisor k
        (homOfAlgHom hF hF' hx hx' hxt hx't (IsScalarTower.toAlgHom k F F'))).toWeilDivisor =
      Divisor.different k F' hF := fun hsep ↦
  have := isInvertible_relativeDifferentials (hF := hF) (hx := hx) hxt
  have := isInvertible_relativeDifferentials (hF := hF') (hx := hx') hx't
  equivDivisor_toWeilDivisor_ramificationCartierDivisor_of_functionFieldMap hF hF' hx hx' hxt hx't _
    (fun z ↦ functionFieldEquiv_functionFieldMap_homOfAlgHom hF hF' hx hx'
      (IsScalarTower.toAlgHom k F F') z)
    hsep

/-- **Subscheme rank of the ramification locus equals the degree of the trace-dual different** on
smooth two-chart models on the separable-residue branch, for `f = homOfAlgHom`. -/
theorem finrank_ramificationIdealSheaf_homOfAlgHom_eq_degree_different
    (hxt : Transcendental k x) (hx't : Transcendental k x')
    [Smooth (twoChartModel hF hx ↘ Spec (.of k))]
    [Smooth (twoChartModel hF' hx' ↘ Spec (.of k))] :
    haveI : FiniteDimensional F F' := hF.finiteDimensional_of_isFunctionField hF'
    (∀ P' : Place k F', Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField) →
    haveI := isCurveOver (hF := hF) (hx := hx) hxt
    haveI := isCurveOver (hF := hF') (hx := hx') hx't
    haveI : (cokernel (cotangentMap k (homOfAlgHom hF hF' hx hx' hxt hx't
        (IsScalarTower.toAlgHom k F F')))).IsFiniteType := by infer_instance
    (((ramificationIdealSheaf k (homOfAlgHom hF hF' hx hx' hxt hx't
        (IsScalarTower.toAlgHom k F F'))).subschemeι ≫
          twoChartModel hF' hx' ↘ Spec (.of k)).finrank default : ℤ) =
      Divisor.degree (Divisor.different k F' hF) := fun hsep ↦
  have := isInvertible_relativeDifferentials (hF := hF) (hx := hx) hxt
  have := isInvertible_relativeDifferentials (hF := hF') (hx := hx') hx't
  finrank_ramificationIdealSheaf_of_functionFieldMap_eq_degree_different hF hF' hx hx' hxt hx't _
    (fun z ↦ functionFieldEquiv_functionFieldMap_homOfAlgHom hF hF' hx hx'
      (IsScalarTower.toAlgHom k F F') z)
    hsep

section PerfectField

variable [PerfectField k]

/-- Over a perfect field `k`, for any finite separable extension `F' / F` of function fields, the
Weil divisor of `ramificationCartierDivisor k (homOfAlgHom ...)` matches
`Divisor.different k F' hF`. -/
theorem equivDivisor_toWeilDivisor_ramificationCartierDivisor_homOfAlgHom_of_perfectField
    (hxt : Transcendental k x) (hx't : Transcendental k x') :
    haveI := smoothOfRelativeDimension_one_of_perfectField (hF := hF) (hx := hx) hxt
    haveI := smoothOfRelativeDimension_one_of_perfectField (hF := hF') (hx := hx') hx't
    haveI := _root_.TauCeti.AlgebraicGeometry.isInvertible_relativeDifferentials
      (X := twoChartModel hF hx) k
    haveI := _root_.TauCeti.AlgebraicGeometry.isInvertible_relativeDifferentials
      (X := twoChartModel hF' hx') k
    haveI : Mono (cotangentMap k (homOfAlgHom hF hF' hx hx' hxt hx't
        (IsScalarTower.toAlgHom k F F'))) :=
      mono_cotangentMap_of_eq hF hF' hx hx' _
        (fun z ↦ functionFieldEquiv_functionFieldMap_homOfAlgHom hF hF' hx hx'
          (IsScalarTower.toAlgHom k F F') z)
    haveI : FiniteDimensional F F' := hF.finiteDimensional_of_isFunctionField hF'
    equivDivisor hx't (ramificationCartierDivisor k
        (homOfAlgHom hF hF' hx hx' hxt hx't (IsScalarTower.toAlgHom k F F'))).toWeilDivisor =
      Divisor.different k F' hF :=
  have := smoothOfRelativeDimension_one_of_perfectField (hF := hF) (hx := hx) hxt
  have := smoothOfRelativeDimension_one_of_perfectField (hF := hF') (hx := hx') hx't
  have := _root_.TauCeti.AlgebraicGeometry.isInvertible_relativeDifferentials
    (X := twoChartModel hF hx) k
  have := _root_.TauCeti.AlgebraicGeometry.isInvertible_relativeDifferentials
    (X := twoChartModel hF' hx') k
  have := hF.finiteDimensional_of_isFunctionField hF'
  equivDivisor_toWeilDivisor_ramificationCartierDivisor_of_functionFieldMap hF hF' hx hx' hxt hx't _
    (fun z ↦ functionFieldEquiv_functionFieldMap_homOfAlgHom hF hF' hx hx'
      (IsScalarTower.toAlgHom k F F') z)
    (Place.isSeparable_residueField_restrict_of_perfectField hF)

/-- Over a perfect field `k`, `dim_k Γ(R_f, 𝒪_{R_f}) = deg Diff(F'/F)` for `f = homOfAlgHom`. -/
theorem finrank_ramificationIdealSheaf_homOfAlgHom_eq_degree_different_of_perfectField
    (hxt : Transcendental k x) (hx't : Transcendental k x') :
    haveI := isCurveOver (hF := hF) (hx := hx) hxt
    haveI := isCurveOver (hF := hF') (hx := hx') hx't
    haveI : (cokernel (cotangentMap k (homOfAlgHom hF hF' hx hx' hxt hx't
        (IsScalarTower.toAlgHom k F F')))).IsFiniteType := by infer_instance
    haveI : FiniteDimensional F F' := hF.finiteDimensional_of_isFunctionField hF'
    (((ramificationIdealSheaf k (homOfAlgHom hF hF' hx hx' hxt hx't
        (IsScalarTower.toAlgHom k F F'))).subschemeι ≫
          twoChartModel hF' hx' ↘ Spec (.of k)).finrank default : ℤ) =
      Divisor.degree (Divisor.different k F' hF) :=
  have := smoothOfRelativeDimension_one_of_perfectField (hF := hF) (hx := hx) hxt
  have := smoothOfRelativeDimension_one_of_perfectField (hF := hF') (hx := hx') hx't
  have := _root_.TauCeti.AlgebraicGeometry.isInvertible_relativeDifferentials
    (X := twoChartModel hF hx) k
  have := _root_.TauCeti.AlgebraicGeometry.isInvertible_relativeDifferentials
    (X := twoChartModel hF' hx') k
  have := hF.finiteDimensional_of_isFunctionField hF'
  finrank_ramificationIdealSheaf_of_functionFieldMap_eq_degree_different hF hF' hx hx' hxt hx't _
    (fun z ↦ functionFieldEquiv_functionFieldMap_homOfAlgHom hF hF' hx hx'
      (IsScalarTower.toAlgHom k F F') z)
    (Place.isSeparable_residueField_restrict_of_perfectField hF)

end PerfectField

end Extension

end TauCeti.AlgebraicGeometry.twoChartModel

end
