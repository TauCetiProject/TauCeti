/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Trivial
public import TauCeti.Examples.AlgebraicGeometry.Modules.LocallyFreeQuotient.Cusp.Spec
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.Examples.AlgebraicGeometry.Scheme.CuspNotSmooth
import TauCeti.Examples.AlgebraicGeometry.Scheme.CuspidalCurveNotNormal
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.RingTheory.KrullDimension.PureDimension

/-!
# Checks: the Nash blowup of the cusp

Let `k` be a field and `X = Spec k[x, y]/(y² − x³)` the cusp, a geometrically reduced curve which is
not smooth over `k`. By `TauCeti.AlgebraicGeometry.isIso_nashBlowupHom_iff`, the projection `ν` of
its Nash blowup is an isomorphism if and only if `Ω_{X/k}` has a locally free quotient of rank `1`.

* Such a quotient exists in characteristic `2` (`dx ↦ 0`, `dy ↦ 1`) and in characteristic `3`
  (`dx ↦ 1`, `dy ↦ 0`). In both cases `ν` is an isomorphism although `X` is not smooth. So the
  characteristic zero hypothesis in Nobile's theorem and the normality in the theorem of Duarte and
  Núñez-Betancourt cannot be dropped.
* In characteristic `0` no such quotient exists, and `ν` is not an isomorphism.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Examples 1 and 2.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti.AlgebraicGeometry
  TauCeti.CuspDifferentialsExample TauCeti.CuspidalCurveExample

universe u

namespace TauCeti.NashBlowupExample

variable (k : Type u) [Field k]

/-- The substitution `x ↦ -x` identifies the cusp `y² − x³ = 0` with the curve `y² + x³ = 0` of
`TauCeti.CuspidalCurveExample`. -/
private noncomputable def cuspRingEquiv : CuspRing k ≃ₐ[k] AdjoinRoot (poly (0 : k) 3) :=
  AdjoinRoot.mapAlgEquiv algEquivAevalNegX _ _ (.of_eq (by simp [cuspPolynomial, poly_def]; ring))

/-- The parametrization of the curve `y² + x³ = 0` by `k[t]`, over `k`. -/
private noncomputable def curveParam : AdjoinRoot (poly (0 : k) 3) →ₐ[k] k[X] where
  toRingHom := param 0 (by decide)
  commutes' c := (param_of 0 _ (C c)).trans C_comp

/-- The cusp is geometrically reduced: its coordinate ring embeds in `k[t]`. -/
private theorem isGeometricallyReduced_cuspRing : Algebra.IsGeometricallyReduced k (CuspRing k) :=
  have : Algebra.IsGeometricallyReduced k k[X] :=
    (Algebra.isGeometricallyReduced_field_iff k _).mpr
      (isReduced_of_injective _ (polyEquivTensor k (AlgebraicClosure k)).symm.injective)
  have : Algebra.IsGeometricallyReduced k (AdjoinRoot (poly (0 : k) 3)) :=
    .of_injective (curveParam k) (param_injective 0 _)
  .of_injective (cuspRingEquiv k).toAlgHom (cuspRingEquiv k).injective

/-- The cusp is a curve. -/
private theorem isPureDimensional_cusp : IsPureDimensional 1 (Spec (.of (CuspRing k))) :=
  have : Module.Finite k[X] (CuspRing k) :=
    (monic_X_pow_sub_C (X ^ 3) two_ne_zero).finite_adjoinRoot
  have h : IsPureDimensional 1 (PrimeSpectrum (CuspRing k)) :=
    (isPureDimensional_primeSpectrum_iff_ringKrullDim_eq.mpr
      (by simp : ringKrullDim k[X] = (1 : ℕ))).of_isIntegral_of_isTorsionFree
      (minimalPrimes.finite_of_isNoetherianRing _)
  h

/-- The projection of the Nash blowup of the cusp is an isomorphism if and only if the differentials
of the cusp have a locally free quotient of rank `1`. -/
theorem isIso_nashBlowupHom_cusp_iff :
    IsIso (nashBlowupHom k (Spec (.of (CuspRing k))) 1) ↔
      HasLocallyFreeQuotientOfDifferentials k (Spec (.of (CuspRing k))) 1 := by
  have := isGeometricallyReduced_cuspRing k
  have : _root_.IsReduced (CuspRing k) := Algebra.isReduced_of_isGeometricallyReduced k
  have : GeometricallyReduced (Spec (.of (CuspRing k)) ↘ Spec (.of k)) :=
    geometricallyReduced_specAlgebraMap k (CuspRing k)
  exact isIso_nashBlowupHom_iff_of_isPureDimensional (isPureDimensional_cusp k)
    (Scheme.Hom.dense_smoothLocus_of_geometricallyReduced _)

variable {k}

/-- **Check.** In characteristic `2` the projection of the Nash blowup of the cusp is an
isomorphism. -/
theorem isIso_nashBlowupHom_cusp_of_two_eq_zero (h2 : (2 : k) = 0) :
    IsIso (nashBlowupHom k (Spec (.of (CuspRing k))) 1) :=
  (isIso_nashBlowupHom_cusp_iff k).mpr
    (hasLocallyFreeQuotientOfDifferentials_cusp_of_two_eq_zero h2)

/-- **Check.** In characteristic `3` the projection of the Nash blowup of the cusp is an
isomorphism. -/
theorem isIso_nashBlowupHom_cusp_of_three_eq_zero (h3 : (3 : k) = 0) :
    IsIso (nashBlowupHom k (Spec (.of (CuspRing k))) 1) :=
  (isIso_nashBlowupHom_cusp_iff k).mpr
    (hasLocallyFreeQuotientOfDifferentials_cusp_of_three_eq_zero h3)

variable (k)

/-- The presentations `k[x, y]/(y² − x³)` and `(k[x])[y]/(y² − x³)` of the cusp ring agree. -/
private noncomputable def mvCuspRingEquiv : CuspNotSmoothExample.CuspRing k ≃ₐ[k] CuspRing k :=
  .ofAlgHom
    (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![cuspX k, cuspY k]) fun a ha ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp [cuspY_sq])
    (AdjoinRoot.liftAlgHom _ (aeval (Ideal.Quotient.mk _ (MvPolynomial.X 0)))
      (Ideal.Quotient.mk _ (MvPolynomial.X 1)) (by
        rw [cuspPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.coe_coe, aeval_X_pow]
        rw [← map_pow, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _))
    (by
      ext
      · simp only [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_of, aeval_X,
          AdjoinRoot.coe_ofAlgHom, Ideal.Quotient.liftₐ_apply]
        exact (Ideal.Quotient.lift_mk _ _ _).trans (by simp [cuspX_def])
      · simp only [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, Ideal.Quotient.liftₐ_apply]
        exact (Ideal.Quotient.lift_mk _ _ _).trans (by simp [cuspY_def]))
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.liftₐ_apply]
      refine (congrArg _ (Ideal.Quotient.lift_mk _ _ _)).trans ?_
      fin_cases i <;> simp [cuspX_def, cuspY_def]))

/-- The cusp is not smooth. -/
theorem not_smooth_cusp : ¬ Smooth (Spec (.of (CuspRing k)) ↘ Spec (.of k)) := fun h ↦ by
  have h' : Algebra.Smooth k (CuspRing k) :=
    RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff (P := @Smooth) |>.mp h)
  exact CuspNotSmoothExample.not_smooth k (.of_equiv (mvCuspRingEquiv k).symm)

/-- **Check.** In characteristic `0` the projection of the Nash blowup of the cusp is not an
isomorphism, by Nobile's theorem. -/
theorem not_isIso_nashBlowupHom_cusp_of_charZero [CharZero k] :
    ¬ IsIso (nashBlowupHom k (Spec (.of (CuspRing k))) 1) := by
  rw [isIso_nashBlowupHom_iff_smooth_of_charZero (isPureDimensional_cusp k)]
  exact not_smooth_cusp k

end TauCeti.NashBlowupExample
