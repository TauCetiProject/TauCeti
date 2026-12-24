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
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.RingTheory.KrullDimension.PureDimension
import Mathlib.Algebra.Polynomial.Expand

/-!
# Checks: the Nash blowup of the cusp

Let `k` be a field and `X = Spec k[x, y]/(y² − x³)` the cusp, a geometrically reduced curve which is
not smooth over `k`. By `TauCeti.AlgebraicGeometry.isIso_nashBlowupHom_iff`, the projection `ν` of
its Nash blowup is an isomorphism if and only if `Ω_{X/k}` has a locally free quotient of rank `1`.

* In characteristic `2` such a quotient exists (`dx ↦ 0`, `dy ↦ 1`), and so it does in characteristic
  `3` (`dx ↦ 1`, `dy ↦ 0`). In both cases `ν` is an isomorphism although `X` is not smooth. So the
  characteristic zero hypothesis in Nobile's theorem and the normality in the theorem of Duarte and
  Núñez-Betancourt cannot be dropped.
* In characteristic `0` no such quotient exists, and `ν` is not an isomorphism.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Examples 1 and 2.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti.AlgebraicGeometry
  TauCeti.CuspDifferentialsExample

universe u

namespace TauCeti.NashBlowupExample

variable (k : Type u) [Field k]

/-- The parametrization `x ↦ t²`, `y ↦ t³` of the cusp. -/
private noncomputable def cuspParam : CuspRing k →ₐ[k] k[X] :=
  AdjoinRoot.liftAlgHom _ (expand k 2) (X ^ 3) (by
    simp only [cuspPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C]
    simp
    ring)

private theorem cuspParam_of (r : k[X]) : cuspParam k (AdjoinRoot.of _ r) = expand k 2 r :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

private theorem cuspParam_root : cuspParam k (AdjoinRoot.root _) = X ^ 3 := by
  simp [cuspParam]

/-- Every element of the cusp ring is `r₀(x) + r₁(x) y`. -/
private theorem exists_eq_add_mul_root (a : CuspRing k) :
    ∃ r₀ r₁ : k[X], a = AdjoinRoot.of _ r₀ + AdjoinRoot.of _ r₁ * AdjoinRoot.root _ := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  have hm : (cuspPolynomial k).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hd : (g %ₘ cuspPolynomial k).degree ≤ 1 := by
    have h := degree_modByMonic_lt g hm
    rw [degree_X_pow_sub_C two_pos] at h
    exact Order.le_of_lt_succ h
  refine ⟨(g %ₘ cuspPolynomial k).coeff 0, (g %ₘ cuspPolynomial k).coeff 1, ?_⟩
  rw [← AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk _ g), AdjoinRoot.modByMonicHom_mk]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hd]
  simp [add_comm]

/-- The parametrization is injective: `r₀(t²)` and `r₁(t²) t³` have no monomial in common. -/
private theorem cuspParam_injective : Function.Injective (cuspParam k) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨r₀, r₁, rfl⟩ := exists_eq_add_mul_root k a
  rw [map_add, map_mul, cuspParam_of, cuspParam_of, cuspParam_root] at ha
  have h₀ : r₀ = 0 := by
    ext n
    have h := congrArg (fun f ↦ f.coeff (2 * n)) ha
    simp only [coeff_add, coeff_mul_X_pow', coeff_expand two_pos, coeff_zero] at h
    have h2 (h3 : 3 ≤ 2 * n) : ¬ 2 ∣ 2 * n - 3 := by omega
    split_ifs at h <;> simp_all
  have h₁ : r₁ = 0 := by
    rw [h₀, map_zero, zero_add] at ha
    exact (expand_eq_zero two_pos).mp ((monic_X_pow 3).mul_left_eq_zero_iff.mp ha)
  simp [h₀, h₁]

/-- The cusp is geometrically reduced: its coordinate ring embeds in `k[t]`. -/
private theorem isGeometricallyReduced_cuspRing : Algebra.IsGeometricallyReduced k (CuspRing k) :=
  have : Algebra.IsGeometricallyReduced k k[X] :=
    (Algebra.isGeometricallyReduced_field_iff k _).mpr
      (isReduced_of_injective _ (polyEquivTensor k (AlgebraicClosure k)).symm.injective)
  .of_injective (cuspParam k) (cuspParam_injective k)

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
  have := isGeometricallyReduced_cuspRing k
  have : _root_.IsReduced (CuspRing k) := Algebra.isReduced_of_isGeometricallyReduced k
  rw [isIso_nashBlowupHom_iff_smooth_of_charZero (isPureDimensional_cusp k)]
  exact not_smooth_cusp k

end TauCeti.NashBlowupExample
