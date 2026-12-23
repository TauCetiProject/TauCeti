/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.DifferentialScalar
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication

/-!
# Endomorphisms over `ℚ` are multiplication by integers

The differential scalar of a morphism and its elementary compatibilities live in
`Isogeny/InvariantDifferential.lean`; its compatibility with the endomorphism ring, base change,
integer multiplication and integrality lives in `Isogeny/Hom/DifferentialScalar.lean`. In
particular the differential scalar `c` of an endomorphism `f` of an elliptic curve is integral over
`ℤ`: the dual isogeny gives the characteristic polynomial `f² = t f - deg f` with integer
coefficients, where `t` is the trace (`TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree`).

Over `ℚ`, an integral rational number is an integer, so `f` is multiplication by that integer: the
canonical ring map `ℤ → Hom W W` is bijective. This includes elliptic curves with geometric
complex multiplication; geometric endomorphisms defined only over an extension need not be
rational integers.

## Main definitions

* `WeierstrassCurve.Affine.intEndRingEquiv`: for an elliptic curve over `ℚ`, the ring equivalence
  `ℤ ≃+* Hom W W`.

## Main results

* `WeierstrassCurve.Affine.differentialScalar_exists_intCast`: the differential scalar of an
  endomorphism over `ℚ` is a rational integer.
* `WeierstrassCurve.Affine.existsUnique_eq_intCast`: over `ℚ`, every endomorphism is
  multiplication by a unique integer.
* `WeierstrassCurve.Affine.intCastRingHom_bijective`: the canonical ring map `ℤ → Hom W W` is
  bijective for an elliptic curve over `ℚ`.
* `WeierstrassCurve.Affine.differentialScalar_eq_intEndRingEquiv_symm`: the inverse of
  `intEndRingEquiv` is the differential scalar, read as an integer.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.2–III.4.3, III.5,
  III.6.2 and III.9.
-/

public section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

/-! ### Integrality of endomorphisms and the rational endomorphism ring -/

/-- **The differential scalar of an endomorphism over `ℚ` is a rational integer**. -/
theorem _root_.WeierstrassCurve.Affine.differentialScalar_exists_intCast
    (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] (f : Hom W W) :
    ∃ n : ℤ, (n : ℚ) = f.differentialScalar := by
  have hint := W.isIntegral_differentialScalar f
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨n, by simpa using hn⟩

/-- **Every endomorphism of an elliptic curve over `ℚ` is multiplication by a unique integer**. -/
theorem _root_.WeierstrassCurve.Affine.existsUnique_eq_intCast
    (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] (f : Hom W W) :
    ∃! n : ℤ, f = (n : Hom W W) := by
  obtain ⟨n, hn⟩ := W.differentialScalar_exists_intCast f
  have hf : f = (n : Hom W W) := (W.differentialScalar_eq_intCast_iff f n).mp hn.symm
  refine ⟨n, hf, fun m hm => ?_⟩
  exact Int.cast_inj.mp (hm.symm.trans hf)

/-- **The canonical ring map `ℤ → Hom W W` is bijective for an elliptic curve over `ℚ`**. -/
theorem _root_.WeierstrassCurve.Affine.intCastRingHom_bijective
    (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] :
    Function.Bijective (Int.castRingHom (Hom W W)) := by
  refine ⟨fun m n h => Int.cast_injective h, fun f => ?_⟩
  obtain ⟨n, hn, -⟩ := W.existsUnique_eq_intCast f
  exact ⟨n, hn.symm⟩

/-- **The endomorphism ring of an elliptic curve over `ℚ` is `ℤ`**: the canonical ring map
`ℤ → Hom W W` is a ring equivalence. -/
noncomputable def _root_.WeierstrassCurve.Affine.intEndRingEquiv
    (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] :
    ℤ ≃+* Hom W W :=
  RingEquiv.ofBijective (Int.castRingHom (Hom W W)) W.intCastRingHom_bijective

/-- The inverse of `intEndRingEquiv` is the differential scalar, read as an integer. -/
theorem _root_.WeierstrassCurve.Affine.differentialScalar_eq_intEndRingEquiv_symm
    (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] (f : Hom W W) :
    f.differentialScalar = (((W.intEndRingEquiv).symm f : ℤ) : ℚ) := by
  have h : (((W.intEndRingEquiv).symm f : ℤ) : Hom W W) = f := by
    simpa using (W.intEndRingEquiv).apply_symm_apply f
  have h' := congrArg (differentialScalar : Hom W W → ℚ) h
  rw [W.differentialScalar_intCast] at h'
  exact h'.symm

/-! ### Examples and checks -/

section Examples

open TauCeti.CurveX3SubX

variable (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]

example : (0 : Hom W W).differentialScalar = 0 := by simp

example : (1 : Hom W W).differentialScalar = 1 := by
  rw [Hom.one_def, WeierstrassCurve.Affine.differentialScalar_id]

example : ((-2 : ℤ) : Hom W W).differentialScalar = -2 := by
  rw [W.differentialScalar_intCast]
  norm_num

example : ((-2 : ℤ) : Hom W W).degree = 4 := by
  rw [W.degree_intCast]
  norm_num

/-- The Gaussian integer `i` on `y² = x³ + a₄x` pulls the invariant differential back by `i`. -/
private theorem differentialScalar_gaussianIntCMAction_sqrtd {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine K) [W.IsShortNF] [W.IsElliptic]
    (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1) :
    (W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd : Hom W W).differentialScalar = i := by
  have h : (W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd).pullbackDifferential
      (invariantDifferential W) = i • invariantDifferential W := by
    simpa using WeierstrassCurve.pullbackDifferential_gaussianIntCMAction_invariantDifferential
      W ha₆ hi Zsqrtd.sqrtd
  exact (differentialScalar_eq_of_pullbackDifferential_eq_smul h).symm

private abbrev QI := QuadraticAlgebra ℚ (-1) 0

/-- Over `ℚ(i)`, the Gaussian endomorphism of `y² = x³ - x` has differential scalar `i`. -/
example :
    ((CurveX3SubX.curve QI).toAffine.gaussianIntCMAction (by simp)
        (QuadraticAlgebra.omega : QI)
        QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero Zsqrtd.sqrtd :
      Hom (CurveX3SubX.curve QI).toAffine (CurveX3SubX.curve QI).toAffine).differentialScalar =
      (QuadraticAlgebra.omega : QI) :=
  differentialScalar_gaussianIntCMAction_sqrtd _ (by simp)
    QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero

/-- Over `ℚ(i)`, the Gaussian endomorphism of `y² = x³ - x` is not multiplication by an
integer. -/
example :
    ((CurveX3SubX.curve QI).toAffine.gaussianIntCMAction (by simp)
        (QuadraticAlgebra.omega : QI)
        QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero Zsqrtd.sqrtd :
      Hom (CurveX3SubX.curve QI).toAffine (CurveX3SubX.curve QI).toAffine) ∉
      Set.range (Int.cast :
        ℤ → Hom (CurveX3SubX.curve QI).toAffine (CurveX3SubX.curve QI).toAffine) := by
  rintro ⟨n, hn⟩
  have hscalar := congrArg (differentialScalar :
    Hom (CurveX3SubX.curve QI).toAffine (CurveX3SubX.curve QI).toAffine → QI) hn
  rw [differentialScalar_gaussianIntCMAction_sqrtd _ (by simp)
      QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero,
    (CurveX3SubX.curve QI).toAffine.differentialScalar_intCast] at hscalar
  exact QuadraticAlgebra.omega_notMem_range_intCast (R := ℚ) (-1) 0 ⟨n, hscalar⟩

/-- The base change of `y² = x³ - x` to `ℚ(i)`. -/
private abbrev curveQI := ((CurveX3SubX.curve ℚ).map (algebraMap ℚ QI)).toAffine

/-- The Gaussian endomorphism of `y² = x³ - x` over `ℚ(i)` is not the base change of an
endomorphism over `ℚ`. -/
example :
    ¬ ∃ f : Hom (CurveX3SubX.curve ℚ).toAffine (CurveX3SubX.curve ℚ).toAffine,
      f.map (algebraMap ℚ QI) =
        (curveQI.gaussianIntCMAction (by simp [curveQI]) (QuadraticAlgebra.omega : QI)
          QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero Zsqrtd.sqrtd :
            Hom curveQI curveQI) := by
  rintro ⟨f, hf⟩
  have hscalar := congrArg (differentialScalar : Hom curveQI curveQI → QI) hf
  rw [differentialScalar_map, differentialScalar_gaussianIntCMAction_sqrtd _ (by simp [curveQI])
    QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero] at hscalar
  obtain ⟨m, hm⟩ := differentialScalar_exists_intCast _ f
  apply QuadraticAlgebra.omega_notMem_range_intCast (R := ℚ) (-1) 0
  refine ⟨m, ?_⟩
  simpa [← hm] using hscalar

/-- `y² = x³ - x` has geometric complex multiplication, but every endomorphism defined over `ℚ`
is an integer. -/
example :
    (CurveX3SubX.curve ℚ).HasGeometricCM ∧
      Function.Bijective (Int.castRingHom (Hom (CurveX3SubX.curve ℚ).toAffine
        (CurveX3SubX.curve ℚ).toAffine)) := by
  constructor
  · exact (CurveX3SubX.curve ℚ).hasGeometricCM_of_a₆_eq_zero (CurveX3SubX.curve_a₆ ℚ)
  · exact intCastRingHom_bijective _

end Examples

end TauCeti.Isogeny.Hom

end
