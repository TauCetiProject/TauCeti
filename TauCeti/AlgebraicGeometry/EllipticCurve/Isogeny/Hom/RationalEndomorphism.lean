/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Differential
public import Mathlib.Algebra.Ring.IsFormallyReal
-- Proof-only: anti-self-dual endomorphisms square to minus their degree.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Integrality
import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.Algebra.Ring.Semireal
import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential.Scalar
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
-- Proof-only: a formally real field has characteristic zero.
import Mathlib.Algebra.Ring.Semireal.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Endomorphisms of elliptic curves over formally real fields

Let `W` be an elliptic curve over a field `K` and `f` an endomorphism of `W`, acting on the
invariant differential by the scalar `[f] ∈ K` (`WeierstrassCurve.endDifferentialRingHom`). If
`[f]` lies in a formally real field `F ⊆ K`, then `f` is multiplication by an integer. Indeed
`u = f - f̂` is anti-self-dual, so `u² = -deg u`, and `[u] = 2[f] - t` lies in `F`, where `t` is the
trace of `f`. In a formally real field `[u]² + deg u = 0` forces `deg u = 0`, so `f` is self-dual,
hence an integer (`TauCeti.Isogeny.Hom.dual_eq_self_iff`).

Thus every endomorphism defined over a formally real field, such as `ℚ`, `ℝ` or a totally real
number field, is multiplication by a unique integer, including for curves with geometric complex
multiplication (`WeierstrassCurve.intCastRingHom_bijective_of_isFormallyReal`). Read the other way,
the differential scalar of a geometric endomorphism which is not an integer never lies in a
formally real field. Informally, this is why a CM field is not contained in a totally real field;
that statement about fields is not formalised here.

## Main definitions

* `WeierstrassCurve.intEndRingEquiv`: for an elliptic curve over `ℚ`, the ring equivalence
  `ℤ ≃+* Hom E E`.

## Main results

* `WeierstrassCurve.mem_range_intCast_of_endDifferentialRingHom_mem_range`: an endomorphism whose
  differential scalar lies in a formally real field is an integer.
* `WeierstrassCurve.intCastRingHom_bijective_of_isFormallyReal`: the endomorphisms of an elliptic
  curve over a formally real field are the integers.
* `WeierstrassCurve.differentialScalar_exists_intCast`: the differential scalar of an
  endomorphism over `ℚ` is a rational integer.
* `WeierstrassCurve.differentialScalar_eq_intEndRingEquiv_symm`: the inverse of
  `intEndRingEquiv` is the differential scalar, read as an integer.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.5 and III.6.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.1.1.
-/

public section

open TauCeti.Isogeny

namespace WeierstrassCurve

/-- **An endomorphism whose differential scalar lies in a formally real field is an integer.** If
the scalar `[f]` by which an endomorphism `f` of an elliptic curve over `K` acts on the invariant
differential lies in the image of a formally real field `F`, then `f` is multiplication by an
integer. -/
theorem mem_range_intCast_of_endDifferentialRingHom_mem_range {F K : Type*} [Field F] [Field K]
    [Algebra F K] [IsFormallyReal F] (W : WeierstrassCurve K) [W.IsElliptic]
    {f : Hom W.toAffine W.toAffine} (hf : endDifferentialRingHom W f ∈ Set.range (algebraMap F K)) :
    f ∈ Set.range ((↑) : ℤ → Hom W.toAffine W.toAffine) := by
  obtain ⟨a, ha⟩ := hf
  set t := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1 with ht
  -- `u = f - f̂` is anti-self-dual, with scalar `[u] = 2a - t ∈ F`
  have hu := Hom.mul_self_eq_neg_degree_of_dual_eq_neg (x := f - f.dual)
    (by rw [Hom.dual_sub, Hom.dual_dual, neg_sub])
  have hsu : endDifferentialRingHom W (f - f.dual) = algebraMap F K (2 * a - t) := by
    rw [Hom.dual_eq_polar_smul_one_sub f, ← ht]
    simp only [map_sub, map_mul, map_ofNat, map_intCast, ha, zsmul_eq_mul, mul_one]
    ring
  have hK := congrArg (endDifferentialRingHom W) hu
  rw [map_mul, hsu] at hK
  -- so `[u]² + deg u = 0` in `F`, which forces `deg u = 0`
  have hF : (2 * a - t) * (2 * a - t) + ((f - f.dual).degree : F) = 0 :=
    (algebraMap F K).injective (by simpa [eq_neg_iff_add_eq_zero] using hK)
  have hdeg : ((f - f.dual).degree : F) = 0 := by
    simpa only [IsFormallyReal.eq_zero_of_mul_self_add (IsSumSq.natCast _) hF, zero_mul,
      zero_add] using hF
  have hself := sub_eq_zero.mp ((Hom.degree_eq_zero_iff _).mp (Nat.cast_eq_zero.mp hdeg))
  exact Hom.dual_eq_self_iff.mp hself.symm

/-- **The endomorphisms of an elliptic curve over a formally real field are the integers**: every
endomorphism defined over a formally real field such as `ℚ`, `ℝ` or a totally real number field is
multiplication by a unique integer. This includes curves with geometric complex
multiplication. -/
theorem intCastRingHom_bijective_of_isFormallyReal {K : Type*} [Field K] [IsFormallyReal K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Function.Bijective (Int.castRingHom (Hom W.toAffine W.toAffine)) :=
  ⟨Int.cast_injective, fun f ↦ by
    simpa only [Set.mem_range, eq_intCast] using
      mem_range_intCast_of_endDifferentialRingHom_mem_range (F := K) W (f := f) ⟨_, rfl⟩⟩

/-- **The differential scalar of an endomorphism over `ℚ` is a rational integer**. -/
theorem differentialScalar_exists_intCast (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (f : Hom E.toAffine E.toAffine) :
    ∃ n : ℤ, (n : ℚ) = f.differentialScalar := by
  have hint : IsIntegral ℤ f.differentialScalar := by
    rw [← endDifferentialRingHom_apply]
    exact isIntegral_endDifferentialRingHom E f
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨n, by simpa using hn⟩

/-- **The endomorphism ring of an elliptic curve over `ℚ` is `ℤ`**: the canonical ring map
`ℤ → Hom E E` is a ring equivalence. -/
noncomputable def intEndRingEquiv (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ℤ ≃+* Hom E.toAffine E.toAffine :=
  RingEquiv.ofBijective (Int.castRingHom (Hom E.toAffine E.toAffine))
    (intCastRingHom_bijective_of_isFormallyReal E)

/-- The inverse of `intEndRingEquiv` is the differential scalar, read as an integer. -/
theorem differentialScalar_eq_intEndRingEquiv_symm (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (f : Hom E.toAffine E.toAffine) :
    f.differentialScalar = (((E.intEndRingEquiv).symm f : ℤ) : ℚ) := by
  have h : (((E.intEndRingEquiv).symm f : ℤ) : Hom E.toAffine E.toAffine) = f := by
    simpa using (E.intEndRingEquiv).apply_symm_apply f
  have h' := congrArg (fun g : Hom E.toAffine E.toAffine ↦ g.differentialScalar) h
  have hcast : TauCeti.Isogeny.Hom.differentialScalar
        ((E.intEndRingEquiv.symm f : ℤ) : Hom E.toAffine E.toAffine) =
      ((E.intEndRingEquiv.symm f : ℤ) : ℚ) := by
    rw [← endDifferentialRingHom_apply]
    exact map_intCast (endDifferentialRingHom E) ((E.intEndRingEquiv.symm f : ℤ))
  exact h'.symm.trans hcast

end WeierstrassCurve

namespace TauCeti.Isogeny.Hom

/-! ### Examples and checks -/

section Examples

open TauCeti.CurveX3SubX

variable (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]

example : (0 : Hom W W).differentialScalar = 0 := by simp

example : (1 : Hom W W).differentialScalar = 1 := by
  rw [Hom.one_def]
  symm
  refine Hom.differentialScalar_eq_of_pullbackDifferential_eq_smul (c := 1) ?_
  rw [Hom.pullbackDifferential_id, LinearMap.id_apply, one_smul]

example : ((-2 : ℤ) : Hom W W).differentialScalar = -2 := by
  rw [W.differentialScalar_intCast]
  norm_num

example : ((-2 : ℤ) : Hom W W).degree = 4 := by
  rw [W.degree_intCast]
  norm_num

private abbrev QI := QuadraticAlgebra ℚ (-1) 0

/-- Over `ℚ(i)`, the Gaussian endomorphism of `y² = x³ - x` has differential scalar `i`. -/
example :
    ((CurveX3SubX.curve QI).toAffine.gaussianIntCMAction (by simp)
        (QuadraticAlgebra.omega : QI)
        QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero Zsqrtd.sqrtd :
      Hom (CurveX3SubX.curve QI).toAffine (CurveX3SubX.curve QI).toAffine).differentialScalar =
      (QuadraticAlgebra.omega : QI) :=
  (CurveX3SubX.curve QI).toAffine.differentialScalar_gaussianIntCMAction_sqrtd (by simp)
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
  rw [(CurveX3SubX.curve QI).toAffine.differentialScalar_gaussianIntCMAction_sqrtd (by simp)
      QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero,
    (CurveX3SubX.curve QI).toAffine.differentialScalar_intCast] at hscalar
  exact QuadraticAlgebra.omega_notMem_range_algebraMap (R := ℚ) (-1) 0
    ⟨(n : ℚ), by simpa using hscalar⟩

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
  rw [differentialScalar_map,
    curveQI.differentialScalar_gaussianIntCMAction_sqrtd (by simp [curveQI])
      QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero] at hscalar
  obtain ⟨m, hm⟩ := WeierstrassCurve.differentialScalar_exists_intCast (CurveX3SubX.curve ℚ) f
  apply QuadraticAlgebra.omega_notMem_range_algebraMap (R := ℚ) (-1) 0
  refine ⟨(m : ℚ), ?_⟩
  simpa [← hm] using hscalar

/-- `y² = x³ - x` has geometric complex multiplication, but every endomorphism defined over `ℚ`
is an integer. -/
example :
    (CurveX3SubX.curve ℚ).HasGeometricCM ∧
      Function.Bijective (Int.castRingHom (Hom (CurveX3SubX.curve ℚ).toAffine
        (CurveX3SubX.curve ℚ).toAffine)) := by
  constructor
  · exact (CurveX3SubX.curve ℚ).hasGeometricCM_of_a₆_eq_zero (CurveX3SubX.curve_a₆ ℚ)
  · exact WeierstrassCurve.intCastRingHom_bijective_of_isFormallyReal _

end Examples

end TauCeti.Isogeny.Hom

end
