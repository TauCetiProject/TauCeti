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
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential.Scalar
-- Proof-only: a formally real field has characteristic zero.
import Mathlib.Algebra.Ring.Semireal.Basic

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

* `WeierstrassCurve.intEndRingEquiv`: for an elliptic curve over a formally real field, the
  ring equivalence `ℤ ≃+* Hom E E`.

## Main results

* `WeierstrassCurve.mem_range_intCast_of_endDifferentialRingHom_mem_range`: an endomorphism whose
  differential scalar lies in a formally real field is an integer.
* `WeierstrassCurve.intCastRingHom_bijective_of_isFormallyReal`: the endomorphisms of an elliptic
  curve over a formally real field are the integers.
* `WeierstrassCurve.intCast_intEndRingEquiv_symm_apply`: an endomorphism `f` is multiplication by
  the integer `W.intEndRingEquiv.symm f`.
* `WeierstrassCurve.differentialScalar_eq_intCast_intEndRingEquiv_symm`: the differential scalar of
  an endomorphism is the integer `W.intEndRingEquiv.symm f`, read in the field.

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

/-- **The endomorphism ring of an elliptic curve over a formally real field is `ℤ`**: the
canonical ring map `ℤ → Hom E E` is a ring equivalence. -/
noncomputable def intEndRingEquiv {K : Type*} [Field K] [IsFormallyReal K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ℤ ≃+* Hom W.toAffine W.toAffine :=
  RingEquiv.ofBijective (Int.castRingHom (Hom W.toAffine W.toAffine))
    (intCastRingHom_bijective_of_isFormallyReal W)

/-- An endomorphism `f` is multiplication by the integer `W.intEndRingEquiv.symm f`. -/
@[simp]
theorem intCast_intEndRingEquiv_symm_apply {K : Type*} [Field K] [IsFormallyReal K]
    (W : WeierstrassCurve K) [W.IsElliptic] (f : Hom W.toAffine W.toAffine) :
    ((W.intEndRingEquiv.symm f : ℤ) : Hom W.toAffine W.toAffine) = f := by
  simpa using W.intEndRingEquiv.apply_symm_apply f

/-- The differential scalar is the integer `W.intEndRingEquiv.symm f`, read in the field. -/
theorem differentialScalar_eq_intCast_intEndRingEquiv_symm {K : Type*} [Field K]
    [IsFormallyReal K] (W : WeierstrassCurve K) [W.IsElliptic]
    (f : Hom W.toAffine W.toAffine) :
    f.differentialScalar = ((W.intEndRingEquiv.symm f : ℤ) : K) := by
  exact (WeierstrassCurve.Affine.differentialScalar_eq_intCast_iff W.toAffine f
    (W.intEndRingEquiv.symm f : ℤ)).mpr (W.intCast_intEndRingEquiv_symm_apply f).symm

end WeierstrassCurve

end
