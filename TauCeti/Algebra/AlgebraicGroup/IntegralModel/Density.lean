/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Density
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Kaehler
import TauCeti.Algebra.AlgebraicGroup.Tangent.FirstOrderPoint
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.SmoothSection

/-!
# Density of the integral points of a smooth group

Let `R` be a henselian local domain with fraction field `K`, for instance the ring of integers of a
nonarchimedean local field, and let `G` be a smooth affine group over `R` with connected generic
fibre. If `R` is not a field, the group `G(R)` is Zariski dense in the generic fibre `G_K`. No
completeness or separatedness of `R` is needed, and the residue field is arbitrary.

The closure of `G(R)` is a closed subgroup of `G_K`. Its Lie algebra contains every tangent vector
`d` at the identity: after scaling, the first-order point `1 + c d` over `R ⧸ (c²)` lifts to a point
of `G(R)`, for every `c` in the maximal ideal. So the closure is all of `G_K`.

## Main results

* `TauCeti.IntegralModel.vanishingIdeal_integralPoints_eq_bot`: a function on `G_K` that vanishes on
  `G(R)` is zero.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §18, for the density of rational points.
* The Stacks Project, Tag 07M7, for the lifting of sections of smooth algebras along henselian
  pairs (R. Elkik, *Solutions d'équations à coefficients dans un anneau hensélien*, Ann. Sci. ENS 6
  (1973)).
-/

public section

open IsLocalRing TauCeti WithConv
open scoped nonZeroDivisors TensorProduct

namespace TauCeti.IntegralModel

/-- Let `G = Spec H` be a smooth affine group over a henselian local domain `R` which is not a
field. A tangent vector `D` at the identity of `G` kills every function `h` that vanishes on `G(R)`:
otherwise lift the first-order point `1 + c D` over `R ⧸ (c²)` to `G(R)`, for `c = ϖ D(h)` with a
nonzero nonunit `ϖ`. -/
private theorem derivation_eq_zero_of_forall_eq_zero {R H : Type*} [CommRing R] [IsDomain R]
    [HenselianLocalRing R] [CommRing H] [HopfAlgebra R H] [Algebra.Smooth R H] (hR : ¬ IsField R)
    (D : Derivation R H (Bialgebra.CounitAlgebra R H R)) {h : H} (hh : ∀ y : H →ₐ[R] R, y h = 0) :
    Bialgebra.CounitAlgebra.algEquivSelf R H R (D h) = 0 := by
  by_contra hne
  obtain ⟨ϖ, hϖ, hϖ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt IsLocalRing.isField_iff_maximalIdeal_eq.mpr hR)
  set a := Bialgebra.CounitAlgebra.algEquivSelf R H R (D h) with ha
  let I := Ideal.span {(ϖ * a) ^ 2}
  have : HenselianRing R I := Ideal.henselianRing_of_le (I := maximalIdeal R) <|
    (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.pow_mem_of_mem _ (Ideal.mul_mem_right _ _ hϖ) 2 two_pos)
  have hc : Ideal.Quotient.mk I (ϖ * a) * Ideal.Quotient.mk I (ϖ * a) = 0 := by
    rw [← map_mul, ← pow_two]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨y, hy⟩ := HenselianRing.comp_surjective I
    (Derivation.firstOrderPoint _ hc (D.mapValue (Ideal.Quotient.mkₐ R I))).ofConv
  have h0 : Coalgebra.counit (R := R) h = 0 := hh (Bialgebra.counitAlgHom R H)
  have h1 : Ideal.Quotient.mk I (ϖ * a * a) = 0 := by
    have := DFunLike.congr_fun hy h
    rw [AlgHom.comp_apply, hh y, Derivation.firstOrderPoint_apply, Derivation.mapValue_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_map, ← ha, h0] at this
    simpa using this.symm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  refine (mem_maximalIdeal _).mp hϖ (.of_mul_eq_one r ?_)
  have : ϖ * a ^ 2 ≠ 0 := mul_ne_zero hϖ0 (pow_ne_zero 2 hne)
  exact mul_left_cancel₀ this (by linear_combination hr)

/-- **The integral points are Zariski dense in the generic fibre.** Let `R` be a henselian local
domain which is not a field, with fraction field `K`, and let `G` be a smooth affine group over `R`
with connected generic fibre. A function on the generic fibre `G_K` that vanishes at the points of
`G(R)` is zero. The hypothesis that `R` is not a field cannot be omitted, since the rational points
of a group over a finite field are finite in number. -/
theorem vanishingIdeal_integralPoints_eq_bot {R K H : Type*} [CommRing R] [HenselianLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing H] [HopfAlgebra R H]
    (hR : ¬ IsField R) [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))] :
    HopfIdeal.vanishingIdeal (integralPoints R K H) = ⊥ := by
  refine HopfIdeal.eq_bot_of_lieSubalgebra_eq_top (H := _root_.CommHopfAlgCat.of K (K ⊗[R] H))
    (.of_connectedSpace K _) _ (eq_top_iff.mpr fun d _ ↦ ?_)
  refine (HopfIdeal.mem_lieSubalgebra_iff _ d).mpr fun x hx ↦ ?_
  replace hx := (HopfIdeal.mem_vanishingIdeal _ x).mp hx
  have hK := IsFractionRing.injective R K
  have := hK.isDomain (algebraMap R K)
  have := HopfAlgebra.projective_cotangentSpace_of_projective_kaehlerDifferential R H
  -- Clear denominators in `x` and in `d`.
  obtain ⟨⟨h, a⟩, ha⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K H 1) x
  replace ha : algebraMap R K a • x = 1 ⊗ₜ h := by simpa [Submonoid.smul_def] using ha
  let e := (Derivation.cotangentDualBaseChangeEquiv R K H).trans
    (Derivation.cotangentLinearEquiv (B := K))
  obtain ⟨z, rfl⟩ := e.surjective d
  obtain ⟨⟨D, b⟩, hb⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K
    (Module.Dual R (Bialgebra.CotangentSpace R H)) 1) z
  replace hb : algebraMap R K b • z = 1 ⊗ₜ D := by simpa [Submonoid.smul_def] using hb
  have hpt (y : H →ₐ[R] R) : y h = 0 := hK <| by
    have h1 := hx ⟨_, pointsBaseChange_mem_integralPoints (K := K) (toConv y)⟩
    have h2 := congrArg (AlgHom.pointsBaseChange (k := R) (A := H) K (toConv y)).ofConv ha
    rw [map_smul, h1, smul_zero] at h2
    simpa using h2.symm
  have hD :=
    derivation_eq_zero_of_forall_eq_zero hR (Derivation.cotangentLinearEquiv (B := R) D) hpt
  rw [Derivation.algEquivSelf_cotangentLinearEquiv_apply] at hD
  have h3 : Bialgebra.CounitAlgebra.algEquivSelf K _ K (e (1 ⊗ₜ D) (1 ⊗ₜ h)) = 0 := by
    rw [LinearEquiv.trans_apply,
      Derivation.algEquivSelf_cotangentLinearEquiv_cotangentDualBaseChangeEquiv_tmul_apply, hD,
      map_zero, mul_zero]
  have ha0 : algebraMap R K a ≠ 0 := by simp
  have hb0 : algebraMap R K b ≠ 0 := by simp
  rw [← hb, ← ha, e.map_smul, Derivation.map_smul, map_smul, smul_eq_zero_iff_right ha0,
    smul_apply, map_smul, smul_eq_zero_iff_right hb0] at h3
  exact (Bialgebra.CounitAlgebra.algEquivSelf K _ K).injective (h3.trans (map_zero _).symm)

end TauCeti.IntegralModel
