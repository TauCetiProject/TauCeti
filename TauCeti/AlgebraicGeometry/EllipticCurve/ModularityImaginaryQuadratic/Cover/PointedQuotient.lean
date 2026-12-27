/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.RationalPoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Unique
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.IsTrivialOn

/-!
# Pointed quotient maps in the tower of reflection twists

The point `(O, 1)` gives a compatible choice of base point for the Abel–Jacobi maps of the
cyclic covers and their reflection twists. The power maps between covers preserve it, and
the projection from the twist to the twisted elliptic curve sends it to the origin.

We express the image of a point by equivalence of valuations after pullback, as in
`TauCeti.Place.restrict_eq_iff_isEquiv_comap`. On the twists we can test the image using
functions common to a cover and its twist. In particular the twisted elliptic curve's
`x`-coordinate pulls back to a nonzero constant multiple of the original `x`-coordinate.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9) and Lemma 3.2.
-/

public section

open TauCeti
open scoped IntermediateField

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type*} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)
  (hm : (m : F) ≠ 0)
  {L' : Type*} [Field L'] [Algebra W.FunctionField L'] [Algebra F L']
  [IsScalarTower F W.FunctionField L'] {d : ℕ} {z : L'}
  (hgen' : W.FunctionField⟮z⟯ = ⊤)
  (hz : z ^ d = algebraMap W.FunctionField L' (W.coverFunction n R))
  (hdm : d ∣ m)

/-- For `d ∣ m`, the quotient `(P, Y) ↦ (P, Y ^ (m / d))` of cyclic covers sends the
point `(O, 1)` of the upper cover to the point `(O, 1)` of the lower cover. -/
theorem isEquiv_comap_coverOriginPlace_coverQuotient :
    ((coverOriginPlace hgen hy hS hR hnegR hm).valuation.comap
      (coverQuotient hgen' hz hy hS hR hnegR hdm).toRingHom).IsEquiv
        (coverOriginPlace hgen' hz hS hR hnegR
          (ne_zero_of_dvd_ne_zero hm (Nat.cast_dvd_cast hdm))).valuation := by
  let q := coverQuotient hgen' hz hy hS hR hnegR hdm
  let := q.toRingHom.toAlgebra
  have : IsScalarTower F L' L := IsScalarTower.of_algebraMap_eq fun c ↦
    (q.map_algebraMap c).symm
  have := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  have := finiteDimensional_of_pow_eq_coverFunction hgen' hz hS hR hnegR
  have := FiniteDimensional.right W.FunctionField L' L
  let P := coverOriginPlace hgen hy hS hR hnegR hm
  rw [← RingHom.algebraMap_toAlgebra q.toRingHom, ← Place.restrict_eq_iff_isEquiv_comap,
    eq_coverOriginPlace_iff, Place.restrict_restrict, restrict_coverOriginPlace]
  refine ⟨rfl, ?_⟩
  have hv := (Place.restrict_eq_iff_isEquiv_comap F L' P _).mp rfl
  apply hv.lt_one_iff_lt_one.mp
  rw [Valuation.comap_apply, RingHom.algebraMap_toAlgebra]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, q, map_sub, map_one, coverQuotient_apply_gen]
  exact P.valuation.map_pow_sub_one_lt_one (valuation_coverOriginPlace_sub_one_lt ..) _

variable [NeZero m] {M : Type*} [Field M] [Algebra F M] [IsGalois F M] [FiniteDimensional F M]
  {N : ℕ} {ξ : M} (hξ : IsPrimitiveRoot ξ N) (hN : 2 < N)
  (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M))
  {E : Type*} [Field E] [Algebra F E]
  (e : E ≃ₐ[F] coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace)

/-- The quotient between reflection twists preserves the descended point `(O, 1)`, in any
function field models `E` and `E'` of the two twists. -/
theorem isEquiv_comap_coverReflectionTwistOriginPlace_coverTwistQuotient [NeZero d]
    {E' : Type*} [Field E'] [Algebra F E']
    (e' : E' ≃ₐ[F] coverReflectionTwist hgen' hz hS hR hnegR hξ hN htrace) :
    ((coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm).valuation.comap
      (e.symm.toAlgHom.comp ((coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace hgen' hz
        hdm).comp e'.toAlgHom)).toRingHom).IsEquiv
          (coverReflectionTwistOriginPlace hgen' hz hS hR hnegR hξ hN htrace e'
            (ne_zero_of_dvd_ne_zero hm (Nat.cast_dvd_cast hdm))).valuation := by
  let Q := coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace e hm
  let π := coverTwistQuotient hgen hy hS hR hnegR hξ hN htrace hgen' hz hdm
  let q := e.symm.toAlgHom.comp (π.comp e'.toAlgHom)
  let := q.toRingHom.toAlgebra
  have := IsFunctionField.isAlgebraic_of_isFunctionField
    (isFunctionField_of_algEquiv_coverReflectionTwist hgen' hz hS hR hnegR hξ hN htrace e')
    (isFunctionField_of_algEquiv_coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace e)
  rw [← RingHom.algebraMap_toAlgebra q.toRingHom, ← Place.restrict_eq_iff_isEquiv_comap,
    eq_coverReflectionTwistOriginPlace_iff]
  -- On a common function, the twisted pullback is the ordinary pullback tensored with 1.
  intro a x ha
  have hQ := (eq_coverReflectionTwistOriginPlace_iff hgen hy hS hR hnegR hξ hN htrace e hm Q).mp
    rfl (π a) (coverQuotient hgen' hz hy hS hR hnegR hdm x) (by
      refine (coe_kummerTwistQuotient_apply ..).trans ?_
      rw [ha, Algebra.TensorProduct.map_tmul]
      have hπ : kummerQuotient hz hgen'
          (finrank_eq_of_pow_eq_coverFunction hgen' hz hS hR hnegR) hy hdm =
          coverQuotient hgen' hz hy hS hR hnegR hdm :=
        (eq_coverQuotient_iff ..).mpr (kummerQuotient_apply_gen ..)
      simp [hπ])
  have hv := (Place.restrict_eq_iff_isEquiv_comap F E' Q _).mp rfl
  refine hv.le_one_iff_le_one.symm.trans ?_
  rw [Valuation.comap_apply, RingHom.algebraMap_toAlgebra]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, q, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply]
  exact hQ.trans (isEquiv_comap_coverOriginPlace_coverQuotient hgen hy hS hR hnegR hm
    hgen' hz hdm).le_one_iff_le_one

/-- The projection of the reflection twist to the quadratic twist of the elliptic curve
sends the descended point `(O, 1)` to the origin. -/
theorem isEquiv_comap_coverReflectionTwistOriginPlace_coverTwistBase {t : F}
    (ht : algebraMap F M t = ξ + ξ⁻¹)
    (e : E ≃ₐ[F] coverReflectionTwist hgen hy hS hR hnegR hξ hN ⟨t, ht⟩) :
    ((coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN ⟨t, ht⟩ e hm).valuation.comap
      (e.symm.toAlgHom.comp
        (coverTwistBase hgen hy hS hR hnegR hξ hN ⟨t, ht⟩ ht)).toRingHom).IsEquiv
          (Place.infinity (W.quadraticTwistOf t 1)).valuation := by
  let P := coverOriginPlace hgen hy hS hR hnegR hm
  let Q := coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN ⟨t, ht⟩ e hm
  let π := coverTwistBase hgen hy hS hR hnegR hξ hN ⟨t, ht⟩ ht
  have hD : t ^ 2 - 4 ≠ 0 := fun h ↦ hξ.add_inv_sq_sub_four_ne_zero hN
    (by simpa [ht, map_ofNat] using congr(algebraMap F M $h))
  -- The original coordinate has a pole at the chosen place of the cover.
  have := finiteDimensional_of_pow_eq_coverFunction hgen hy hS hR hnegR
  have hpole : 1 < P.valuation (algebraMap W.FunctionField L W.genericX) := by
    have hv := (Place.restrict_eq_iff_isEquiv_comap F W.FunctionField P _).mp
      (restrict_coverOriginPlace hgen hy hS hR hnegR hm)
    apply hv.one_lt_iff_one_lt.mpr
    rw [Place.valuation_infinity, genericX_eq_algebraMap]
    exact one_lt_infinityPlace_X W
  -- The twisted coordinate is common to the two models up to a constant factor.
  have hQ := (eq_coverReflectionTwistOriginPlace_iff hgen hy hS hR hnegR hξ hN ⟨t, ht⟩ e hm Q).mp
    rfl (π (genericX (W.quadraticTwistOf t 1)))
      (algebraMap F L (t ^ 2 - 4) * algebraMap W.FunctionField L W.genericX) (by
        refine (coe_coverTwistBase_genericX ..).trans ?_
        rw [Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul])
  rw [map_mul, P.isTrivialOn.eq_one _ hD, one_mul] at hQ
  rw [Place.valuation_infinity]
  apply isEquiv_infinityPlace_of_one_lt
  rw [← genericX_eq_algebraMap, Valuation.comap_apply]
  simpa [π, Q] using lt_of_not_ge (mt hQ.mp hpole.not_ge)

end WeierstrassCurve.Affine
