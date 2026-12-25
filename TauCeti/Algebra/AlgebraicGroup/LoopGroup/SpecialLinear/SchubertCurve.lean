/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.SpecialLinear.Basic
public import TauCeti.CategoryTheory.CosetPresheaf
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.DoubleCoset
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# The rank-one Schubert curve of the split group `SL₂`

Let `A` be a commutative algebra over a commutative ring `k`, and let `LG` be the loop group
`R ↦ SL₂((A ⊗[k] R)⸨X⸩)` with positive loop group `L⁺G : R ↦ SL₂((A ⊗[k] R)⟦X⟧)`
(`TauCeti.SpecialLinear.loopGroup`). This file constructs the morphism from the affine line to
the presheaf `LG / L⁺G` of cosets that sends `a` to the class of the lower root element
`!![1, 0; X⁻¹ a, 1]`.

The curve sends `0` to the base point. If `A` is faithfully flat over `k`, for example a nonzero
algebra over a field, then the point with parameter `a ∈ R` lies in the `L⁺G(R)`-orbit of the
translation `diag(X, X⁻¹)` exactly when `a` is a unit: the preimage of this orbit is the
multiplicative group. In particular, over a field every nonzero parameter gives a point of the
orbit. The curve is defined for all commutative `k`-algebras `R`, so it commutes with every
extension of the coefficients.

The orbit statement rests on a computation in `SL₂` of Laurent series over an arbitrary
commutative ring `S`: the lower root element `!![1, 0; X⁻¹ a, 1]` lies in the double coset of
`diag(X, X⁻¹)` for `SL₂(S⟦X⟧)` exactly when `a` is a unit of `S`. This is the special case
`ϖ = X` of `Matrix.SpecialLinearGroup.transvection_mem_doubleCoset_diag2nUnit_iff`, since `X` and
`a` are coprime in `S⟦X⟧` exactly when `a` is a unit.

The affine line is the forgetful functor of commutative `k`-algebras, and `LG / L⁺G` is the
presheaf of cosets, before sheafification.

## Main definitions

* `TauCeti.SpecialLinear.schubertCurve`: the curve `a ↦ !![1, 0; X⁻¹ a, 1] L⁺G` in `LG / L⁺G`.

## Main results

* `Matrix.SpecialLinearGroup.transvection_hahnSeriesSingle_mem_doubleCoset_diag2nUnit_unitX_iff`:
  the lower root element `!![1, 0; X⁻¹ a, 1]` lies in the double coset of `diag(X, X⁻¹)` exactly
  when `a` is a unit.
* `TauCeti.SpecialLinear.schubertCurve_app_zero`: the value at `0` is the base point.
* `TauCeti.SpecialLinear.schubertCurve_app_mem_orbit_iff`: a point of the curve lies in the orbit
  of the translation exactly when its parameter is a unit.

## References

* M. Kisin and R. Zhou, *Independence of `ℓ` for Frobenius conjugacy classes attached to abelian
  varieties*, proof of Proposition 5.2.3, Case 1. There the group is `Res_{K/F_q((t))} SL₂` for a
  finite separable extension `K` of `F_q((t))` with uniformizer `u`, and the curve is
  `a ↦ u₋(u⁻¹ a)`; here `K = A⸨X⸩` and `u = X`.
-/

public section

open CategoryTheory Matrix LaurentSeries TensorProduct DoubleCoset
open TauCeti.CategoryTheory (cosetPresheaf)
open TauCeti.LaurentSeries (unitX)

universe u w

namespace Matrix.SpecialLinearGroup

/-- **The lower root element `!![1, 0; X⁻¹ a, 1]` lies in the double coset of `diag(X, X⁻¹)` for
`SL₂(S⟦X⟧)` exactly when `a` is a unit**, for every commutative ring `S`. -/
theorem transvection_hahnSeriesSingle_mem_doubleCoset_diag2nUnit_unitX_iff {S : Type*} [CommRing S]
    {a : S} :
    transvection (one_ne_zero' (Fin 2)) (HahnSeries.single (-1) a : S⸨X⸩) ∈
      doubleCoset (diag2nUnit (zero_ne_one' (Fin 2)) unitX)
        (map (n := Fin 2) (HahnSeries.ofPowerSeries ℤ S)).range
        (map (n := Fin 2) (HahnSeries.ofPowerSeries ℤ S)).range ↔ IsUnit a := by
  have ha : (HahnSeries.single (-1) a : S⸨X⸩) =
      ↑(unitX⁻¹ : S⸨X⸩ˣ) * HahnSeries.ofPowerSeries ℤ S (PowerSeries.C a) := by
    rw [TauCeti.LaurentSeries.val_inv_unitX, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
      HahnSeries.single_mul_single]
    simp
  rw [ha, transvection_mem_doubleCoset_diag2nUnit_iff _ HahnSeries.ofPowerSeries_injective
    (ϖ := PowerSeries.X) (by rw [TauCeti.LaurentSeries.val_unitX, HahnSeries.ofPowerSeries_X])]
  simp

end Matrix.SpecialLinearGroup

namespace TauCeti.SpecialLinear

variable {k : Type u} [CommRing k] {A : Type w} [CommRing A] [Algebra k A]

variable (A) in
/-- **The rank-one Schubert curve of `SL₂`**: the morphism from the affine line to the cosets of
the positive loops that sends `a ∈ R` to the class of `!![1, 0; X⁻¹ a, 1]` over
`(A ⊗[k] R)⸨X⸩`. -/
noncomputable def schubertCurve :
    forget (CommAlgCat.{w} k) ⟶ cosetPresheaf.{w} (positiveLoopToLoop (Fin 2) A) where
  app R := ↾fun a ↦ cosetPresheaf.mk _ R
    (SpecialLinearGroup.transvection (one_ne_zero' (Fin 2))
      (HahnSeries.single (-1) ((1 : A) ⊗ₜ[k] a)))
  naturality R R' f := by
    ext a
    refine ((cosetPresheaf.map_mk _ f _).trans (congrArg (cosetPresheaf.mk _ R') ?_)).symm
    rw [loopGroup_map_apply, SpecialLinearGroup.map_transvection, HahnSeries.mapRingHom_single]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
      map_one]
    -- Both sides apply `f` to `a`; they differ only in implicit arguments (the carrier of `R`
    -- seen through `forget`), so `ConcreteCategory.forget_map_eq_ofHom` cannot rewrite them.
    rfl

/-- The curve sends `a` to the class of the lower root element with parameter `X⁻¹ (1 ⊗ a)`. -/
@[simp]
theorem schubertCurve_app_apply (R : CommAlgCat.{w} k) (a : R) :
    (schubertCurve A).app R a = cosetPresheaf.mk (positiveLoopToLoop (Fin 2) A) R
      (SpecialLinearGroup.transvection (one_ne_zero' (Fin 2))
        (HahnSeries.single (-1) ((1 : A) ⊗ₜ[k] a))) :=
  (rfl)

/-- **The curve sends `0` to the base point.** -/
theorem schubertCurve_app_zero (R : CommAlgCat.{w} k) :
    (schubertCurve A).app R (0 : R) = cosetPresheaf.mk (positiveLoopToLoop (Fin 2) A) R 1 := by
  rw [schubertCurve_app_apply, tmul_zero, map_zero, SpecialLinearGroup.transvection_coeff_zero]
  -- The two sides are the identities of the same group, of `(loopGroup (Fin 2) A).obj R` on the
  -- right.
  rfl

/-- **The preimage under the curve of the orbit of the translation `diag(X, X⁻¹)` is the
multiplicative group**, if `A` is faithfully flat over `k`. Here the group of positive loops over
`(A ⊗[k] R)⟦X⟧` acts. -/
theorem schubertCurve_app_mem_orbit_iff [Module.FaithfullyFlat k A] {R : CommAlgCat.{w} k}
    {a : R} :
    (schubertCurve A).app R a ∈ MulAction.orbit ((positiveLoopToLoop (Fin 2) A).app R).hom.range
      (cosetPresheaf.mk (positiveLoopToLoop (Fin 2) A) R
        (SpecialLinearGroup.diag2nUnit (zero_ne_one' (Fin 2)) unitX)) ↔ IsUnit a := by
  rw [schubertCurve_app_apply]
  refine (cosetPresheaf.mk_mem_orbit_iff _ _ _ _).trans ?_
  rw [range_positiveLoopToLoop_app]
  exact
    SpecialLinearGroup.transvection_hahnSeriesSingle_mem_doubleCoset_diag2nUnit_unitX_iff.trans
      Module.FaithfullyFlat.isUnit_one_tmul_iff

end TauCeti.SpecialLinear
