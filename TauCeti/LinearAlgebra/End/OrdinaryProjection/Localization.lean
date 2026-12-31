/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Polynomial.Module.AEval
public import TauCeti.LinearAlgebra.End.OrdinaryProjection.Basic

/-!
# The ordinary part as a localization

Let `U` act on a module `M` finite as a set. Give `M` the polynomial module structure
`Module.AEval' U` in which `X` acts by `U`. The ordinary projector then exhibits its range
as the localization at `X`. Indeed, `U` is invertible on the range, and a single power of
`U` equalizes any two vectors with the same projection.

`Module.End.ordinaryEquivLocalizedModule` sends an ordinary vector to its fraction with
denominator one. Its inverse sends `x / X ^ n` to the ordinary projection of `x` acted on
by the inverse of the restricted operator `n` times.

## References

* Allen, Calegari, Caraiani, Gee, Helm, Le Hung, Newton, Scholze, Taylor and Thorne,
  *Potential automorphy over CM fields*, §5.2.1 and Proposition 5.2.15, pp. 994, 999–1000.
-/

public section

open Function LinearMap Nat Polynomial

namespace Module.End

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Finite M]
    (U : Module.End R M)

/-- The ordinary projection as a polynomial-linear map, with `X` acting on the ordinary
part by the restriction of `U`. -/
noncomputable def ordinaryProjectionAEval :
    AEval' U →ₗ[R[X]] AEval' U.ordinaryEquiv.toLinearMap :=
  LinearMap.ofAEval U
    ((AEval'.of U.ordinaryEquiv.toLinearMap).toLinearMap ∘ₗ U.ordinaryProjection.rangeRestrict)
    fun x ↦ by
      simp only [Module.End.smul_def, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, AEval'.X_smul_of]
      apply congrArg (AEval'.of U.ordinaryEquiv.toLinearMap)
      apply Subtype.ext
      simp only [coe_ordinaryEquiv_apply, LinearMap.codRestrict_apply]
      rw [← mul_apply_eq_comp, U.commute_ordinaryProjection.symm.eq, mul_apply_eq_comp]

@[simp]
theorem ordinaryProjectionAEval_apply_of (x : M) :
    U.ordinaryProjectionAEval (AEval'.of U x) =
      AEval'.of U.ordinaryEquiv.toLinearMap (U.ordinaryProjection.rangeRestrict x) :=
  (rfl)

/-- The ordinary projection exhibits the ordinary part as the localization at `X`. -/
instance isLocalizedModule_ordinaryProjectionAEval :
    IsLocalizedModule (Submonoid.powers (X : R[X])) U.ordinaryProjectionAEval := by
  refine IsLocalizedModule.Away.mk ?_ ?_ ?_
  · rw [Module.End.isUnit_iff,
      ← Bijective.of_comp_iff _ (AEval'.of U.ordinaryEquiv.toLinearMap).bijective]
    simpa only [Function.comp_def, Module.algebraMap_end_apply, AEval'.X_smul_of,
      LinearEquiv.coe_toLinearMap] using
      (AEval'.of U.ordinaryEquiv.toLinearMap).bijective.comp U.ordinaryEquiv.bijective
  · intro y
    obtain ⟨x, rfl⟩ := (AEval'.of U.ordinaryEquiv.toLinearMap).surjective y
    refine ⟨0, AEval'.of U (x : M), ?_⟩
    rw [pow_zero, one_smul, ordinaryProjectionAEval_apply_of,
      isIdempotentElem_ordinaryProjection.rangeRestrict_coe]
  · intro x y
    obtain ⟨a, rfl⟩ := (AEval'.of U).surjective x
    obtain ⟨b, rfl⟩ := (AEval'.of U).surjective y
    simp only [ordinaryProjectionAEval_apply_of, EmbeddingLike.apply_eq_iff_eq,
      Subtype.ext_iff, LinearMap.codRestrict_apply]
    intro hab
    refine ⟨(Nat.card M)!, ?_⟩
    simp only [AEval'.X_pow_smul_of, Module.End.smul_def, ← ordinaryProjection_def, hab]

/-- The ordinary part of a finite module is polynomial-linearly isomorphic to the
localization inverting its operator. -/
noncomputable def ordinaryEquivLocalizedModule :
    AEval' U.ordinaryEquiv.toLinearMap ≃ₗ[R[X]] LocalizedModule.Away (X : R[X]) (AEval' U) :=
  (IsLocalizedModule.iso (Submonoid.powers X) U.ordinaryProjectionAEval).symm

@[simp]
theorem ordinaryEquivLocalizedModule_apply_of (x : range U.ordinaryProjection) :
    U.ordinaryEquivLocalizedModule (AEval'.of U.ordinaryEquiv.toLinearMap x) =
      LocalizedModule.mk (AEval'.of U (x : M)) 1 := by
  have h := IsLocalizedModule.iso_symm_apply (Submonoid.powers X) U.ordinaryProjectionAEval
    (AEval'.of U (x : M))
  rw [ordinaryProjectionAEval_apply_of, isIdempotentElem_ordinaryProjection.rangeRestrict_coe] at h
  exact h

@[simp]
theorem ordinaryEquivLocalizedModule_symm_mk_one (x : M) :
    U.ordinaryEquivLocalizedModule.symm (LocalizedModule.mk (AEval'.of U x) 1) =
      AEval'.of U.ordinaryEquiv.toLinearMap (U.ordinaryProjection.rangeRestrict x) := by
  rw [ordinaryEquivLocalizedModule, LinearEquiv.symm_symm, IsLocalizedModule.iso_mk_one,
    ordinaryProjectionAEval_apply_of]

/-- To recover the ordinary vector represented by `x / X ^ n`, project the numerator
and apply the inverse of the ordinary automorphism `n` times. -/
@[simp]
theorem ordinaryEquivLocalizedModule_symm_mk_pow (x : M) (n : ℕ) :
    U.ordinaryEquivLocalizedModule.symm (LocalizedModule.mk (AEval'.of U x) (Submonoid.pow X n)) =
      AEval'.of U.ordinaryEquiv.toLinearMap
        (U.ordinaryEquiv.symm^[n] (U.ordinaryProjection.rangeRestrict x)) := by
  rw [LinearEquiv.symm_apply_eq, ordinaryEquivLocalizedModule]
  symm
  apply IsLocalizedModule.iso_symm_apply'
  simp only [Submonoid.smul_def, Submonoid.pow_coe, AEval'.X_pow_smul_of, Module.End.smul_def,
    pow_apply_eq_iterate, LinearEquiv.coe_toLinearMap, ordinaryProjectionAEval_apply_of]
  exact congrArg _ (U.ordinaryEquiv.symm.left_inv.iterate n _)

end Module.End
