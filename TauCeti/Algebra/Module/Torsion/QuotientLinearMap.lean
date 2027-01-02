/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# Linear maps out of quotient-ring modules

For an ideal `J` of a commutative ring `R` and an `R`-module `M`, evaluation at `1` identifies the
linear maps `R ⧸ J → M` with the elements of `M` killed by `J`:
`Hom_R(R ⧸ J, M) ≅ M[J]`. This is the quotient form of Mathlib's `ringLmapEquivSelf`, which is the
case `J = 0`. For a left ideal `J` of an arbitrary ring it is a bijection onto the elements killed
by `J`. In Matlis duality it identifies the layer `E[𝔪ⁿ]` of an injective hull `E` with the
Matlis dual of `R ⧸ 𝔪ⁿ`.

For an `R ⧸ I`-module `M`, an `R`-linear map to `N` takes values in `N[I]`.
Factoring through this submodule identifies `Hom_R(M, N)` with `Hom_{R/I}(M, N[I])`.
For `N = R`, the target is the dual with values in the annihilator of `I`; comparison
with the `R ⧸ I`-valued dual requires an isomorphism of these coefficient modules.
No finiteness, freeness or self-injectivity assumption is needed.

## Main declarations

* `Ideal.quotientLinearMapEquiv`: for a left ideal `J` of any ring `R`, the bijection between
  `(R ⧸ J) →ₗ[R] M` and the elements of `M` killed by `J`, given by evaluation at the class of `1`.
* `Ideal.quotientLinearMapEquivTorsionBySet`: the linear equivalence
  `((R ⧸ J) →ₗ[R] M) ≃ₗ[R] torsionBySet R M J`, given by evaluation at `1`.
* `Ideal.quotientSpanSingletonLinearMapEquivTorsionBy`: the case of a principal ideal,
  `((R ⧸ (r)) →ₗ[R] M) ≃ₗ[R] torsionBy R M r`.
* `Ideal.linearMapEquivLinearMapTorsionBySet`: the general torsion-valued comparison for
  maps out of an arbitrary `R ⧸ I`-module, compatible with evaluation and precomposition.
* `Ideal.linearMapEquivLinearMapQuotient`, `Ideal.linearEquivEquivLinearEquivQuotient`: for a
  two-sided ideal `I` of an arbitrary ring `R` and two `R ⧸ I`-modules, `R`-linear maps
  (equivalences) and `R ⧸ I`-linear maps (equivalences) are the same, with inverse
  `restrictScalars R`; hence `TauCeti.nonempty_linearEquiv_iff_of_isScalarTower_quotient`.
-/

public section

noncomputable section

namespace Ideal

open Submodule

section LeftIdeal

variable {R : Type*} [Ring R] (J : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]

/-- **Linear maps out of a cyclic module.** For a left ideal `J` of any ring `R`, evaluation at the
class of `1` identifies the `R`-linear maps `R ⧸ J → M` with the elements of `M` killed by `J`. -/
def quotientLinearMapEquiv : ((R ⧸ J) →ₗ[R] M) ≃ {x : M // ∀ r ∈ J, r • x = 0} where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun r hr ↦ by
    rw [← TauCeti.map_quotient_mk_eq_smul_map_mk_one f, (Submodule.Quotient.mk_eq_zero J).2 hr,
      map_zero]⟩
  invFun x := J.liftQ (LinearMap.toSpanSingleton R M x) fun r hr ↦ by simpa using x.property r hr
  left_inv f := linearMap_qext _ (LinearMap.ext_ring (by simp))
  right_inv x := Subtype.ext (by simp)

/-- The identification evaluates at the class of `1`. -/
@[simp]
theorem coe_quotientLinearMapEquiv_apply (f : (R ⧸ J) →ₗ[R] M) :
    (J.quotientLinearMapEquiv M f : M) = f (Submodule.Quotient.mk 1) :=
  (rfl)

/-- The linear map with value `x` at the class of `1` sends the class of `r` to `r • x`. -/
@[simp]
theorem quotientLinearMapEquiv_symm_apply_mk (x : {x : M // ∀ r ∈ J, r • x = 0}) (r : R) :
    (J.quotientLinearMapEquiv M).symm x (Submodule.Quotient.mk r) = r • (x : M) := by
  rw [quotientLinearMapEquiv, Equiv.coe_fn_symm_mk, liftQ_apply, LinearMap.toSpanSingleton_apply]

end LeftIdeal

variable {R : Type*} [CommRing R]

/-- A compatible action of `R ⧸ I` makes every element of the module annihilated by `I`. -/
theorem isTorsionBySet_of_isScalarTower (I : Ideal R) (M : Type*) [AddCommMonoid M]
    [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M] :
    Module.IsTorsionBySet R M I := by
  intro x r
  rw [← IsScalarTower.algebraMap_smul (R ⧸ I)]
  simp [Quotient.algebraMap_eq, Quotient.eq_zero_iff_mem.mpr r.property]

variable (J : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]

/-- Evaluation at `1` identifies linear maps `R ⧸ J → M` with the elements of `M` killed by `J`. -/
def quotientLinearMapEquivTorsionBySet :
    ((R ⧸ J) →ₗ[R] M) ≃ₗ[R] torsionBySet R M J where
  __ := (J.quotientLinearMapEquiv M).trans <| Equiv.subtypeEquivRight fun _ ↦ by
    simp [mem_torsionBySet_iff]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_quotientLinearMapEquivTorsionBySet_apply (f : (R ⧸ J) →ₗ[R] M) :
    (J.quotientLinearMapEquivTorsionBySet M f : M) = f 1 :=
  (rfl)

@[simp]
theorem quotientLinearMapEquivTorsionBySet_symm_apply_mk (x : torsionBySet R M J) (r : R) :
    (J.quotientLinearMapEquivTorsionBySet M).symm x (Ideal.Quotient.mk J r) = r • (x : M) :=
  J.quotientLinearMapEquiv_symm_apply_mk M _ r

/-- Evaluation at `1` identifies linear maps `R ⧸ (r) → M` with the `r`-torsion elements of `M`. -/
def quotientSpanSingletonLinearMapEquivTorsionBy (r : R) :
    ((R ⧸ Ideal.span {r}) →ₗ[R] M) ≃ₗ[R] torsionBy R M r :=
  (Ideal.span {r}).quotientLinearMapEquivTorsionBySet M ≪≫ₗ
    LinearEquiv.ofEq _ _ (torsionBySet_ideal_span_singleton_eq r)

@[simp]
theorem coe_quotientSpanSingletonLinearMapEquivTorsionBy_apply {r : R}
    (f : (R ⧸ Ideal.span {r}) →ₗ[R] M) :
    (quotientSpanSingletonLinearMapEquivTorsionBy M r f : M) = f 1 :=
  coe_quotientLinearMapEquivTorsionBySet_apply _ M f

@[simp]
theorem quotientSpanSingletonLinearMapEquivTorsionBy_symm_apply_mk {r : R} (x : torsionBy R M r)
    (a : R) :
    (quotientSpanSingletonLinearMapEquivTorsionBy M r).symm x (Ideal.Quotient.mk _ a) =
      a • (x : M) :=
  quotientLinearMapEquivTorsionBySet_symm_apply_mk _ M _ a

@[simp]
theorem quotientSpanSingletonLinearMapEquivTorsionBy_symm_apply_one {r : R}
    (x : torsionBy R M r) :
    (quotientSpanSingletonLinearMapEquivTorsionBy M r).symm x 1 = x := by
  rw [← map_one (Ideal.Quotient.mk _), quotientSpanSingletonLinearMapEquivTorsionBy_symm_apply_mk,
    one_smul]

section QuotientModule

variable {R : Type*} [CommRing R] (I : Ideal R)
  (M N : Type*) [AddCommMonoid M] [Module R M] [Module (R ⧸ I) M]
  [IsScalarTower R (R ⧸ I) M] [AddCommGroup N] [Module R N]

/-- Factoring through the submodule killed by `I` identifies `R`-linear maps out of an
`R ⧸ I`-module with `R ⧸ I`-linear maps to that submodule. In particular, the `R`-dual
of `M` is the `R ⧸ I`-dual with values in the annihilator of `I`. -/
def linearMapEquivLinearMapTorsionBySet :
    (M →ₗ[R] N) ≃ₗ[R] (M →ₗ[R ⧸ I] torsionBySet R N I) where
  toFun f := (f.codRestrict (torsionBySet R N I) fun x ↦
    (mem_torsionBySet_iff _ _).mpr fun r ↦ by
      rw [← map_smul, I.isTorsionBySet_of_isScalarTower M, map_zero]).extendScalarsOfSurjective
        Quotient.mk_surjective
  invFun g := (torsionBySet R N I).subtype.comp (g.restrictScalars R)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {M N}

/-- The coefficient comparison preserves evaluation after inclusion into `N`. -/
@[simp]
theorem coe_linearMapEquivLinearMapTorsionBySet_apply (f : M →ₗ[R] N) (x : M) :
    (I.linearMapEquivLinearMapTorsionBySet M N f x : N) = f x :=
  (rfl)

/-- The inverse coefficient comparison is inclusion of the values into `N`. -/
@[simp]
theorem linearMapEquivLinearMapTorsionBySet_symm_apply
    (f : M →ₗ[R ⧸ I] torsionBySet R N I) (x : M) :
    (I.linearMapEquivLinearMapTorsionBySet M N).symm f x = (f x : N) :=
  (rfl)

/-- The coefficient comparison commutes with precomposition by a quotient-linear map. -/
@[simp]
theorem linearMapEquivLinearMapTorsionBySet_comp {P : Type*} [AddCommMonoid P] [Module R P]
    [Module (R ⧸ I) P] [IsScalarTower R (R ⧸ I) P]
    (f : M →ₗ[R] N) (g : P →ₗ[R ⧸ I] M) :
    I.linearMapEquivLinearMapTorsionBySet P N (f.comp (g.restrictScalars R)) =
      (I.linearMapEquivLinearMapTorsionBySet M N f).comp g := by
  ext x
  rfl

end QuotientModule

section NoncommQuotientModule

variable {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
  (M N : Type*) [AddCommMonoid M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]
  [AddCommMonoid N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N]

variable {I M} in
/-- On an `R ⧸ I`-module, `Ideal.Quotient.mk I a` acts as `a`. -/
@[simp]
theorem _root_.TauCeti.quotient_mk_smul_of_isScalarTower (a : R) (x : M) :
    Ideal.Quotient.mk I a • x = a • x := by
  -- The `R`-action on `R ⧸ I` is the `Submodule.Quotient` one, where `a • 1` is computed.
  have h : a • (1 : R ⧸ I) = Ideal.Quotient.mk I a := by
    simpa using (Submodule.Quotient.mk_smul I a (1 : R)).symm
  rw [← h, smul_one_smul]

/-- `R`-linear maps between `R ⧸ I`-modules are `R ⧸ I`-linear: the bijection
`(M →ₗ[R] N) ≃ (M →ₗ[R ⧸ I] N)`, with inverse `restrictScalars R`. -/
def linearMapEquivLinearMapQuotient : (M →ₗ[R] N) ≃ (M →ₗ[R ⧸ I] N) where
  toFun f :=
    { toFun := f
      map_add' := f.map_add
      map_smul' q x := by
        obtain ⟨a, rfl⟩ := Quotient.mk_surjective q
        rw [RingHom.id_apply, TauCeti.quotient_mk_smul_of_isScalarTower,
          TauCeti.quotient_mk_smul_of_isScalarTower, f.map_smul] }
  invFun g := g.restrictScalars R
  left_inv _ := rfl
  right_inv _ := rfl

variable {M N}

/-- The comparison does not change the underlying function. -/
@[simp]
theorem linearMapEquivLinearMapQuotient_apply (f : M →ₗ[R] N) (x : M) :
    I.linearMapEquivLinearMapQuotient M N f x = f x :=
  (rfl)

/-- The inverse comparison is restriction of scalars to `R`. -/
@[simp]
theorem linearMapEquivLinearMapQuotient_symm_apply (g : M →ₗ[R ⧸ I] N) :
    (I.linearMapEquivLinearMapQuotient M N).symm g = g.restrictScalars R :=
  (rfl)

variable (M N)

/-- `R`-linear equivalences between `R ⧸ I`-modules are `R ⧸ I`-linear: the bijection
`(M ≃ₗ[R] N) ≃ (M ≃ₗ[R ⧸ I] N)`, with inverse `restrictScalars R`. -/
def linearEquivEquivLinearEquivQuotient : (M ≃ₗ[R] N) ≃ (M ≃ₗ[R ⧸ I] N) where
  toFun e :=
    { I.linearMapEquivLinearMapQuotient M N e.toLinearMap with
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }
  invFun e := e.restrictScalars R
  left_inv _ := rfl
  right_inv _ := rfl

variable {M N}

/-- The comparison does not change the underlying function. -/
@[simp]
theorem linearEquivEquivLinearEquivQuotient_apply (e : M ≃ₗ[R] N) (x : M) :
    I.linearEquivEquivLinearEquivQuotient M N e x = e x :=
  (rfl)

/-- The inverse comparison is restriction of scalars to `R`. -/
@[simp]
theorem linearEquivEquivLinearEquivQuotient_symm_apply (e : M ≃ₗ[R ⧸ I] N) :
    (I.linearEquivEquivLinearEquivQuotient M N).symm e = e.restrictScalars R :=
  (rfl)

variable {I} in
/-- **Isomorphism over `R` and over `R ⧸ I` agree** for `R ⧸ I`-modules. -/
theorem _root_.TauCeti.nonempty_linearEquiv_iff_of_isScalarTower_quotient :
    Nonempty (M ≃ₗ[R] N) ↔ Nonempty (M ≃ₗ[R ⧸ I] N) :=
  (I.linearEquivEquivLinearEquivQuotient M N).nonempty_congr

end NoncommQuotientModule

end Ideal
