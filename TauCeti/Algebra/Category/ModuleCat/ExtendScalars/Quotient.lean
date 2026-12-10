/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extension of scalars to the quotient by an ideal

For an ideal `J` of a commutative ring `R` and an `R`-module `M`, extending scalars of `M` along
the quotient map `R → R ⧸ J` gives `(R ⧸ J) ⊗[R] M ≃ M ⧸ J • M`, as `R ⧸ J`-modules.

## Main declarations

* `Ideal.extendScalarsMkEquivQuotSMul J M`: the `R ⧸ J`-linear isomorphism between the extension
  of scalars of `M` along `Ideal.Quotient.mk J` and `M ⧸ J • M`.
* `Ideal.not_isZero_extendScalars_mk_of_ne_top`: for `J ≠ ⊤`, the extension of scalars of `R`
  along `R → R ⧸ J` is nonzero.
* `Ideal.extendScalars_mk_map_ofHom_mulLeft_eq_zero`: for `r ∈ J`, multiplication by `r` on `R`
  reduces to zero along `R → R ⧸ J`.
* `LinearMap.baseChange_quotient_eq_zero_iff` and `Ideal.extendScalars_mk_map_eq_zero_iff`: a
  linear map reduces to zero along `R → R ⧸ J` exactly when its range lies in `J` times its
  target.
-/

public section

open CategoryTheory

universe u v

namespace Ideal

variable {R : Type u} [CommRing R] (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]

/-- The extension of scalars of an `R`-module `M` along `R → R ⧸ J` is `M ⧸ J • M`, as
`R ⧸ J`-modules. -/
noncomputable def extendScalarsMkEquivQuotSMul :
    (ModuleCat.extendScalars.{u, u, v} (Ideal.Quotient.mk J)).obj (ModuleCat.of R M) ≃ₗ[R ⧸ J]
      M ⧸ (J • ⊤ : Submodule R M) :=
  -- Identify the extension of scalars with `(R ⧸ J) ⊗[R] M`
  -- (`ModuleCat.extendScalarsAlgebraMapIso`), then apply `TensorProduct.quotTensorEquivQuotSMul`,
  -- which is `R ⧸ J`-linear because `R → R ⧸ J` is surjective.
  (ModuleCat.extendScalarsAlgebraMapIso (S := R ⧸ J) (ModuleCat.of R M)).toLinearEquiv ≪≫ₗ
    (TensorProduct.quotTensorEquivQuotSMul M J).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective

/-- `Ideal.extendScalarsMkEquivQuotSMul` sends `Ideal.Quotient.mk J r ⊗ₜ m` to the class of
`r • m`. -/
@[simp]
theorem extendScalarsMkEquivQuotSMul_mk_tmul (r : R) (m : M) :
    extendScalarsMkEquivQuotSMul J M
        (Ideal.Quotient.mk J r ⊗ₜ[R] m :
          (ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj (ModuleCat.of R M)) =
      Submodule.Quotient.mk (r • m) :=
  -- The first factor sends `r ⊗ m` to `r ⊗ m`, and the second sends that to the class of `r • m`.
  (congrArg (TensorProduct.quotTensorEquivQuotSMul M J)
    (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (S := R ⧸ J) (ModuleCat.of R M)
      (Ideal.Quotient.mk J r) m)).trans (TensorProduct.quotTensorEquivQuotSMul_mk_tmul J r m)

variable {J} in
/-- The base change of a linear map `g : N → P` to `R ⧸ J` vanishes exactly when the range of `g`
lies in `J • P`. -/
theorem _root_.LinearMap.baseChange_quotient_eq_zero_iff {N P : Type*} [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (g : N →ₗ[R] P) :
    g.baseChange (R ⧸ J) = 0 ↔ LinearMap.range g ≤ J • (⊤ : Submodule R P) := by
  -- Under `(R ⧸ J) ⊗ P ≃ P ⧸ J • P`, the element `1 ⊗ g n = (g.baseChange _) (1 ⊗ n)` is the class
  -- of `g n`.
  have key (n : N) : g.baseChange (R ⧸ J) (1 ⊗ₜ n) = 0 ↔ g n ∈ J • (⊤ : Submodule R P) := by
    rw [LinearMap.baseChange_tmul, ← (TensorProduct.quotTensorEquivQuotSMul P J).map_eq_zero_iff,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ TensorProduct.AlgebraTensorModule.ext fun s n ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [← key, h, LinearMap.zero_apply]
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [← mul_one (Ideal.Quotient.mk J r), ← smul_eq_mul, ← TensorProduct.smul_tmul',
      LinearMap.map_smul, (key n).2 (h ⟨n, rfl⟩), smul_zero, LinearMap.zero_apply]

variable {J} in
/-- Extension of scalars along `R → R ⧸ J` kills a linear map `φ` exactly when the range of `φ`
lies in `J` times its target. -/
theorem extendScalars_mk_map_eq_zero_iff {N P : ModuleCat.{v} R} (φ : N ⟶ P) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk J)).map φ = 0 ↔
      LinearMap.range φ.hom ≤ J • (⊤ : Submodule R P) := by
  -- Identify the extension of scalars of `φ` with its base change `(R ⧸ J) ⊗ φ`.
  -- The ring map `algebraMap R (R ⧸ J)` is `Ideal.Quotient.mk J` by definition, so the naturality
  -- square of `ModuleCat.extendScalarsAlgebraMapIso` applies to the extension along the latter.
  rw [← LinearMap.baseChange_quotient_eq_zero_iff, ← Preadditive.IsIso.comp_right_eq_zero _
    (ModuleCat.extendScalarsAlgebraMapIso (S := R ⧸ J) P).hom]
  refine (Eq.congr_left (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality φ)).trans ?_
  rw [Preadditive.IsIso.comp_left_eq_zero]
  exact ⟨fun h ↦ by simpa using congrArg ModuleCat.Hom.hom h, fun h ↦ by simp [h]⟩

variable {J} in
/-- The extension of scalars of the regular module along `R → R ⧸ J` is nonzero when `J ≠ ⊤`. -/
theorem not_isZero_extendScalars_mk_of_ne_top (hJ : J ≠ ⊤) :
    ¬ Limits.IsZero ((ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj (ModuleCat.of R R)) := by
  intro h
  have := ModuleCat.subsingleton_of_isZero h
  have : Subsingleton (R ⧸ (J • ⊤ : Submodule R R)) :=
    (extendScalarsMkEquivQuotSMul J R).symm.injective.subsingleton
  exact hJ (by simpa using Submodule.Quotient.subsingleton_iff.1 this)

variable {J} in
/-- For `r ∈ J`, extending scalars along `R → R ⧸ J` sends multiplication by `r` on `R` to the
zero map. -/
@[simp]
theorem extendScalars_mk_map_ofHom_mulLeft_eq_zero {r : R} (hr : r ∈ J) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk J)).map
      (ModuleCat.ofHom (LinearMap.mulLeft R r)) = 0 := by
  have h : ModuleCat.ofHom (LinearMap.mulLeft R r) = r • 𝟙 (ModuleCat.of R R) := by
    ext; simp
  rw [h, ModuleCat.extendScalars_map_smul_id, Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_smul]

end Ideal
