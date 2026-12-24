/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Extension of scalars to the quotient by an ideal

For an ideal `J` of a commutative ring `R` and an `R`-module `M`, extending scalars of `M` along
the quotient map `R → R ⧸ J` gives `(R ⧸ J) ⊗[R] M ≃ M ⧸ J • M`, as `R ⧸ J`-modules. Along an
arbitrary algebra `S` over `R`, extension of scalars sends the quotient `R ⧸ J` to `S ⧸ J S`.

## Main declarations

* `Ideal.extendScalarsMkEquivQuotSMul J M`: the `R ⧸ J`-linear isomorphism between the extension
  of scalars of `M` along `Ideal.Quotient.mk J` and `M ⧸ J • M`.
* `Ideal.not_isZero_extendScalars_mk_of_ne_top`: for `J ≠ ⊤`, the extension of scalars of `R`
  along `R → R ⧸ J` is nonzero.
* `Ideal.extendScalars_mk_map_ofHom_mulLeft_eq_zero`: for `r ∈ J`, multiplication by `r` on `R`
  reduces to zero along `R → R ⧸ J`.
* `Ideal.extendScalars_mk_map_eq_zero_iff`: a linear map reduces to zero along `R → R ⧸ J`
  exactly when its range lies in `J` times its target.
* `Ideal.extendScalars_mk_map_smul_eq_zero`: for `r ∈ J`, the multiples of `r` reduce to zero.
* `Ideal.exists_eq_smul_of_extendScalars_mk_map_eq_zero`: a morphism from a projective module that
  reduces to zero modulo `r` is a multiple of `r`.
* `ModuleCat.extendScalarsQuotientIso J`: the `S`-linear isomorphism `S ⊗[R] R ⧸ J ≅ S ⧸ J S`.
* `Ideal.oneTmul_mk_surjective`, `Ideal.oneTmul_mk_eq_zero_iff` and
  `Ideal.oneTmul_mk_mem_map_smul_top`: the reduction map `m ↦ 1 ⊗ m`
  (`ModuleCat.ExtendScalars.oneTmul`) along `R → R ⧸ J` is surjective, has kernel `J • M`, and
  sends `I • M` into the multiples of the image of `I`.
* `Ideal.shortExact_smul_id_extendRestrictScalarsAdj_mk_unit_app`: for `r` acting injectively on
  `N`, the short exact sequence `0 ⟶ N ⟶ N ⟶ N/rN ⟶ 0` whose maps are multiplication by `r` and the
  unit of extension and restriction of scalars along `R → R ⧸ (r)`.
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
/-- Extension of scalars along `R → R ⧸ J` kills the multiples of each element of `J`. -/
@[simp high]
theorem extendScalars_mk_map_smul_eq_zero {r : R} (hr : r ∈ J) {N P : ModuleCat.{v} R}
    (g : N ⟶ P) : (ModuleCat.extendScalars (Ideal.Quotient.mk J)).map (r • g) = 0 := by
  rw [ModuleCat.extendScalars_map_smul, Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_smul]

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
  rw [h, extendScalars_mk_map_smul_eq_zero hr]

section OneTmul

variable {M' : ModuleCat.{v} R}

/-- `Ideal.extendScalarsMkEquivQuotSMul` sends the reduction `1 ⊗ m` of `m` to the class of `m`. -/
@[simp]
theorem extendScalarsMkEquivQuotSMul_oneTmul (m : M') :
    extendScalarsMkEquivQuotSMul J M' (ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk J) M' m) =
      Submodule.Quotient.mk m := by
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ← (Ideal.Quotient.mk J).map_one]
  exact (extendScalarsMkEquivQuotSMul_mk_tmul J M' 1 m).trans (congrArg _ (one_smul R m))

/-- Every element of the extension of scalars of `M` along `R → R ⧸ J` is a reduction `1 ⊗ m`. -/
theorem oneTmul_mk_surjective :
    Function.Surjective (ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk J) M') := fun z ↦ by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (extendScalarsMkEquivQuotSMul J M' z)
  exact ⟨m, (extendScalarsMkEquivQuotSMul J M').injective
    ((extendScalarsMkEquivQuotSMul_oneTmul J m).trans hm)⟩

/-- The reduction `1 ⊗ m` of `m` along `R → R ⧸ J` is zero exactly when `m ∈ J • M`. -/
@[simp]
theorem oneTmul_mk_eq_zero_iff (m : M') :
    ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk J) M' m = 0 ↔
      m ∈ (J • ⊤ : Submodule R M') := by
  rw [← (extendScalarsMkEquivQuotSMul J M').map_eq_zero_iff, extendScalarsMkEquivQuotSMul_oneTmul,
    Submodule.Quotient.mk_eq_zero]

variable {J} in
/-- For `m ∈ I • M`, the reduction `1 ⊗ m` of `m` along `R → R ⧸ J` is a multiple of the image of
`I` in `R ⧸ J`. -/
theorem oneTmul_mk_mem_map_smul_top {I : Ideal R} {m : M'} (hm : m ∈ (I • ⊤ : Submodule R M')) :
    ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk J) M' m ∈
      (I.map (Ideal.Quotient.mk J) • ⊤ :
        Submodule (R ⧸ J) ((ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj M')) := by
  refine Submodule.smul_induction_on hm (fun a ha m _ ↦ ?_) fun m m' hm hm' ↦ ?_
  · rw [map_smulₛₗ]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial
  · rw [map_add]
    exact add_mem hm hm'

end OneTmul

section Unit

variable {N : ModuleCat.{max v u} R}

/-- The unit `N ⟶ N/JN` of extension and restriction of scalars along `R → R ⧸ J` kills exactly the
elements of `J • N`. -/
theorem extendRestrictScalarsAdj_mk_unit_app_eq_zero_iff (x : N) :
    ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk J)).unit.app N).hom x = 0 ↔
      x ∈ (J • ⊤ : Submodule R N) := by
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply, ← ModuleCat.ExtendScalars.oneTmul_apply]
  exact oneTmul_mk_eq_zero_iff J x

variable (N) in
/-- The unit `N ⟶ N/JN` of extension and restriction of scalars along `R → R ⧸ J` is
surjective. -/
theorem extendRestrictScalarsAdj_mk_unit_app_surjective :
    Function.Surjective
      ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk J)).unit.app N).hom := fun z ↦ by
  obtain ⟨x, hx⟩ := oneTmul_mk_surjective J z
  refine ⟨x, ?_⟩
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply, ← ModuleCat.ExtendScalars.oneTmul_apply]
  exact hx

variable {J} in
variable (N) in
/-- For `r ∈ J`, multiplication by `r` on `N` followed by the unit `N ⟶ N/JN` of extension and
restriction of scalars along `R → R ⧸ J` is zero. -/
@[reassoc]
theorem smul_id_comp_extendRestrictScalarsAdj_mk_unit_app {r : R} (hr : r ∈ J) :
    (r • 𝟙 N) ≫ (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk J)).unit.app N = 0 := by
  ext x
  exact (extendRestrictScalarsAdj_mk_unit_app_eq_zero_iff J _).2
    (Submodule.smul_mem_smul hr trivial)

/-- **Reduction modulo a regular element.** If `r` acts injectively on `N`, multiplication by `r`
and the unit of extension and restriction of scalars along `R → R ⧸ (r)` form a short exact sequence
`0 ⟶ N ⟶ N ⟶ N/rN ⟶ 0`. -/
theorem shortExact_smul_id_extendRestrictScalarsAdj_mk_unit_app {r : R} (hN : IsSMulRegular N r) :
    (ShortComplex.mk (r • 𝟙 N) _ (smul_id_comp_extendRestrictScalarsAdj_mk_unit_app N
      (Ideal.mem_span_singleton_self r))).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ by
    have hx := (extendRestrictScalarsAdj_mk_unit_app_eq_zero_iff _ x).1 hx
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, -, hy⟩ := hx
    exact ⟨y, hy⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 hN
  epi_g := (ModuleCat.epi_iff_surjective _).2 (extendRestrictScalarsAdj_mk_unit_app_surjective _ N)

end Unit

/-- A morphism from a projective module that reduces to zero modulo `r` is a multiple of `r`. -/
theorem exists_eq_smul_of_extendScalars_mk_map_eq_zero {r : R} {N P : ModuleCat.{v} R}
    [Module.Projective R N] (g : N ⟶ P)
    (hg : (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {r}))).map g = 0) :
    ∃ h : N ⟶ P, g = r • h := by
  have h : g.hom ∈ LinearMap.ker (LinearMap.compRight (M := N) R
      (Ideal.span {algebraMap R R r} • (⊤ : Submodule R P)).mkQ) := by
    rw [LinearMap.mem_ker, LinearMap.compRight_apply, ← LinearMap.range_le_ker_iff,
      Submodule.ker_mkQ]
    simpa only [Algebra.algebraMap_self_apply] using (extendScalars_mk_map_eq_zero_iff g).mp hg
  rw [TauCeti.ker_compRight_mkQ_eq_smul_top_of_projective] at h
  obtain ⟨h, -, hh⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
  exact ⟨ModuleCat.ofHom h, ModuleCat.hom_ext hh.symm⟩

end Ideal

namespace ModuleCat

open scoped ChangeOfRings

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (J : Ideal R)

/-- Extension of scalars sends `R ⧸ J` to `S ⧸ J S`: the `S`-linear isomorphism
`S ⊗[R] R ⧸ J ≅ S ⧸ J S`, `s ⊗ r ↦ r s` (Mathlib's
`Algebra.TensorProduct.quotIdealMapEquivTensorQuot`). -/
noncomputable def extendScalarsQuotientIso :
    (extendScalars.{u, u, u} (algebraMap R S)).obj (of R (R ⧸ J)) ≅
      of S (S ⧸ J.map (algebraMap R S)) :=
  extendScalarsAlgebraMapIso _ ≪≫
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J).symm.toLinearEquiv.toModuleIso

/-- `ModuleCat.extendScalarsQuotientIso` sends `s ⊗ r` to the class of `r s`. -/
@[simp]
theorem extendScalarsQuotientIso_hom_tmul (s : S) (r : R) :
    (extendScalarsQuotientIso (S := S) J).hom
        (s ⊗ₜ[R, algebraMap R S] Ideal.Quotient.mk J r) =
      Ideal.Quotient.mk _ (algebraMap R S r * s) := by
  -- The first factor sends `s ⊗ r` to `s ⊗ r` in `S ⊗[R] R ⧸ J`, and the second sends that to
  -- the class of `r • s`.
  refine (congrArg (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J).symm
    (extendScalarsAlgebraMapIso_hom_tmul (S := S) (of R (R ⧸ J)) s
      (Ideal.Quotient.mk J r))).trans ?_
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def]
  exact Ideal.Quotient.mk_eq_mk _

/-- The inverse of `ModuleCat.extendScalarsQuotientIso` sends the class of `s` to `s ⊗ 1`. -/
@[simp]
theorem extendScalarsQuotientIso_inv_mk (s : S) :
    (extendScalarsQuotientIso (S := S) J).inv (Ideal.Quotient.mk _ s) =
      s ⊗ₜ[R, algebraMap R S] (1 : R ⧸ J) :=
  -- The inverse of the second factor sends the class of `s` to `s ⊗ 1` in `S ⊗[R] R ⧸ J`, and the
  -- inverse of the first sends that to `s ⊗ 1`.
  (congrArg (extendScalarsAlgebraMapIso (S := S) (of R (R ⧸ J))).inv
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk S J s)).trans
      (extendScalarsAlgebraMapIso_inv_tmul (of R (R ⧸ J)) s 1)

end ModuleCat
