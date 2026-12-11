/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Limits
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Ext

/-!
# Extension groups and difference cohomology for invertible difference modules

Let `R` be a commutative ring equipped with a `Multiplicative ℤ`-action, and let
`σ : R →+* R` be the action of the positive generator `ofAdd 1`. Under the equivalence
`TauCeti.FrobeniusModuleCat.skewLaurentEquivalence` with left modules over the skew Laurent
polynomial ring `R[Φ, Φ⁻¹; σ]`, we transport the skew Laurent `Ext` computation to
`TauCeti.FrobeniusModuleCat σ`.

For difference modules `N` and `M`:

* `Ext⁰(N, M)` is the kernel of the difference operator `homFrobeniusSubOne N M : f ↦ Φ_M ∘ f ∘
  Φ_N⁻¹ - f` on `R`-linear maps `N →ₗ[R] M`.
* When `N` is projective over `R`, `Ext¹(N, M)` is the cokernel of `homFrobeniusSubOne N M`, and
  `Extⁿ⁺²(N, M)` vanishes.
* When `N` is finite projective over `R`, `N.dual ⊗ M` represents `Hom_R(N, M)` with Frobenius
  `F^∨ ⊗ F`, identifying `Ext⁰(N, M)` and `Ext¹(N, M)` with the cohomology groups
  `(N.dual ⊗ M).cochainComplex.homology 0` and `(N.dual ⊗ M).cochainComplex.homology 1`.
* When `R` is an algebra over a field `k` commuting with the `Multiplicative ℤ`-action, the
  identifications over `R[Φ, Φ⁻¹; σ]` are `k`-linear.

## Main definitions

* `TauCeti.FrobeniusModuleCat.skewLaurentRestrictScalarsIso`: isomorphism `M.carrier ≅
  (restrictScalars singleOneRingHom).obj ((skewLaurentEquivalence R).functor.obj M)`.
* `TauCeti.FrobeniusModuleCat.homFrobeniusSubOne`: difference operator `f ↦ Φ_M ∘ f ∘ Φ_N⁻¹ - f`.
* `TauCeti.FrobeniusModuleCat.extZeroAddEquivKerHom` and
  `TauCeti.FrobeniusModuleCat.extOneAddEquivCokerHom`: `Ext⁰` and `Ext¹` as kernel and cokernel
  of `homFrobeniusSubOne`.
* `TauCeti.FrobeniusModuleCat.extZeroAddEquivHomology` and
  `TauCeti.FrobeniusModuleCat.extOneAddEquivHomology`: comparison with the Frobenius cohomology of
  `N.dual ⊗ M`.

## Main results

* `TauCeti.FrobeniusModuleCat.subsingleton_ext_of_projective`: `Extⁿ⁺²(N, M)` vanishes when `N` is
  projective over `R`.
* `TauCeti.FrobeniusModuleCat.extOneAddEquivCokerHom_symm_mk_comp_mk₀` and
  `TauCeti.FrobeniusModuleCat.mk₀_comp_extOneAddEquivCokerHom_symm_mk`: covariant and
  contravariant naturality of `extOneAddEquivCokerHom`.
* `TauCeti.FrobeniusModuleCat.skewLaurentExtZeroAddEquiv_smul` and
  `TauCeti.FrobeniusModuleCat.skewLaurentExtOneAddEquiv_smul`: `k`-linearity of the
  identifications over `R[Φ, Φ⁻¹; σ]`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory Multiplicative SkewMonoidAlgebra
  TensorProduct

universe w u v

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section

variable {R : Type u} [CommRing R] [MulSemiringAction (Multiplicative ℤ) R]

local instance preservesFiniteLimitsExtendScalarsRingEquivBasic (e : R ≃+* R) :
    Limits.PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (e : R →+* R)) := by
  rw [← RingEquiv.toRingHom_eq_coe]
  infer_instance

local instance skewLaurentFunctorAdditiveBasic :
    (skewLaurentEquivalence R).functor.Additive :=
  (skewLaurentEquivalence R).functor.additive_of_preserves_binary_products

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))

section RestrictScalars

/-- Under the skew Laurent equivalence, the inverse shift unit acts by
`M.frobeniusEquiv.symm`. -/
theorem skewLaurentObjAddEquiv_symm_shiftUnit_inv_smul
    (M : FrobeniusModuleCat (σ : R →+* R))
    (x : (skewLaurentEquivalence R).functor.obj M) :
    M.skewLaurentObjAddEquiv.symm
        ((↑((shiftUnit R)⁻¹) : SkewMonoidAlgebra R (Multiplicative ℤ)) • x) =
      M.frobeniusEquiv.symm (M.skewLaurentObjAddEquiv.symm x) := by
  rw [coe_shiftUnit_inv, skewLaurentObjAddEquiv_symm_single_smul, toAdd_ofAdd, neg_one_zsmul,
    one_smul]
  rfl

/-- Isomorphism of `R`-modules between `M.carrier` and the `R`-module underlying
`(skewLaurentEquivalence R).functor.obj M`. -/
def skewLaurentRestrictScalarsIso (M : FrobeniusModuleCat (σ : R →+* R)) :
    M.carrier ≅ (ModuleCat.restrictScalars
      (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
        ((skewLaurentEquivalence R).functor.obj M) :=
  (RingHom.restrictScalarsIsoOfAddEquiv
    (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))
    M.skewLaurentObjAddEquiv.symm
    (fun a x ↦ M.skewLaurentObjAddEquiv_symm_single_one_smul a x)).symm

@[simp]
theorem skewLaurentRestrictScalarsIso_hom_apply (M : FrobeniusModuleCat (σ : R →+* R))
    (m : M.carrier) :
    (skewLaurentRestrictScalarsIso M).hom m = M.skewLaurentObjAddEquiv m :=
  RingHom.restrictScalarsIsoOfAddEquiv_inv_apply _ _ _ m

@[simp]
theorem skewLaurentRestrictScalarsIso_inv_apply (M : FrobeniusModuleCat (σ : R →+* R))
    (x : (ModuleCat.restrictScalars
      (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
        ((skewLaurentEquivalence R).functor.obj M)) :
    (skewLaurentRestrictScalarsIso M).inv x = M.skewLaurentObjAddEquiv.symm x :=
  RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ x

/-- `skewLaurentRestrictScalarsIso` is natural in morphisms of difference modules. -/
theorem skewLaurentRestrictScalarsIso_naturality
    {M N : FrobeniusModuleCat (σ : R →+* R)} (f : M ⟶ N) :
    f.hom.f ≫ (skewLaurentRestrictScalarsIso N).hom =
      (skewLaurentRestrictScalarsIso M).hom ≫
        (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).map
            ((skewLaurentEquivalence R).functor.map f) := by
  ext m
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, skewLaurentRestrictScalarsIso_hom_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, skewLaurentRestrictScalarsIso_hom_apply]
  exact (M.skewLaurentObjAddEquiv_map f m).symm

/-- If `M.carrier` is projective over `R`, so is the `R`-module underlying
`(skewLaurentEquivalence R).functor.obj M`. -/
instance projective_restrictScalars_skewLaurent (M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Projective R M.carrier] :
    Module.Projective R
      ((ModuleCat.restrictScalars
        (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
          ((skewLaurentEquivalence R).functor.obj M)) :=
  Module.Projective.of_equiv (skewLaurentRestrictScalarsIso M).toLinearEquiv

end RestrictScalars

section EnoughProjectives

/-- The category of invertible difference modules over `(R, σ)` has enough projectives. -/
theorem enoughProjectives_skewLaurent : EnoughProjectives (FrobeniusModuleCat (σ : R →+* R)) :=
  (Equivalence.enoughProjectives_iff (skewLaurentEquivalence R)).mpr inferInstance

/-- The category of invertible difference modules over `(R, σ)` satisfies `HasExt.{u}`. -/
theorem hasExt_skewLaurent : HasExt.{u} (FrobeniusModuleCat (σ : R →+* R)) :=
  have := enoughProjectives_skewLaurent (R := R)
  hasExt_of_enoughProjectives _

end EnoughProjectives

section HomDiff

/-- The difference operator `f ↦ Φ_M ∘ f ∘ Φ_N⁻¹ - f` on `R`-linear maps `N →ₗ[R] M`. -/
@[expose] def homFrobeniusSubOne (N M : FrobeniusModuleCat (σ : R →+* R)) :
    (N.carrier →ₗ[R] M.carrier) →ₗ[(σ : R →+* R).eqLocus (RingHom.id R)]
      (N.carrier →ₗ[R] M.carrier) where
  toFun f :=
    { toFun := fun n ↦ M.frobenius (f (N.frobeniusEquiv.symm n)) - f n
      map_add' := fun x y ↦ by simp only [map_add]; abel
      map_smul' := fun r n ↦ by
        rw [RingHom.id_apply]
        have hr : (σ : R →+* R) ((σ).symm r) = r := (σ).apply_symm_apply r
        have hsm : N.frobeniusEquiv.symm (r • n) = (σ).symm r • N.frobeniusEquiv.symm n :=
          N.frobeniusEquiv.symm.map_smulₛₗ r n
        rw [hsm, LinearMap.map_smul, LinearMap.map_smulₛₗ, hr, LinearMap.map_smul, smul_sub] }
  map_add' f g := LinearMap.ext fun n ↦ by
    change M.frobenius (f (N.frobeniusEquiv.symm n) + g (N.frobeniusEquiv.symm n)) - (f n + g n) =
      (M.frobenius (f (N.frobeniusEquiv.symm n)) - f n) +
        (M.frobenius (g (N.frobeniusEquiv.symm n)) - g n)
    rw [map_add]
    abel
  map_smul' c f := LinearMap.ext fun n ↦ by
    have hc : (σ : R →+* R) (c : R) = c := c.prop
    change M.frobenius ((c : R) • f (N.frobeniusEquiv.symm n)) - (c : R) • f n =
      (c : R) • (M.frobenius (f (N.frobeniusEquiv.symm n)) - f n)
    rw [LinearMap.map_smulₛₗ, hc, smul_sub]

@[simp]
theorem homFrobeniusSubOne_apply {N M : FrobeniusModuleCat (σ : R →+* R)}
    (f : N.carrier →ₗ[R] M.carrier) (n : N.carrier) :
    homFrobeniusSubOne N M f n = M.frobenius (f (N.frobeniusEquiv.symm n)) - f n :=
  rfl

/-- Transfer of `R`-linear maps between `(res).obj (F.obj N)` and `N.carrier`. -/
def homAddEquivRestrictScalarsHom (N M : FrobeniusModuleCat (σ : R →+* R)) :
    (N.carrier →ₗ[R] M.carrier) ≃+
      ((ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
          ((skewLaurentEquivalence R).functor.obj N) ⟶
        (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
          ((skewLaurentEquivalence R).functor.obj M)) where
  toFun f := (skewLaurentRestrictScalarsIso N).inv ≫ ModuleCat.ofHom f ≫
    (skewLaurentRestrictScalarsIso M).hom
  invFun g :=
    ((skewLaurentRestrictScalarsIso N).hom ≫ g ≫ (skewLaurentRestrictScalarsIso M).inv).hom
  left_inv f := LinearMap.ext fun n ↦ by simp
  right_inv g := by ext x; simp
  map_add' f₁ f₂ := by ext x; simp

@[simp]
theorem homAddEquivRestrictScalarsHom_apply {N M : FrobeniusModuleCat (σ : R →+* R)}
    (f : N.carrier →ₗ[R] M.carrier)
    (x : (ModuleCat.restrictScalars
        (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
      ((skewLaurentEquivalence R).functor.obj N)) :
    homAddEquivRestrictScalarsHom N M f x =
      M.skewLaurentObjAddEquiv (f (N.skewLaurentObjAddEquiv.symm x)) := by
  change (skewLaurentRestrictScalarsIso M).hom (f ((skewLaurentRestrictScalarsIso N).inv x)) = _
  rw [skewLaurentRestrictScalarsIso_hom_apply, skewLaurentRestrictScalarsIso_inv_apply]

@[simp]
theorem homAddEquivRestrictScalarsHom_symm_apply {N M : FrobeniusModuleCat (σ : R →+* R)}
    (g : (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
        ((skewLaurentEquivalence R).functor.obj N) ⟶
      (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
        ((skewLaurentEquivalence R).functor.obj M))
    (n : N.carrier) :
    (homAddEquivRestrictScalarsHom N M).symm g n =
      M.skewLaurentObjAddEquiv.symm (g (N.skewLaurentObjAddEquiv n)) := by
  change (skewLaurentRestrictScalarsIso M).inv (g ((skewLaurentRestrictScalarsIso N).hom n)) = _
  rw [skewLaurentRestrictScalarsIso_hom_apply, skewLaurentRestrictScalarsIso_inv_apply]

/-- `homAddEquivRestrictScalarsHom` intertwines `homFrobeniusSubOne` with
`skewLaurentHomDiff`. -/
theorem homAddEquivRestrictScalarsHom_homFrobeniusSubOne
    (N M : FrobeniusModuleCat (σ : R →+* R)) (f : N.carrier →ₗ[R] M.carrier) :
    homAddEquivRestrictScalarsHom N M (homFrobeniusSubOne N M f) =
      ModuleCat.skewLaurentHomDiff ((skewLaurentEquivalence R).functor.obj N)
        ((skewLaurentEquivalence R).functor.obj M) (homAddEquivRestrictScalarsHom N M f) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  rw [ModuleCat.skewLaurentHomDiff_apply, homAddEquivRestrictScalarsHom_apply,
    homAddEquivRestrictScalarsHom_apply, homAddEquivRestrictScalarsHom_apply,
    homFrobeniusSubOne_apply]
  erw [map_sub]
  congr 1
  symm
  let x' : (skewLaurentEquivalence R).functor.obj N := x
  apply M.skewLaurentObjAddEquiv.symm.injective
  change M.skewLaurentObjAddEquiv.symm
      ((shiftUnit R : SkewMonoidAlgebra R (Multiplicative ℤ)) •
        M.skewLaurentObjAddEquiv (f (N.skewLaurentObjAddEquiv.symm
          ((↑((shiftUnit R)⁻¹) : SkewMonoidAlgebra R (Multiplicative ℤ)) • x')))) = _
  rw [M.skewLaurentObjAddEquiv_symm_shiftUnit_smul, AddEquiv.symm_apply_apply,
    N.skewLaurentObjAddEquiv_symm_shiftUnit_inv_smul, AddEquiv.symm_apply_apply]

end HomDiff

section Ext

private def kerHomAddEquivKerSkewLaurent (N M : FrobeniusModuleCat (σ : R →+* R)) :
    LinearMap.ker (ModuleCat.skewLaurentHomDiff ((skewLaurentEquivalence R).functor.obj N)
        ((skewLaurentEquivalence R).functor.obj M)) ≃+
      LinearMap.ker (homFrobeniusSubOne N M) where
  toFun g := ⟨(homAddEquivRestrictScalarsHom N M).symm g.val, by
    rw [LinearMap.mem_ker]
    apply (homAddEquivRestrictScalarsHom N M).injective
    rw [map_zero, homAddEquivRestrictScalarsHom_homFrobeniusSubOne, AddEquiv.apply_symm_apply,
      LinearMap.mem_ker.mp g.prop]⟩
  invFun f := ⟨homAddEquivRestrictScalarsHom N M f.val, by
    rw [LinearMap.mem_ker, ← homAddEquivRestrictScalarsHom_homFrobeniusSubOne,
      LinearMap.mem_ker.mp f.prop, map_zero]⟩
  left_inv g := Subtype.ext ((homAddEquivRestrictScalarsHom N M).apply_symm_apply g.val)
  right_inv f := Subtype.ext ((homAddEquivRestrictScalarsHom N M).symm_apply_apply f.val)
  map_add' g₁ g₂ := Subtype.ext (map_add _ g₁.val g₂.val)

/-- Additive equivalence between the cokernels of `skewLaurentHomDiff` and
`homFrobeniusSubOne`. -/
def cokerSkewLaurentAddEquivCokerHom (N M : FrobeniusModuleCat (σ : R →+* R)) :
    (((ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
          ((skewLaurentEquivalence R).functor.obj N) ⟶
        (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
          ((skewLaurentEquivalence R).functor.obj M)) ⧸
        LinearMap.range (ModuleCat.skewLaurentHomDiff ((skewLaurentEquivalence R).functor.obj N)
          ((skewLaurentEquivalence R).functor.obj M))) ≃+
      ((N.carrier →ₗ[R] M.carrier) ⧸ LinearMap.range (homFrobeniusSubOne N M)) :=
  ((Submodule.Quotient.equiv _
      ((LinearMap.range (homFrobeniusSubOne N M)).restrictScalars ℤ)
      (homAddEquivRestrictScalarsHom N M).symm.toIntLinearEquiv <| by
    ext f
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearMap.mem_range,
      LinearEquiv.coe_toLinearMap, AddEquiv.coe_toIntLinearEquiv]
    constructor
    · rintro ⟨g, ⟨h, rfl⟩, rfl⟩
      refine ⟨(homAddEquivRestrictScalarsHom N M).symm h, ?_⟩
      apply (homAddEquivRestrictScalarsHom N M).injective
      rw [homAddEquivRestrictScalarsHom_homFrobeniusSubOne, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply]
    · rintro ⟨h, rfl⟩
      refine ⟨ModuleCat.skewLaurentHomDiff ((skewLaurentEquivalence R).functor.obj N)
        ((skewLaurentEquivalence R).functor.obj M) (homAddEquivRestrictScalarsHom N M h),
        ⟨_, rfl⟩, ?_⟩
      rw [← homAddEquivRestrictScalarsHom_homFrobeniusSubOne,
        AddEquiv.symm_apply_apply]).trans
    (Submodule.Quotient.restrictScalarsEquiv ℤ _)).toAddEquiv

@[simp]
theorem cokerSkewLaurentAddEquivCokerHom_mk (N M : FrobeniusModuleCat (σ : R →+* R))
    (g : (ModuleCat.restrictScalars
        (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
        ((skewLaurentEquivalence R).functor.obj N) ⟶
      (ModuleCat.restrictScalars
        (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
        ((skewLaurentEquivalence R).functor.obj M)) :
    cokerSkewLaurentAddEquivCokerHom N M (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk ((homAddEquivRestrictScalarsHom N M).symm g) := by
  rw [cokerSkewLaurentAddEquivCokerHom]
  rfl

variable [HasExt.{w} (FrobeniusModuleCat
  ((MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ)) : R →+* R)))]

/-- `Ext⁰(N, M)` for difference modules is `ker (homFrobeniusSubOne N M)`. -/
def extZeroAddEquivKerHom (N M : FrobeniusModuleCat (σ : R →+* R)) :
    Ext.{w} N M 0 ≃+ LinearMap.ker (homFrobeniusSubOne N M) :=
  ((skewLaurentEquivalence R).extAddEquiv N M 0).trans
    ((ModuleCat.skewLaurentExtZeroAddEquiv ((skewLaurentEquivalence R).functor.obj N)
      ((skewLaurentEquivalence R).functor.obj M)).trans (kerHomAddEquivKerSkewLaurent N M))

@[simp]
theorem coe_extZeroAddEquivKerHom_mk₀ {N M : FrobeniusModuleCat (σ : R →+* R)} (f : N ⟶ M) :
    (extZeroAddEquivKerHom N M (Ext.mk₀ f) : N.carrier →ₗ[R] M.carrier) = f.hom.f.hom := by
  rw [extZeroAddEquivKerHom, AddEquiv.trans_apply, AddEquiv.trans_apply,
    Equivalence.extAddEquiv_apply, Ext.mapExactFunctor_mk₀]
  change (homAddEquivRestrictScalarsHom N M).symm
      (ModuleCat.skewLaurentExtZeroAddEquiv ((skewLaurentEquivalence R).functor.obj N)
        ((skewLaurentEquivalence R).functor.obj M)
        (Ext.mk₀ ((skewLaurentEquivalence R).functor.map f))).val = _
  rw [ModuleCat.coe_skewLaurentExtZeroAddEquiv_mk₀.{u, u, u}]
  exact LinearMap.ext fun n ↦ by
    rw [homAddEquivRestrictScalarsHom_symm_apply]
    erw [N.skewLaurentObjAddEquiv_map f n, AddEquiv.symm_apply_apply]

@[simp]
theorem extZeroAddEquivKerHom_symm_apply {N M : FrobeniusModuleCat (σ : R →+* R)}
    (f : LinearMap.ker (homFrobeniusSubOne N M)) :
    (extZeroAddEquivKerHom N M).symm f =
      Ext.mk₀ (homMkOfFrobenius (ModuleCat.ofHom f.val) (fun n ↦ by
        have hf : homFrobeniusSubOne N M f.val (N.frobenius n) = 0 := by
          rw [LinearMap.mem_ker.mp f.prop]; rfl
        rw [homFrobeniusSubOne_apply, N.frobeniusEquiv_symm_frobenius, sub_eq_zero] at hf
        exact hf.symm)) := by
  apply (extZeroAddEquivKerHom N M).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_extZeroAddEquivKerHom_mk₀, homMkOfFrobenius_hom_f]
  rfl

/-- `Ext¹(N, M)` for difference modules with `N` projective over `R` is the cokernel of
`homFrobeniusSubOne N M`. -/
def extOneAddEquivCokerHom (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Projective R N.carrier] :
    Ext.{w} N M 1 ≃+
      ((N.carrier →ₗ[R] M.carrier) ⧸ LinearMap.range (homFrobeniusSubOne N M)) :=
  ((skewLaurentEquivalence R).extAddEquiv N M 1).trans
    ((ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
      ((skewLaurentEquivalence R).functor.obj M)).trans (cokerSkewLaurentAddEquivCokerHom N M))

theorem extOneAddEquivCokerHom_apply (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Projective R N.carrier] (e : Ext.{w} N M 1) :
    extOneAddEquivCokerHom N M e =
      cokerSkewLaurentAddEquivCokerHom N M
        (ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
          ((skewLaurentEquivalence R).functor.obj M)
          ((skewLaurentEquivalence R).extAddEquiv N M 1 e)) := by
  rw [extOneAddEquivCokerHom, AddEquiv.trans_apply, AddEquiv.trans_apply]

private theorem extOneAddEquivCokerHom_symm_mk_eq {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Projective R N.carrier] (f : N.carrier →ₗ[R] M.carrier) :
    (extOneAddEquivCokerHom N M).symm (Submodule.Quotient.mk f) =
      ((skewLaurentEquivalence R).extAddEquiv N M 1).symm
        ((ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
          ((skewLaurentEquivalence R).functor.obj M)).symm
          (Submodule.Quotient.mk (homAddEquivRestrictScalarsHom N M f))) := by
  rw [extOneAddEquivCokerHom, AddEquiv.symm_trans_apply, AddEquiv.symm_trans_apply]
  refine congrArg ((skewLaurentEquivalence R).extAddEquiv N M 1).symm
    (congrArg (ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
      ((skewLaurentEquivalence R).functor.obj M)).symm ?_)
  apply (cokerSkewLaurentAddEquivCokerHom N M).injective
  rw [AddEquiv.apply_symm_apply]
  exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (homFrobeniusSubOne N M)))
    ((homAddEquivRestrictScalarsHom N M).symm_apply_apply f).symm

/-- Covariant naturality of `extOneAddEquivCokerHom` in the second argument. -/
@[simp]
theorem extOneAddEquivCokerHom_symm_mk_comp_mk₀
    {N M M' : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Projective R N.carrier] (f : N.carrier →ₗ[R] M.carrier) (g : M ⟶ M') :
    ((extOneAddEquivCokerHom N M).symm (Submodule.Quotient.mk f)).comp (Ext.mk₀ g)
        (add_zero 1) =
      (extOneAddEquivCokerHom N M').symm (Submodule.Quotient.mk (g.hom.f.hom ∘ₗ f)) := by
  apply ((skewLaurentEquivalence R).extAddEquiv N M' 1).injective
  rw [extOneAddEquivCokerHom_symm_mk_eq, extOneAddEquivCokerHom_symm_mk_eq,
    AddEquiv.apply_symm_apply, Equivalence.extAddEquiv_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← Equivalence.extAddEquiv_apply, AddEquiv.apply_symm_apply,
    ModuleCat.skewLaurentExtOneAddEquiv_symm_mk_comp_mk₀.{u, u, u}]
  congr 2
  ext x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, homAddEquivRestrictScalarsHom_apply,
    homAddEquivRestrictScalarsHom_apply]
  change ((skewLaurentEquivalence R).functor.map g) (M.skewLaurentObjAddEquiv _) = _
  rw [M.skewLaurentObjAddEquiv_map g _]
  rfl

/-- Contravariant naturality of `extOneAddEquivCokerHom` in the first argument. -/
@[simp]
theorem mk₀_comp_extOneAddEquivCokerHom_symm_mk
    {N' N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Projective R N'.carrier] [Module.Projective R N.carrier]
    (h : N' ⟶ N) (f : N.carrier →ₗ[R] M.carrier) :
    (Ext.mk₀ h).comp ((extOneAddEquivCokerHom N M).symm (Submodule.Quotient.mk f))
        (zero_add 1) =
      (extOneAddEquivCokerHom N' M).symm (Submodule.Quotient.mk (f ∘ₗ h.hom.f.hom)) := by
  apply ((skewLaurentEquivalence R).extAddEquiv N' M 1).injective
  rw [extOneAddEquivCokerHom_symm_mk_eq, extOneAddEquivCokerHom_symm_mk_eq,
    AddEquiv.apply_symm_apply, Equivalence.extAddEquiv_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← Equivalence.extAddEquiv_apply, AddEquiv.apply_symm_apply,
    ModuleCat.mk₀_comp_skewLaurentExtOneAddEquiv_symm_mk.{u, u, u}]
  congr 2
  ext x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, homAddEquivRestrictScalarsHom_apply,
    homAddEquivRestrictScalarsHom_apply]
  change M.skewLaurentObjAddEquiv (f (N.skewLaurentObjAddEquiv.symm
      (((skewLaurentEquivalence R).functor.map h) x))) =
    M.skewLaurentObjAddEquiv (f (h.hom.f (N'.skewLaurentObjAddEquiv.symm x)))
  erw [← N'.skewLaurentObjAddEquiv.apply_symm_apply x, N'.skewLaurentObjAddEquiv_map h,
    AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]

/-- Higher `Ext` groups out of a difference module that is projective over `R` vanish in degrees
at least `2`. -/
theorem subsingleton_ext_of_projective (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Projective R N.carrier] (n : ℕ) :
    Subsingleton (Ext.{w} N M (n + 2)) :=
  have := ModuleCat.subsingleton_ext_of_projective_restrictScalars.{u, u, u}
    ((skewLaurentEquivalence R).functor.obj N) ((skewLaurentEquivalence R).functor.obj M) n
  (skewLaurentEquivalence R).extAddEquiv N M (n + 2) |>.injective.subsingleton

end Ext

section DualTensor

/-- Linear equivalence identifying `(N.dual ⊗ M).carrier` with `N.carrier →ₗ[R] M.carrier`. -/
@[expose] def dualTensorHomLinearEquiv (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    (N.dual ⊗ M).carrier ≃ₗ[R] (N.carrier →ₗ[R] M.carrier) :=
  dualTensorHomEquiv R N.carrier M.carrier

@[simp]
theorem dualTensorHomLinearEquiv_tmul (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier]
    (f : Module.Dual R N.carrier) (m : M.carrier) (n : N.carrier) :
    dualTensorHomLinearEquiv N M ((f : N.dual.carrier) ⊗ₜ[R] m) n = f n • m :=
  rfl

/-- Under `dualTensorHomEquiv`, the operator `F^∨ ⊗ F - 1` on `N^∨ ⊗ M` becomes
`f ↦ Φ_M ∘ f ∘ Φ_N⁻¹ - f` on `N →ₗ[R] M`. -/
theorem dualTensorHomEquiv_frobeniusSubOne (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] (x : (N.dual ⊗ M).carrier) :
    dualTensorHomLinearEquiv N M ((N.dual ⊗ M).frobeniusSubOne x) =
      homFrobeniusSubOne N M (dualTensorHomLinearEquiv N M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f m =>
    apply LinearMap.ext
    intro n
    let f' : Module.Dual R N.carrier := f
    erw [frobeniusSubOne_apply, homFrobeniusSubOne_apply, tensor_frobenius_tmul, frobenius_dual,
      map_sub, LinearMap.sub_apply]
    change dualTensorHomLinearEquiv N M ((N.dualFrobenius f' : N.dual.carrier) ⊗ₜ[R]
        M.frobenius m) n - dualTensorHomLinearEquiv N M ((f' : N.dual.carrier) ⊗ₜ[R] m) n =
      M.frobenius (dualTensorHomLinearEquiv N M ((f' : N.dual.carrier) ⊗ₜ[R] m)
        (N.frobeniusEquiv.symm n)) -
        dualTensorHomLinearEquiv N M ((f' : N.dual.carrier) ⊗ₜ[R] m) n
    rw [dualTensorHomLinearEquiv_tmul, dualTensorHomLinearEquiv_tmul,
      dualTensorHomLinearEquiv_tmul, ← N.frobenius_frobeniusEquiv_symm n,
      N.dualFrobenius_apply_frobenius, N.frobenius_frobeniusEquiv_symm, LinearMap.map_smulₛₗ]
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]

/-- Linear isomorphism between `ker (F^∨ ⊗ F - 1)` and `ker (homFrobeniusSubOne N M)`. -/
def dualTensorEquivKerHom (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    LinearMap.ker (N.dual ⊗ M).frobeniusSubOne ≃ₗ[(σ : R →+* R).eqLocus (RingHom.id R)]
      LinearMap.ker (homFrobeniusSubOne N M) where
  toFun x := ⟨dualTensorHomLinearEquiv N M x.val, by
    have hx := LinearMap.mem_ker.mp x.prop
    rw [LinearMap.mem_ker, ← dualTensorHomEquiv_frobeniusSubOne N M, hx, map_zero]⟩
  invFun f := ⟨(dualTensorHomLinearEquiv N M).symm f.val, by
    rw [LinearMap.mem_ker]
    apply (dualTensorHomLinearEquiv N M).injective
    rw [dualTensorHomEquiv_frobeniusSubOne N M, LinearEquiv.apply_symm_apply, map_zero,
      LinearMap.mem_ker.mp f.prop]⟩
  left_inv x := Subtype.ext ((dualTensorHomLinearEquiv N M).symm_apply_apply x.val)
  right_inv f := Subtype.ext ((dualTensorHomLinearEquiv N M).apply_symm_apply f.val)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (dualTensorHomLinearEquiv N M) (c : R) x.val)

/-- Linear isomorphism between `(N^∨ ⊗ M) ⧸ (F^∨ ⊗ F - 1)` and the cokernel of
`homFrobeniusSubOne N M`. -/
def dualTensorEquivCokerHom (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    ((N.dual ⊗ M).carrier ⧸ LinearMap.range (N.dual ⊗ M).frobeniusSubOne)
        ≃ₗ[(σ : R →+* R).eqLocus (RingHom.id R)]
      ((N.carrier →ₗ[R] M.carrier) ⧸ LinearMap.range (homFrobeniusSubOne N M)) :=
  Submodule.Quotient.equiv _ _
    ((dualTensorHomLinearEquiv N M).restrictScalars
      ((σ : R →+* R).eqLocus (RingHom.id R))) <| by
    ext f
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      exact ⟨dualTensorHomLinearEquiv N M y, (dualTensorHomEquiv_frobeniusSubOne N M y).symm⟩
    · rintro ⟨g, rfl⟩
      refine ⟨(N.dual ⊗ M).frobeniusSubOne ((dualTensorHomLinearEquiv N M).symm g),
        ⟨_, rfl⟩, ?_⟩
      rw [dualTensorHomEquiv_frobeniusSubOne N M, LinearEquiv.apply_symm_apply]

variable [HasExt.{w} (FrobeniusModuleCat
  ((MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ)) : R →+* R)))]

/-- When `N` is finite projective over `R`,
`Ext⁰(N, M) ≃+ ker ((N.dual ⊗ M).frobeniusSubOne)`. -/
def extZeroAddEquivDualTensor (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    Ext.{w} N M 0 ≃+ LinearMap.ker (N.dual ⊗ M).frobeniusSubOne :=
  (extZeroAddEquivKerHom N M).trans (dualTensorEquivKerHom N M).symm.toAddEquiv

/-- When `N` is finite projective over `R`,
`Ext¹(N, M) ≃+ (N.dual ⊗ M).carrier ⧸ range ((N.dual ⊗ M).frobeniusSubOne)`. -/
def extOneAddEquivDualTensor (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    Ext.{w} N M 1 ≃+
      ((N.dual ⊗ M).carrier ⧸ LinearMap.range (N.dual ⊗ M).frobeniusSubOne) :=
  (extOneAddEquivCokerHom N M).trans (dualTensorEquivCokerHom N M).symm.toAddEquiv

/-- `Ext⁰(N, M)` is the degree-`0` Frobenius cohomology of `N.dual ⊗ M`. -/
def extZeroAddEquivHomology (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    Ext.{w} N M 0 ≃+ (N.dual ⊗ M).cochainComplex.homology 0 :=
  (extZeroAddEquivDualTensor N M).trans (N.dual ⊗ M).homologyZeroIso.toLinearEquiv.symm.toAddEquiv

/-- `Ext¹(N, M)` is the degree-`1` Frobenius cohomology of `N.dual ⊗ M`. -/
def extOneAddEquivHomology (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    Ext.{w} N M 1 ≃+ (N.dual ⊗ M).cochainComplex.homology 1 :=
  (extOneAddEquivDualTensor N M).trans (N.dual ⊗ M).homologyOneIso.toLinearEquiv.symm.toAddEquiv

@[simp]
theorem homologyZeroIso_hom_extZeroAddEquivHomology {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] (e : Ext.{w} N M 0) :
    (N.dual ⊗ M).homologyZeroIso.hom (extZeroAddEquivHomology N M e) =
      extZeroAddEquivDualTensor N M e :=
  (N.dual ⊗ M).homologyZeroIso.toLinearEquiv.apply_symm_apply (extZeroAddEquivDualTensor N M e)

@[simp]
theorem extOneAddEquivHomology_symm_homologyOneIso_inv
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier]
    (x : (N.dual ⊗ M).carrier ⧸ LinearMap.range (N.dual ⊗ M).frobeniusSubOne) :
    (extOneAddEquivHomology N M).symm ((N.dual ⊗ M).homologyOneIso.inv x) =
      (extOneAddEquivDualTensor N M).symm x :=
  congrArg (extOneAddEquivDualTensor N M).symm
    ((N.dual ⊗ M).homologyOneIso.toLinearEquiv.apply_symm_apply x)

end DualTensor

end

section Linear

variable (R : Type u) (k : Type v) [CommSemiring k] [CommRing R] [Algebra k R]
  [MulSemiringAction (Multiplicative ℤ) R] [SMulCommClass (Multiplicative ℤ) k R]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))

/-- A commutative semiring `k` whose action commutes with the shift maps into the fixed subring
`R^{σ = 1}`. -/
def fixedRingMapOfSMulComm : k →+* (σ : R →+* R).eqLocus (RingHom.id R) where
  toFun c := ⟨algebraMap k R c, RingHom.mem_eqLocus.mpr <| by
    change ofAdd (1 : ℤ) • (algebraMap k R c) = algebraMap k R c
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' c₁ c₂ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' c₁ c₂ := Subtype.ext (map_add _ _ _)

end Linear

section FieldLinear

variable {R : Type u} {k : Type v} [Field k] [CommRing R] [Algebra k R]
  [MulSemiringAction (Multiplicative ℤ) R] [SMulCommClass (Multiplicative ℤ) k R]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))

/-- Over `R[Φ, Φ⁻¹; σ]`, the identification of `Ext⁰` with `ker (homFrobeniusSubOne N M)` respects
scalar multiplication by `k`. -/
theorem skewLaurentExtZeroAddEquiv_smul (N M : FrobeniusModuleCat (σ : R →+* R)) (c : k)
    (α : Ext.{u} ((skewLaurentEquivalence R).functor.obj N)
      ((skewLaurentEquivalence R).functor.obj M) 0) :
    (homAddEquivRestrictScalarsHom N M).symm
        ((ModuleCat.skewLaurentExtZeroAddEquiv ((skewLaurentEquivalence R).functor.obj N)
          ((skewLaurentEquivalence R).functor.obj M)) (c • α)).val =
      (fixedRingMapOfSMulComm R k c) •
        (homAddEquivRestrictScalarsHom N M).symm
          ((ModuleCat.skewLaurentExtZeroAddEquiv ((skewLaurentEquivalence R).functor.obj N)
            ((skewLaurentEquivalence R).functor.obj M)) α).val := by
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective α
  rw [Ext.addEquiv₀_symm_apply, ← Ext.mk₀_smul c f,
    ModuleCat.coe_skewLaurentExtZeroAddEquiv_mk₀.{u, u, u},
    ModuleCat.coe_skewLaurentExtZeroAddEquiv_mk₀.{u, u, u}]
  ext n
  rw [homAddEquivRestrictScalarsHom_symm_apply, LinearMap.smul_apply,
    homAddEquivRestrictScalarsHom_symm_apply]
  change M.skewLaurentObjAddEquiv.symm
      (algebraMap k (SkewMonoidAlgebra R (Multiplicative ℤ)) c •
        f.hom (N.skewLaurentObjAddEquiv n)) =
    (fixedRingMapOfSMulComm R k c : R) •
      M.skewLaurentObjAddEquiv.symm (f.hom (N.skewLaurentObjAddEquiv n))
  rw [SkewMonoidAlgebra.coe_algebraMap]
  exact M.skewLaurentObjAddEquiv_symm_single_one_smul (algebraMap k R c) _

private theorem homAddEquivRestrictScalarsHom_comp_smul
    (N M : FrobeniusModuleCat (σ : R →+* R)) (c : k) (f : N.carrier →ₗ[R] M.carrier) :
    (homAddEquivRestrictScalarsHom N M f) ≫
        (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).map
          (c • 𝟙 ((skewLaurentEquivalence R).functor.obj M)) =
      homAddEquivRestrictScalarsHom N M ((fixedRingMapOfSMulComm R k c : R) • f) := by
  ext x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, homAddEquivRestrictScalarsHom_apply,
    homAddEquivRestrictScalarsHom_apply]
  let x' : (skewLaurentEquivalence R).functor.obj N := x
  change algebraMap k (SkewMonoidAlgebra R (Multiplicative ℤ)) c •
      M.skewLaurentObjAddEquiv (f (N.skewLaurentObjAddEquiv.symm x')) =
    M.skewLaurentObjAddEquiv (((fixedRingMapOfSMulComm R k c : R) • f)
      (N.skewLaurentObjAddEquiv.symm x'))
  rw [SkewMonoidAlgebra.coe_algebraMap]
  apply M.skewLaurentObjAddEquiv.symm.injective
  change M.skewLaurentObjAddEquiv.symm (single (1 : Multiplicative ℤ) (algebraMap k R c) •
      M.skewLaurentObjAddEquiv (f (N.skewLaurentObjAddEquiv.symm x'))) =
    M.skewLaurentObjAddEquiv.symm (M.skewLaurentObjAddEquiv (((fixedRingMapOfSMulComm R k c : R) •
      f) (N.skewLaurentObjAddEquiv.symm x')))
  rw [M.skewLaurentObjAddEquiv_symm_single_one_smul, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply]
  rfl

/-- Over `R[Φ, Φ⁻¹; σ]`, the identification of `Ext¹` with the cokernel of
`homFrobeniusSubOne N M` respects scalar multiplication by `k`. -/
theorem skewLaurentExtOneAddEquiv_smul (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Projective R N.carrier] (c : k)
    (α : Ext.{u} ((skewLaurentEquivalence R).functor.obj N)
      ((skewLaurentEquivalence R).functor.obj M) 1) :
    cokerSkewLaurentAddEquivCokerHom N M
        (ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
          ((skewLaurentEquivalence R).functor.obj M) (c • α)) =
      (fixedRingMapOfSMulComm R k c) •
        cokerSkewLaurentAddEquivCokerHom N M
          (ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
            ((skewLaurentEquivalence R).functor.obj M) α) := by
  let _ : Module.Projective R ((ModuleCat.restrictScalars
      (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
      ((skewLaurentEquivalence R).functor.obj N)) := projective_restrictScalars_skewLaurent N
  let e := (ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
    ((skewLaurentEquivalence R).functor.obj M)).trans (cokerSkewLaurentAddEquivCokerHom N M)
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (e α)
  have hα : α = e.symm (Submodule.Quotient.mk f) := by rw [hf, e.symm_apply_apply]
  rw [hα]
  have hsymm : ∀ g : N.carrier →ₗ[R] M.carrier,
      e.symm (Submodule.Quotient.mk g) =
        (ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
          ((skewLaurentEquivalence R).functor.obj M)).symm
          (Submodule.Quotient.mk (homAddEquivRestrictScalarsHom N M g)) := by
    intro g
    rw [AddEquiv.symm_trans_apply]
    congr 1
  rw [hsymm f, Ext.smul_eq_comp_mk₀,
    ModuleCat.skewLaurentExtOneAddEquiv_symm_mk_comp_mk₀.{u, u, u},
    homAddEquivRestrictScalarsHom_comp_smul]
  change e ((ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
      ((skewLaurentEquivalence R).functor.obj M)).symm
      (Submodule.Quotient.mk (homAddEquivRestrictScalarsHom N M
        ((fixedRingMapOfSMulComm R k c : R) • f)))) =
    (fixedRingMapOfSMulComm R k c) • e (e.symm (Submodule.Quotient.mk f))
  rw [← hsymm ((fixedRingMapOfSMulComm R k c : R) • f), e.apply_symm_apply, e.apply_symm_apply]
  rfl

end FieldLinear

end TauCeti.FrobeniusModuleCat
