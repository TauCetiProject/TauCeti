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
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Hom
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.Algebra.Ring.EqLocus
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
  identifications of `Ext⁰` and `Ext¹` are `k`-linear for the `k`-module structure of `Ext` over
  `R[Φ, Φ⁻¹; σ]`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.homAddEquivRestrictScalarsHom`: `R`-linear maps `N → M` as
  morphisms between the `R`-modules underlying the skew Laurent modules of `N` and `M`.
* `TauCeti.FrobeniusModuleCat.extZeroAddEquivKerHom` and
  `TauCeti.FrobeniusModuleCat.extOneAddEquivCokerHom`: `Ext⁰` and `Ext¹` as kernel and cokernel
  of `homFrobeniusSubOne`.
* `TauCeti.FrobeniusModuleCat.extZeroAddEquivHomologyDualTensor` and
  `TauCeti.FrobeniusModuleCat.extOneAddEquivHomologyDualTensor`: comparison with the Frobenius
  cohomology of `N.dual ⊗ M`.

## Main results

* `TauCeti.FrobeniusModuleCat.subsingleton_ext_of_projective`: `Extⁿ⁺²(N, M)` vanishes when `N` is
  projective over `R`.
* `TauCeti.FrobeniusModuleCat.extOneAddEquivCokerHom_symm_mk_comp_mk₀` and
  `TauCeti.FrobeniusModuleCat.mk₀_comp_extOneAddEquivCokerHom_symm_mk`: covariant and
  contravariant naturality of `extOneAddEquivCokerHom`.
* `TauCeti.FrobeniusModuleCat.extZeroAddEquivKerHom_extAddEquiv_symm_smul` and
  `TauCeti.FrobeniusModuleCat.extOneAddEquivCokerHom_extAddEquiv_symm_smul`: `k`-linearity of
  `extZeroAddEquivKerHom` and `extOneAddEquivCokerHom`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), Appendix A.7.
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

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))

section EnoughProjectives

/-- The category of invertible difference modules over `(R, σ)` has enough projectives. -/
instance enoughProjectives_skewLaurent : EnoughProjectives (FrobeniusModuleCat (σ : R →+* R)) :=
  (Equivalence.enoughProjectives_iff (skewLaurentEquivalence R)).mpr inferInstance

/-- The category of invertible difference modules over `(R, σ)` satisfies `HasExt.{u}`. -/
theorem hasExt_skewLaurent : HasExt.{u} (FrobeniusModuleCat (σ : R →+* R)) :=
  hasExt_of_enoughProjectives _

end EnoughProjectives

section HomDiff

/-- Additive equivalence between `N.carrier →ₗ[R] M.carrier` and `R`-linear maps between the
`R`-modules underlying `(skewLaurentEquivalence R).functor.obj N` and `.obj M`, given by
conjugation with `skewLaurentRestrictScalarsIso`. -/
def homAddEquivRestrictScalarsHom (N M : FrobeniusModuleCat (σ : R →+* R)) :
    (N.carrier →ₗ[R] M.carrier) ≃+
      ((ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
          ((skewLaurentEquivalence R).functor.obj N) ⟶
        (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
          ((skewLaurentEquivalence R).functor.obj M)) :=
  ModuleCat.homAddEquiv.symm.trans (Linear.homCongr ℤ (skewLaurentRestrictScalarsIso N)
    (skewLaurentRestrictScalarsIso M)).toAddEquiv

@[simp]
theorem homAddEquivRestrictScalarsHom_apply {N M : FrobeniusModuleCat (σ : R →+* R)}
    (f : N.carrier →ₗ[R] M.carrier)
    (x : (ModuleCat.restrictScalars
        (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).obj
      ((skewLaurentEquivalence R).functor.obj N)) :
    homAddEquivRestrictScalarsHom N M f x =
      M.skewLaurentObjAddEquiv (f (N.skewLaurentObjAddEquiv.symm x)) := by
  -- `homCongr` conjugates by the two isomorphisms; the statement reads its source element as an
  -- element of the forward image of `N`, which `skewLaurentRestrictScalarsIso_inv_apply` expects
  -- on the restricted module.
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
  -- The inverse of `homCongr` conjugates back by the two isomorphisms, read on elements.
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
  -- The subtraction is taken in the restricted module, which is the forward image of `M`.
  erw [map_sub]
  congr 1
  symm
  let x' : (skewLaurentEquivalence R).functor.obj N := x
  apply M.skewLaurentObjAddEquiv.symm.injective
  -- Restriction of scalars keeps the elements and the action of `Φ` and `Φ⁻¹`.
  change M.skewLaurentObjAddEquiv.symm
      ((shiftUnit R : SkewMonoidAlgebra R (Multiplicative ℤ)) •
        M.skewLaurentObjAddEquiv (f (N.skewLaurentObjAddEquiv.symm
          ((↑((shiftUnit R)⁻¹) : SkewMonoidAlgebra R (Multiplicative ℤ)) • x')))) = _
  rw [M.skewLaurentObjAddEquiv_symm_shiftUnit_smul, AddEquiv.symm_apply_apply,
    N.skewLaurentObjAddEquiv_symm_shiftUnit_inv_smul, AddEquiv.symm_apply_apply]

/-- `homAddEquivRestrictScalarsHom` sends the identity linear map to the identity morphism. -/
@[simp]
theorem homAddEquivRestrictScalarsHom_id (N : FrobeniusModuleCat (σ : R →+* R)) :
    homAddEquivRestrictScalarsHom N N LinearMap.id = 𝟙 _ := by
  ext x
  rw [homAddEquivRestrictScalarsHom_apply, LinearMap.id_apply, ModuleCat.id_apply]
  exact N.skewLaurentObjAddEquiv.apply_symm_apply x

/-- `homAddEquivRestrictScalarsHom` is natural in the target: postcomposing with the image of a
morphism `g : M ⟶ M'` composes the `R`-linear map with `g`. -/
theorem homAddEquivRestrictScalarsHom_comp_map {N M M' : FrobeniusModuleCat (σ : R →+* R)}
    (f : N.carrier →ₗ[R] M.carrier) (g : M ⟶ M') :
    homAddEquivRestrictScalarsHom N M f ≫
        (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).map
          ((skewLaurentEquivalence R).functor.map g) =
      homAddEquivRestrictScalarsHom N M' (g.hom.f.hom ∘ₗ f) := by
  ext x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, homAddEquivRestrictScalarsHom_apply,
    homAddEquivRestrictScalarsHom_apply]
  -- Restriction of scalars keeps the forward image of `g` on elements.
  change ((skewLaurentEquivalence R).functor.map g) (M.skewLaurentObjAddEquiv _) = _
  rw [M.skewLaurentObjAddEquiv_map g _, LinearMap.comp_apply]

/-- `homAddEquivRestrictScalarsHom` is natural in the source: precomposing with the image of a
morphism `h : N' ⟶ N` precomposes the `R`-linear map with `h`. -/
theorem map_comp_homAddEquivRestrictScalarsHom {N' N M : FrobeniusModuleCat (σ : R →+* R)}
    (h : N' ⟶ N) (f : N.carrier →ₗ[R] M.carrier) :
    (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).map
          ((skewLaurentEquivalence R).functor.map h) ≫
        homAddEquivRestrictScalarsHom N M f =
      homAddEquivRestrictScalarsHom N' M (f ∘ₗ h.hom.f.hom) := by
  ext x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, homAddEquivRestrictScalarsHom_apply,
    homAddEquivRestrictScalarsHom_apply]
  -- Restriction of scalars keeps the forward image of `h` on elements; `x` is an element of the
  -- forward image of `N'`.
  change M.skewLaurentObjAddEquiv (f (N.skewLaurentObjAddEquiv.symm
      (((skewLaurentEquivalence R).functor.map h) x))) =
    M.skewLaurentObjAddEquiv (f (h.hom.f (N'.skewLaurentObjAddEquiv.symm x)))
  erw [← N'.skewLaurentObjAddEquiv.apply_symm_apply x, N'.skewLaurentObjAddEquiv_map h,
    AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]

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
      Submodule.Quotient.mk ((homAddEquivRestrictScalarsHom N M).symm g) :=
  (rfl)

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
  -- `kerHomAddEquivKerSkewLaurent` transports the underlying map along
  -- `homAddEquivRestrictScalarsHom`.
  change (homAddEquivRestrictScalarsHom N M).symm
      (ModuleCat.skewLaurentExtZeroAddEquiv ((skewLaurentEquivalence R).functor.obj N)
        ((skewLaurentEquivalence R).functor.obj M)
        (Ext.mk₀ ((skewLaurentEquivalence R).functor.map f))).val = _
  rw [ModuleCat.coe_skewLaurentExtZeroAddEquiv_mk₀.{u, u, u}]
  exact LinearMap.ext fun n ↦ by
    rw [homAddEquivRestrictScalarsHom_symm_apply]
    -- Restriction of scalars keeps the forward image of `f` on elements, which `rw` cannot see.
    erw [N.skewLaurentObjAddEquiv_map f n, AddEquiv.symm_apply_apply]

@[simp]
theorem extZeroAddEquivKerHom_symm_apply {N M : FrobeniusModuleCat (σ : R →+* R)}
    (f : LinearMap.ker (homFrobeniusSubOne N M)) :
    (extZeroAddEquivKerHom N M).symm f =
      Ext.mk₀ (homMkOfFrobenius (ModuleCat.ofHom f.val) (fun n ↦ by
        have hf : homFrobeniusSubOne N M f.val (N.frobenius n) = 0 := by
          rw [LinearMap.mem_ker.mp f.prop, LinearMap.zero_apply]
        rw [homFrobeniusSubOne_apply, N.frobeniusEquiv_symm_frobenius, sub_eq_zero] at hf
        exact hf.symm)) := by
  apply (extZeroAddEquivKerHom N M).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_extZeroAddEquivKerHom_mk₀, homMkOfFrobenius_hom_f, ModuleCat.hom_ofHom]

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
    ModuleCat.skewLaurentExtOneAddEquiv_symm_mk_comp_mk₀.{u, u, u},
    homAddEquivRestrictScalarsHom_comp_map]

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
    ModuleCat.mk₀_comp_skewLaurentExtOneAddEquiv_symm_mk.{u, u, u},
    map_comp_homAddEquivRestrictScalarsHom]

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

variable [HasExt.{w} (FrobeniusModuleCat
  ((MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ)) : R →+* R)))]

/-- When `N` is finite projective over `R`,
`Ext⁰(N, M) ≃+ ker ((N.dual ⊗ M).frobeniusSubOne)`. -/
def extZeroAddEquivDualTensor (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    Ext.{w} N M 0 ≃+ LinearMap.ker (N.dual ⊗ M).frobeniusSubOne :=
  (extZeroAddEquivKerHom N M).trans (dualTensorEquivKerHom N M).symm.toAddEquiv

@[simp]
theorem dualTensorEquivKerHom_extZeroAddEquivDualTensor
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] (e : Ext.{w} N M 0) :
    dualTensorEquivKerHom N M (extZeroAddEquivDualTensor N M e) =
      extZeroAddEquivKerHom N M e :=
  (dualTensorEquivKerHom N M).apply_symm_apply (extZeroAddEquivKerHom N M e)

@[simp]
theorem dualTensorHomLinearEquiv_extZeroAddEquivDualTensor
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] (e : Ext.{w} N M 0) :
    dualTensorHomLinearEquiv N M (extZeroAddEquivDualTensor N M e) =
      (extZeroAddEquivKerHom N M e : N.carrier →ₗ[R] M.carrier) := by
  rw [← coe_dualTensorEquivKerHom_apply, dualTensorEquivKerHom_extZeroAddEquivDualTensor]

@[simp]
theorem extZeroAddEquivDualTensor_symm_apply
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier]
    (x : LinearMap.ker (N.dual ⊗ M).frobeniusSubOne) :
    (extZeroAddEquivDualTensor N M).symm x =
      (extZeroAddEquivKerHom N M).symm (dualTensorEquivKerHom N M x) := by
  rw [extZeroAddEquivDualTensor, AddEquiv.symm_trans_apply]
  rfl

/-- When `N` is finite projective over `R`,
`Ext¹(N, M) ≃+ (N.dual ⊗ M).carrier ⧸ range ((N.dual ⊗ M).frobeniusSubOne)`. -/
def extOneAddEquivDualTensor (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    Ext.{w} N M 1 ≃+
      ((N.dual ⊗ M).carrier ⧸ LinearMap.range (N.dual ⊗ M).frobeniusSubOne) :=
  (extOneAddEquivCokerHom N M).trans (dualTensorEquivCokerHom N M).symm.toAddEquiv

@[simp]
theorem dualTensorEquivCokerHom_extOneAddEquivDualTensor
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] (e : Ext.{w} N M 1) :
    dualTensorEquivCokerHom N M (extOneAddEquivDualTensor N M e) =
      extOneAddEquivCokerHom N M e :=
  (dualTensorEquivCokerHom N M).apply_symm_apply (extOneAddEquivCokerHom N M e)

@[simp]
theorem extOneAddEquivDualTensor_symm_mk
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier]
    (x : (N.dual ⊗ M).carrier) :
    (extOneAddEquivDualTensor N M).symm (Submodule.Quotient.mk x) =
      (extOneAddEquivCokerHom N M).symm
        (Submodule.Quotient.mk (dualTensorHomLinearEquiv N M x)) := by
  rw [extOneAddEquivDualTensor, AddEquiv.symm_trans_apply]
  exact congrArg (extOneAddEquivCokerHom N M).symm (dualTensorEquivCokerHom_mk N M x)

/-- `Ext⁰(N, M)` is the degree-`0` Frobenius cohomology of `N.dual ⊗ M`. -/
def extZeroAddEquivHomologyDualTensor (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    Ext.{w} N M 0 ≃+ (N.dual ⊗ M).cochainComplex.homology 0 :=
  (extZeroAddEquivDualTensor N M).trans (N.dual ⊗ M).homologyZeroIso.toLinearEquiv.symm.toAddEquiv

/-- `Ext¹(N, M)` is the degree-`1` Frobenius cohomology of `N.dual ⊗ M`. -/
def extOneAddEquivHomologyDualTensor (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] :
    Ext.{w} N M 1 ≃+ (N.dual ⊗ M).cochainComplex.homology 1 :=
  (extOneAddEquivDualTensor N M).trans (N.dual ⊗ M).homologyOneIso.toLinearEquiv.symm.toAddEquiv

@[simp]
theorem homologyZeroIso_hom_extZeroAddEquivHomologyDualTensor
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] (e : Ext.{w} N M 0) :
    (N.dual ⊗ M).homologyZeroIso.hom (extZeroAddEquivHomologyDualTensor N M e) =
      extZeroAddEquivDualTensor N M e :=
  (N.dual ⊗ M).homologyZeroIso.toLinearEquiv.apply_symm_apply (extZeroAddEquivDualTensor N M e)

@[simp]
theorem extZeroAddEquivHomologyDualTensor_symm_homologyZeroIso_inv
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier]
    (x : LinearMap.ker (N.dual ⊗ M).frobeniusSubOne) :
    (extZeroAddEquivHomologyDualTensor N M).symm ((N.dual ⊗ M).homologyZeroIso.inv x) =
      (extZeroAddEquivDualTensor N M).symm x :=
  congrArg (extZeroAddEquivDualTensor N M).symm
    ((N.dual ⊗ M).homologyZeroIso.toLinearEquiv.apply_symm_apply x)

@[simp]
theorem homologyOneIso_hom_extOneAddEquivHomologyDualTensor
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier] (e : Ext.{w} N M 1) :
    (N.dual ⊗ M).homologyOneIso.hom (extOneAddEquivHomologyDualTensor N M e) =
      extOneAddEquivDualTensor N M e :=
  (N.dual ⊗ M).homologyOneIso.toLinearEquiv.apply_symm_apply (extOneAddEquivDualTensor N M e)

@[simp]
theorem extOneAddEquivHomologyDualTensor_symm_homologyOneIso_inv
    {N M : FrobeniusModuleCat (σ : R →+* R)}
    [Module.Finite R N.carrier] [Module.Projective R N.carrier]
    (x : (N.dual ⊗ M).carrier ⧸ LinearMap.range (N.dual ⊗ M).frobeniusSubOne) :
    (extOneAddEquivHomologyDualTensor N M).symm ((N.dual ⊗ M).homologyOneIso.inv x) =
      (extOneAddEquivDualTensor N M).symm x :=
  congrArg (extOneAddEquivDualTensor N M).symm
    ((N.dual ⊗ M).homologyOneIso.toLinearEquiv.apply_symm_apply x)

end DualTensor

end

section Linear

variable {R : Type u} {k : Type v} [Field k] [CommRing R] [Algebra k R]
  [MulSemiringAction (Multiplicative ℤ) R] [SMulCommClass (Multiplicative ℤ) k R]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))

private theorem homAddEquivRestrictScalarsHom_comp_smul
    (N M : FrobeniusModuleCat (σ : R →+* R)) (c : k) (f : N.carrier →ₗ[R] M.carrier) :
    (homAddEquivRestrictScalarsHom N M f) ≫
        (ModuleCat.restrictScalars
          (singleOneRingHom : R →+* SkewMonoidAlgebra R (Multiplicative ℤ))).map
          (c • 𝟙 ((skewLaurentEquivalence R).functor.obj M)) =
      homAddEquivRestrictScalarsHom N M (algebraMap k R c • f) := by
  ext x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, homAddEquivRestrictScalarsHom_apply,
    homAddEquivRestrictScalarsHom_apply]
  let x' : (skewLaurentEquivalence R).functor.obj N := x
  apply M.skewLaurentObjAddEquiv.symm.injective
  -- Restriction of scalars keeps elements, and `c • 𝟙` acts by the scalar `algebraMap k D c`.
  change M.skewLaurentObjAddEquiv.symm (algebraMap k (SkewMonoidAlgebra R (Multiplicative ℤ)) c •
      M.skewLaurentObjAddEquiv (f (N.skewLaurentObjAddEquiv.symm x'))) =
    M.skewLaurentObjAddEquiv.symm (M.skewLaurentObjAddEquiv ((algebraMap k R c • f)
      (N.skewLaurentObjAddEquiv.symm x')))
  rw [SkewMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    M.skewLaurentObjAddEquiv_symm_single_one_smul,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, LinearMap.smul_apply]

variable [HasExt.{w} (FrobeniusModuleCat
  ((MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ)) : R →+* R)))]

private theorem coe_extZeroAddEquivKerHom_extAddEquiv_symm (N M : FrobeniusModuleCat (σ : R →+* R))
    (β : Ext.{u} ((skewLaurentEquivalence R).functor.obj N)
      ((skewLaurentEquivalence R).functor.obj M) 0) :
    (extZeroAddEquivKerHom N M (((skewLaurentEquivalence R).extAddEquiv N M 0).symm β) :
        N.carrier →ₗ[R] M.carrier) =
      (homAddEquivRestrictScalarsHom N M).symm
        (ModuleCat.skewLaurentExtZeroAddEquiv ((skewLaurentEquivalence R).functor.obj N)
          ((skewLaurentEquivalence R).functor.obj M) β).val := by
  rw [extZeroAddEquivKerHom, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    AddEquiv.trans_apply]
  rfl

/-- `extZeroAddEquivKerHom` is `k`-linear for the `k`-module structure of `Ext⁰` over
`R[Φ, Φ⁻¹; σ]`: scalars of `k` act on `ker (homFrobeniusSubOne N M)` through the fixed ring. -/
theorem extZeroAddEquivKerHom_extAddEquiv_symm_smul (N M : FrobeniusModuleCat (σ : R →+* R))
    (c : k) (α : Ext.{u} ((skewLaurentEquivalence R).functor.obj N)
      ((skewLaurentEquivalence R).functor.obj M) 0) :
    extZeroAddEquivKerHom N M (((skewLaurentEquivalence R).extAddEquiv N M 0).symm (c • α)) =
      MulSemiringAction.algebraMapEqLocus (R := R) (Multiplicative ℤ) k (ofAdd (1 : ℤ)) c •
        extZeroAddEquivKerHom N M (((skewLaurentEquivalence R).extAddEquiv N M 0).symm α) := by
  apply Subtype.ext
  rw [SetLike.val_smul, coe_extZeroAddEquivKerHom_extAddEquiv_symm,
    coe_extZeroAddEquivKerHom_extAddEquiv_symm]
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective α
  rw [Ext.addEquiv₀_symm_apply, ← Ext.mk₀_smul c f,
    ModuleCat.coe_skewLaurentExtZeroAddEquiv_mk₀.{u, u, u},
    ModuleCat.coe_skewLaurentExtZeroAddEquiv_mk₀.{u, u, u}]
  ext n
  rw [homAddEquivRestrictScalarsHom_symm_apply, LinearMap.smul_apply,
    homAddEquivRestrictScalarsHom_symm_apply, Subring.smul_def,
    MulSemiringAction.coe_algebraMapEqLocus_apply]
  -- Restriction of scalars keeps elements, and `c • f` acts by the scalar `algebraMap k D c`.
  change M.skewLaurentObjAddEquiv.symm
      (algebraMap k (SkewMonoidAlgebra R (Multiplicative ℤ)) c •
        f.hom (N.skewLaurentObjAddEquiv n)) =
    algebraMap k R c • M.skewLaurentObjAddEquiv.symm (f.hom (N.skewLaurentObjAddEquiv n))
  rw [SkewMonoidAlgebra.coe_algebraMap, Function.comp_apply]
  exact M.skewLaurentObjAddEquiv_symm_single_one_smul (algebraMap k R c) _

/-- `extOneAddEquivCokerHom` is `k`-linear for the `k`-module structure of `Ext¹` over
`R[Φ, Φ⁻¹; σ]`: scalars of `k` act on the cokernel of `homFrobeniusSubOne N M` through the fixed
ring. -/
theorem extOneAddEquivCokerHom_extAddEquiv_symm_smul (N M : FrobeniusModuleCat (σ : R →+* R))
    [Module.Projective R N.carrier] (c : k)
    (α : Ext.{u} ((skewLaurentEquivalence R).functor.obj N)
      ((skewLaurentEquivalence R).functor.obj M) 1) :
    extOneAddEquivCokerHom N M (((skewLaurentEquivalence R).extAddEquiv N M 1).symm (c • α)) =
      MulSemiringAction.algebraMapEqLocus (R := R) (Multiplicative ℤ) k (ofAdd (1 : ℤ)) c •
        extOneAddEquivCokerHom N M (((skewLaurentEquivalence R).extAddEquiv N M 1).symm α) := by
  rw [extOneAddEquivCokerHom_apply, extOneAddEquivCokerHom_apply, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]
  let e := (ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
    ((skewLaurentEquivalence R).functor.obj M)).trans (cokerSkewLaurentAddEquivCokerHom N M)
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (e α)
  have hα : α = e.symm (Submodule.Quotient.mk f) := by rw [hf, e.symm_apply_apply]
  have hsymm (g : N.carrier →ₗ[R] M.carrier) :
      e.symm (Submodule.Quotient.mk g) =
        (ModuleCat.skewLaurentExtOneAddEquiv ((skewLaurentEquivalence R).functor.obj N)
          ((skewLaurentEquivalence R).functor.obj M)).symm
          (Submodule.Quotient.mk (homAddEquivRestrictScalarsHom N M g)) := by
    rw [AddEquiv.symm_trans_apply]
    congr 1
  rw [hα, hsymm f, Ext.smul_eq_comp_mk₀,
    ModuleCat.skewLaurentExtOneAddEquiv_symm_mk_comp_mk₀.{u, u, u},
    homAddEquivRestrictScalarsHom_comp_smul, ← hsymm, ← AddEquiv.trans_apply,
    ← AddEquiv.trans_apply]
  -- Both sides now apply `e` and `e.symm` in turn.
  change e (e.symm (Submodule.Quotient.mk (algebraMap k R c • f))) =
    _ • e (e.symm (Submodule.Quotient.mk f))
  rw [e.apply_symm_apply, e.apply_symm_apply, ← Submodule.Quotient.mk_smul, Subring.smul_def,
    MulSemiringAction.coe_algebraMapEqLocus_apply]

end Linear

end TauCeti.FrobeniusModuleCat
