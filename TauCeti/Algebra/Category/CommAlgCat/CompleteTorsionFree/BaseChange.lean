/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion.Basic
public import TauCeti.Algebra.Category.CommAlgCat.CompleteTorsionFree.Basic
public import TauCeti.Algebra.Regular.SMul
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic

import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Completed base change of `p`-complete `p`-torsion-free algebras

Let `p` be a natural number and `Λ` an `S`-algebra. Restriction of scalars sends `p`-complete
`p`-torsion-free `Λ`-algebras to `p`-complete `p`-torsion-free `S`-algebras. When `Λ` is flat over
`S`, completed base change `D ↦ (Λ ⊗[S] D)^` goes the other way and is left adjoint to it. On
underlying `S`-modules, the map `Λ ⊗[S] D → (Λ ⊗[S] D)^` to the completion is an isomorphism modulo
`p`.

## Main definitions and results

* `TauCeti.CompleteTorsionFreeAlg.restrictScalars`,
  `TauCeti.CompleteTorsionFreeAlg.completedExtendScalars`: the two functors, and
  `TauCeti.CompleteTorsionFreeAlg.completedExtendRestrictScalarsAdj` the
  adjunction, with its unit `x ↦ 1 ⊗ x` and its inverse hom-set equivalence
  (`completedExtendRestrictScalarsAdj_homEquiv_symm_apply_of`).
* `TauCeti.CompleteTorsionFreeAlg.toModuleCat`: the underlying `S`-module, which is derived
  `(p)`-complete and `p`-torsion-free (`isDerivedComplete_toModuleCat_obj`,
  `isSMulRegular_toModuleCat_obj`).
* `TauCeti.CompleteTorsionFreeAlg.toCompletedExtendScalars`: the natural map
  `Λ ⊗[S] D → (Λ ⊗[S] D)^` of `S`-module functors; composed with the quotient of the target by
  `p`, it is a reduction modulo `p` (`isSMulReductionMod_mkQ_toCompletedExtendScalars`).

## Provenance

Adapted from `New.Variety.crysBaseChange`, `New.Variety.toCrysBaseChange`,
`New.Variety.crysBaseChangeAdj` and the reduction step of
`New.Variety.bijective_pullₗ_toCrysBaseChange` in
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the base is a `p`-complete discrete
valuation ring and the target the period ring `A_max`; here `Λ` is any flat `S`-algebra.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct Pointwise

universe u

namespace TauCeti.CompleteTorsionFreeAlg

variable (p : ℕ) (S Λ : Type u) [CommRing S] [CommRing Λ] [Algebra S Λ]

/-- Restriction of scalars along `S → Λ`, from `p`-complete `p`-torsion-free `Λ`-algebras to
`p`-complete `p`-torsion-free `S`-algebras. -/
noncomputable abbrev restrictScalars : CompleteTorsionFreeAlg p Λ ⥤ CompleteTorsionFreeAlg p S :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars (algebraMap S Λ))
    fun B ↦ B.property

/-- Restriction of scalars keeps the underlying ring. -/
@[simp]
theorem restrictScalars_obj_obj (B : CompleteTorsionFreeAlg p Λ) :
    ((restrictScalars p S Λ).obj B).obj = (CommAlgCat.restrictScalars (algebraMap S Λ)).obj B.obj :=
  rfl

/-- Restriction of scalars keeps the underlying ring map. -/
@[simp]
theorem restrictScalars_map_hom {B B' : CompleteTorsionFreeAlg p Λ} (f : B ⟶ B') :
    ((restrictScalars p S Λ).map f).hom = (CommAlgCat.restrictScalars (algebraMap S Λ)).map f.hom :=
  rfl

/-- The underlying `S`-module of a `p`-complete `p`-torsion-free `S`-algebra. -/
noncomputable abbrev toModuleCat : CompleteTorsionFreeAlg p S ⥤ ModuleCat.{u} S :=
  ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{u} S) (AlgCat.{u} S) ⋙
    forget₂ (AlgCat.{u} S) (ModuleCat.{u} S)

/-- A `p`-complete `p`-torsion-free `S`-algebra is derived `(p)`-complete as an `S`-module. -/
theorem isDerivedComplete_toModuleCat_obj (B : CompleteTorsionFreeAlg p S) :
    IsDerivedComplete (Ideal.span {(p : S)}) ((toModuleCat p S).obj B) := by
  have h : IsDerivedComplete (Ideal.span {(p : B.obj)}) B.obj := IsDerivedComplete.of_isAdicComplete
  rw [← Ideal.map_span_natCast (algebraMap S B.obj) p] at h
  exact (isDerivedComplete_map_iff (W := S) (S := B.obj) (M' := B.obj)).1 h

/-- A `p`-complete `p`-torsion-free `S`-algebra is `p`-torsion-free as an `S`-module. -/
theorem isSMulRegular_toModuleCat_obj (B : CompleteTorsionFreeAlg p S) :
    IsSMulRegular ((toModuleCat p S).obj B) (p : S) :=
  (isSMulRegular_algebraMap_iff (A := B.obj) (M := B.obj) (r := (p : S))).mp (by
    rw [map_natCast]
    exact B.property.2)

variable [Module.Flat S Λ]

/-- **Completed base change** `D ↦ (Λ ⊗[S] D)^` from `p`-complete `p`-torsion-free `S`-algebras
to `p`-complete `p`-torsion-free `Λ`-algebras, for a flat `S`-algebra `Λ`. -/
@[expose] noncomputable def completedExtendScalars :
    CompleteTorsionFreeAlg p S ⥤ CompleteTorsionFreeAlg p Λ :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
      CommAlgCat.completedExtendScalars.{u, u, u} S Λ (Ideal.span {(p : S)})
        (show (Ideal.span {(p : S)}).FG from Submodule.fg_span_singleton _) ⋙ ObjectProperty.ι _)
    fun D ↦ by
      let X := (CommAlgCat.completedExtendScalars.{u, u, u} S Λ (Ideal.span {(p : S)})
        (show (Ideal.span {(p : S)}).FG from Submodule.fg_span_singleton _)).obj D.obj
      have hJ : ((Ideal.span {(p : S)}).map (algebraMap S Λ)).map (algebraMap Λ X.obj) =
          Ideal.span {(p : X.obj)} := by
        simp only [Ideal.map_span_natCast]
      refine ⟨hJ ▸ X.property, ?_⟩
      have hD : IsSMulRegular D.obj (p : S) := isSMulRegular_toModuleCat_obj p S D
      have h := CommAlgCat.isSMulRegular_completedExtendScalars_obj.{u, u, u} S Λ (p : S) D.obj hD
      have h' := (isSMulRegular_algebraMap_iff (A := X.obj) (M := X.obj)
        (r := algebraMap S Λ (p : S))).mpr h
      rw [map_natCast, map_natCast] at h'
      exact h'

/-- `p`-complete `p`-torsion-free `Λ`-algebras are complete for the image of `(p)` from `S`. -/
private noncomputable abbrev toAdicCompleteAlg :
    CompleteTorsionFreeAlg p Λ ⥤
      CommAlgCat.AdicCompleteAlg.{u, u} Λ ((Ideal.span {(p : S)}).map (algebraMap S Λ)) :=
  ObjectProperty.ιOfLE fun B hB ↦ by
    have hJ : ((Ideal.span {(p : S)}).map (algebraMap S Λ)).map (algebraMap Λ B) =
        Ideal.span {(p : B)} := by
      simp only [Ideal.map_span_natCast]
    exact hJ.symm ▸ hB.1

/-- Completed base change is left adjoint to restriction of scalars on `p`-complete
`p`-torsion-free algebras. -/
noncomputable def completedExtendRestrictScalarsAdj :
    completedExtendScalars p S Λ ⊣ restrictScalars p S Λ :=
  (CommAlgCat.completedExtendRestrictScalarsAdj.{u, u, u} S Λ (Ideal.span {(p : S)})
    (show (Ideal.span {(p : S)}).FG from Submodule.fg_span_singleton _)).restrictFullyFaithful
    (iC := ObjectProperty.ι _) (iD := toAdicCompleteAlg p S Λ) (ObjectProperty.fullyFaithfulι _)
    -- Both squares commute on the nose: the two functors are lifts of the `CommAlgCat` functors.
    (ObjectProperty.fullyFaithfulιOfLE _) (eqToIso rfl) (eqToIso rfl)

/-- Underlying algebra of `completedExtendScalars`: the `p`-adic completion of `Λ ⊗[S] D`. -/
@[simp]
theorem completedExtendScalars_obj_obj (D : CompleteTorsionFreeAlg p S) :
    ((completedExtendScalars p S Λ).obj D).obj =
      ((CommAlgCat.completedExtendScalars.{u, u, u} S Λ (Ideal.span {(p : S)})
        (show (Ideal.span {(p : S)}).FG from Submodule.fg_span_singleton _)).obj D.obj).obj :=
  rfl

/-- Underlying ring map of `completedExtendScalars`: the completed base change of the map. -/
@[simp]
theorem completedExtendScalars_map_hom {D D' : CompleteTorsionFreeAlg p S} (f : D ⟶ D') :
    ((completedExtendScalars p S Λ).map f).hom =
      ((CommAlgCat.completedExtendScalars.{u, u, u} S Λ (Ideal.span {(p : S)})
        (show (Ideal.span {(p : S)}).FG from Submodule.fg_span_singleton _)).map f.hom).hom :=
  rfl

/-- Element-level evaluation of the hom-set equivalence of `completedExtendRestrictScalarsAdj`:
the map `D → B` attached to `f : (Λ ⊗[S] D)^ → B` is `x ↦ f (1 ⊗ x)`. -/
@[simp]
theorem completedExtendRestrictScalarsAdj_homEquiv_apply_hom (D : CompleteTorsionFreeAlg p S)
    (B : CompleteTorsionFreeAlg p Λ) (f : (completedExtendScalars p S Λ).obj D ⟶ B) (x : D.obj) :
    dsimp% only [ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj]
      ((((completedExtendRestrictScalarsAdj p S Λ).homEquiv D B f).hom).hom x =
        f.hom.hom (AdicCompletion.of
          (((Ideal.span {(p : S)}).map (algebraMap S Λ)).map (algebraMap Λ (Λ ⊗[S] D.obj)))
          (Λ ⊗[S] D.obj) ((1 : Λ) ⊗ₜ[S] x))) := by
  rw [completedExtendRestrictScalarsAdj, Adjunction.restrictFullyFaithful_homEquiv_apply]
  simp [CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom.{u, u, u} S Λ _ _ D.obj x]
  -- What is left is `eqToIso rfl`, an identity, and the restriction of `f` to the underlying
  -- `CommAlgCat` map, which is `f.hom` by definition of the full subcategory.
  rfl

/-- Element-level evaluation of the unit of `completedExtendRestrictScalarsAdj`:
`x ↦ 1 ⊗ x`. -/
theorem completedExtendRestrictScalarsAdj_unit_app_hom (D : CompleteTorsionFreeAlg p S)
    (x : D.obj) :
    dsimp% only [Functor.id_obj, Functor.comp_obj, ObjectProperty.ι_obj,
      ObjectProperty.lift_obj_obj]
      ((((completedExtendRestrictScalarsAdj p S Λ).unit.app D).hom).hom x =
        AdicCompletion.of
          (((Ideal.span {(p : S)}).map (algebraMap S Λ)).map (algebraMap Λ (Λ ⊗[S] D.obj)))
          (Λ ⊗[S] D.obj) ((1 : Λ) ⊗ₜ[S] x)) := by
  rw [← Adjunction.homEquiv_id]
  exact completedExtendRestrictScalarsAdj_homEquiv_apply_hom p S Λ D _ (𝟙 _) x


/-- The ideal of `Λ ⊗[S] D` along which `completedExtendScalars` completes: the extension of
`(p)` from `S`. -/
noncomputable abbrev extendScalarsIdeal (D : CompleteTorsionFreeAlg p S) : Ideal (Λ ⊗[S] D.obj) :=
  ((Ideal.span {(p : S)}).map (algebraMap S Λ)).map (algebraMap Λ (Λ ⊗[S] D.obj))

/-- Element-level evaluation of the inverse hom-set equivalence of
`completedExtendRestrictScalarsAdj` on pure tensors: the extension of `g : D → B` to
`(Λ ⊗[S] D)^` sends `a ⊗ x` to `a • g x`. -/
theorem completedExtendRestrictScalarsAdj_homEquiv_symm_apply_of (D : CompleteTorsionFreeAlg p S)
    (B : CompleteTorsionFreeAlg p Λ) (g : D ⟶ (restrictScalars p S Λ).obj B) (a : Λ)
    (x : D.obj) :
    (((completedExtendRestrictScalarsAdj p S Λ).homEquiv D B).symm g).hom.hom
      (AdicCompletion.of (extendScalarsIdeal p S Λ D) (Λ ⊗[S] D.obj) (a ⊗ₜ[S] x)) =
      HSMul.hSMul (β := B.obj) a (g.hom.hom x) := by
  have h := completedExtendRestrictScalarsAdj_homEquiv_apply_hom p S Λ D B
    (((completedExtendRestrictScalarsAdj p S Λ).homEquiv D B).symm g) x
  rw [Equiv.apply_symm_apply] at h
  rw [show (a ⊗ₜ[S] x : Λ ⊗[S] D.obj) = a • ((1 : Λ) ⊗ₜ[S] x) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    LinearMap.map_smul_of_tower, h]
  -- the completion of `Λ ⊗[S] D` is the underlying ring of `(completedExtendScalars p S Λ).obj D`
  -- by definition, and the extension is `Λ`-linear
  exact map_smul (((completedExtendRestrictScalarsAdj p S Λ).homEquiv D B).symm g).hom.hom a _

/-- The forgetful functor from commutative `S`-algebras to `S`-modules. -/
private noncomputable abbrev forgetModule : CommAlgCat.{u} S ⥤ ModuleCat.{u} S :=
  forget₂ (CommAlgCat.{u} S) (AlgCat.{u} S) ⋙ forget₂ (AlgCat.{u} S) (ModuleCat.{u} S)

/-- `Λ ⊗[S] A` with its `S`-module structure is `Λ ⊗[S] A` restricted from `Λ` to `S` (the
identity map). -/
private noncomputable def tensorToRestrictScalars (A : CommAlgCat.{u} S) :
    (tensorLeft (ModuleCat.of S Λ)).obj ((forgetModule S).obj A) ⟶
      (forgetModule S).obj ((CommAlgCat.restrictScalars (algebraMap S Λ)).obj
        ((CommAlgCat.extendScalars.{u, u, u} S Λ).obj A)) :=
  ModuleCat.ofHom
    { toFun x := x
      map_add' _ _ := rfl
      map_smul' s x := by
        let y : Λ ⊗[S] A := x
        -- On the restricted module, `s` acts on `y` as `algebraMap S Λ s`, by definition of
        -- `CommAlgCat.restrictScalars`.
        change s • y = algebraMap S Λ s • y
        exact (algebraMap_smul Λ s y).symm }

/-- The natural map `Λ ⊗[S] D → (Λ ⊗[S] D)^` to the completion, as a map of `S`-module
functors. -/
noncomputable def toCompletedExtendScalars :
    𝟭 _ ⋙ (toModuleCat p S ⋙ tensorLeft (ModuleCat.of S Λ)) ⟶
      completedExtendScalars p S Λ ⋙ restrictScalars p S Λ ⋙ toModuleCat p S where
  app D := tensorToRestrictScalars S Λ D.obj ≫ (forgetModule S).map
      ((CommAlgCat.restrictScalars (algebraMap S Λ)).map
        ((CommAlgCat.adicCompletionOf.{u, u} Λ ((Ideal.span {(p : S)}).map (algebraMap S Λ))).app
          ((CommAlgCat.extendScalars.{u, u, u} S Λ).obj D.obj)))
  naturality D D' f := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a d ↦ ?_)
    let J := (Ideal.span {(p : S)}).map (algebraMap S Λ)
    have h := congrArg (fun g : (CommAlgCat.extendScalars.{u, u, u} S Λ).obj D.obj ⟶
        (CommAlgCat.adicCompletion.{u, u} Λ J).obj ((CommAlgCat.extendScalars.{u, u, u} S Λ).obj
          D'.obj) ↦ ((forgetModule S).map ((CommAlgCat.restrictScalars (algebraMap S Λ)).map g)).hom
        ((tensorToRestrictScalars S Λ D.obj).hom (a ⊗ₜ[S] d)))
      ((CommAlgCat.adicCompletionOf.{u, u} Λ J).naturality
        ((CommAlgCat.extendScalars.{u, u, u} S Λ).map f.hom))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
    -- `h` is the goal up to definitional unfolding: `tensorToRestrictScalars` is the identity on
    -- elements, and the image of `a ⊗ d` under `(forgetModule S).map (restrictScalars.map _)` is
    -- its image under the underlying ring map; neither unfolding is reached by a rewrite, since
    -- the two sides only differ in these wrappers.
    exact h

/-- `toCompletedExtendScalars` is the map to the completion. -/
theorem toCompletedExtendScalars_app_apply (D : CompleteTorsionFreeAlg p S)
    (x : Λ ⊗[S] D.obj) :
    (toCompletedExtendScalars p S Λ).app D x =
      (AdicCompletion.of (extendScalarsIdeal p S Λ D) (Λ ⊗[S] D.obj) x :
        AdicCompletion (extendScalarsIdeal p S Λ D) (Λ ⊗[S] D.obj)) :=
  -- By definition `toCompletedExtendScalars` is `tensorToRestrictScalars`, the identity on
  -- elements, followed by `CommAlgCat.adicCompletionOf` read as a map of `S`-modules, so it is
  -- evaluated by `CommAlgCat.adicCompletionOf_app_hom`.
  CommAlgCat.adicCompletionOf_app_hom Λ _ ((CommAlgCat.extendScalars.{u, u, u} S Λ).obj D.obj) x

/-- Modulo `p`, the map `Λ ⊗[S] D → (Λ ⊗[S] D)^` is an isomorphism. -/
theorem isSMulReductionMod_mkQ_toCompletedExtendScalars (D : CompleteTorsionFreeAlg p S) :
    IsSMulReductionMod (p : S) (fun x ↦ ((p : S) • (⊤ : Submodule S
      ((completedExtendScalars p S Λ ⋙ restrictScalars p S Λ ⋙ toModuleCat p S).obj D))).mkQ
        ((toCompletedExtendScalars p S Λ).app D x)) := by
  let A := Λ ⊗[S] D.obj
  let J : Ideal A := extendScalarsIdeal p S Λ D
  have hJ : J = Ideal.span {(p : A)} := by
    simp only [J, extendScalarsIdeal, Ideal.map_span_natCast]
    -- The casts of `p` through `S → Λ → Λ ⊗[S] D` and into `A` agree by definition.
    rfl
  have hfg : J.FG := hJ ▸ Submodule.fg_span_singleton _
  have hJ1 : (J ^ 1).map (algebraMap A (AdicCompletion J A)) =
      Ideal.span {(p : AdicCompletion J A)} := by
    rw [pow_one, hJ, Ideal.map_span_natCast]
  -- Multiples of `p` for the various actions are the `p`-fold sums.
  have hmem {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (x : M) :
      x ∈ (p : R) • (⊤ : Submodule R M) ↔ ∃ y : M, p • y = x := by
    simp [Submodule.mem_smul_pointwise_iff_exists, Nat.cast_smul_eq_nsmul]
  have hspan {R : Type u} [CommRing R] (x : R) :
      x ∈ Ideal.span {(p : R)} ↔ ∃ y : R, p • y = x := by
    simp [Ideal.mem_span_singleton', nsmul_eq_mul, mul_comm]
  refine (isSMulReductionMod_iff _ _).2 ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    let y' : AdicCompletion J A := y
    obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg 1 y'
    rw [hJ1, hspan] at hx
    obtain ⟨z, hz⟩ := hx
    refine ⟨x, (Submodule.Quotient.eq _).2 ((hmem _).2 ⟨-z, ?_⟩)⟩
    rw [toCompletedExtendScalars_app_apply]
    -- `algebraMap A Â` is `AdicCompletion.of`.
    have h : p • -z = algebraMap A (AdicCompletion J A) x - y' := by rw [smul_neg, hz, neg_sub]
    exact h
  · beta_reduce
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmem,
      toCompletedExtendScalars_app_apply]
    have h := AdicCompletion.algebraMap_mem_map_pow_iff (I := J) 1 (x := x)
    rw [hJ1, hspan] at h
    have hx : (x : A) ∈ J ^ 1 ↔ ∃ y : A, p • y = x := by
      rw [pow_one, hJ]
      exact hspan (R := A) x
    simp only [Set.mem_range, Nat.cast_smul_eq_nsmul]
    -- `algebraMap A Â` is `AdicCompletion.of`.
    exact h.trans hx

end TauCeti.CompleteTorsionFreeAlg
