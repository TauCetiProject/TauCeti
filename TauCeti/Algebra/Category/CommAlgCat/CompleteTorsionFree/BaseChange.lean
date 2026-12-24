/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion
public import TauCeti.Algebra.Category.CommAlgCat.CompleteTorsionFree
public import TauCeti.Algebra.Regular.SMul
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

import Mathlib.RingTheory.AdicCompletion.Completeness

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
  adjunction, with its unit `x ↦ 1 ⊗ x`.
* `TauCeti.CompleteTorsionFreeAlg.toModuleCat`: the underlying `S`-module, which is derived
  `(p)`-complete and `p`-torsion-free (`isDerivedComplete_toModuleCat_obj`,
  `isSMulRegular_toModuleCat_obj`).
* `TauCeti.CompleteTorsionFreeAlg.toCompletedExtendScalars`: the natural map
  `Λ ⊗[S] D → (Λ ⊗[S] D)^` of `S`-module functors, a reduction modulo `p`
  (`isSMulReductionMod_toCompletedExtendScalars`).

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

/-- The ideal `(p)` of `S`, mapped to an `S`-algebra `B`, is `(p)`. -/
theorem map_span_natCast {B : Type*} [CommRing B] [Algebra Λ B] :
    ((Ideal.span {(p : S)}).map (algebraMap S Λ)).map (algebraMap Λ B) =
      Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton, map_natCast,
    map_natCast]

/-- The ideal `(p)` of `S` is finitely generated. -/
theorem fg_span_natCast : (Ideal.span {(p : S)}).FG :=
  Submodule.fg_span_singleton _

/-- The underlying `S`-module of a `p`-complete `p`-torsion-free `S`-algebra. -/
noncomputable abbrev toModuleCat : CompleteTorsionFreeAlg p S ⥤ ModuleCat.{u} S :=
  ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{u} S) (AlgCat.{u} S) ⋙
    forget₂ (AlgCat.{u} S) (ModuleCat.{u} S)

/-- A `p`-complete `p`-torsion-free `S`-algebra is derived `(p)`-complete as an `S`-module. -/
theorem isDerivedComplete_toModuleCat_obj (B : CompleteTorsionFreeAlg p S) :
    IsDerivedComplete (Ideal.span {(p : S)}) ((toModuleCat p S).obj B) := by
  have h : IsDerivedComplete (Ideal.span {(p : B.obj)}) B.obj := IsDerivedComplete.of_isAdicComplete
  rw [← map_natCast (algebraMap S B.obj), ← Set.image_singleton, ← Ideal.map_span] at h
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
        (fg_span_natCast p S) ⋙ ObjectProperty.ι _)
    fun D ↦ by
      let X := (CommAlgCat.completedExtendScalars.{u, u, u} S Λ (Ideal.span {(p : S)})
        (fg_span_natCast p S)).obj D.obj
      refine ⟨map_span_natCast p S Λ (B := X.obj) ▸ X.property, ?_⟩
      have hD : IsSMulRegular D.obj (p : S) :=
        (isSMulRegular_algebraMap_iff (A := D.obj) (M := D.obj) (r := (p : S))).mp (by
          rw [map_natCast]
          exact D.property.2)
      have h := CommAlgCat.isSMulRegular_completedExtendScalars_obj.{u, u, u} S Λ (p : S) D.obj hD
      have h' := (isSMulRegular_algebraMap_iff (A := X.obj) (M := X.obj)
        (r := algebraMap S Λ (p : S))).mpr h
      rw [map_natCast, map_natCast] at h'
      exact h'

/-- `p`-complete `p`-torsion-free `Λ`-algebras are complete for the image of `(p)` from `S`. -/
noncomputable abbrev toAdicCompleteAlg :
    CompleteTorsionFreeAlg p Λ ⥤
      CommAlgCat.AdicCompleteAlg.{u, u} Λ ((Ideal.span {(p : S)}).map (algebraMap S Λ)) :=
  ObjectProperty.ιOfLE fun B hB ↦ (map_span_natCast p S Λ (B := B)).symm ▸ hB.1

/-- Completed base change is left adjoint to restriction of scalars on `p`-complete
`p`-torsion-free algebras. -/
noncomputable def completedExtendRestrictScalarsAdj :
    completedExtendScalars p S Λ ⊣ restrictScalars p S Λ :=
  (CommAlgCat.completedExtendRestrictScalarsAdj.{u, u, u} S Λ (Ideal.span {(p : S)})
    (fg_span_natCast p S)).restrictFullyFaithful
    (iC := ObjectProperty.ι _) (iD := toAdicCompleteAlg p S Λ) (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulιOfLE _) (eqToIso rfl) (eqToIso rfl)

/-- Underlying algebra of `completedExtendScalars`: the `p`-adic completion of `Λ ⊗[S] D`. -/
@[simp]
theorem completedExtendScalars_obj_obj (D : CompleteTorsionFreeAlg p S) :
    ((completedExtendScalars p S Λ).obj D).obj =
      ((CommAlgCat.completedExtendScalars.{u, u, u} S Λ (Ideal.span {(p : S)})
        (fg_span_natCast p S)).obj D.obj).obj :=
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


/-- The ideal of `Λ ⊗[S] D` along which `completedExtendScalars` completes. -/
noncomputable abbrev completionIdeal (D : CompleteTorsionFreeAlg p S) : Ideal (Λ ⊗[S] D.obj) :=
  ((Ideal.span {(p : S)}).map (algebraMap S Λ)).map (algebraMap Λ (Λ ⊗[S] D.obj))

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
    exact h

/-- `toCompletedExtendScalars` is the map to the completion. -/
theorem toCompletedExtendScalars_app_apply (D : CompleteTorsionFreeAlg p S)
    (x : Λ ⊗[S] D.obj) :
    (toCompletedExtendScalars p S Λ).app D x =
      (AdicCompletion.of (completionIdeal p S Λ D) (Λ ⊗[S] D.obj) x :
        AdicCompletion (completionIdeal p S Λ D) (Λ ⊗[S] D.obj)) :=
  CommAlgCat.adicCompletionOf_app_hom Λ _ ((CommAlgCat.extendScalars.{u, u, u} S Λ).obj D.obj) x

/-- Modulo `p`, the map `Λ ⊗[S] D → (Λ ⊗[S] D)^` is an isomorphism. -/
theorem isSMulReductionMod_toCompletedExtendScalars (D : CompleteTorsionFreeAlg p S) :
    IsSMulReductionMod (p : S) (fun x ↦ ((p : S) • (⊤ : Submodule S
      ((completedExtendScalars p S Λ ⋙ restrictScalars p S Λ ⋙ toModuleCat p S).obj D))).mkQ
        ((toCompletedExtendScalars p S Λ).app D x)) := by
  let A := Λ ⊗[S] D.obj
  let J : Ideal A := completionIdeal p S Λ D
  have hJ : J = Ideal.span {(p : A)} := map_span_natCast p S Λ
  have hfg : J.FG := hJ ▸ Submodule.fg_span_singleton _
  -- Multiples of `p` for the various actions are the `p`-fold sums.
  have hmem {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (x : M) :
      x ∈ (p : R) • (⊤ : Submodule R M) ↔ ∃ y : M, p • y = x := by
    simp [Submodule.mem_smul_pointwise_iff_exists, Nat.cast_smul_eq_nsmul]
  have hJmem {M : Type u} [AddCommGroup M] [Module A M] (x : M) :
      x ∈ J ^ 1 • (⊤ : Submodule A M) ↔ ∃ y : M, p • y = x := by
    rw [pow_one, hJ, Submodule.ideal_span_singleton_smul, hmem]
  -- `eval 1` is reduction modulo `p` on the completion.
  have hker (y : AdicCompletion J A) : AdicCompletion.eval J A 1 y = 0 ↔ ∃ z, p • z = y := by
    rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hfg, hJmem]
  have hof (x : A) : AdicCompletion.eval J A 1 (AdicCompletion.of J A x) = 0 ↔
      ∃ z, p • z = x := by
    rw [AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hJmem]
  refine (isSMulReductionMod_iff _ _).2 ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    let y' : AdicCompletion J A := y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (J ^ 1 • (⊤ : Submodule A A))
      (AdicCompletion.eval J A 1 y')
    obtain ⟨z, hz⟩ := (hker (y' - AdicCompletion.of J A x)).1 (by
      rw [_root_.map_sub, AdicCompletion.eval_of, hx, sub_self])
    refine ⟨x, (Submodule.Quotient.eq _).2 ((hmem _).2 ⟨-z, ?_⟩)⟩
    rw [toCompletedExtendScalars_app_apply]
    have h : p • -z = AdicCompletion.of J A x - y' := by rw [smul_neg, hz, neg_sub]
    exact h
  · change Submodule.mkQ _ _ = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmem,
      toCompletedExtendScalars_app_apply]
    refine ((hker _).symm.trans (hof x)).trans ?_
    simp only [Set.mem_range, Nat.cast_smul_eq_nsmul]
    exact Iff.rfl

end TauCeti.CompleteTorsionFreeAlg
