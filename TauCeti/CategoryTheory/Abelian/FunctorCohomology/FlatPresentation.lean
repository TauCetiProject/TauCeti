/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Homology.Ext.SignComm
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Flat-valued projective presentations and degree-two `Ext` commutation

This file provides the homological algebra prerequisites for tensoring degree-two `Ext` classes
between flat-valued functors `C ⥤ AddCommGrpCat` with arbitrary functors:

* `CategoryTheory.Functor.HasFlatValues.of_mono`: a subfunctor of a flat-valued functor to abelian
  groups again has flat values.
* `CategoryTheory.objectwiseTensor.shortExact_map_obj`: a short exact sequence in
  `C ⥤ AddCommGrpCat` whose quotient has flat values stays short exact after objectwise tensoring
  on the left with any functor `K : C ⥤ AddCommGrpCat`.
* `CategoryTheory.Abelian.TotalExt.comp_degreeTwo_comm`: in arbitrary abelian categories `𝒜`, `ℬ`
  with enough injectives in `𝒜`, a degree-two `Ext` class factored as the Yoneda composite of two
  extension classes of objectwise short exact sequences of functors and a natural transformation
  commutes with every `TotalExt` class (the two `(-1)^a` sign factors cancel).
* `CategoryTheory.Abelian.exists_flat_projective_shortExact`: every functor `M : C ⥤ AddCommGrpCat`
  fits into a short exact sequence `0 → K → P → M → 0` with `P` projective and both `P` and `K`
  flat-valued.

## References

* `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  files `src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean` (`New.Variety.abTensor_shortExact`),
  `src/Lib/General/Algebra/LongExactSequences.lean` (`New.Variety.exists_acyclic_cover`), and
  `src/Lib/Cohomology/TorsionTheories.lean` (the flat-kernel and degree-two sign-cancellation
  steps of `New.Variety.exists_isTensorClass`). Adapted and generalized from these declarations.
-/

public section

open CategoryTheory Limits

universe w w' v u v₁ u₁ v₂ u₂

namespace CategoryTheory

/-- A subfunctor of a flat-valued functor `C ⥤ AddCommGrpCat` has flat values, since subgroups of
torsion-free abelian groups are torsion-free and hence `ℤ`-flat. -/
lemma Functor.HasFlatValues.of_mono {C : Type u} [Category.{v} C] {M N : C ⥤ AddCommGrpCat.{w}}
    (f : M ⟶ N) [Mono f] [N.HasFlatValues] : M.HasFlatValues := by
  refine ⟨fun c ↦ ?_⟩
  have := Functor.HasFlatValues.flat (F := N) c
  have : Module.IsTorsionFree ℤ (M.obj c) := ⟨fun {a} ha x y hxy ↦
    ((AddCommGrpCat.mono_iff_injective (f.app c)).mp inferInstance)
      (smul_right_injective (N.obj c) ha.ne_zero
        (by simpa [map_zsmul] using congrArg (f.app c) hxy))⟩
  infer_instance

/-- A short exact sequence in `C ⥤ AddCommGrpCat` whose quotient has flat values stays short exact
after objectwise tensoring on the left with any functor `K : C ⥤ AddCommGrpCat`. -/
lemma objectwiseTensor.shortExact_map_obj {C : Type u} [Category.{v} C]
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} (hS : S.ShortExact) [S.X₃.HasFlatValues]
    (K : C ⥤ AddCommGrpCat.{w}) : (S.map ((objectwiseTensor C).obj K)).ShortExact := by
  have hSc (c : C) := hS.map_of_exact ((evaluation C AddCommGrpCat.{w}).obj c)
  refine ShortComplex.shortExact_of_forall_function_exact (fun c ↦ ?_)
    (fun c ↦ lTensor_exact (K.obj c) ((ShortComplex.ab_exact_iff_function_exact _).mp (hSc c).exact)
      ((AddCommGrpCat.epi_iff_surjective _).mp (hSc c).epi_g))
    (fun c ↦ LinearMap.lTensor_surjective (K.obj c)
      ((AddCommGrpCat.epi_iff_surjective _).mp (hSc c).epi_g))
  have := Functor.HasFlatValues.flat (F := S.X₃) c
  exact LinearMap.lTensor_injective_of_exact_of_flat (S.g.app c).hom.toIntLinearMap
    ((AddCommGrpCat.epi_iff_surjective _).mp (hSc c).epi_g) (S.f.app c).hom.toIntLinearMap
    ((AddCommGrpCat.mono_iff_injective _).mp (hSc c).mono_f)
    ((ShortComplex.ab_exact_iff_function_exact _).mp (hSc c).exact) (K.obj c)

namespace Abelian

/-- A degree-two `Ext` class factored through two objectwise short exact sequences of functors and
a natural transformation commutes with every `TotalExt` class, since the two `(-1)^a` sign factors
cancel. -/
theorem TotalExt.comp_degreeTwo_comm {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
    [EnoughInjectives 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ]
    {F₀ F₁ F₂ F₃ F₄ G : 𝒜 ⥤ ℬ} [F₀.Additive] [PreservesFiniteLimits F₀] [PreservesFiniteColimits F₀]
    [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    [F₄.Additive] [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {f₁ : F₂ ⟶ F₃} {g₁ : F₃ ⟶ F₄} {hfg₁ : f₁ ≫ g₁ = 0}
    {f₂ : F₀ ⟶ F₁} {g₂ : F₁ ⟶ F₂} {hfg₂ : f₂ ≫ g₂ = 0}
    (hS₁ : ∀ Z : 𝒜, ((ShortComplex.mk f₁ g₁ hfg₁).map ((evaluation 𝒜 ℬ).obj Z)).ShortExact)
    (hS₂ : ∀ Z : 𝒜, ((ShortComplex.mk f₂ g₂ hfg₂).map ((evaluation 𝒜 ℬ).obj Z)).ShortExact)
    (u : F₀ ⟶ G) {X Y : 𝒜} (y : TotalExt.{w} X Y) :
    let ξ (Z : 𝒜) : Ext.{w'} (F₄.obj Z) (G.obj Z) 2 :=
      (hS₁ Z).extClass.comp ((hS₂ Z).extClass.comp (Ext.mk₀ (u.app Z)) (add_zero 1)) rfl
    TotalExt.comp (TotalExt.map F₄ y) (DirectSum.of _ 2 (ξ Y)) =
      TotalExt.comp (DirectSum.of _ 2 (ξ X)) (TotalExt.map G y) := by
  dsimp only
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | add y₁ y₂ hy₁ hy₂ => simp only [map_add, AddMonoidHom.add_apply, hy₁, hy₂]
  | of a y =>
    have hsplit (Z : 𝒜) : DirectSum.of (Ext (F₄.obj Z) (G.obj Z)) 2 (((hS₁ Z).extClass.comp
        ((hS₂ Z).extClass.comp (Ext.mk₀ (u.app Z)) (add_zero 1)) rfl)) =
        TotalExt.comp (DirectSum.of (Ext (F₄.obj Z) (F₂.obj Z)) 1 (hS₁ Z).extClass)
          (TotalExt.comp (DirectSum.of (Ext (F₂.obj Z) (F₀.obj Z)) 1 (hS₂ Z).extClass)
            (TotalExt.mk₀ (u.app Z))) := by
      rw [TotalExt.comp_of_of (Y := F₀.obj Z) _ _ (add_zero 1),
        TotalExt.comp_of_of (Y := F₂.obj Z) _ _ rfl]
    have h1 := TotalExt.extClass_sign_comm_of_enoughInjectives (ShortComplex.mk f₁ g₁ hfg₁) hS₁ y
    have h2 := TotalExt.extClass_sign_comm_of_enoughInjectives (ShortComplex.mk f₂ g₂ hfg₂) hS₂ y
    dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃, evaluation_obj_obj] at h1 h2
    rw [hsplit Y, hsplit X, ← TotalExt.comp_assoc, h1, map_zsmul, AddMonoidHom.zsmul_apply,
      TotalExt.comp_assoc, ← TotalExt.comp_assoc (TotalExt.map F₂ _), h2, map_zsmul,
      AddMonoidHom.zsmul_apply, map_zsmul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
      one_smul, TotalExt.comp_assoc, TotalExt.comp_map_mk₀ (τ := u)]
    simp only [TotalExt.comp_assoc]

/-- Every functor `M : C ⥤ AddCommGrpCat` fits into a short exact sequence `0 → K → P → M → 0`
with `P` projective and both `P` and `K` flat-valued. -/
lemma exists_flat_projective_shortExact {C : Type u} [Category.{v} C]
    (M : C ⥤ AddCommGrpCat.{max u v w}) :
    ∃ (K P : C ⥤ AddCommGrpCat.{max u v w}) (f : K ⟶ P) (p : P ⟶ M) (hfp : f ≫ p = 0),
      (ShortComplex.mk f p hfp).ShortExact ∧ Projective P ∧ P.HasFlatValues ∧ K.HasFlatValues := by
  let ι := Σ A : C, M.obj A
  let Y : C ⥤ Type (max u v w) :=
    { obj c := Σ i : ι, ULift.{max u w} (i.fst ⟶ c)
      map f := TypeCat.ofHom fun x ↦ ⟨x.fst, ULift.up (x.snd.down ≫ f)⟩ }
  let P : C ⥤ AddCommGrpCat.{max u v w} := Y ⋙ AddCommGrpCat.free
  let mkHom {E : C ⥤ AddCommGrpCat.{max u v w}} (e : ∀ i : ι, E.obj i.fst) : P ⟶ E :=
    { app c := AddCommGrpCat.ofHom (FreeAddCommGroup.lift fun x ↦ E.map x.snd.down (e x.fst))
      naturality c c' h := AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun x ↦
        (FreeAddCommGroup.lift_apply_of _ _).trans <|
          (congrArg (fun k ↦ k (e x.fst)) (E.map_comp x.snd.down h)).trans <|
            congrArg (E.map h) (FreeAddCommGroup.lift_apply_of
              (fun y : Y.obj c ↦ E.map y.snd.down (e y.fst)) x).symm }
  have hP_proj : Projective P := ⟨fun {E Z} f g _ ↦ by
    choose e he using fun i : ι ↦ (AddCommGrpCat.epi_iff_surjective (g.app i.fst)).mp inferInstance
      (f.app i.fst (FreeAddCommGroup.of ⟨i, ULift.up (𝟙 i.fst)⟩))
    refine ⟨mkHom e, NatTrans.ext <| funext fun c ↦ AddCommGrpCat.hom_ext <|
      FreeAddCommGroup.lift_ext _ _ fun x ↦ ?_⟩
    have hnat :=
      NatTrans.naturality_apply f x.snd.down (FreeAddCommGroup.of ⟨x.fst, ULift.up (𝟙 x.fst.fst)⟩)
    exact (congrArg (g.app c) (FreeAddCommGroup.lift_apply_of _ _)).trans <|
      (NatTrans.naturality_apply g x.snd.down (e x.fst)).trans <|
      (congrArg (Z.map x.snd.down) (he x.fst)).trans <|
      (hnat.symm.trans <| congrArg (f.app c) <|
        (FreeAddCommGroup.map_of_apply _).trans (by simp [Y]))⟩
  have hP_flat : P.HasFlatValues := ⟨fun c ↦
    Module.Flat.of_linearEquiv (FreeAddCommGroup.equivFinsupp (Y.obj c)).toIntLinearEquiv⟩
  let p : P ⟶ M := mkHom fun i ↦ i.snd
  have (c : C) : Epi (p.app c) := (AddCommGrpCat.epi_iff_surjective _).mpr fun x ↦
    ⟨FreeAddCommGroup.of ⟨⟨c, x⟩, ULift.up (𝟙 c)⟩,
      (FreeAddCommGroup.lift_apply_of _ _).trans (by simp)⟩
  have : Epi p := NatTrans.epi_of_epi_app p
  exact ⟨kernel p, P, kernel.ι p, p, kernel.condition p,
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
      inferInstance inferInstance, hP_proj, hP_flat, Functor.HasFlatValues.of_mono (kernel.ι p)⟩

end Abelian

end CategoryTheory
