/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Ideal
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Terms of ideal décalage

The degree-`n` term is the `n`-th twist of the submodule of elements whose differential
belongs to `I Cⁿ⁺¹`. The identification is induced by twisting the submodule inclusion.
-/

public section

open CategoryTheory TensorProduct Submodule HomologicalComplex

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R] (I : Ideal R) (C : CochainComplex (ModuleCat.{u} R) ℤ)

/-- Elements whose differential is divisible by the ideal. -/
def idealDecalageSubmodule (n : ℤ) : Submodule R (C.X n) :=
  (I • (⊤ : Submodule R (C.X (n + 1)))).comap (C.d n (n + 1)).hom

lemma mem_idealDecalageSubmodule_iff (n : ℤ) (x : C.X n) :
    x ∈ idealDecalageSubmodule I C n ↔ C.d n (n + 1) x ∈ I • (⊤ : Submodule R (C.X (n + 1))) :=
  Iff.rfl

private lemma range_eq_ker_map (F : ModuleCat.{u} R ≌ ModuleCat.{u} R)
    {X Y Z : ModuleCat.{u} R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : LinearMap.range f.hom = LinearMap.ker g.hom) :
    LinearMap.range (F.functor.map f).hom = LinearMap.ker (F.functor.map g).hom := by
  have he : f ≫ g = 0 := by
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    exact show f.hom x ∈ LinearMap.ker g.hom from h ▸ LinearMap.mem_range_self _ _
  let S := ShortComplex.mk f g he
  exact (ShortComplex.moduleCat_exact_iff_range_eq_ker (S.map F.functor)).mp
    (((ShortComplex.moduleCat_exact_iff_range_eq_ker S).mpr h).map F.functor)

variable [Module.Invertible R I]

lemma range_idealTwistMul (X : ModuleCat.{u} R) :
    LinearMap.range ((idealTwistMul I).app X).hom = I • (⊤ : Submodule R X) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (idealTwistMul I).app X x ∈ _
    induction (show X ⊗[R] I from x) using TensorProduct.inductionOn with
    | tmul y a =>
      rw [idealTwistMul_tmul]
      exact smul_mem_smul a.property mem_top
    | add y z hy hz => erw [map_add]; exact add_mem hy hz
  · intro x hx
    refine smul_induction_on hx (fun a ha y _ ↦ ?_) (fun _ _ ↦ add_mem)
    exact ⟨y ⊗ₜ[R] (⟨a, ha⟩ : I), idealTwistMul_tmul I X y _⟩

variable {C} (hC : ∀ n, torsionBySet R (C.X n) I = ⊥)

lemma idealFiltration_term (n : ℤ) :
    (idealFiltration I hC).term n =
      LinearMap.range ((idealTwist I ^ n).functor.map
        (ModuleCat.ofHom (idealDecalageSubmodule I C n).subtype)).hom := by
  let E := idealTwist I ^ n
  let Y := C.X (n + 1)
  let π := ModuleCat.ofHom (I • (⊤ : Submodule R Y)).mkQ
  let d := C.d n (n + 1)
  let j := ModuleCat.ofHom (idealDecalageSubmodule I C n).subtype
  have h₁ := range_eq_ker_map E ((idealTwistMul I).app Y) π (by
    rw [range_idealTwistMul]; exact (ker_mkQ _).symm)
  have h₂ := range_eq_ker_map E j (d ≫ π) (by
    rw [ModuleCat.hom_comp, LinearMap.ker_comp]
    exact (range_subtype _).trans (congrArg (comap d.hom) (ker_mkQ _).symm))
  rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.ker_comp, ← h₁] at h₂
  ext x
  rw [DecalageFiltration.mem_term_iff]
  change x ∈ (LinearMap.range ((DecalageFiltration.powerStep (idealTwist I)
    (idealTwistMul I) n).app Y).hom).comap (E.functor.map d).hom ↔
      x ∈ LinearMap.range (E.functor.map j).hom
  erw [DecalageFiltration.powerStep_app, ModuleCat.hom_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      ((ModuleCat.epi_iff_surjective _).mp inferInstance))]
  erw [h₂]

/-- The degree-`n` term of ideal décalage, as the `n`-th twist of the divisibility
submodule. The forward map into the term is given by the twisted inclusion. -/
noncomputable def idealDecalageTermEquiv (n : ℤ) :
    (idealTwist I ^ n).functor.obj (ModuleCat.of R (idealDecalageSubmodule I C n)) ≃ₗ[R]
      (idealDecalage I hC).X n := by
  let j := ModuleCat.ofHom (idealDecalageSubmodule I C n).subtype
  have : Mono j := (ModuleCat.mono_iff_injective j).mpr Subtype.val_injective
  let f := (idealTwist I ^ n).functor.map j
  exact (LinearEquiv.ofInjective f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance)).trans
    (LinearEquiv.ofEq _ _ (idealFiltration_term I hC n).symm)

lemma idealDecalageTermEquiv_val (n : ℤ)
    (x : (idealTwist I ^ n).functor.obj (ModuleCat.of R (idealDecalageSubmodule I C n))) :
    (idealDecalageTermEquiv I hC n x).val =
      (idealTwist I ^ n).functor.map (ModuleCat.ofHom (idealDecalageSubmodule I C n).subtype) x :=
  (rfl)

/-- The differential is the unique lift of the twisted differential through the
transition to the next tensor power. -/
lemma idealDecalage_step_d (n : ℤ) (x : (idealDecalage I hC).X n) :
    (DecalageFiltration.powerStep (idealTwist I) (idealTwistMul I) n).app (C.X (n + 1))
        ((idealDecalage I hC).d n (n + 1) x).val =
      (idealTwist I ^ n).functor.map (C.d n (n + 1)) x.val :=
  (idealFiltration I hC).step_d n x

variable {D : CochainComplex (ModuleCat.{u} R) ℤ}
  (hD : ∀ n, torsionBySet R (D.X n) I = ⊥) (φ : C ⟶ D)

/-- Restriction of the cochain map to the submodules defined by ideal divisibility. -/
noncomputable def idealDecalageSubmoduleMap (n : ℤ) :
    ModuleCat.of R (idealDecalageSubmodule I C n) ⟶
      ModuleCat.of R (idealDecalageSubmodule I D n) :=
  ModuleCat.ofHom ((φ.f n).hom.restrict (by
    intro x hx
    rw [mem_idealDecalageSubmodule_iff, Hom.comm_apply]
    exact Submodule.smul_top_le_comap_smul_top _ _
      ((mem_idealDecalageSubmodule_iff I C n x).mp hx)))

lemma idealDecalageTermEquiv_naturality (n : ℤ)
    (x : (idealTwist I ^ n).functor.obj (ModuleCat.of R (idealDecalageSubmodule I C n))) :
    (idealDecalageMap I hC hD φ).f n (idealDecalageTermEquiv I hC n x) =
      idealDecalageTermEquiv I hD n
        ((idealTwist I ^ n).functor.map (idealDecalageSubmoduleMap I φ n) x) := by
  have he : ModuleCat.ofHom (idealDecalageSubmodule I C n).subtype ≫ φ.f n =
      idealDecalageSubmoduleMap I φ n ≫ ModuleCat.ofHom (idealDecalageSubmodule I D n).subtype := by
    ext y
    rfl
  apply Subtype.ext
  unfold idealDecalageMap
  erw [DecalageFiltration.powersMap_f_apply, idealDecalageTermEquiv_val, idealDecalageTermEquiv_val,
    ← ModuleCat.comp_apply, ← Functor.map_comp, he, Functor.map_comp]
  rfl

end CochainComplex
