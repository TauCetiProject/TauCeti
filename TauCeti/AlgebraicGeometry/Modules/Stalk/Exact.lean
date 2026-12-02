/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.Topology.Sheaves.Stalks

/-!
# Stalks of kernels, cokernels and exact sequences of scheme modules

Taking the stalk `M_x` of an `𝒪_X`-module at a point `x` is exact. This file records the
consequences of this used to compute supports `{x | M_x ≠ 0}` along morphisms of `𝒪_X`-modules:

* a monomorphism is injective on stalks
  (`AlgebraicGeometry.Scheme.Modules.Hom.stalkₗ_injective_of_mono`), complementing Tau Ceti's
  surjectivity of epimorphisms on stalks;
* an exact sequence of `𝒪_X`-modules is exact on stalks
  (`AlgebraicGeometry.Scheme.Modules.exact_stalkₗ_of_exact`);
* a module vanishes exactly when all its stalks do
  (`AlgebraicGeometry.Scheme.Modules.isZero_iff_forall_subsingleton_stalk`), and a biproduct has
  zero stalk where both summands do (`AlgebraicGeometry.Scheme.Modules.subsingleton_stalk_biprod`);
* the kernel of a morphism injective on the stalk at `x`, and the cokernel of a morphism
  surjective on it, have zero stalk at `x`;
* a morphism bijective on sections over every open inside `R`, for instance one restricting to an
  isomorphism over an open subscheme, is bijective on stalks at the points of `R`.

Stalks of sheaves of modules on the small Zariski site are filtered colimits of sections, and the
proofs work with germs and Tau Ceti's local lifting of sections along exact sequences
(`AlgebraicGeometry.Scheme.Modules.exists_app_eq_of_exact`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- The stalk map of a sum of morphisms is the sum of the stalk maps. -/
@[simp]
theorem Hom.stalkₗ_add (φ ψ : M ⟶ N) (x : X) :
    (φ + ψ).stalkₗ x = φ.stalkₗ x + ψ.stalkₗ x := by
  ext m
  obtain ⟨U, hxU, m, rfl⟩ := M.presheaf.exists_germ_eq m
  simp

/-- A monomorphism of `𝒪_X`-modules is injective on every stalk. -/
theorem Hom.stalkₗ_injective_of_mono (φ : M ⟶ N) [Mono φ] (x : X) :
    Function.Injective (φ.stalkₗ x) := by
  have h := TopCat.Presheaf.stalk_mono_of_mono
    ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map φ) x
  rw [Hom.coe_stalkₗ, ← TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf_map_hom]
  exact (AddCommGrpCat.mono_iff_injective _).mp h

/-- An `𝒪_X`-module is zero exactly when all its stalks are zero. -/
theorem isZero_iff_forall_subsingleton_stalk (M : X.Modules) :
    IsZero M ↔ ∀ x : X, Subsingleton (M.presheaf.stalk x) := by
  refine ⟨fun h x ↦ subsingleton_of_forall_eq 0 fun m ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun φ : M ⟶ M ↦ φ.stalkₗ x m) (h.eq_zero_of_src (𝟙 M))
    simpa using h'
  · have h' : IsZero ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).obj M) :=
      (TopCat.Sheaf.isZero_iff_forall_isZero_stalk _).mpr fun x ↦
        @AddCommGrpCat.isZero_of_subsingleton _ (h x)
    rw [IsZero.iff_id_eq_zero] at h' ⊢
    exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map_injective (by simpa using h')

/-- **Stalks are exact.** An exact sequence `M₁ ⟶ M₂ ⟶ M₃` of `𝒪_X`-modules is exact on the
stalks at every point. -/
theorem exact_stalkₗ_of_exact {K : ShortComplex X.Modules} (hK : K.Exact) (x : X) :
    Function.Exact (K.f.stalkₗ x) (K.g.stalkₗ x) := by
  intro b
  refine ⟨fun hb ↦ ?_, ?_⟩
  · obtain ⟨U, hxU, s, rfl⟩ := K.X₂.presheaf.exists_germ_eq b
    rw [Hom.stalkₗ_germ, ← map_zero (ConcreteCategory.hom (K.X₃.presheaf.germ U x hxU))] at hb
    obtain ⟨W, hxW, i, i', hW⟩ := TopCat.Presheaf.germ_eq _ x hxU hxU _ _ hb
    rw [map_zero] at hW
    have hs : K.g.app W (K.X₂.presheaf.map i.op s) = 0 := by
      rw [Hom.naturality_apply, hW]
    obtain ⟨V, j, t, hxV, ht⟩ := exists_app_eq_of_exact hK _ hs hxW
    refine ⟨K.X₁.presheaf.germ V x hxV t, ?_⟩
    rw [Hom.stalkₗ_germ, ht, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · rintro ⟨a, rfl⟩
    rw [← LinearMap.comp_apply, ← Hom.stalkₗ_comp, K.zero, Hom.stalkₗ_zero, LinearMap.zero_apply]

/-- The kernel of a morphism of `𝒪_X`-modules that is injective on the stalk at `y` has zero stalk
at `y`. -/
theorem Hom.subsingleton_stalk_kernel_of_injective_stalkₗ (φ : M ⟶ N) {y : X}
    (hφ : Function.Injective (φ.stalkₗ y)) : Subsingleton ((kernel φ).presheaf.stalk y) := by
  refine subsingleton_of_forall_eq 0 fun k ↦ (kernel.ι φ).stalkₗ_injective_of_mono y (hφ ?_)
  rw [← LinearMap.comp_apply, ← Hom.stalkₗ_comp, kernel.condition, Hom.stalkₗ_zero, map_zero,
    map_zero, LinearMap.zero_apply]

/-- The cokernel of a morphism of `𝒪_X`-modules that is surjective on the stalk at `y` has zero
stalk at `y`. -/
theorem Hom.subsingleton_stalk_cokernel_of_surjective_stalkₗ (φ : M ⟶ N) {y : X}
    (hφ : Function.Surjective (φ.stalkₗ y)) : Subsingleton ((cokernel φ).presheaf.stalk y) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨n, rfl⟩ := (cokernel.π φ).stalkₗ_surjective_of_epi y c
  obtain ⟨m, rfl⟩ := hφ n
  rw [← LinearMap.comp_apply, ← Hom.stalkₗ_comp, cokernel.condition, Hom.stalkₗ_zero,
    LinearMap.zero_apply]

/-- The biproduct of two `𝒪_X`-modules has zero stalk at every point where both summands do. -/
theorem subsingleton_stalk_biprod {y : X} [Subsingleton (M.presheaf.stalk y)]
    [Subsingleton (N.presheaf.stalk y)] : Subsingleton ((M ⊞ N).presheaf.stalk y) := by
  refine subsingleton_of_forall_eq 0 fun w ↦ ?_
  have h := congrArg (fun f ↦ Hom.stalkₗ f y w) (biprod.total (X := M) (Y := N))
  simp only [Hom.stalkₗ_add, Hom.stalkₗ_comp, Hom.stalkₗ_id, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply] at h
  rw [← h, Subsingleton.elim ((biprod.fst : M ⊞ N ⟶ M).stalkₗ y w) 0,
    Subsingleton.elim ((biprod.snd : M ⊞ N ⟶ N).stalkₗ y w) 0, map_zero, map_zero, add_zero]

/-- A morphism of `𝒪_X`-modules that is bijective on the sections over every open contained in
`R` is bijective on the stalks at the points of `R`. -/
theorem Hom.stalkₗ_bijective_of_bijective_app (φ : M ⟶ N) {R : X.Opens}
    (h : ∀ W ≤ R, Function.Bijective (φ.app W)) {y : X} (hy : y ∈ R) :
    Function.Bijective (φ.stalkₗ y) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨W, hyW, s, rfl⟩ := M.presheaf.exists_germ_eq a
    have hyWR : y ∈ W ⊓ R := ⟨hyW, hy⟩
    rw [← M.presheaf.germ_res_apply (homOfLE (inf_le_left : W ⊓ R ≤ W)) y hyWR] at ha ⊢
    rw [Hom.stalkₗ_germ, ← map_zero (ConcreteCategory.hom (N.presheaf.germ (W ⊓ R) y hyWR))] at ha
    obtain ⟨V, hyV, i, i', e⟩ := TopCat.Presheaf.germ_eq _ y _ _ _ _ ha
    rw [map_zero, ← Hom.naturality_apply] at e
    have hzero := (h V (i.le.trans inf_le_right)).1
      (e.trans (map_zero (ConcreteCategory.hom (φ.app V))).symm)
    rw [← M.presheaf.germ_res_apply i y hyV, hzero, map_zero]
  · intro b
    obtain ⟨W, hyW, t, rfl⟩ := N.presheaf.exists_germ_eq b
    obtain ⟨s, hs⟩ := (h (W ⊓ R) inf_le_right).2 (N.presheaf.map (homOfLE inf_le_left).op t)
    have hyWR : y ∈ W ⊓ R := ⟨hyW, hy⟩
    refine ⟨M.presheaf.germ (W ⊓ R) y hyWR s, ?_⟩
    rw [Hom.stalkₗ_germ, hs, TopCat.Presheaf.germ_res_apply]

/-- A morphism of `𝒪_X`-modules whose restriction along an open immersion `j` is an isomorphism
is bijective on the stalks at the points of the image of `j`. -/
theorem Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (φ : M ⟶ N) [IsIso ((restrictFunctor j).map φ)] {y : X}
    (hy : y ∈ j.opensRange) : Function.Bijective (φ.stalkₗ y) := by
  refine φ.stalkₗ_bijective_of_bijective_app (fun W hW ↦ ?_) hy
  -- Sections over `W ⊆ j(U)` are sections of the restriction over `j⁻¹ W`.
  have hW' : j ''ᵁ (j ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW]
  have e : φ.app (j ''ᵁ (j ⁻¹ᵁ W)) = (M.restrictAppIso j _).inv ≫
      ((restrictFunctor j).map φ).app (j ⁻¹ᵁ W) ≫ (N.restrictAppIso j _).hom := by
    rw [restrictFunctor_map_app_restrictAppIso_hom, Iso.inv_hom_id_assoc]
  have : IsIso (φ.app (j ''ᵁ (j ⁻¹ᵁ W))) := by
    rw [e]
    infer_instance
  rw [← hW']
  exact ConcreteCategory.bijective_of_isIso _

end AlgebraicGeometry.Scheme.Modules
