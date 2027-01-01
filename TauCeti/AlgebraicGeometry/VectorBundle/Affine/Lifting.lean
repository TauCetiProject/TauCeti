/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Ext

/-!
# Lifting morphisms out of a vector bundle on an affine scheme

Finite locally free sheaves on an affine scheme correspond to finite projective modules, so
morphisms out of them lift along epimorphisms of quasi-coherent sheaves. In particular such a sheaf
`E` is a direct summand of a finite free sheaf, so its sections over any open `W`, affine or not,
are linear combinations of restrictions of global sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_comp_eq_of_isAffine`: the lifting property.
* `AlgebraicGeometry.Scheme.Modules.span_range_presheaf_map_eq_top`: for a finite locally free sheaf
  `E` on a scheme `X`, an affine open `U` and an open `W ≤ U`, the module `Γ(E, W)` is spanned over
  `Γ(X, W)` by the restrictions of the sections of `E` over `U`.
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType]

variable {E} in
/-- On an affine scheme, a morphism from a finite locally free sheaf to a quasi-coherent sheaf lifts
along every epimorphism of quasi-coherent sheaves. -/
theorem exists_comp_eq_of_isAffine [IsAffine X] {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (p : M ⟶ N) [Epi p] (f : E ⟶ N) : ∃ g : E ⟶ M, g ≫ p = f := by
  let := HasExt.standard X.Modules
  have hS : (ShortComplex.kernelSequence p).ShortExact := TauCeti.kernelSequence_shortExact p
  have := subsingleton_ext_succ_of_isAffine E (kernel p) 0
  exact (hS.mk₀_comp_extClass_eq_zero_iff f).1 (this.elim _ _)

/-- Let `E` be a finite locally free sheaf on a scheme, `U` an affine open and `W ≤ U` any open. The
sections of `E` over `W` are the linear combinations, with coefficients in `Γ(X, W)`, of the
restrictions of the sections of `E` over `U`. -/
theorem span_range_presheaf_map_eq_top {U W : X.Opens} (hU : IsAffineOpen U) (hWU : W ≤ U) :
    Submodule.span Γ(X, W) (Set.range (E.presheaf.map (homOfLE hWU).op)) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨W', rfl⟩ : ∃ W' : U.toScheme.Opens, U.ι ''ᵁ W' = W :=
    ⟨U.ι ⁻¹ᵁ W, by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.2 hWU]⟩
  have : IsAffine U.toScheme := hU
  let E' := E.restrict U.ι
  have hE' : isFiniteLocallyFree U.toScheme E' := isFiniteLocallyFree_restrict U.ι
    (E.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.2 ⟨inferInstance, inferInstance⟩)
  obtain ⟨_, _⟩ := E'.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.1 hE'
  have : E'.IsQuasicoherent := E'.isQuasicoherent_of_isFiniteLocallyFree hE'
  have := E'.finite_sections_of_isAffineOpen _ (isAffineOpen_top U.toScheme)
  -- `E'` is a direct summand of a finite free sheaf `F`, whose sections are combinations of the
  -- tautological global sections.
  obtain ⟨I, _, π₀, hπ⟩ := E'.exists_epi_free_of_finite
  let F : U.toScheme.Modules := SheafOfModules.free I
  let π : F ⟶ E' := π₀
  have : Epi π := hπ
  have : F.IsQuasicoherent :=
    F.isQuasicoherent_of_isFiniteLocallyFree (isFiniteLocallyFree_free _ I)
  obtain ⟨σ, hσ⟩ := exists_comp_eq_of_isAffine π (𝟙 E')
  have := Fintype.ofFinite I
  let x' : Γ(E', W') := (E.restrictAppIso U.ι W').inv x
  let y : I → Γ(F, W') := fun k ↦ (SheafOfModules.freeSection k).eval (op W')
  obtain ⟨a, ha⟩ : ∃ a : I → Γ(U.toScheme, W'), σ.app W' x' = ∑ k, a k • y k :=
    TauCeti.SheafOfModules.exists_eq_sum_smul_freeSection (σ.app W' x')
  have hx : x = ∑ k, (U.ι.appIso W').inv (a k) •
      (E.restrictAppIso U.ι W').hom (π.app W' (y k)) := by
    have h : x' = π.app W' (σ.app W' x') := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, hσ, Hom.id_app, ConcreteCategory.id_apply]
    rw [ha, map_sum] at h
    calc x = (E.restrictAppIso U.ι W').hom x' := by
          rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
      _ = _ := by
          rw [h, map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Hom.app_smul, smul_restrictAppIso_hom_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  -- `y k` is the restriction of a global section `z` of `F`, so its image comes from `U`.
  let z : Γ(F, ⊤) := (SheafOfModules.freeSection k).eval (op ⊤)
  have hz : F.presheaf.map (homOfLE le_top).op z = y k :=
    (SheafOfModules.freeSection k).property (homOfLE le_top).op
  refine ⟨E.presheaf.map (homOfLE U.ι_image_top.ge).op ((E.restrictAppIso U.ι ⊤).hom (π.app ⊤ z)),
    ?_⟩
  rw [← hz, Hom.naturality_apply, map_restrictAppIso_hom_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp]
  -- Both sides restrict along the inclusion `W ≤ U`, and there is only one such morphism.
  congr 1

end AlgebraicGeometry.Scheme.Modules
