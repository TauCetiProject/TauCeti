/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections of products of modules on a scheme

Limits of `𝒪_X`-modules are computed on sections: taking sections over an open `U` preserves
limits. In particular the sections over `U` of a product `∏ⱼ Fⱼ` of `𝒪_X`-modules are the
families of sections of the factors. This file records the consequence used to compute modules
assembled as products of modules supported on disjoint open sets: if every factor other than
`Fᵢ` has no nonzero section over `U`, then the projection `Γ(∏ⱼ Fⱼ, U) → Γ(Fᵢ, U)` is bijective
(`AlgebraicGeometry.Scheme.Modules.bijective_app_π_of_subsingleton`).

For a finite biproduct the comparison is linear over `Γ(X, U)`, and its inverse is the sum of the
inclusions (`AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivPi`). For the direct sum of two
modules this is `AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivProd`, and
`AlgebraicGeometry.Scheme.Modules.Hom.bijective_app_biprod_desc_iff` tests bijectivity of a map
out of it on the sections of the two summands.

-/

public section

open CategoryTheory Limits TopologicalSpace

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Over an open `U` on which every factor other than `F i` has only the zero section, the
projection from the sections of a product of `𝒪_X`-modules to the sections of `F i` is
bijective. -/
theorem bijective_app_π_of_subsingleton {ι : Type v} [Small.{u} ι] (F : ι → X.Modules)
    [HasProduct F] (i : ι) (U : X.Opens) (h : ∀ j ≠ i, Subsingleton Γ(F j, U)) :
    Function.Bijective ((Pi.π F i).app U) := by
  classical
  -- Sections over `U` form a limit-preserving functor to types, so they turn the product into
  -- the product of the types of sections.
  let G : X.Modules ⥤ Type u :=
    toPresheaf X ⋙ (CategoryTheory.evaluation _ _).obj (Opposite.op U) ⋙ CategoryTheory.forget Ab
  have : PreservesLimitsOfSize.{u, u}
      ((CategoryTheory.evaluation (Opens X)ᵒᵖ Ab.{u}).obj (Opposite.op U) ⋙
        CategoryTheory.forget Ab.{u}) :=
    comp_preservesLimits _ _
  have : PreservesLimitsOfSize.{u, u} G := comp_preservesLimits _ _
  -- `ι` is `u`-small, so `G` preserves `ι`-indexed products.
  have : PreservesLimitsOfShape (Discrete ι) G :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence (equivShrink.{u} ι).symm) G
  let e := PreservesProduct.iso G F ≪≫ Types.Small.productIso fun j ↦ G.obj (F j)
  have he : G.map (Pi.π F i) =
      e.hom ≫ ↾fun s ↦ (equivShrink (∀ j, G.obj (F j))).symm s i := by
    simp [e, piComparison_comp_π]
  have hev : Function.Bijective fun s : (∀ j, G.obj (F j)) ↦ s i := by
    refine ⟨fun s t hst ↦ funext fun j ↦ ?_,
      fun x ↦ ⟨Function.update (fun j ↦ (0 : Γ(F j, U))) i x, Function.update_self ..⟩⟩
    by_cases hj : j = i
    · subst hj
      exact hst
    · exact (h j hj).elim _ _
  -- `G` is by definition the functor of sections over `U`, so `G.map φ` is `φ.app U`.
  have hG : ⇑((Pi.π F i).app U) = G.map (Pi.π F i) := rfl
  rw [hG, he, types_comp]
  exact (hev.comp (equivShrink _).symm.bijective).comp
    ((isIso_iff_bijective e.hom).mp inferInstance)

section Biproduct

variable {ι : Type*} [Fintype ι] {N : ι → X.Modules} {b : Bicone N}

/-- The sections over `U` of a finite biproduct of `𝒪_X`-modules are the product of the sections of
the summands, through the projections. -/
noncomputable def sectionsLinearEquivPi (hb : b.IsBilimit) (U : X.Opens) :
    Γ(b.pt, U) ≃ₗ[Γ(X, U)] ∀ i, Γ(N i, U) where
  __ := LinearMap.pi fun i ↦ (b.π i).appₗ U
  invFun t := ∑ i, (b.ι i).app U (t i)
  left_inv s := by
    -- Evaluate the identity `∑ i, π i ≫ ι i = 𝟙` at `s`.
    simpa [map_sum] using
      congrArg (evalAtSectionAddHom b.pt U s (N := b.pt)) (IsBilimit.total hb)
  right_inv t := by
    classical
    ext i
    have h (j : ι) : (b.π i).app U ((b.ι j).app U (t j)) = if j = i then t i else 0 := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app]
      split_ifs with hij
      · subst hij
        simp
      · simp [bicone_ι_π_ne b hij]
    simp [map_sum, h]

@[simp]
theorem sectionsLinearEquivPi_apply (hb : b.IsBilimit) (U : X.Opens) (s : Γ(b.pt, U)) (i : ι) :
    sectionsLinearEquivPi hb U s i = (b.π i).app U s :=
  Hom.appₗ_apply (b.π i) U s

@[simp]
theorem sectionsLinearEquivPi_symm_apply (hb : b.IsBilimit) (U : X.Opens) (t : ∀ i, Γ(N i, U)) :
    (sectionsLinearEquivPi hb U).symm t = ∑ i, (b.ι i).app U (t i) :=
  (rfl)

/-- A morphism out of a direct sum of `𝒪_X`-modules is bijective on the sections over `U` if and
only if its two components together are. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.bijective_app_biprod_desc_iff {X : Scheme.{u}}
    {M N K : X.Modules} (φ : M ⟶ K) (ψ : N ⟶ K) (U : X.Opens) :
    Function.Bijective ((biprod.desc φ ψ).app U) ↔ Function.Bijective
      (((sectionsFunctor U).map φ).hom.coprod
        ((sectionsFunctor U).map ψ).hom) := by
  let F := sectionsFunctor U
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have happ : ⇑(F.map (biprod.desc φ ψ)).hom = (biprod.desc φ ψ).app U :=
    funext (sectionsFunctor_map_hom_apply U _)
  rw [← happ]
  exact F.bijective_map_biprod_desc_iff M N φ ψ

variable (M M' : X.Modules) (U : X.Opens)

/-- The sections over `U` of a direct sum of two `𝒪_X`-modules are the pairs of sections of the
summands, through the projections. This is `CategoryTheory.Functor.mapBiprodLinearEquiv` for the
functor of sections over `U`. -/
noncomputable def sectionsLinearEquivProd : Γ(M ⊞ M', U) ≃ₗ[Γ(X, U)] Γ(M, U) × Γ(M', U) :=
  haveI := preservesBinaryBiproducts_of_preservesBiproducts (sectionsFunctor U)
  -- By definition `sectionsFunctor U` takes a module to its sections over `U`.
  (sectionsFunctor U).mapBiprodLinearEquiv M M'

@[simp]
theorem sectionsLinearEquivProd_apply (s : Γ(M ⊞ M', U)) :
    sectionsLinearEquivProd M M' U s =
      ((biprod.fst : M ⊞ M' ⟶ M).app U s, (biprod.snd : M ⊞ M' ⟶ M').app U s) :=
  haveI := preservesBinaryBiproducts_of_preservesBiproducts (sectionsFunctor U)
  ((sectionsFunctor U).mapBiprodLinearEquiv_apply M M' s).trans
    (Prod.ext (sectionsFunctor_map_hom_apply ..) (sectionsFunctor_map_hom_apply ..))

@[simp]
theorem sectionsLinearEquivProd_symm_apply (t : Γ(M, U) × Γ(M', U)) :
    (sectionsLinearEquivProd M M' U).symm t =
      (biprod.inl : M ⟶ M ⊞ M').app U t.1 + (biprod.inr : M' ⟶ M ⊞ M').app U t.2 :=
  haveI := preservesBinaryBiproducts_of_preservesBiproducts (sectionsFunctor U)
  ((sectionsFunctor U).mapBiprodLinearEquiv_symm_apply M M' t).trans
    (congrArg₂ (· + ·) (sectionsFunctor_map_hom_apply ..) (sectionsFunctor_map_hom_apply ..))

end Biproduct

end AlgebraicGeometry.Scheme.Modules
