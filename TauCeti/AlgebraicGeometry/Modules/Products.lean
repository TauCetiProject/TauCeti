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
public import TauCeti.AlgebraicGeometry.Modules.Sections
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
inclusions (`AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivPi`, and
`AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivProd` for two summands).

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

variable {M M' : X.Modules} {c : BinaryBicone M M'}

/-- The sections over `U` of a binary biproduct of `𝒪_X`-modules are the product of the sections of
the summands, through the projections. -/
noncomputable def sectionsLinearEquivProd (hc : c.IsBilimit) (U : X.Opens) :
    Γ(c.pt, U) ≃ₗ[Γ(X, U)] Γ(M, U) × Γ(M', U) where
  __ := (c.fst.appₗ U).prod (c.snd.appₗ U)
  invFun t := c.inl.app U t.1 + c.inr.app U t.2
  left_inv s := by
    -- Evaluate the identity `fst ≫ inl + snd ≫ inr = 𝟙` at `s`.
    simpa using congrArg (evalAtSectionAddHom c.pt U s (N := c.pt)) (IsBilimit.binary_total hc)
  right_inv t := by
    refine Prod.ext ?_ ?_ <;> simp [← ConcreteCategory.comp_apply, ← Hom.comp_app]

@[simp]
theorem sectionsLinearEquivProd_apply (hc : c.IsBilimit) (U : X.Opens) (s : Γ(c.pt, U)) :
    sectionsLinearEquivProd hc U s = (c.fst.app U s, c.snd.app U s) :=
  Prod.ext (Hom.appₗ_apply c.fst U s) (Hom.appₗ_apply c.snd U s)

@[simp]
theorem sectionsLinearEquivProd_symm_apply (hc : c.IsBilimit) (U : X.Opens)
    (t : Γ(M, U) × Γ(M', U)) :
    (sectionsLinearEquivProd hc U).symm t = c.inl.app U t.1 + c.inr.app U t.2 :=
  (rfl)

end Biproduct

end AlgebraicGeometry.Scheme.Modules
