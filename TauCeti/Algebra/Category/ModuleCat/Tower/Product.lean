/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import TauCeti.Algebra.Category.ModuleCat.Tower.Exact

/-!
# The product functor on towers of modules

The product `∏ₙ Aₙ` of the terms of a tower `A` of `R`-modules is functorial in `A`. This file
packages it as an additive functor `ModuleTower R ⥤ ModuleCat R`, shows that it is exact (products
of modules are exact), hence preserves homology, and records the shift maps
`δ(x)ₙ = xₙ - φₙ(xₙ₊₁)` and the projections `∏ₖ Aₖ → Aₙ` as natural transformations. The limit
`lim A` is likewise functorial, and its inclusion into `∏ₙ Aₙ` is a natural transformation whose
composite with the shift vanishes; for a tower with vanishing `lim¹`, for instance one with
surjective transitions, the resulting sequence `0 → lim A → ∏ₙ Aₙ → ∏ₙ Aₙ → 0` is short exact.

## Main declarations

* `TauCeti.ModuleTower.productFunctor`: the product functor `A ↦ ∏ₙ Aₙ` on towers, which is exact
  (`TauCeti.ModuleTower.exact_map_productFunctor`) and preserves homology.
* `TauCeti.ModuleTower.shiftNatTrans`: the shift maps `δ`, as a natural endomorphism of the
  product functor.
* `TauCeti.ModuleTower.productπ`: the projections `∏ₖ Aₖ → Aₙ`, related to the shift by
  `TauCeti.ModuleTower.shiftNatTrans_comp_productπ`.
* `TauCeti.ModuleTower.limFunctor`: the limit functor `A ↦ lim A` on towers, with the inclusion
  `TauCeti.ModuleTower.limι : lim A → ∏ₙ Aₙ` and comparison `TauCeti.ModuleTower.limFunctorIsoLim`
  with Mathlib's `CategoryTheory.Limits.lim`.
* `TauCeti.ModuleTower.limRestrictScalarsNatIso`: natural isomorphism commuting `limFunctor` with
  `ModuleCat.restrictScalars`.
* `TauCeti.ModuleTower.shortExact_limι_shiftNatTrans`: for a tower with vanishing `lim¹`,
  `0 → lim A → ∏ₙ Aₙ → ∏ₙ Aₙ → 0` is short exact.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Opposite

universe v u

namespace ModuleTower

variable (R : Type u) [Ring R]

/-- The product functor `A ↦ ∏ₙ Aₙ` on towers of `R`-modules. -/
@[expose, simps]
def productFunctor : ModuleTower.{v} R ⥤ ModuleCat.{v} R where
  obj F := ModuleCat.of R F.Product
  map f := ModuleCat.ofHom (productMap f)
  map_id F := by
    ext1
    exact productMap_id
  map_comp f g := by
    ext1
    exact productMap_comp f g

instance : (productFunctor.{v} R).Additive where
  map_add {_ _ f g} := by
    ext1
    exact productMap_add f g

variable {R} in
/-- The product functor is exact: it sends exact short complexes of towers to exact short
complexes of modules. -/
theorem exact_map_productFunctor {S : ShortComplex (ModuleTower.{v} R)} (hS : S.Exact) :
    (S.map (productFunctor R)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact exact_productMap fun n ↦
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hS.map ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n)))

instance : (productFunctor.{v} R).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS ↦ exact_map_productFunctor hS

/-- The shift maps `δ(x)ₙ = xₙ - φₙ(xₙ₊₁)`, as a natural endomorphism of the product functor. -/
@[expose, simps]
def shiftNatTrans : productFunctor.{v} R ⟶ productFunctor.{v} R where
  app F := ModuleCat.ofHom F.shift
  naturality _ _ f := by
    ext1
    exact shift_natural f

/-- The projection `∏ₖ Aₖ → Aₙ`, as a natural transformation from the product functor to the
evaluation at `n`. -/
@[expose, simps]
def productπ (n : ℕ) :
    productFunctor.{v} R ⟶ (evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj (op n) where
  app F := ModuleCat.ofHom (LinearMap.proj n)
  naturality _ _ f := by
    ext x : 2
    exact productMap_apply f x n

/-- The shift followed by the projection onto `Aₙ` is the projection onto `Aₙ` minus the
projection onto `Aₙ₊₁` followed by the transition `Aₙ₊₁ → Aₙ`. -/
theorem shiftNatTrans_comp_productπ (n : ℕ) :
    shiftNatTrans.{v} R ≫ productπ R n =
      productπ R n - productπ R (n + 1) ≫
        (evaluation ℕᵒᵖ (ModuleCat.{v} R)).map (homOfLE (Nat.le_succ n)).op := by
  ext F : 2
  ext x
  -- Both sides are `xₙ - φₙ(xₙ₊₁)`, by `shift_apply` and `transition_def`.
  exact (F.shift_apply x n).trans (by rw [transition_def]; rfl)

/-- The limit functor `A ↦ lim A` on towers of `R`-modules. -/
@[expose, simps]
def limFunctor : ModuleTower.{v} R ⥤ ModuleCat.{v} R where
  obj F := ModuleCat.of R F.lim
  map f := ModuleCat.ofHom (limMap f)
  map_id F := by
    ext1
    exact limMap_id
  map_comp f g := by
    ext1
    exact limMap_comp f g

instance : (limFunctor.{v} R).Additive where
  map_add {_ _ f g} := by
    ext1
    exact limMap_add f g

/-- The inclusion `lim A → ∏ₙ Aₙ`, as a natural transformation from the limit functor to the
product functor. -/
def limι : limFunctor.{v} R ⟶ productFunctor.{v} R where
  app F := ModuleCat.ofHom F.lim.subtype
  naturality _ _ f := by
    ext x : 2
    exact coe_limMap_apply f x

@[simp]
theorem limι_app (F : ModuleTower.{v} R) :
    (limι R).app F = ModuleCat.ofHom F.lim.subtype :=
  (rfl)

/-- The inclusion of the limit followed by the shift vanishes: `lim A` is the kernel of `δ`. -/
@[reassoc]
theorem limι_app_comp_shiftNatTrans_app (F : ModuleTower.{v} R) :
    (limι R).app F ≫ (shiftNatTrans R).app F = 0 := by
  ext x : 2
  exact (exact_lim_subtype_shift F).apply_apply_eq_zero x

variable {R} in
/-- For a tower with vanishing `lim¹`, `0 → lim A → ∏ₙ Aₙ → ∏ₙ Aₙ → 0` is short exact, the second
map being the shift `δ`. This applies to towers with surjective transitions
(`TauCeti.ModuleTower.subsingleton_limOne_of_surjective`). -/
theorem shortExact_limι_shiftNatTrans {F : ModuleTower.{v} R} (hF : Subsingleton F.limOne) :
    (ShortComplex.mk _ _ (limι_app_comp_shiftNatTrans_app R F)).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    (exact_lim_subtype_shift F)
  mono_f := (ModuleCat.mono_iff_injective _).2 F.lim.injective_subtype
  epi_g := (ModuleCat.epi_iff_surjective _).2 (F.subsingleton_limOne_iff.1 hF)

section RestrictScalars

universe u₁ u₂

/-- `limFunctor R` is naturally isomorphic to Mathlib's `CategoryTheory.Limits.lim`. -/
def limFunctorIsoLim (R : Type u) [Ring R] :
    limFunctor.{v} R ≅ Limits.lim :=
  NatIso.ofComponents
    (fun F ↦ Limits.IsLimit.conePointUniqueUpToIso F.isLimitLimCone (Limits.limit.isLimit F))
    fun {F G} f ↦ by
      refine Limits.limit.hom_ext fun j ↦ ?_
      have hG : (Limits.IsLimit.conePointUniqueUpToIso G.isLimitLimCone
          (Limits.limit.isLimit G)).hom ≫ Limits.limit.π G j = G.limCone.π.app j :=
        Limits.IsLimit.conePointUniqueUpToIso_hom_comp _ _ j
      have hF : (Limits.IsLimit.conePointUniqueUpToIso F.isLimitLimCone
          (Limits.limit.isLimit F)).hom ≫ Limits.limit.π F j = F.limCone.π.app j :=
        Limits.IsLimit.conePointUniqueUpToIso_hom_comp _ _ j
      have hπ : ((limFunctor R).map f : F.limCone.pt ⟶ G.limCone.pt) ≫ G.limCone.π.app j =
          F.limCone.π.app j ≫ f.app j := by
        ext x
        exact LinearMap.congr_fun (limπ_comp_limMap f j.unop) x
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hG).trans
          (hπ.trans
            ((congrArg (· ≫ f.app j) hF.symm).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (Limits.limMap_π f j).symm).trans
                  (Category.assoc _ _ _).symm)))))

variable {R} in
@[simp]
theorem limFunctorIsoLim_hom_app_π (F : ModuleTower.{v} R) (j : ℕᵒᵖ) :
    (limFunctorIsoLim.{v} R).hom.app F ≫ Limits.limit.π F j = F.limCone.π.app j :=
  Limits.IsLimit.conePointUniqueUpToIso_hom_comp F.isLimitLimCone (Limits.limit.isLimit F) j

variable {R} in
@[simp]
theorem limFunctorIsoLim_inv_app_π (F : ModuleTower.{v} R) (j : ℕᵒᵖ) :
    (limFunctorIsoLim.{v} R).inv.app F ≫ F.limCone.π.app j = Limits.limit.π F j :=
  Limits.IsLimit.conePointUniqueUpToIso_inv_comp F.isLimitLimCone (Limits.limit.isLimit F) j

/-- Taking `limFunctor` commutes naturally with `ModuleCat.restrictScalars` via Mathlib's
`CategoryTheory.preservesLimitNatIso`. -/
def limRestrictScalarsNatIso {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (φ : R →+* S) :
    limFunctor.{v} S ⋙ ModuleCat.restrictScalars φ ≅
      (Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{v} S) (ModuleCat.{v} R)).obj
          (ModuleCat.restrictScalars φ) ⋙
        limFunctor.{v} R :=
  letI : Limits.PreservesLimitsOfShape ℕᵒᵖ (ModuleCat.restrictScalars.{v} φ) :=
    ⟨fun {_} ↦ inferInstance⟩
  Functor.isoWhiskerRight (limFunctorIsoLim.{v} S) (ModuleCat.restrictScalars φ) ≪≫
    preservesLimitNatIso (ModuleCat.restrictScalars.{v} φ) ≪≫
    Functor.isoWhiskerLeft _ (limFunctorIsoLim.{v} R).symm

/-- On each tower `F`, `limRestrictScalarsNatIso φ` restricts to `limRestrictScalarsIso φ F`. -/
theorem limRestrictScalarsNatIso_app {R : Type u₁} {S : Type u₂} [Ring R] [Ring S]
    (φ : R →+* S) (F : ModuleTower.{v} S) :
    (limRestrictScalarsNatIso.{v} φ).app F = limRestrictScalarsIso φ F := by
  let : Limits.PreservesLimitsOfShape ℕᵒᵖ (ModuleCat.restrictScalars.{v} φ) :=
    ⟨fun {_} ↦ inferInstance⟩
  ext1
  refine (isLimitLimCone (F ⋙ ModuleCat.restrictScalars φ)).hom_ext fun j ↦ ?_
  have h1 : (limFunctorIsoLim.{v} R).inv.app (F ⋙ ModuleCat.restrictScalars φ) ≫
      (limCone (F ⋙ ModuleCat.restrictScalars φ)).π.app j =
      Limits.limit.π (F ⋙ ModuleCat.restrictScalars φ) j :=
    limFunctorIsoLim_inv_app_π (F ⋙ ModuleCat.restrictScalars φ) j
  have h2 : (preservesLimitNatIso (ModuleCat.restrictScalars.{v} φ)).hom.app F ≫
      Limits.limit.π (F ⋙ ModuleCat.restrictScalars φ) j =
      (ModuleCat.restrictScalars φ).map (Limits.limit.π F j) :=
    preservesLimitIso_hom_π (ModuleCat.restrictScalars.{v} φ) F j
  have h3 : (ModuleCat.restrictScalars φ).map ((limFunctorIsoLim.{v} S).hom.app F) ≫
      (ModuleCat.restrictScalars φ).map (Limits.limit.π F j) =
      (ModuleCat.restrictScalars φ).map (F.limCone.π.app j) := by
    rw [← Functor.map_comp, limFunctorIsoLim_hom_app_π]
    rfl
  have hcomp : ((limRestrictScalarsNatIso.{v} φ).hom.app F) ≫
      (limCone (F ⋙ ModuleCat.restrictScalars φ)).π.app j =
      (ModuleCat.restrictScalars φ).map (F.limCone.π.app j) :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h1).trans h2))).trans h3)
  refine hcomp.trans ?_
  ext x
  exact (limπ_limRestrictScalarsIso_hom φ F j.unop x).symm

end RestrictScalars

end ModuleTower

end TauCeti
