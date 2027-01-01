/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic

/-!
# The sheaf of modules of holomorphic sections of a holomorphic vector bundle

Let `V` be a complex vector bundle over a complex manifold `X`. The sheaf of holomorphic sections of
`V` is constructed as a sheaf of complex vector spaces in `TauCeti.holomorphicSectionSheaf`. A
holomorphic function on an open set `U` multiplies the holomorphic sections over `U`, and this makes
it a sheaf of modules over the sheaf `𝒪` of holomorphic functions on `X`. We construct it in
Mathlib's category `SheafOfModules`, over the sheaf of rings underlying
`TauCeti.holomorphicStructureSheaf`, with the morphisms induced by holomorphic maps of vector
bundles.

The sections over `U` are identified with those of `TauCeti.holomorphicSectionSheaf` by
`TauCeti.holomorphicSectionModule.sectionsEquiv`, so that `sectionsEquiv U s x` is the value of a
section `s` at the point `x`.

If `V` is a holomorphic vector bundle of finite rank, then its sheaf of sections is locally free,
and the morphisms between two such sheaves are the maps of vector bundles. See
`TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Module.Frame` and
`TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Module.Hom`.

The construction follows that of the sheaf of modules of forms of type `(p,q)` in
`TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Module`.

## Main declarations

* `TauCeti.holomorphicSectionModule`: the `𝒪`-module of holomorphic sections of `V`.
* `TauCeti.holomorphicSectionModule.sectionsEquiv`: its sections over `U`, as a module over `𝒪(U)`.
* `TauCeti.holomorphicSectionModule.toSheafIso`: its underlying abelian sheaf.
* `TauCeti.holomorphicSectionModule.homOfLinearMap` and
  `TauCeti.holomorphicSectionModule.isoOfLinearEquiv`: the morphisms and isomorphisms induced by
  maps and isomorphisms of vector bundles.
* `TauCeti.holomorphicSectionModule.trivialIso`: the `𝒪`-module of the trivial line bundle is `𝒪`.

## References

* Jean-Pierre Demailly, *Complex Analytic and Differential Geometry*, Chapter V, Sections 8 and 11.
-/

public noncomputable section

open Bundle CategoryTheory Opposite TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ContDiff Manifold

universe v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : X → Type v) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

/-! ### The sheaf of modules -/

/-- The module structure of the holomorphic sections, for the presheaf of rings and the presheaf of
abelian groups underlying the two sheaves. -/
private abbrev presheafSectionsModule (U : (Opens (TopCat.of X))ᵒᵖ) :
    Module ((ringCatSheaf (holomorphicStructureSheaf I X)).obj.obj U)
      (((holomorphicSectionSheaf I F V).obj ⋙
        forget₂ (ModuleCat.{v} ℂ) AddCommGrpCat.{v}).obj U) :=
  inferInstanceAs (Module ((holomorphicStructureSheaf I X).obj.obj U)
    ((holomorphicSectionSheaf I F V).obj.obj U))

attribute [local instance] presheafSectionsModule in
/-- **The `𝒪`-module of holomorphic sections** of a holomorphic vector bundle `V` over a complex
manifold `X`: the sheaf of modules over the sheaf `𝒪` of holomorphic functions on `X` whose sections
over `U` are the holomorphic sections of `V` over `U`. -/
def holomorphicSectionModule :
    SheafOfModules.{v} (ringCatSheaf (holomorphicStructureSheaf I X)) where
  val := PresheafOfModules.ofPresheaf
    ((holomorphicSectionSheaf I F V).obj ⋙ forget₂ (ModuleCat.{v} ℂ) AddCommGrpCat.{v})
    fun _ _ h f s ↦ holomorphicSectionSheaf.map_holomorphic_smul h f s
  isSheaf := ((sheafCompose _ (forget₂ (ModuleCat.{v} ℂ) AddCommGrpCat)).obj
    (holomorphicSectionSheaf I F V)).property

namespace holomorphicSectionModule

/-- The abelian sheaf underlying the `𝒪`-module of holomorphic sections is the one underlying the
sheaf of complex vector spaces `TauCeti.holomorphicSectionSheaf`. -/
def toSheafIso : (SheafOfModules.toSheaf _).obj (holomorphicSectionModule I F V) ≅
    (sheafCompose _ (forget₂ (ModuleCat.{v} ℂ) AddCommGrpCat)).obj
      (holomorphicSectionSheaf I F V) :=
  Iso.refl _

variable {I F V}

/-- The sections over `U` of the `𝒪`-module of holomorphic sections of `V` are the holomorphic
sections of `V` over `U`, as a module over the holomorphic functions on `U`. -/
def sectionsEquiv (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicSectionModule I F V).val.obj U ≃ₗ[(holomorphicStructureSheaf I X).obj.obj U]
      (holomorphicSectionSheaf I F V).obj.obj U :=
  LinearEquiv.refl _ _

/-- The identifications of the sections of the `𝒪`-module and of the sheaf of complex vector spaces
agree under `TauCeti.holomorphicSectionModule.toSheafIso`. -/
theorem toSheafIso_hom_app (U : (Opens (TopCat.of X))ᵒᵖ)
    (s : ((SheafOfModules.toSheaf _).obj (holomorphicSectionModule I F V)).obj.obj U) :
    (toSheafIso I F V).hom.hom.app U s = sectionsEquiv U s :=
  (rfl)

-- Not a `simp` lemma: `simp` does not see through the restriction of scalars in the codomain of
-- `(holomorphicSectionModule I F V).val.map h`. The same holds for the following lemmas.
/-- Restriction of sections of the `𝒪`-module is restriction of holomorphic sections. -/
theorem sectionsEquiv_map {U W : (Opens (TopCat.of X))ᵒᵖ} (h : U ⟶ W)
    (s : (holomorphicSectionModule I F V).val.obj U) :
    sectionsEquiv W ((holomorphicSectionModule I F V).val.map h s) =
      (holomorphicSectionSheaf I F V).obj.map h (sectionsEquiv U s) :=
  (rfl)

/-- Restriction of sections of the `𝒪`-module does not change their values. -/
theorem sectionsEquiv_map_apply {U W : (Opens (TopCat.of X))ᵒᵖ} (h : U ⟶ W)
    (s : (holomorphicSectionModule I F V).val.obj U) (x : ↥(unop W)) :
    sectionsEquiv W ((holomorphicSectionModule I F V).val.map h s) x =
      sectionsEquiv U s (Opens.inclusion (leOfHom h.unop) x) :=
  holomorphicSectionSheaf.map_apply h (sectionsEquiv U s) x

/-- A linear combination of sections of the `𝒪`-module is evaluated pointwise. -/
theorem sectionsEquiv_sum_smul_apply {ι : Type*} (t : Finset ι) {U : (Opens (TopCat.of X))ᵒᵖ}
    (c : ι → (holomorphicStructureSheaf I X).obj.obj U)
    (s : ι → (holomorphicSectionModule I F V).val.obj U) (x : ↥(unop U)) :
    sectionsEquiv U (∑ i ∈ t, c i • s i) x = ∑ i ∈ t, c i x • sectionsEquiv U (s i) x := by
  rw [map_sum, holomorphicSectionSheaf.sum_apply]
  simp only [map_smul, holomorphicSectionSheaf.holomorphic_smul_apply]

/-- Two sections of the `𝒪`-module of holomorphic sections are equal if they have the same
values. -/
@[ext]
theorem section_ext {U : (Opens (TopCat.of X))ᵒᵖ} {s t : (holomorphicSectionModule I F V).val.obj U}
    (h : ∀ x, sectionsEquiv U s x = sectionsEquiv U t x) : s = t :=
  (sectionsEquiv U).injective (holomorphicSectionSheaf.ext h)

/-- Every vector of a holomorphic vector bundle is a value of a holomorphic section over an open
set. -/
theorem exists_sectionsEquiv_apply_eq [ContMDiffVectorBundle ω F V I] {x : X} (v : V x) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : (holomorphicSectionModule I F V).val.obj (op U)),
      sectionsEquiv (op U) s ⟨x, hx⟩ = v :=
  let e := trivializationAt F V x
  let hx := mem_baseSet_trivializationAt F V x
  let ⟨s, hs⟩ := e.sectionEval_surjective (I := I) (U := ⟨_, e.open_baseSet⟩) subset_rfl x hx v
  ⟨⟨_, e.open_baseSet⟩, hx, (sectionsEquiv _).symm s, by
    rw [LinearEquiv.apply_symm_apply]
    exact (holomorphicSectionSheaf.sectionEval_apply _ x hx s).symm.trans hs⟩

/-! ### Morphisms induced by maps of vector bundles -/

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {V₁ : X → Type v} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  {V₂ : X → Type v} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [VectorBundle ℂ F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
  {V₃ : X → Type v} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, TopologicalSpace (V₃ x)]
  [FiberBundle F₃ V₃] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℂ (V₃ x)] [VectorBundle ℂ F₃ V₃]

/-- Two morphisms between `𝒪`-modules of holomorphic sections are equal if they agree on the values
of all sections. -/
theorem hom_ext {f g : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂}
    (h : ∀ (U : (Opens (TopCat.of X))ᵒᵖ) (s : (holomorphicSectionModule I F₁ V₁).val.obj U) (x),
      sectionsEquiv U (f.val.app U s) x = sectionsEquiv U (g.val.app U s) x) : f = g :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext <| LinearMap.ext fun s ↦ section_ext (h U s)

-- This lemma and those on composites and sums are for rewriting and not for `simp`, which first
-- simplifies the morphisms on their left sides.
/-- The identity morphism does not change the values of sections. -/
theorem sectionsEquiv_id_app_apply (U : (Opens (TopCat.of X))ᵒᵖ)
    (s : (holomorphicSectionModule I F₁ V₁).val.obj U) (x : ↥(unop U)) :
    sectionsEquiv U ((SheafOfModules.Hom.val (𝟙 (holomorphicSectionModule I F₁ V₁))).app U s) x =
      sectionsEquiv U s x := by
  rw [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply]

/-- A composite of morphisms of `𝒪`-modules maps a section to its successive images. -/
theorem sectionsEquiv_comp_app_apply
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂)
    (g : holomorphicSectionModule I F₂ V₂ ⟶ holomorphicSectionModule I F₃ V₃)
    (U : (Opens (TopCat.of X))ᵒᵖ) (s : (holomorphicSectionModule I F₁ V₁).val.obj U)
    (x : ↥(unop U)) :
    sectionsEquiv U ((f ≫ g).val.app U s) x = sectionsEquiv U (g.val.app U (f.val.app U s)) x := by
  rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]

-- The `no_index` in this and the following `simp` lemmas is needed for `simp` to find them: the
-- carriers of the modules in the argument are indexed differently in the lemma and in a goal.
/-- The zero morphism maps every section to a section with the value zero at every point. -/
@[simp]
theorem sectionsEquiv_zero_app_apply (U : (Opens (TopCat.of X))ᵒᵖ)
    (s : (holomorphicSectionModule I F₁ V₁).val.obj U) (x : ↥(unop U)) :
    sectionsEquiv U (no_index ((0 : holomorphicSectionModule I F₁ V₁ ⟶
      holomorphicSectionModule I F₂ V₂).val.app U s)) x = 0 := by
  have h : (0 : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂).val = 0 :=
    (SheafOfModules.forget _).map_zero _ _
  simp [h]

/-- The values of the image of a section under a sum of morphisms are the sums of the values of its
images. -/
theorem sectionsEquiv_add_app_apply
    (f g : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂)
    (U : (Opens (TopCat.of X))ᵒᵖ) (s : (holomorphicSectionModule I F₁ V₁).val.obj U)
    (x : ↥(unop U)) :
    sectionsEquiv U ((f + g).val.app U s) x =
      sectionsEquiv U (f.val.app U s) x + sectionsEquiv U (g.val.app U s) x := by
  simp

/-- The value at a point of the image of a section `s` under a morphism of `𝒪`-modules does not
change when `s` is restricted to a smaller open set. -/
theorem sectionsEquiv_app_map_apply
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂)
    {U W : (Opens (TopCat.of X))ᵒᵖ} (h : U ⟶ W) (s : (holomorphicSectionModule I F₁ V₁).val.obj U)
    (x : ↥(unop W)) :
    sectionsEquiv W (f.val.app W ((holomorphicSectionModule I F₁ V₁).val.map h s)) x =
      sectionsEquiv U (f.val.app U s) (Opens.inclusion (leOfHom h.unop) x) :=
  -- Naturality is an equality in the sections over `W` with the scalars restricted from `U`. By
  -- definition these are the sections over `W`.
  (congrArg (fun s : (holomorphicSectionModule I F₂ V₂).val.obj W ↦ sectionsEquiv W s x)
    (PresheafOfModules.naturality_apply f.val h s)).trans (sectionsEquiv_map_apply h _ x)

/-- A morphism of `𝒪`-modules maps linear combinations of sections to linear combinations of their
images. -/
theorem sectionsEquiv_app_sum_smul_apply {ι : Type*} (t : Finset ι)
    (f : holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂)
    {U : (Opens (TopCat.of X))ᵒᵖ} (c : ι → (holomorphicStructureSheaf I X).obj.obj U)
    (s : ι → (holomorphicSectionModule I F₁ V₁).val.obj U) (x : ↥(unop U)) :
    sectionsEquiv U (f.val.app U (∑ i ∈ t, c i • s i)) x =
      ∑ i ∈ t, c i x • sectionsEquiv U (f.val.app U (s i)) x :=
  (congrArg (fun s : (holomorphicSectionModule I F₂ V₂).val.obj U ↦ sectionsEquiv U s x)
    ((map_sum (f.val.app U).hom _ t).trans
      (Finset.sum_congr rfl fun i _ ↦ SheafOfModules.val_app_smul f (c i) (s i)))).trans
    (sectionsEquiv_sum_smul_apply t c _ x)

/-- A holomorphic map `φ : V₁ → V₂` of vector bundles, linear on the fibres, induces an `𝒪`-linear
morphism of the `𝒪`-modules of holomorphic sections, by `s ↦ (x ↦ φ x (s x))`. -/
def homOfLinearMap (φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd))) :
    holomorphicSectionModule I F₁ V₁ ⟶ holomorphicSectionModule I F₂ V₂ where
  val := PresheafOfModules.homMk
    (Functor.whiskerRight (holomorphicSectionSheaf.homOfLinearMap φ hφ).hom
      (forget₂ (ModuleCat.{v} ℂ) AddCommGrpCat.{v}))
    -- The action on the sections is, by definition, that on `holomorphicSectionSheaf`.
    fun U f s ↦ holomorphicSectionSheaf.homOfLinearMap_app_holomorphic_smul φ hφ
      (U := U) f (sectionsEquiv U s)

/-- The morphism induced by a map of vector bundles applies this map to the values of sections. -/
@[simp]
theorem sectionsEquiv_homOfLinearMap_app (φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (U : (Opens (TopCat.of X))ᵒᵖ) (s : (holomorphicSectionModule I F₁ V₁).val.obj U) :
    sectionsEquiv U (no_index ((homOfLinearMap φ hφ).val.app U s)) =
      (holomorphicSectionSheaf.homOfLinearMap φ hφ).hom.app U (sectionsEquiv U s) :=
  (rfl)

/-- The identity of a vector bundle induces the identity. -/
@[simp]
theorem homOfLinearMap_id
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₁)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₁ v.proj (LinearMap.id (R := ℂ) v.snd))) :
    homOfLinearMap (fun _ ↦ LinearMap.id) hφ = 𝟙 (holomorphicSectionModule I F₁ V₁) :=
  hom_ext fun U s x ↦ by
    rw [sectionsEquiv_homOfLinearMap_app, holomorphicSectionSheaf.homOfLinearMap_app_apply,
      sectionsEquiv_id_app_apply, LinearMap.id_apply]

-- The `no_index` is needed for `simp` to find this lemma, as above.
/-- The composite of two maps of vector bundles induces the composite morphism. -/
@[reassoc (attr := simp)]
theorem homOfLinearMap_comp
    (φ : ∀ x, V₁ x →ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (ψ : ∀ x, V₂ x →ₗ[ℂ] V₃ x)
    (hψ : ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₃)) ω
      (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₃ v.proj (ψ v.proj v.snd))) :
    CategoryStruct.comp (obj := no_index _) (homOfLinearMap φ hφ) (homOfLinearMap ψ hψ) =
      homOfLinearMap (fun x ↦ ψ x ∘ₗ φ x) (hψ.comp hφ) :=
  hom_ext fun U s x ↦ by
    rw [sectionsEquiv_comp_app_apply]
    simp

/-- An isomorphism of holomorphic vector bundles induces an isomorphism of the `𝒪`-modules of
holomorphic sections. -/
def isoOfLinearEquiv (φ : ∀ x, V₁ x ≃ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (hφ' : ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₁)) ω
      (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₁ v.proj ((φ v.proj).symm v.snd))) :
    holomorphicSectionModule I F₁ V₁ ≅ holomorphicSectionModule I F₂ V₂ where
  hom := homOfLinearMap (fun x ↦ (φ x).toLinearMap) hφ
  inv := homOfLinearMap (fun x ↦ (φ x).symm.toLinearMap) hφ'
  hom_inv_id := by
    rw [homOfLinearMap_comp, ← homOfLinearMap_id contMDiff_id]
    simp only [LinearEquiv.symm_comp]
  inv_hom_id := by
    rw [homOfLinearMap_comp, ← homOfLinearMap_id contMDiff_id]
    simp only [LinearEquiv.comp_symm]

@[simp]
theorem isoOfLinearEquiv_hom (φ : ∀ x, V₁ x ≃ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (hφ' : ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₁)) ω
      (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₁ v.proj ((φ v.proj).symm v.snd))) :
    (isoOfLinearEquiv φ hφ hφ').hom = homOfLinearMap (fun x ↦ (φ x).toLinearMap) hφ :=
  (rfl)

@[simp]
theorem isoOfLinearEquiv_inv (φ : ∀ x, V₁ x ≃ₗ[ℂ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℂ, F₁)) (I.prod 𝓘(ℂ, F₂)) ω
      (fun v : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ v.proj (φ v.proj v.snd)))
    (hφ' : ContMDiff (I.prod 𝓘(ℂ, F₂)) (I.prod 𝓘(ℂ, F₁)) ω
      (fun v : TotalSpace F₂ V₂ ↦ TotalSpace.mk' F₁ v.proj ((φ v.proj).symm v.snd))) :
    (isoOfLinearEquiv φ hφ hφ').inv = homOfLinearMap (fun x ↦ (φ x).symm.toLinearMap) hφ' :=
  (rfl)

/-! ### The trivial line bundle -/

/-- The holomorphic sections of the trivial line bundle over `U` are the holomorphic functions on
`U`, as modules over the holomorphic functions on `U`. The underlying bijection is that of
`TauCeti.holomorphicSectionSheaf.trivialIso`. -/
private def trivialSectionsEquiv (U : (Opens (TopCat.of X))ᵒᵖ) :
    (holomorphicSectionSheaf I ℂ (Trivial X ℂ)).obj.obj U
      ≃ₗ[(holomorphicStructureSheaf I X).obj.obj U] (holomorphicStructureSheaf I X).obj.obj U :=
  let e := (((sheafToPresheaf _ _).mapIso (holomorphicSectionSheaf.trivialIso I X)).app
    U).toLinearEquiv ≪≫ₗ holomorphicStructureSheafModules.sectionsLinearEquiv I X U
  have he (s : (holomorphicSectionSheaf I ℂ (Trivial X ℂ)).obj.obj U) (x : ↥(unop U)) :
      holomorphicStructureSheaf.toFun I X U (e s) x = s x :=
    (holomorphicStructureSheafModules.sectionsLinearEquiv_apply I X U _ x).trans
      (holomorphicSectionSheaf.trivialIso_hom_app_apply (U := unop U) s x)
  { e with
    map_smul' f s := holomorphicStructureSheaf.ext fun x ↦ by
      refine (he _ x).trans ((holomorphicSectionSheaf.holomorphic_smul_apply f s x).trans ?_)
      exact ((holomorphicStructureSheaf.mul_apply f (e s) x).trans
        (congrArg (f x * ·) (he s x))).symm }

private theorem trivialSectionsEquiv_apply (U : (Opens (TopCat.of X))ᵒᵖ)
    (s : (holomorphicSectionSheaf I ℂ (Trivial X ℂ)).obj.obj U) (x : ↥(unop U)) :
    trivialSectionsEquiv U s x = s x :=
  (holomorphicStructureSheafModules.sectionsLinearEquiv_apply I X U _ x).trans
    (holomorphicSectionSheaf.trivialIso_hom_app_apply (U := unop U) s x)

variable (I X) in
/-- The `𝒪`-module of holomorphic sections of the trivial line bundle `X × ℂ` is `𝒪`. -/
def trivialIso : holomorphicSectionModule I ℂ (Trivial X ℂ) ≅
    SheafOfModules.unit (ringCatSheaf (holomorphicStructureSheaf I X)) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
    (fun U ↦ ((sectionsEquiv U).trans (trivialSectionsEquiv U)).toModuleIso)
    fun U W h ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ holomorphicStructureSheaf.ext fun x ↦
      -- Both sides are the value of `s` at `x`, by the formulas for restriction in the two sheaves.
      -- By definition, the left side is the image of the restriction of `sectionsEquiv U s`, see
      -- `sectionsEquiv_map`, and the right side is the restriction of the image of this section.
      (trivialSectionsEquiv_apply W ((holomorphicSectionSheaf I ℂ (Trivial X ℂ)).obj.map h
        (sectionsEquiv U s)) x).trans <| (holomorphicSectionSheaf.map_apply h _ x).trans <|
      (trivialSectionsEquiv_apply U (sectionsEquiv U s) _).symm.trans
        (holomorphicStructureSheaf.map_apply h _ x).symm

/-- The components of the isomorphism with `𝒪` are the identifications of the sections. -/
private theorem trivialIso_hom_app (U : (Opens (TopCat.of X))ᵒᵖ)
    (s : (holomorphicSectionModule I ℂ (Trivial X ℂ)).val.obj U) :
    (trivialIso I X).hom.val.app U s = trivialSectionsEquiv U (sectionsEquiv U s) :=
  -- This is the definition of `trivialIso`.
  rfl

/-- The isomorphism with `𝒪` does not change the values of sections. -/
@[simp]
theorem trivialIso_hom_app_apply (U : (Opens (TopCat.of X))ᵒᵖ)
    (s : (holomorphicSectionModule I ℂ (Trivial X ℂ)).val.obj U) (x : ↥(unop U)) :
    holomorphicStructureSheaf.toFun I X U (no_index ((trivialIso I X).hom.val.app U s)) x =
      sectionsEquiv U s x := by
  rw [trivialIso_hom_app, trivialSectionsEquiv_apply]

/-- The inverse of the isomorphism with `𝒪` does not change the values of sections. -/
@[simp]
theorem sectionsEquiv_trivialIso_inv_app_apply (U : (Opens (TopCat.of X))ᵒᵖ)
    (f : (holomorphicStructureSheaf I X).obj.obj U) (x : ↥(unop U)) :
    sectionsEquiv U (no_index ((trivialIso I X).inv.val.app U f)) x = f x := by
  have h : (trivialIso I X).inv.val.app U ≫ (trivialIso I X).hom.val.app U = 𝟙 _ := by
    rw [← PresheafOfModules.comp_app, ← SheafOfModules.comp_val, Iso.inv_hom_id,
      SheafOfModules.id_val, PresheafOfModules.id_app]
  -- The sections over `U` of `𝒪`, as a module over itself, are by definition those of `𝒪`.
  exact (trivialIso_hom_app_apply U ((trivialIso I X).inv.val.app U f) x).symm.trans <|
    congrArg (fun g : (holomorphicStructureSheaf I X).obj.obj U ↦ g x)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) f)

end holomorphicSectionModule

end TauCeti
