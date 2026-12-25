/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import TauCeti.AlgebraicGeometry.Modules.GenericSections
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.Topology.Sets.Opens
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions

/-!
# Sections of line bundles on integral schemes

A section of a line bundle on an integral scheme is determined by its restriction to any
nonempty open subset, and even by its germ at any point of its domain. In particular, the
map to the generic stalk is injective. A rational section is regular on an open subset exactly
when it comes from the stalk at every point of that subset
(`mem_range_genericPoint_germ_iff`). These are the uniqueness and gluing inputs for realizing a
line bundle as a subsheaf of rational sections in the divisor--line-bundle correspondence.

A `K(X)`-linear map from a module's generic stalk to `K(X)` induces a morphism to the
rational-function sheaf, `AlgebraicGeometry.Scheme.Modules.rationalFunctionsHomOfGenericStalkMap`,
characterized on sections by
`AlgebraicGeometry.Scheme.Modules.rationalFunctionsEquiv_rationalFunctionsHomOfGenericStalkMap_app`.
For a line bundle and an injective map, for instance a trivialization, this morphism is a
monomorphism. Conversely, every morphism `φ : M ⟶ 𝒦_X` induces a `K(X)`-linear map from the
generic stalk of `M` to `K(X)`, `AlgebraicGeometry.Scheme.Modules.Hom.genericStalkToFunctionField`,
and the two constructions are mutually inverse. The generic-stalk map of a monomorphism is
injective (`AlgebraicGeometry.Scheme.Modules.Hom.genericStalkToFunctionField_injective_of_mono`).

The statements require only integrality, and the constructions only irreducibility; no
Noetherian, dimension, or properness hypotheses are needed.

See Hartshorne, *Algebraic Geometry*, II.6, for the rational-section construction of the
divisor associated with a line bundle. The local regularity argument extends the gluing argument
of `TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range`
from regular functions to line-bundle sections.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X]

private theorem map_injective_on_chart (L : InvertibleSheaf X) {T U V : X.Opens}
    (e : L.obj.over T ≅ SheafOfModules.unit (X.ringCatSheaf.over T))
    (i : V ⟶ U) (hU : U ≤ T) [Nonempty V] :
    Function.Injective (L.obj.presheaf.map i.op) := by
  let e' : (L.obj.over T).val.presheaf ≅
      (SheafOfModules.unit (X.ringCatSheaf.over T)).val.presheaf :=
    (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso e
  let A : Over T := Over.mk (homOfLE hU)
  let B : Over T := Over.mk (homOfLE (i.le.trans hU))
  let f : B ⟶ A := Over.homMk i
  -- On the slice site, the restricted module and the unit evaluate as the original
  -- module and structure sheaf at the domain of the `Over` object.
  have hnat (s : Γ(L.obj, U)) :
      e'.hom.app (op B) (L.obj.presheaf.map i.op s) =
        X.presheaf.map i.op (e'.hom.app (op A) s) :=
    e'.hom.naturality_apply f.op s
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (e'.hom.app (op A))).injective
  apply AlgebraicGeometry.map_injective_of_isIntegral X i
  rw [← hnat, ← hnat, hab]

/-- Restricting sections of a line bundle on an integral scheme to a nonempty open subset
is injective. -/
theorem map_injective_of_isIntegral (L : InvertibleSheaf X) {U V : X.Opens} (i : V ⟶ U)
    [Nonempty V] : Function.Injective (L.obj.presheaf.map i.op) := by
  classical
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let W : t.I → X.Opens := fun j ↦ U ⊓ t.X j
  intro a b hab
  apply TopCat.Sheaf.eq_of_locally_eq'
    (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    W U (fun _ ↦ homOfLE inf_le_left)
  · intro x hx
    have hcover := (Opens.coversTop_iff (X : Type u) t.X).mp t.coversTop
    rw [IsOpenCover] at hcover
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨j, hx, hj⟩
  · intro j
    by_cases hW : Nonempty (W j)
    · let := hW
      let Z : X.Opens := V ⊓ W j
      have : Nonempty Z := ⟨⟨genericPoint X,
        Scheme.genericPoint_mem V, Scheme.genericPoint_mem (W j)⟩⟩
      apply map_injective_on_chart L
        ((t.iso j).symm ≪≫
          TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over (t.X j)))
        (homOfLE (inf_le_right : Z ≤ W j)) inf_le_right
      have h := congrArg (L.obj.presheaf.map (homOfLE (inf_le_left : Z ≤ V)).op) hab
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h ⊢
      exact h
    · apply TopCat.Presheaf.section_ext
        (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      intro x hx
      exact (hW ⟨⟨x, hx⟩⟩).elim

/-- A section of a line bundle on an integral scheme is determined by its germ at any
point of its domain. At the generic point this embeds sections into rational sections. -/
theorem germ_injective_of_isIntegral (L : InvertibleSheaf X) {U : X.Opens} (x : X)
    (hx : x ∈ U) :
    Function.Injective (L.obj.presheaf.germ U x hx) := by
  intro a b hab
  obtain ⟨V, hxV, i, j, h⟩ := L.obj.presheaf.germ_eq x hx hx a b hab
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  exact L.map_injective_of_isIntegral i (by simpa only [Subsingleton.elim j i] using h)

/-- A rational section of a line bundle is regular on a nonempty open subset if and only if
it lies in the image of the stalk at every point of that open subset. The local images are taken
under specialization to the generic stalk. -/
theorem mem_range_genericPoint_germ_iff (L : InvertibleSheaf X) {U : X.Opens}
    [Nonempty U] (q : L.obj.presheaf.stalk (genericPoint X)) :
    q ∈ Set.range (L.obj.presheaf.germ U (genericPoint X) (Scheme.genericPoint_mem U)) ↔
      ∀ x ∈ U, q ∈ Set.range
        (L.obj.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x))) := by
  exact L.obj.mem_range_sections_iff_forall_mem_range_stalk
    (fun V _ ↦ L.obj.presheaf.germ V (genericPoint X) (Scheme.genericPoint_mem V))
    (fun x ↦ L.obj.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x)))
    (fun V _ ↦ L.germ_injective_of_isIntegral (genericPoint X) (Scheme.genericPoint_mem V))
    (fun _ _ _ hx s ↦ ConcreteCategory.congr_hom (L.obj.presheaf.germ_stalkSpecializes hx _) s) q

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} [IrreducibleSpace X]

noncomputable section

private def genericStalkMapApp (M : X.Modules)
    (f : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField)
    (U : X.Opens) [Nonempty U] :
    M.val.obj (op U) ⟶ (Scheme.rationalFunctions X).val.obj (op U) :=
  let x : U := ⟨genericPoint X, Scheme.genericPoint_mem U⟩
  letI := M.moduleSectionStalk x
  letI := M.isScalarTower_sectionStalk x
  ModuleCat.ofHom ((Scheme.rationalFunctionsEquiv U).symm.toLinearMap.comp
    ((f.restrictScalars Γ(X, U)).comp (M.germₗ x)))

private lemma genericStalkMapApp_apply (M : X.Modules)
    (f : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField)
    (U : X.Opens) [Nonempty U] (s : Γ(M, U)) :
    genericStalkMapApp M f U s = (Scheme.rationalFunctionsEquiv U).symm
      (f (M.presheaf.germ U (genericPoint X) (Scheme.genericPoint_mem U) s)) := by
  -- Expose the component's composite of the germ map, `f` and the linear equivalence.
  change (Scheme.rationalFunctionsEquiv U).symm
    (f (M.germₗ ⟨genericPoint X, Scheme.genericPoint_mem U⟩ s)) = _
  rw [Scheme.Modules.germₗ_apply]

private lemma genericStalkMapApp_naturality (M : X.Modules)
    (f : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField)
    {U V : X.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U) (s : Γ(M, U)) :
    genericStalkMapApp M f V (M.presheaf.map i.op s) =
      (Scheme.rationalFunctions X).presheaf.map i.op (genericStalkMapApp M f U s) := by
  apply (Scheme.rationalFunctionsEquiv V).injective
  calc
    _ = f (M.presheaf.germ V (genericPoint X) (Scheme.genericPoint_mem V)
        (M.presheaf.map i.op s)) :=
      (congrArg (Scheme.rationalFunctionsEquiv V) (genericStalkMapApp_apply M f V _)).trans
        ((Scheme.rationalFunctionsEquiv V).apply_symm_apply _)
    _ = f (M.presheaf.germ U (genericPoint X) (Scheme.genericPoint_mem U) s) :=
      congrArg f (M.presheaf.germ_res_apply i _ _ s)
    _ = Scheme.rationalFunctionsEquiv U (genericStalkMapApp M f U s) :=
      ((congrArg (Scheme.rationalFunctionsEquiv U) (genericStalkMapApp_apply M f U s)).trans
        ((Scheme.rationalFunctionsEquiv U).apply_symm_apply _)).symm
    _ = _ := (Scheme.rationalFunctionsEquiv_map i _).symm

/-- The morphism to rational functions induced by a `K(X)`-linear map `f` from the generic
stalk to the function field: a section `s` goes to the rational function `f s_η`. -/
def rationalFunctionsHomOfGenericStalkMap (M : X.Modules)
    (f : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField) :
    M ⟶ Scheme.rationalFunctions X :=
  Scheme.rationalFunctionsHom M (genericStalkMapApp M f)
    (fun i s ↦ genericStalkMapApp_naturality M f i s)

/-- The morphism induced by a generic-stalk map evaluates a section on its germ. -/
@[simp]
theorem rationalFunctionsEquiv_rationalFunctionsHomOfGenericStalkMap_app (M : X.Modules)
    (f : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField)
    (U : X.Opens) [Nonempty U] (s : Γ(M, U)) :
    Scheme.rationalFunctionsEquiv U ((rationalFunctionsHomOfGenericStalkMap M f).app U s) =
      f (M.presheaf.germ U (genericPoint X) (Scheme.genericPoint_mem U) s) := by
  rw [rationalFunctionsHomOfGenericStalkMap, Scheme.rationalFunctionsHom_app,
    genericStalkMapApp_apply]
  exact (Scheme.rationalFunctionsEquiv U).apply_symm_apply _

/-- On a line bundle over an integral scheme, the morphism induced by an injective generic-stalk
map is injective on sections over every open subset. -/
theorem rationalFunctionsHomOfGenericStalkMap_app_injective [IsIntegral X] (M : X.Modules)
    [SheafOfModules.isInvertible X M]
    {f : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField}
    (hf : Function.Injective f) (U : X.Opens) :
    Function.Injective ((rationalFunctionsHomOfGenericStalkMap M f).app U) :=
  Scheme.rationalFunctionsHom_app_injective M _ _ (fun V _ s t h ↦ by
    have hst := (genericStalkMapApp_apply M f V s).symm.trans
      (h.trans (genericStalkMapApp_apply M f V t))
    exact InvertibleSheaf.germ_injective_of_isIntegral ⟨M, ‹_›⟩ (genericPoint X)
      (Scheme.genericPoint_mem V)
      (hf ((Scheme.rationalFunctionsEquiv V).symm.injective hst))) U

/-- On a line bundle over an integral scheme, the morphism induced by an injective generic-stalk
map is a monomorphism. -/
theorem mono_rationalFunctionsHomOfGenericStalkMap [IsIntegral X] (M : X.Modules)
    [SheafOfModules.isInvertible X M]
    {f : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField}
    (hf : Function.Injective f) : Mono (rationalFunctionsHomOfGenericStalkMap M f) :=
  (SheafOfModules.forget _).mono_of_mono_map
    (PresheafOfModules.mono_of_injective fun U ↦
      rationalFunctionsHomOfGenericStalkMap_app_injective M hf U.unop)

/-- On a line bundle over an integral scheme, a trivialization of the generic stalk induces a
monomorphism to rational functions. -/
instance mono_rationalFunctionsHomOfGenericStalkMap_toLinearMap [IsIntegral X] (M : X.Modules)
    [SheafOfModules.isInvertible X M]
    (τ : M.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] X.functionField) :
    Mono (rationalFunctionsHomOfGenericStalkMap M τ.toLinearMap) :=
  mono_rationalFunctionsHomOfGenericStalkMap M τ.injective

private def genericStalkSection {M : X.Modules} (φ : M ⟶ Scheme.rationalFunctions X)
    (U : X.Opens) (hU : genericPoint X ∈ U) : Γ(M, U) →+ X.functionField :=
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  (Scheme.rationalFunctionsEquiv U).toAddMonoidHom.comp (φ.app U).hom

private lemma genericStalkSection_res {M : X.Modules} (φ : M ⟶ Scheme.rationalFunctions X)
    {U V : X.Opens} (i : U ⟶ V) (hU : genericPoint X ∈ U) (s : Γ(M, V)) :
    genericStalkSection φ U hU (M.presheaf.map i.op s) = genericStalkSection φ V (i.le hU) s := by
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty V := ⟨⟨_, i.le hU⟩⟩
  exact (congrArg (Scheme.rationalFunctionsEquiv U) (φ.naturality_apply i s)).trans
    (Scheme.rationalFunctionsEquiv_map i _)

private lemma genericStalkSection_smul {M : X.Modules} (φ : M ⟶ Scheme.rationalFunctions X)
    (U : X.Opens) (hU : genericPoint X ∈ U) (r : Γ(X, U)) (s : Γ(M, U)) :
    genericStalkSection φ U hU (r • s) =
      X.presheaf.germ U (genericPoint X) hU r • genericStalkSection φ U hU s := by
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  -- The section-ring action on `K(X)` is multiplication by the generic germ.
  exact (congrArg (Scheme.rationalFunctionsEquiv U) (φ.app_smul r s)).trans
    ((Scheme.rationalFunctionsEquiv U).map_smul r _)

/-- The `K(X)`-linear map from the generic stalk of `M` to the function field induced by a
morphism `φ : M ⟶ 𝒦_X`: the germ of a section `s` goes to the rational function `φ s`. It is
inverse to `AlgebraicGeometry.Scheme.Modules.rationalFunctionsHomOfGenericStalkMap`. -/
def Hom.genericStalkToFunctionField {M : X.Modules} (φ : M ⟶ Scheme.rationalFunctions X) :
    M.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField :=
  M.val.stalkLiftCommRing (S := X.presheaf) (genericPoint X) (genericStalkSection φ)
    (genericStalkSection_res φ) (genericStalkSection_smul φ)

/-- The generic-stalk map of a morphism to `𝒦_X` sends a germ to the rational function that
is the image of the section. -/
@[simp]
theorem Hom.genericStalkToFunctionField_germ {M : X.Modules}
    (φ : M ⟶ Scheme.rationalFunctions X) (U : X.Opens) [Nonempty U] (s : Γ(M, U)) :
    φ.genericStalkToFunctionField
        (M.presheaf.germ U (genericPoint X) (Scheme.genericPoint_mem U) s) =
      Scheme.rationalFunctionsEquiv U (φ.app U s) :=
  M.val.stalkLiftCommRing_germ (S := X.presheaf) (genericPoint X) (genericStalkSection φ)
    (genericStalkSection_res φ) (genericStalkSection_smul φ) U _ s

/-- A morphism to `𝒦_X` is determined by its generic-stalk map. -/
theorem Hom.genericStalkToFunctionField_injective (M : X.Modules) :
    Function.Injective
      (Hom.genericStalkToFunctionField : (M ⟶ Scheme.rationalFunctions X) → _) := by
  intro φ ψ h
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  by_cases hU : Nonempty U.unop
  · ext s
    apply (Scheme.rationalFunctionsEquiv U.unop).injective
    exact (φ.genericStalkToFunctionField_germ U.unop s).symm.trans
      ((LinearMap.congr_fun h _).trans (ψ.genericStalkToFunctionField_germ U.unop s))
  · have := Scheme.subsingleton_rationalFunctions U.unop
      (TopologicalSpace.Opens.eq_bot_of_not_nonempty hU)
    ext s
    exact Subsingleton.elim (α := Γ(Scheme.rationalFunctions X, U.unop)) _ _

/-- The generic-stalk map of a composite is the composite with the generic stalk map of the
first morphism. -/
@[simp]
theorem Hom.genericStalkToFunctionField_comp {M N : X.Modules} (ψ : N ⟶ M)
    (φ : M ⟶ Scheme.rationalFunctions X) :
    (ψ ≫ φ).genericStalkToFunctionField =
      φ.genericStalkToFunctionField ∘ₗ ψ.stalkₗ (genericPoint X) := by
  ext m
  obtain ⟨U, hU, s, rfl⟩ := N.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  rw [LinearMap.comp_apply, Hom.stalkₗ_germ, Hom.genericStalkToFunctionField_germ,
    Hom.genericStalkToFunctionField_germ, Hom.comp_app, ConcreteCategory.comp_apply]

/-- The generic-stalk map of the morphism induced by a generic-stalk map is that map. -/
@[simp]
theorem genericStalkToFunctionField_rationalFunctionsHomOfGenericStalkMap (M : X.Modules)
    (f : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField] X.functionField) :
    (rationalFunctionsHomOfGenericStalkMap M f).genericStalkToFunctionField = f := by
  ext m
  obtain ⟨U, hU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact (Hom.genericStalkToFunctionField_germ _ U s).trans
    (rationalFunctionsEquiv_rationalFunctionsHomOfGenericStalkMap_app M f U s)

/-- A morphism to `𝒦_X` is the morphism induced by its generic-stalk map. -/
@[simp]
theorem rationalFunctionsHomOfGenericStalkMap_genericStalkToFunctionField {M : X.Modules}
    (φ : M ⟶ Scheme.rationalFunctions X) :
    rationalFunctionsHomOfGenericStalkMap M φ.genericStalkToFunctionField = φ :=
  Hom.genericStalkToFunctionField_injective M
    (genericStalkToFunctionField_rationalFunctionsHomOfGenericStalkMap M _)

/-- The generic-stalk map of the identity of `𝒦_X` is injective. -/
private lemma genericStalkToFunctionField_id_injective :
    Function.Injective (Hom.genericStalkToFunctionField (𝟙 (Scheme.rationalFunctions X))) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  obtain ⟨U, hU, s, rfl⟩ := (Scheme.rationalFunctions X).presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  rw [Hom.genericStalkToFunctionField_germ, Hom.id_app, ConcreteCategory.id_apply,
    LinearEquiv.map_eq_zero_iff] at hm
  rw [hm, map_zero]

/-- The generic-stalk map of a monomorphism to `𝒦_X` is injective. -/
theorem Hom.genericStalkToFunctionField_injective_of_mono {M : X.Modules}
    (φ : M ⟶ Scheme.rationalFunctions X) [Mono φ] :
    Function.Injective φ.genericStalkToFunctionField := by
  have h := Hom.genericStalkToFunctionField_comp φ (𝟙 _)
  rw [Category.comp_id] at h
  rw [h]
  exact (genericStalkToFunctionField_id_injective (X := X)).comp (φ.stalkₗ_injective_of_mono _)

end

end AlgebraicGeometry.Scheme.Modules
