/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.Topology.Sets.Opens

/-!
# Morphisms to rational functions and generic-stalk maps

On an irreducible scheme `X`, a `K(X)`-linear map from a module's generic stalk to `K(X)`
induces a morphism to the rational-function sheaf,
`AlgebraicGeometry.Scheme.Modules.rationalFunctionsHomOfGenericStalkMap`, characterized on
sections by
`AlgebraicGeometry.Scheme.Modules.rationalFunctionsEquiv_rationalFunctionsHomOfGenericStalkMap_app`.
Conversely, every morphism `φ : M ⟶ 𝒦_X` induces a `K(X)`-linear map from the generic stalk of
`M` to `K(X)`, `AlgebraicGeometry.Scheme.Modules.Hom.genericStalkToFunctionField`, and the two
constructions are mutually inverse. The generic-stalk map of a monomorphism is injective
(`AlgebraicGeometry.Scheme.Modules.Hom.genericStalkToFunctionField_injective_of_mono`).

The constructions require only irreducibility of `X` and apply to arbitrary modules.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

universe u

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
