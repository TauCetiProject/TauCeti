/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.CofilteredSystem

/-!
# Sections of diagrams of modules and maps between them

For a diagram `F : J ⥤ ModuleCat R`, Mathlib's `ModuleCat.sectionsSubmodule F` is the module of
compatible families `(s j)_j`, the concrete model of the limit of `F`. This file adds the linear
maps attached to it: the projections `ModuleCat.sectionsπ F j` to the stages, and the map
`ModuleCat.sectionsMap α` on sections induced by a natural transformation `α : F ⟶ G`, applied
componentwise.

Taking sections is left exact: if every component of `α` is injective, so is `sectionsMap α`.
It is not right exact in general, but it is over a cofiltered index category when the components
of `α` have finite kernels. Then a compatible family whose every component lies in the range of
the corresponding component of `α` is the image of a compatible family: the preimages of the
components form a cofiltered system of nonempty finite sets, which has a section by Kőnig's lemma
(`nonempty_sections_of_finite_cofiltered_system`). Hence `sectionsMap` carries a cofiltered system
of exact sequences `F' ⟶ F ⟶ F''` whose first maps have finite kernels to an exact sequence of
sections, and componentwise surjections with finite kernels to a surjection. In particular the
limit of a cofiltered system of short exact sequences of finite modules is short exact.

## Main definitions

* `ModuleCat.sectionsπ F j`: the projection from the sections of `F` to `F.obj j`.
* `ModuleCat.sectionsMap α`: the linear map on sections induced by a natural transformation.

## Main results

* `ModuleCat.sectionsMap_injective`: componentwise injective maps induce injective maps.
* `ModuleCat.mem_range_sectionsMap_iff`: over a cofiltered index category, for `α` with finite
  kernels, a section lies in the range of `sectionsMap α` iff each component lies in the range of
  the corresponding component of `α`.
* `ModuleCat.exact_sectionsMap`, `ModuleCat.sectionsMap_surjective`: exactness and surjectivity
  pass to sections along cofiltered systems with finite kernels.
-/

public section

open CategoryTheory Function

universe u v t w

namespace ModuleCat

variable {R : Type u} [Ring R] {J : Type v} [Category.{t} J]

/-- Membership in the module of sections: compatibility with every transition map. -/
theorem mem_sectionsSubmodule {F : J ⥤ ModuleCat.{w} R} {s : ∀ j, F.obj j} :
    s ∈ sectionsSubmodule F ↔ ∀ {i j : J} (f : i ⟶ j), F.map f (s i) = s j :=
  Iff.rfl

/-- The components of a section are compatible with the transition maps. -/
theorem map_sectionsSubmodule_apply {F : J ⥤ ModuleCat.{w} R} (s : sectionsSubmodule F)
    {i j : J} (f : i ⟶ j) : F.map f (s.val i) = s.val j :=
  mem_sectionsSubmodule.1 s.property f

/-- Two sections agree as soon as all their components agree. -/
theorem sectionsSubmodule_ext {F : J ⥤ ModuleCat.{w} R} {s s' : sectionsSubmodule F}
    (h : ∀ j, s.val j = s'.val j) : s = s' :=
  Subtype.ext (funext h)

/-- Two sections agree exactly when all their components agree. -/
theorem sectionsSubmodule_ext_iff {F : J ⥤ ModuleCat.{w} R} {s s' : sectionsSubmodule F} :
    s = s' ↔ ∀ j, s.val j = s'.val j :=
  ⟨fun h _ ↦ h ▸ rfl, sectionsSubmodule_ext⟩

section Maps

variable (F : J ⥤ ModuleCat.{w} R) {G H : J ⥤ ModuleCat.{w} R}

/-- The projection from the module of sections of `F` to the stage `F.obj j`. -/
def sectionsπ (j : J) : sectionsSubmodule F →ₗ[R] F.obj j :=
  (LinearMap.proj j).comp (sectionsSubmodule F).subtype

@[simp]
theorem sectionsπ_apply (j : J) (s : sectionsSubmodule F) : sectionsπ F j s = s.val j :=
  (rfl)

/-- The projections are compatible with the transition maps. -/
theorem map_sectionsπ_apply {i j : J} (f : i ⟶ j) (s : sectionsSubmodule F) :
    F.map f (sectionsπ F i s) = sectionsπ F j s :=
  map_sectionsSubmodule_apply s f

/-- A section vanishing at a stage vanishes at every later stage. -/
theorem ker_sectionsπ_le {i j : J} (f : i ⟶ j) :
    LinearMap.ker (sectionsπ F i) ≤ LinearMap.ker (sectionsπ F j) := fun s hs ↦ by
  rw [LinearMap.mem_ker, ← map_sectionsπ_apply F f, LinearMap.mem_ker.1 hs, map_zero]

variable {F}

/-- A section lies in the kernel of the projection to a stage when it vanishes there. -/
theorem mem_ker_sectionsπ {j : J} {s : sectionsSubmodule F} :
    s ∈ LinearMap.ker (sectionsπ F j) ↔ s.val j = 0 :=
  LinearMap.mem_ker

/-- Applying a natural transformation componentwise to a section gives a section. -/
theorem app_mem_sectionsSubmodule (α : F ⟶ G) (s : sectionsSubmodule F) :
    (fun j ↦ α.app j (s.val j)) ∈ sectionsSubmodule G := by
  rw [mem_sectionsSubmodule]
  intro i j f
  rw [← map_sectionsSubmodule_apply s f, ← ModuleCat.comp_apply, ← α.naturality,
    ModuleCat.comp_apply]

/-- The linear map between modules of sections induced by a natural transformation, applied
componentwise. -/
def sectionsMap (α : F ⟶ G) : sectionsSubmodule F →ₗ[R] sectionsSubmodule G where
  toFun s := ⟨fun j ↦ α.app j (s.val j), app_mem_sectionsSubmodule α s⟩
  map_add' _ _ := sectionsSubmodule_ext fun _ ↦ map_add _ _ _
  map_smul' _ _ := sectionsSubmodule_ext fun _ ↦ map_smul _ _ _

@[simp]
theorem sectionsMap_apply_coe (α : F ⟶ G) (s : sectionsSubmodule F) (j : J) :
    (sectionsMap α s).val j = α.app j (s.val j) :=
  (rfl)

/-- Projecting the image of a section is applying the component of the transformation. -/
@[simp]
theorem sectionsπ_comp_sectionsMap (α : F ⟶ G) (j : J) :
    sectionsπ G j ∘ₗ sectionsMap α = (α.app j).hom ∘ₗ sectionsπ F j :=
  (rfl)

/-- The map induced on sections preserves vanishing at each stage. -/
theorem ker_sectionsπ_le_comap_sectionsMap (α : F ⟶ G) (j : J) :
    LinearMap.ker (sectionsπ F j) ≤ (LinearMap.ker (sectionsπ G j)).comap (sectionsMap α) :=
  fun s hs ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, ← LinearMap.comp_apply,
      sectionsπ_comp_sectionsMap, LinearMap.comp_apply, LinearMap.mem_ker.1 hs, map_zero]

@[simp]
theorem sectionsMap_id : sectionsMap (𝟙 F) = LinearMap.id :=
  LinearMap.ext fun _ ↦ sectionsSubmodule_ext fun _ ↦ rfl

@[simp]
theorem sectionsMap_comp (α : F ⟶ G) (β : G ⟶ H) :
    sectionsMap (α ≫ β) = sectionsMap β ∘ₗ sectionsMap α :=
  LinearMap.ext fun _ ↦ sectionsSubmodule_ext fun _ ↦ rfl

/-- Taking sections is left exact: componentwise injective maps induce an injective map. -/
theorem sectionsMap_injective {α : F ⟶ G} (hα : ∀ j, Injective (α.app j)) :
    Injective (sectionsMap α) := fun _ _ h ↦
  sectionsSubmodule_ext fun j ↦ hα j (congr_arg (fun s : sectionsSubmodule G ↦ s.val j) h)

/-- The cofiltered system of preimages of the components of a section of `G` under the
components of `α : F ⟶ G`. -/
private abbrev preimageFunctor (α : F ⟶ G) (s : sectionsSubmodule G) : J ⥤ Type w where
  obj j := {x : F.obj j // α.app j x = s.val j}
  map f := TypeCat.ofHom fun x ↦ ⟨F.map f x.val, by
    rw [← ModuleCat.comp_apply, α.naturality, ModuleCat.comp_apply, x.property,
      map_sectionsSubmodule_apply]⟩
  map_id j := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-- **Kőnig's lemma for sections of modules.** Over a cofiltered index category, let `α : F ⟶ G`
have components with finite kernels. Then a section of `G` is the image of a section of `F` as
soon as each of its components is in the range of the corresponding component of `α`. -/
theorem mem_range_sectionsMap_iff [IsCofilteredOrEmpty J] {α : F ⟶ G}
    (hα : ∀ j, Finite (LinearMap.ker (α.app j).hom)) {s : sectionsSubmodule G} :
    s ∈ LinearMap.range (sectionsMap α) ↔ ∀ j, s.val j ∈ LinearMap.range (α.app j).hom := by
  refine ⟨fun ⟨t, ht⟩ j ↦ ⟨t.val j, by rw [← ht, sectionsMap_apply_coe]⟩, fun hs ↦ ?_⟩
  have hne : ∀ j, Nonempty ((preimageFunctor α s).obj j) := fun j ↦
    let ⟨x, hx⟩ := hs j
    ⟨⟨x, hx⟩⟩
  -- each preimage is a coset of the finite kernel
  have hfin : ∀ j, Finite ((preimageFunctor α s).obj j) := fun j ↦ by
    obtain ⟨x₀⟩ := hne j
    refine Finite.of_injective (β := LinearMap.ker (α.app j).hom)
      (fun x ↦ ⟨x.val - x₀.val, by simp [x.property, x₀.property]⟩) fun x y hxy ↦ Subtype.ext ?_
    simpa using congr_arg Subtype.val hxy
  obtain ⟨t, ht⟩ := nonempty_sections_of_finite_cofiltered_system (preimageFunctor α s)
  refine ⟨⟨fun j ↦ (t j).val, ?_⟩, sectionsSubmodule_ext fun j ↦ (t j).property⟩
  rw [mem_sectionsSubmodule]
  intro i j f
  exact congr_arg Subtype.val (ht f)

/-- Over a cofiltered index category, a cofiltered system of exact sequences `F ⟶ G ⟶ H` whose
first maps have finite kernels induces an exact sequence of sections. -/
theorem exact_sectionsMap [IsCofilteredOrEmpty J] {α : F ⟶ G} {β : G ⟶ H}
    (hαβ : ∀ j, Exact (α.app j) (β.app j)) (hα : ∀ j, Finite (LinearMap.ker (α.app j).hom)) :
    Exact (sectionsMap α) (sectionsMap β) := fun s ↦ by
  rw [← LinearMap.coe_range, SetLike.mem_coe, mem_range_sectionsMap_iff hα]
  refine ⟨fun hs j ↦ (hαβ j (s.val j)).1 ?_, fun hs ↦ sectionsSubmodule_ext fun j ↦ ?_⟩
  · simpa using congr_arg (fun s : sectionsSubmodule H ↦ s.val j) hs
  · exact (hαβ j (s.val j)).2 (hs j)

/-- Over a cofiltered index category, componentwise surjections with finite kernels induce a
surjection on sections. -/
theorem sectionsMap_surjective [IsCofilteredOrEmpty J] {α : F ⟶ G}
    (hα : ∀ j, Surjective (α.app j)) (hfin : ∀ j, Finite (LinearMap.ker (α.app j).hom)) :
    Surjective (sectionsMap α) := fun s ↦
  (mem_range_sectionsMap_iff hfin).2 fun j ↦ hα j (s.val j)

end Maps

end ModuleCat
