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
-- Proof-only: `AddMonoidHom.finite_fiber`.
import TauCeti.GroupTheory.Coset.Fiber
-- Proof-only: `LinearMap.map_mem_ker_of_comp_eq`.
import TauCeti.LinearAlgebra.LinearMap.Ker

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
* `ModuleCat.nonempty_isLimit_iff`: a cone is a limit cone iff every compatible family comes from a
  unique element of the cone point.
* `ModuleCat.exact_of_isLimit`, `ModuleCat.surjective_of_isLimit`: exactness and surjectivity pass
  to the points of limit cones along cofiltered systems with finite kernels.
-/

public section

open CategoryTheory Function

universe u v t w

namespace ModuleCat

variable {R : Type u} [Ring R] {J : Type v} [Category.{t} J]

/-- Membership in the module of sections: compatibility with every transition map. -/
@[simp]
theorem mem_sectionsSubmodule {F : J ⥤ ModuleCat.{w} R} {s : ∀ j, F.obj j} :
    s ∈ sectionsSubmodule F ↔ ∀ {i j : J} (f : i ⟶ j), F.map f (s i) = s j :=
  Iff.rfl

/-- The components of a section are compatible with the transition maps. -/
@[simp]
theorem map_sectionsSubmodule_apply {F : J ⥤ ModuleCat.{w} R} (s : sectionsSubmodule F)
    {i j : J} (f : i ⟶ j) : F.map f (s.val i) = s.val j :=
  mem_sectionsSubmodule.1 s.property f

/-- Two sections agree as soon as all their components agree. -/
@[ext]
theorem sectionsSubmodule_ext {F : J ⥤ ModuleCat.{w} R} {s s' : sectionsSubmodule F}
    (h : ∀ j, s.val j = s'.val j) : s = s' :=
  Subtype.ext (funext h)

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
    LinearMap.ker (sectionsπ F i) ≤ LinearMap.ker (sectionsπ F j) :=
  (LinearMap.ker_le_ker_comp (sectionsπ F i) (F.map f).hom).trans_eq
    (congrArg LinearMap.ker (LinearMap.ext (map_sectionsπ_apply F f)))

variable {F}

/-- A section lies in the kernel of the projection to a stage when it vanishes there. -/
theorem mem_ker_sectionsπ {j : J} {s : sectionsSubmodule F} :
    s ∈ LinearMap.ker (sectionsπ F j) ↔ s.val j = 0 :=
  LinearMap.mem_ker

/-- The linear map between modules of sections induced by a natural transformation, applied
componentwise. Its underlying map is Mathlib's map on sections. -/
def sectionsMap (α : F ⟶ G) : sectionsSubmodule F →ₗ[R] sectionsSubmodule G where
  toFun := (Functor.sectionsFunctor J).map (Functor.whiskerRight α (forget _))
  map_add' _ _ := sectionsSubmodule_ext fun j ↦ map_add (α.app j).hom _ _
  map_smul' _ _ := sectionsSubmodule_ext fun j ↦ map_smul (α.app j).hom _ _

@[simp]
theorem sectionsMap_apply (α : F ⟶ G) (s : sectionsSubmodule F) (j : J) :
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
  fun _ ↦ LinearMap.map_mem_ker_of_comp_eq (sectionsMap α) (sectionsπ_comp_sectionsMap α j).symm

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
  refine ⟨fun ⟨t, ht⟩ j ↦ ⟨t.val j, by rw [← ht, sectionsMap_apply]⟩, fun hs ↦ ?_⟩
  have hne : ∀ j, Nonempty ((preimageFunctor α s).obj j) := fun j ↦
    let ⟨x, hx⟩ := hs j
    ⟨⟨x, hx⟩⟩
  have hfin : ∀ j, Finite ((preimageFunctor α s).obj j) := fun j ↦
    have : Finite (α.app j).hom.toAddMonoidHom.ker := hα j
    (α.app j).hom.toAddMonoidHom.finite_fiber (s.val j)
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

open Limits in
/-- A cone over a diagram of modules is a limit cone if and only if every compatible family is the
family of projections of a unique element of the cone point. -/
theorem nonempty_isLimit_iff [Small.{w} J] {F : J ⥤ ModuleCat.{w} R} (c : Cone F) :
    Nonempty (IsLimit c) ↔ ∀ s : sectionsSubmodule F, ∃! x : c.pt, ∀ j, c.π.app j x = s.val j := by
  have := hasLimitsOfShape.{t, v, w} (R := R) (J := J)
  have : PreservesLimit F (forget (ModuleCat.{w} R)) :=
    preservesLimit_of_preserves_limit_cone (HasLimits.limitConeIsLimit F)
      (Types.Small.limitConeIsLimit.{v} (F ⋙ forget _))
  have := reflectsLimit_of_reflectsIsomorphisms F (forget (ModuleCat.{w} R))
  exact (show Nonempty (IsLimit c) ↔ Nonempty (IsLimit ((forget _).mapCone c)) from
    ⟨fun ⟨h⟩ ↦ ⟨isLimitOfPreserves _ h⟩, fun ⟨h⟩ ↦ ⟨isLimitOfReflects _ h⟩⟩).trans <|
      (Types.isLimit_iff _).trans
        -- `sectionsSubmodule F` is by definition the submodule carried by these sections.
        ⟨fun h s ↦ h s.val s.property, fun h s hs ↦ h ⟨s, hs⟩⟩

section Cofiltered

open Limits

variable [Small.{w} J] [IsCofilteredOrEmpty J] {F G H : J ⥤ ModuleCat.{w} R} {β : G ⟶ H}
  {c₂ : Cone G} {c₃ : Cone H} {g : c₂.pt ⟶ c₃.pt}

/-- The compatible family of projections of an element of the point of a cone. -/
private abbrev coneSection (c : Cone F) (x : c.pt) : sectionsSubmodule F :=
  ⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩

/-- Over a cofiltered index category, a morphism of limits induced by componentwise surjections with
finite kernels is surjective. -/
theorem surjective_of_isLimit (h₂ : IsLimit c₂) (h₃ : IsLimit c₃)
    (hg : ∀ j, g ≫ c₃.π.app j = c₂.π.app j ≫ β.app j) (hβ : ∀ j, Surjective (β.app j))
    (hfin : ∀ j, Finite (LinearMap.ker (β.app j).hom)) : Surjective g := fun z ↦ by
  obtain ⟨r, hr⟩ := sectionsMap_surjective hβ hfin (coneSection c₃ z)
  obtain ⟨y, hy, -⟩ := (nonempty_isLimit_iff c₂).1 ⟨h₂⟩ r
  refine ⟨y, ((nonempty_isLimit_iff c₃).1 ⟨h₃⟩ (coneSection c₃ z)).unique (fun j ↦ ?_) fun j ↦ rfl⟩
  rw [← ModuleCat.comp_apply, hg, ModuleCat.comp_apply, hy, ← sectionsMap_apply, hr]

/-- Over a cofiltered index category, the limit of a system of exact sequences `F ⟶ G ⟶ H` whose
first maps have finite kernels is exact. -/
theorem exact_of_isLimit {α : F ⟶ G} {c₁ : Cone F} {f : c₁.pt ⟶ c₂.pt} (h₁ : IsLimit c₁)
    (h₂ : IsLimit c₂) (h₃ : IsLimit c₃) (hf : ∀ j, f ≫ c₂.π.app j = c₁.π.app j ≫ α.app j)
    (hg : ∀ j, g ≫ c₃.π.app j = c₂.π.app j ≫ β.app j)
    (hαβ : ∀ j, Exact (α.app j) (β.app j)) (hfin : ∀ j, Finite (LinearMap.ker (α.app j).hom)) :
    Exact f g := fun y ↦ by
  let s := coneSection c₂ y
  have hgy (j : J) : c₃.π.app j (g y) = β.app j (s.val j) := ConcreteCategory.congr_hom (hg j) y
  have hfx (x : c₁.pt) (j : J) : c₂.π.app j (f x) = α.app j (c₁.π.app j x) :=
    ConcreteCategory.congr_hom (hf j) x
  have hy : g y = 0 ↔ sectionsMap β s = 0 := by
    refine ⟨fun h ↦ sectionsSubmodule_ext fun j ↦ ?_, fun h ↦
      ((nonempty_isLimit_iff c₃).1 ⟨h₃⟩ 0).unique (fun j ↦ ?_) fun j ↦ map_zero _⟩
    · rw [sectionsMap_apply, ← hgy, h, map_zero, ← sectionsπ_apply, map_zero]
    · rw [hgy, ← sectionsMap_apply, h]
  rw [hy, exact_sectionsMap hαβ hfin s]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨coneSection c₁ x, ?_⟩⟩
  · obtain ⟨x, hx, -⟩ := (nonempty_isLimit_iff c₁).1 ⟨h₁⟩ r
    refine ⟨x, ((nonempty_isLimit_iff c₂).1 ⟨h₂⟩ s).unique (fun j ↦ ?_) fun j ↦ rfl⟩
    rw [hfx, hx, ← sectionsMap_apply, hr]
  · exact sectionsSubmodule_ext fun j ↦ by rw [sectionsMap_apply, ← hfx, hx]

end Cofiltered

end ModuleCat
