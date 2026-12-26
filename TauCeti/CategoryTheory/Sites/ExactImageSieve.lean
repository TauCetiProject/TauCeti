/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.CategoryTheory.Sites.Abelian.LocallySurjective
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Exactness of abelian sheaves and local lifts of kernel sections

Let `F₁ ⟶ F₂ ⟶ F₃` be a complex of sheaves of abelian groups on a site `(C, J)` admitting
sheafification. It is exact if and only if every section of `F₂` over `U` killed by `F₂ ⟶ F₃` comes
from `F₁` locally: the sieve of morphisms `V ⟶ U` along which its restriction lies in the image of
`F₁` covers `U`. The same condition on a complex of presheaves says that its sheafification is
exact, provided that local isomorphisms are the locally bijective maps
(`CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective`).

Both criteria rest on the case of presheaves `P₁ ⟶ P₂ ⟶ P₃`: the map from `P₁` to the kernel of
`P₂ ⟶ P₃` is locally surjective if and only if the sections of `P₂` killed by `P₂ ⟶ P₃` lift
locally. This holds because composing with a monomorphism does not change image sieves
(`CategoryTheory.Presheaf.imageSieve_comp_of_mono`).

## Main declarations

* `CategoryTheory.ShortComplex.isLocallySurjective_iff_imageSieve_mem`: for a short complex of
  presheaves of abelian groups, the map from the first term to a kernel of the second map is locally
  surjective if and only if the image sieve of every section of the middle term killed by the second
  map is covering.
* `CategoryTheory.ShortComplex.exact_map_presheafToSheaf_iff`: the sheafification of a short
  complex of presheaves of abelian groups is exact if and only if the image sieve of every section
  of the middle term killed by the second map is covering.
* `CategoryTheory.ShortComplex.exact_iff_imageSieve_mem`: the same criterion for the exactness of a
  short complex of abelian sheaves.
* `CategoryTheory.ShortComplex.Exact.imageSieve_mem`: for an exact short complex of abelian
  sheaves, the image sieve of a section of the middle term killed by the second map is covering.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Let `i : K ⟶ S.X₂` be a kernel of `S.g` for a complex `S` of presheaves of abelian groups. The
map `p : S.X₁ ⟶ K` induced by `S.f` is locally surjective if and only if every section of `S.X₂`
killed by `S.g` lifts to `S.X₁` locally. -/
lemma isLocallySurjective_iff_imageSieve_mem {S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})}
    {K : Cᵒᵖ ⥤ AddCommGrpCat.{w}} {i : K ⟶ S.X₂} (hi : i ≫ S.g = 0)
    (hK : IsLimit (KernelFork.ofι i hi)) {p : S.X₁ ⟶ K} (hp : p ≫ i = S.f) :
    Presheaf.IsLocallySurjective J p ↔
      ∀ ⦃U : C⦄ (x : S.X₂.obj (Opposite.op U)), S.g.app (Opposite.op U) x = 0 →
        Presheaf.imageSieve S.f x ∈ J U := by
  have : Mono i := mono_of_isLimit_fork hK
  -- Kernels of presheaves are computed on sections.
  have hker := (exact_iff_forall_function_exact (.mk i S.g hi)).1 (exact_of_f_is_kernel _ hK)
  refine ⟨fun hc U x hx ↦ ?_, fun hx ↦ ⟨fun {U} y ↦ ?_⟩⟩
  · obtain ⟨y, rfl⟩ := (hker _ x).1 hx
    rw [← hp, Presheaf.imageSieve_comp_of_mono]
    exact hc.imageSieve_mem y
  · rw [← Presheaf.imageSieve_comp_of_mono p i, hp]
    exact hx _ ((hker _ _).2 ⟨y, rfl⟩)

/-- **Exactness of a sheafified complex.** The sheafification of a complex `P₁ ⟶ P₂ ⟶ P₃` of
presheaves of abelian groups is exact if and only if every section `x` of `P₂` with image zero in
`P₃` lifts to `P₁` locally: its image sieve under `P₁ ⟶ P₂` is a covering sieve. -/
theorem exact_map_presheafToSheaf_iff [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})) :
    (S.map (presheafToSheaf J AddCommGrpCat.{w})).Exact ↔
      ∀ ⦃U : C⦄ (x : S.X₂.obj (Opposite.op U)), S.g.app (Opposite.op U) x = 0 →
        Presheaf.imageSieve S.f x ∈ J U := by
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{w}
  -- Sheafification is exact, so the condition is local surjectivity of `S.X₁ ⟶ S.cycles`.
  rw [(S.leftHomologyData.map (presheafToSheaf J AddCommGrpCat.{w})).exact_iff_epi_f',
    LeftHomologyData.map_f', ← Sheaf.isLocallySurjective_iff_epi',
    Presheaf.isLocallySurjective_presheafToSheaf_map_iff]
  exact isLocallySurjective_iff_imageSieve_mem _ S.leftHomologyData.hi S.leftHomologyData.f'_i

/-- **Exactness is local lifting of kernel sections.** A complex `F₁ ⟶ F₂ ⟶ F₃` of sheaves of
abelian groups is exact if and only if every section `x` of `F₂` with image zero in `F₃` lifts to
`F₁` locally: its image sieve under `F₁ ⟶ F₂` is a covering sieve. -/
theorem exact_iff_imageSieve_mem [HasSheafify J AddCommGrpCat.{w}]
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w})) :
    S.Exact ↔ ∀ ⦃U : C⦄ (x : S.X₂.obj.obj (Opposite.op U)), S.g.hom.app (Opposite.op U) x = 0 →
      Presheaf.imageSieve S.f.hom x ∈ J U := by
  -- Exactness is local surjectivity of `S.X₁ ⟶ S.cycles`.
  have hepi : Epi S.toCycles ↔ Sheaf.IsLocallySurjective S.toCycles :=
    ⟨fun _ ↦ Sheaf.isLocallySurjective_of_epi_addCommGrp _,
      fun _ ↦ Sheaf.epi_of_isLocallySurjective _⟩
  -- The inclusion of sheaves into presheaves preserves the kernel `S.cycles`.
  exact S.exact_iff_epi_toCycles.trans <| hepi.trans <|
    isLocallySurjective_iff_imageSieve_mem (S := S.map (sheafToPresheaf J AddCommGrpCat.{w})) _
      (isLimitForkMapOfIsLimit' (sheafToPresheaf J AddCommGrpCat.{w}) S.iCycles_g S.cyclesIsKernel)
      (congrArg (·.hom) S.toCycles_i)

/-- **Exact sequences of sheaves lift kernel sections locally.** For an exact short complex
`F₁ ⟶ F₂ ⟶ F₃` of sheaves of abelian groups, a section `x` of `F₂` over `U` with image zero in
`F₃` lifts to `F₁` locally on `U`: its image sieve under `F₁ ⟶ F₂` is a covering sieve. -/
theorem Exact.imageSieve_mem [HasSheafify J AddCommGrpCat.{w}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.Exact) {U : C}
    (x : S.X₂.obj.obj (Opposite.op U)) (hx : S.g.hom.app (Opposite.op U) x = 0) :
    Presheaf.imageSieve S.f.hom x ∈ J U :=
  S.exact_iff_imageSieve_mem.1 hS x hx

end CategoryTheory.ShortComplex
