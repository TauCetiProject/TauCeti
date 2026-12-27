/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sections
public import TauCeti.LinearAlgebra.End.Profinite.OrdinaryProjection

/-!
# Ordinary parts of cofiltered limits of finite modules

Let `F : J ⥤ ModuleCat R` be a cofiltered system of modules that are finite as sets, and let
`U : F ⟶ F` be an endomorphism of the system, so that each stage `M_j = F.obj j` carries an
endomorphism `U_j` compatible with the transition maps. The limit `M = lim_j M_j`, realised as the
module of compatible families `ModuleCat.sectionsSubmodule F`, carries the endomorphism
`ModuleCat.sectionsMap U` acting componentwise.

The kernels of the projections `M → M_j` form a finite quotient system for `(M, U)`
(`Module.End.FiniteQuotientSystem.ofSections`), so `M` has Hida's ordinary projector
`e = lim_n U ^ n !`. It is computed stage by stage: the `j`-th component of `e x` is the ordinary
projector of the finite module `M_j` applied to the `j`-th component of `x`
(`Module.End.FiniteQuotientSystem.ordinaryProjection_ofSections_apply`). Hence the ordinary
part of the limit is the limit of the ordinary parts, `(lim_j M_j)_ord = lim_j (M_j)_ord`, and
likewise for the non-ordinary parts.

Along a cofiltered system of equivariant exact sequences `M'_j → M_j → M''_j` of finite modules,
the limit sequence is exact (`ModuleCat.exact_sectionsMap`), the maps between the limits are
continuous for these finite quotient systems, and so taking ordinary parts, or non-ordinary parts,
of the limits is exact as well: the exactness theorems for the profinite ordinary projector apply
to the limit sequence.

## Main definitions

* `Module.End.FiniteQuotientSystem.ofSections U`: the finite quotient system on the limit of a
  cofiltered system of finite modules, given by the kernels of the projections to the stages.

## Main results

* `Module.End.FiniteQuotientSystem.ordinaryProjection_ofSections_apply`: the ordinary
  projector of the limit is the limit of the ordinary projectors of the stages.
* `Module.End.FiniteQuotientSystem.mem_range_ordinaryProjection_ofSections_iff`,
  `Module.End.FiniteQuotientSystem.mem_ker_ordinaryProjection_ofSections_iff`: the ordinary and
  non-ordinary parts of the limit are the limits of the ordinary and non-ordinary parts of the
  stages.
* `Module.End.FiniteQuotientSystem.ordinaryProjection_ofSections_sectionsMap`: naturality for
  maps of systems intertwining the endomorphisms.
* `Module.End.FiniteQuotientSystem.map_range_ordinaryProjection_ofSections_of_exact`,
  `Module.End.FiniteQuotientSystem.map_range_ordinaryProjection_ofSections_of_surjective`: for a
  cofiltered system of equivariant exact sequences of finite modules, the ordinary parts of the
  limits form an exact sequence.
* `Module.End.FiniteQuotientSystem.map_ker_ordinaryProjection_ofSections_of_exact`,
  `Module.End.FiniteQuotientSystem.map_ker_ordinaryProjection_ofSections_of_surjective`: the same
  for the non-ordinary parts of the limits.

## References

* C. Khare and J. Thorne, *Potential automorphy and the Leopoldt conjecture*, Amer. J. Math. 139
  (2017), §2.4, Lemma 2.11 and the proof of Lemma 2.13.
-/

public section

open CategoryTheory Function LinearMap ModuleCat

universe u v t w

namespace Module.End.FiniteQuotientSystem

variable {R : Type u} [Ring R] {J : Type v} [Category.{t} J] [IsCofilteredOrEmpty J]
  {F : J ⥤ ModuleCat.{w} R} [∀ j, Finite (F.obj j)]

/-- The finite quotient system on the limit `lim_j M_j` of a cofiltered system of modules
`M_j = F.obj j` that are finite as sets, for the endomorphism induced by an endomorphism `U` of the
system: its members are the kernels of the projections `lim_j M_j → M_j`. -/
def ofSections (U : F ⟶ F) : Module.End.FiniteQuotientSystem (sectionsMap U) J where
  submodule j := ker (sectionsπ F j)
  directed i j := by
    obtain ⟨k, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs i j
    exact ⟨k, ker_sectionsπ_le F f, ker_sectionsπ_le F g⟩
  le_comap := ker_sectionsπ_le_comap_sectionsMap U
  finite_quotient j := Finite.of_equiv _ (sectionsπ F j).quotKerEquivRange.symm.toEquiv
  iInf_eq_bot := eq_bot_iff.2 fun s hs ↦ by
    rw [Submodule.mem_iInf] at hs
    exact (Submodule.mem_bot R).2 (sectionsSubmodule_ext fun j ↦ mem_ker_sectionsπ.1 (hs j))
  exists_sModEq x hx := by
    -- the `j`-th component of the limit is the `j`-th component of `x j`
    have hxj : ∀ {i j : J}, (i ⟶ j) → (x i).val j = (x j).val j := fun f ↦
      sub_eq_zero.1 (by simpa using SModEq.sub_mem.1 (hx _ _ (ker_sectionsπ_le F f)))
    refine ⟨⟨fun j ↦ (x j).val j, ?_⟩, fun i ↦ SModEq.sub_mem.2 ?_⟩
    · rw [mem_sectionsSubmodule]
      intro i j f
      rw [map_sectionsSubmodule_apply, hxj f]
    · simp

@[simp]
theorem ofSections_submodule (U : F ⟶ F) (j : J) :
    (ofSections U).submodule j = ker (sectionsπ F j) :=
  (rfl)

/-- **The ordinary projector of a cofiltered limit of finite modules is the limit of the ordinary
projectors.** The `j`-th component of `e x` is the ordinary projector of the endomorphism `U_j`
of the finite module `F.obj j`, applied to the `j`-th component of `x`. -/
@[simp]
theorem ordinaryProjection_ofSections_apply (U : F ⟶ F) (s : sectionsSubmodule F) (j : J) :
    ((ofSections U).ordinaryProjection s).val j =
      Module.End.ordinaryProjection (U.app j).hom (s.val j) := by
  have := (ofSections U).ordinaryProjection_apply_comm (ofFinite (U.app j).hom)
    (f := sectionsπ F j) (sectionsπ_comp_sectionsMap U j).symm
    (fun _ ↦ ⟨j, fun s hs ↦ by simpa using hs⟩) s
  rw [ordinaryProjection_eq_of_finite] at this
  simpa using this.symm

/-- The projection to each stage intertwines the ordinary projector of the limit with the
ordinary projector of the stage. -/
theorem sectionsπ_comp_ordinaryProjection_ofSections (U : F ⟶ F) (j : J) :
    sectionsπ F j ∘ₗ (ofSections U).ordinaryProjection =
      Module.End.ordinaryProjection (U.app j).hom ∘ₗ sectionsπ F j :=
  LinearMap.ext fun s ↦ by simp

/-- **The ordinary part of the limit is the limit of the ordinary parts:**
`(lim_j M_j)_ord = lim_j (M_j)_ord`. A compatible family lies in the ordinary part of the limit
exactly when each of its components lies in the ordinary part of its stage. -/
theorem mem_range_ordinaryProjection_ofSections_iff {U : F ⟶ F} {s : sectionsSubmodule F} :
    s ∈ range (ofSections U).ordinaryProjection ↔
      ∀ j, s.val j ∈ range (Module.End.ordinaryProjection (U.app j).hom) := by
  simp_rw [(ofSections U).isIdempotentElem_ordinaryProjection.mem_range_iff,
    Module.End.isIdempotentElem_ordinaryProjection.mem_range_iff,
    ModuleCat.sectionsSubmodule_ext_iff, ordinaryProjection_ofSections_apply]

/-- The non-ordinary part of the limit is the limit of the non-ordinary parts. -/
theorem mem_ker_ordinaryProjection_ofSections_iff {U : F ⟶ F} {s : sectionsSubmodule F} :
    s ∈ ker (ofSections U).ordinaryProjection ↔
      ∀ j, s.val j ∈ ker (Module.End.ordinaryProjection (U.app j).hom) := by
  simp [ModuleCat.sectionsSubmodule_ext_iff]

variable {G : J ⥤ ModuleCat.{w} R} [∀ j, Finite (G.obj j)]

/-- Naturality: a map of cofiltered systems intertwining the endomorphisms induces a map of limits
intertwining their ordinary projectors. -/
theorem ordinaryProjection_ofSections_sectionsMap {U : F ⟶ F} {V : G ⟶ G} {α : F ⟶ G}
    (hα : α ≫ V = U ≫ α) (s : sectionsSubmodule F) :
    (ofSections V).ordinaryProjection (sectionsMap α s) =
      sectionsMap α ((ofSections U).ordinaryProjection s) :=
  (ofSections U).ordinaryProjection_apply_comm (ofSections V)
    (by rw [← sectionsMap_comp, ← sectionsMap_comp, hα])
    (fun j ↦ ⟨j, ker_sectionsπ_le_comap_sectionsMap α j⟩) s

variable {H : J ⥤ ModuleCat.{w} R}

/-- **Exactness of ordinary parts of cofiltered limits.** For a cofiltered system of equivariant
exact sequences `M'_j → M_j → M''_j` of finite modules, the ordinary vectors of `lim_j M_j` killed
by the map to `lim_j M''_j` are the images of the ordinary vectors of `lim_j M'_j`. -/
theorem map_range_ordinaryProjection_ofSections_of_exact {U' : F ⟶ F} {U : G ⟶ G} {α : F ⟶ G}
    {β : G ⟶ H} (hαβ : ∀ j, Exact (α.app j) (β.app j)) (hα : α ≫ U = U' ≫ α) :
    (range (ofSections U').ordinaryProjection).map (sectionsMap α) =
      ker (sectionsMap β) ⊓ range (ofSections U).ordinaryProjection :=
  (ofSections U).map_range_ordinaryProjection_of_exact (ofSections U')
    (exact_sectionsMap hαβ fun _ ↦ inferInstance)
    (by rw [← sectionsMap_comp, ← sectionsMap_comp, hα])
    (fun j ↦ ⟨j, ker_sectionsπ_le_comap_sectionsMap α j⟩)

/-- **Exactness of non-ordinary parts of cofiltered limits.** For a cofiltered system of equivariant
exact sequences `M'_j → M_j → M''_j` of finite modules, the non-ordinary vectors of `lim_j M_j`
killed by the map to `lim_j M''_j` are the images of the non-ordinary vectors of `lim_j M'_j`. -/
theorem map_ker_ordinaryProjection_ofSections_of_exact {U' : F ⟶ F} {U : G ⟶ G} {α : F ⟶ G}
    {β : G ⟶ H} (hαβ : ∀ j, Exact (α.app j) (β.app j)) (hα : α ≫ U = U' ≫ α) :
    (ker (ofSections U').ordinaryProjection).map (sectionsMap α) =
      ker (sectionsMap β) ⊓ ker (ofSections U).ordinaryProjection :=
  (ofSections U).map_ker_ordinaryProjection_of_exact (ofSections U')
    (exact_sectionsMap hαβ fun _ ↦ inferInstance)
    (by rw [← sectionsMap_comp, ← sectionsMap_comp, hα])
    (fun j ↦ ⟨j, ker_sectionsπ_le_comap_sectionsMap α j⟩)

/-- For a cofiltered system of equivariant surjections `M_j → M''_j` of finite modules, the map of
limits sends the ordinary part of `lim_j M_j` onto the ordinary part of `lim_j M''_j`. -/
theorem map_range_ordinaryProjection_ofSections_of_surjective [∀ j, Finite (H.obj j)]
    {U : G ⟶ G} {U'' : H ⟶ H} {β : G ⟶ H} (hβ : ∀ j, Surjective (β.app j)) (hβU : β ≫ U'' = U ≫ β) :
    (range (ofSections U).ordinaryProjection).map (sectionsMap β) =
      range (ofSections U'').ordinaryProjection :=
  (ofSections U).map_range_ordinaryProjection_of_surjective (ofSections U'')
    (sectionsMap_surjective hβ fun _ ↦ inferInstance)
    (by rw [← sectionsMap_comp, ← sectionsMap_comp, hβU])
    (fun j ↦ ⟨j, ker_sectionsπ_le_comap_sectionsMap β j⟩)

/-- For a cofiltered system of equivariant surjections `M_j → M''_j` of finite modules, the map of
limits sends the non-ordinary part of `lim_j M_j` onto the non-ordinary part of `lim_j M''_j`. -/
theorem map_ker_ordinaryProjection_ofSections_of_surjective [∀ j, Finite (H.obj j)]
    {U : G ⟶ G} {U'' : H ⟶ H} {β : G ⟶ H} (hβ : ∀ j, Surjective (β.app j)) (hβU : β ≫ U'' = U ≫ β) :
    (ker (ofSections U).ordinaryProjection).map (sectionsMap β) =
      ker (ofSections U'').ordinaryProjection :=
  (ofSections U).map_ker_ordinaryProjection_of_surjective (ofSections U'')
    (sectionsMap_surjective hβ fun _ ↦ inferInstance)
    (by rw [← sectionsMap_comp, ← sectionsMap_comp, hβU])
    (fun j ↦ ⟨j, ker_sectionsπ_le_comap_sectionsMap β j⟩)

end Module.End.FiniteQuotientSystem
