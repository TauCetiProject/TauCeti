/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.DirectSum.Module

/-!
# Direct sums of submodules inside a direct sum of modules

Let `N i` be a submodule of `M i` for every `i`. Their direct sum, as a submodule of `⨁ i, M i`, is
the supremum of the images of the `N i`. It consists of the elements all of whose components lie in
the `N i`.

## Main results

* `DirectSum.range_lmap_subtype`: it is the range of the map `⨁ i, N i → ⨁ i, M i`.
* `DirectSum.mem_iSup_map_lof_iff`: the description by components.
* `DirectSum.lof_mem_iSup_map_lof_iff`: the case of an element of one summand.
* `DirectSum.smul_iSup_map_lof`: `I • ⨁ i, N i` is the direct sum of the `I • N i`.
-/

public section

open scoped DirectSum

namespace DirectSum

variable {R ι : Type*} {M : ι → Type*} [Semiring R] [DecidableEq ι] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] (N : ∀ i, Submodule R (M i))

/-- The range of the map `⨁ i, N i → ⨁ i, M i` induced by the inclusions of submodules `N i` is the
supremum of the images of the `N i`. -/
theorem range_lmap_subtype :
    LinearMap.range (lmap fun i ↦ (N i).subtype) = ⨆ i, (N i).map (lof R ι M i) := by
  have h : lmap (fun i ↦ (N i).subtype) = toModule R ι _ fun i ↦ lof R ι M i ∘ₗ (N i).subtype :=
    linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by simp [lmap_lof]
  simp only [h, range_toModule, LinearMap.range_comp, Submodule.range_subtype]

variable {N}

/-- An element of `⨁ i, M i` lies in the supremum of the images of submodules `N i` if and only if
all its components lie in the `N i`. -/
theorem mem_iSup_map_lof_iff {x : ⨁ i, M i} :
    x ∈ ⨆ i, (N i).map (lof R ι M i) ↔ ∀ i, x i ∈ N i := by
  simp [← range_lmap_subtype, range_lmap]

/-- An element `v` of the summand `M i` lies in the supremum of the images of submodules `N j` if
and only if it lies in `N i`. -/
@[simp]
theorem lof_mem_iSup_map_lof_iff {i : ι} {v : M i} :
    lof R ι M i v ∈ ⨆ j, (N j).map (lof R ι M j) ↔ v ∈ N i :=
  ⟨fun h ↦ by simpa only [lof_apply] using mem_iSup_map_lof_iff.mp h i,
    fun h ↦ Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem h)⟩

variable (N) in
/-- The multiple by an ideal `I` of the supremum of the images of submodules `N i` is the supremum
of the images of the `I • N i`. -/
theorem smul_iSup_map_lof (I : Ideal R) :
    I • ⨆ i, (N i).map (lof R ι M i) = ⨆ i, (I • N i).map (lof R ι M i) := by
  simp only [Submodule.smul_iSup, Submodule.map_smul'']

end DirectSum
