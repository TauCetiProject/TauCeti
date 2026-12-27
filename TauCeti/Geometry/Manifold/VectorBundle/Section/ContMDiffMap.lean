/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Sections as maps into the total space

A `C^n` section `s` of a vector bundle `V → M` is the same as its graph `x ↦ (x, s x)`, a `C^n`
map `M → TotalSpace F V` (`ContMDiffSection.toContMDiffMap`). In this form sections are points of
a space of `C^n` maps, so that topologies on maps, such as the weak Whitney topology, apply to
them; the zero section of the bundle is `(0 : Cₛ^n⟮I; F, V⟯).toContMDiffMap`.

## Main declarations

* `ContMDiffSection.toContMDiffMap`: a `C^n` section as a `C^n` map into the total space.
* `ContMDiffSection.toContMDiffMap_injective`: a section is determined by its graph.
* `ContMDiffSection.mem_range_toContMDiffMap_iff`: a `C^n` map into the total space is the graph
  of a section exactly when it lies over the identity of the base.
* `ContMDiffSection.toContMDiffMap_zero_apply`: the graph of the zero section is the zero section
  of the bundle.
* `ContMDiffSection.toContMDiffMap_apply_eq_zeroSection_iff`: a graph passes through the zero
  section at a base point exactly when the section vanishes there.
* `ContMDiffMap.totalSpaceProj`: the bundle projection `TotalSpace F V → M`, as a `C^n` map.
-/

public section

open Bundle
open scoped Manifold

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- A `C^n` section `s` of a vector bundle, as the `C^n` map `x ↦ (x, s x)` into the total
space. -/
def toContMDiffMap (s : Cₛ^n⟮I; F, V⟯) : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ :=
  ⟨fun x ↦ TotalSpace.mk' F x (s x), s.contMDiff⟩

@[simp]
theorem toContMDiffMap_apply (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    s.toContMDiffMap x = TotalSpace.mk' F x (s x) :=
  (rfl)

/-- A `C^n` section is determined by its graph. -/
theorem toContMDiffMap_injective :
    Function.Injective (toContMDiffMap : Cₛ^n⟮I; F, V⟯ → _) :=
  fun _ _ h ↦ ContMDiffSection.ext fun x ↦ TotalSpace.mk_inj.1 (DFunLike.congr_fun h x)

@[simp]
theorem toContMDiffMap_inj {s t : Cₛ^n⟮I; F, V⟯} : s.toContMDiffMap = t.toContMDiffMap ↔ s = t :=
  toContMDiffMap_injective.eq_iff

/-- A `C^n` map into the total space of a vector bundle is the graph of a section exactly when it
lies over the identity of the base. -/
theorem mem_range_toContMDiffMap_iff
    {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯} :
    S ∈ Set.range (toContMDiffMap : Cₛ^n⟮I; F, V⟯ → _) ↔ ∀ x, (S x).proj = x := by
  constructor
  · rintro ⟨s, rfl⟩ x
    rw [toContMDiffMap_apply]
  · intro hproj
    have hcast (x : M) :
        TotalSpace.mk' F x (cast (congrArg V (hproj x)) (S x).snd) = S x :=
      (TotalSpace.mk_cast (F := F) (E := V) (hproj x) (S x).snd).trans
        (TotalSpace.eta (S x))
    let s : Cₛ^n⟮I; F, V⟯ :=
      { toFun := fun x ↦ cast (congrArg V (hproj x)) (S x).snd
        contMDiff_toFun := by
          have hSeq : (fun x ↦
              TotalSpace.mk' F x (cast (congrArg V (hproj x)) (S x).snd)) = S := by
            funext x
            exact hcast x
          rw [hSeq]
          exact S.contMDiff }
    refine ⟨s, ?_⟩
    apply ContMDiffMap.ext
    intro x
    rw [toContMDiffMap_apply]
    exact hcast x

/-- The graph of the zero section is the zero section `Bundle.zeroSection` of the bundle. -/
theorem toContMDiffMap_zero_apply [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [VectorBundle 𝕜 F V] (x : M) :
    (0 : Cₛ^n⟮I; F, V⟯).toContMDiffMap x = zeroSection F V x :=
  (rfl)

/-- A graph passes through the zero section at a base point exactly when the section vanishes
there. -/
theorem toContMDiffMap_apply_eq_zeroSection_iff [∀ x, Zero (V x)]
    (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    s.toContMDiffMap x = zeroSection F V x ↔ s x = 0 := by
  rw [toContMDiffMap_apply]
  exact TotalSpace.mk_inj

end ContMDiffSection

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- The projection `TotalSpace F V → M` of a fibre bundle, as a `C^n` map. -/
def totalSpaceProj : C^n⟮I.prod 𝓘(𝕜, F), TotalSpace F V; I, M⟯ :=
  ⟨TotalSpace.proj, Bundle.contMDiff_proj V⟩

@[simp]
theorem totalSpaceProj_apply (v : TotalSpace F V) :
    (totalSpaceProj : C^n⟮I.prod 𝓘(𝕜, F), TotalSpace F V; I, M⟯) v = v.proj :=
  (rfl)

end ContMDiffMap
