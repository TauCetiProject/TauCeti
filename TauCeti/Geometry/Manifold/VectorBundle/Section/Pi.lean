/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pi
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.LinearAlgebra.Pi.Decomposition

/-!
# Sections of a finite direct sum of vector bundles

A section of the direct sum `fun b ↦ ∀ i, E i b` of finitely many vector bundles is a family of
sections, one of each summand, and it is smooth exactly when each component is
(`Bundle.contMDiffAt_section_pi_iff`). This file packages the projections and the inclusions of
sections,

`proj i : Γ(⊕ E i) → Γ(E i)` and `single i : Γ(E i) → Γ(⊕ E i)`,

as linear maps (`ContMDiffSection.projLinearMap`, `ContMDiffSection.singleLinearMap`). As in
`TauCeti.Geometry.Manifold.VectorBundle.Section.Prod`, the case of two summands, the bundles are
vector bundles over a field `𝕜'` above the field `𝕜` of the base, and the maps are `𝕜'`-linear and
commute with multiplication by `𝕜'`-valued functions
(`ContMDiffSection.projLinearMap_smul_function`, `ContMDiffSection.singleLinearMap_smul_function`).
A section is determined by its components (`ContMDiffSection.pi_ext`). The maps satisfy the
identities of a biproduct, so they exhibit `Γ(⊕ E i)` as the direct sum of the
`Γ(E i)` (`ContMDiffSection.isPiDecomposition_singleLinearMap_projLinearMap`).

## Main definitions

* `ContMDiffSection.projLinearMap`: the component at `i` of a section of a finite direct sum.
* `ContMDiffSection.singleLinearMap`: the section with a given component at `i` and zero elsewhere.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {I : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {ι : Type*} [Fintype ι]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  [∀ i, NormedSpace 𝕜' (F i)] [∀ i, IsScalarTower 𝕜 𝕜' (F i)] {n : ℕ∞ω}
  {E : ι → B → Type*} [∀ i x, TopologicalSpace (E i x)] [∀ i x, AddCommGroup (E i x)]
  [∀ i x, Module 𝕜 (E i x)] [∀ i x, Module 𝕜' (E i x)]
  [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] [∀ i, FiberBundle (F i) (E i)]
  [∀ i, VectorBundle 𝕜 (F i) (E i)] [∀ i, VectorBundle 𝕜' (F i) (E i)]

/-! ### Projections and inclusions -/

variable (𝕜' I F E n) in
/-- The component `x ↦ s(x) i` of a section `s` of the direct sum `fun x ↦ ∀ i, E i x`, as a
linear map. -/
def projLinearMap (i : ι) :
    Cₛ^n⟮I; ∀ i, F i, fun x ↦ ∀ i, E i x⟯ →ₗ[𝕜'] Cₛ^n⟮I; F i, E i⟯ where
  toFun s := ⟨fun x ↦ s x i, fun x ↦ Bundle.contMDiffAt_section_pi_iff.1 (s.contMDiff x) i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem projLinearMap_apply (i : ι) (s : Cₛ^n⟮I; ∀ i, F i, fun x ↦ ∀ i, E i x⟯) (x : B) :
    projLinearMap 𝕜' I F n E i s x = s x i :=
  (rfl)

/-- Two sections of a finite direct sum are equal when their components are. -/
theorem pi_ext {s t : Cₛ^n⟮I; ∀ i, F i, fun x ↦ ∀ i, E i x⟯}
    (h : ∀ i, projLinearMap 𝕜' I F n E i s = projLinearMap 𝕜' I F n E i t) : s = t := by
  ext x i
  exact congr($(h i) x)

variable [DecidableEq ι]

variable (𝕜' I F E n) in
/-- The section `x ↦ Pi.single i (s x)` of the direct sum `fun x ↦ ∀ i, E i x`, with component `s`
at `i` and zero elsewhere, for a section `s` of `E i`, as a linear map. -/
def singleLinearMap (i : ι) :
    Cₛ^n⟮I; F i, E i⟯ →ₗ[𝕜'] Cₛ^n⟮I; ∀ i, F i, fun x ↦ ∀ i, E i x⟯ where
  toFun s := ⟨fun x ↦ Pi.single i (s x), fun x ↦
    Bundle.contMDiffAt_section_pi_iff.2 fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa using s.contMDiff x
      · simpa [Pi.single_eq_of_ne hj] using (0 : Cₛ^n⟮I; F j, E j⟯).contMDiff x⟩
  map_add' s t := by
    ext x : 1
    exact Pi.single_add (f := fun i ↦ E i x) i (s x) (t x)
  map_smul' c s := by
    ext x : 1
    exact Pi.single_smul (f := fun i ↦ E i x) i c (s x)

@[simp]
theorem singleLinearMap_apply (i : ι) (s : Cₛ^n⟮I; F i, E i⟯) (x : B) :
    singleLinearMap 𝕜' I F n E i s x = Pi.single i (s x) :=
  (rfl)

/-! ### The biproduct identities -/

/-- The component at `i` of the inclusion of a section of `E i` is that section. -/
@[simp]
theorem projLinearMap_singleLinearMap_self (i : ι) (s : Cₛ^n⟮I; F i, E i⟯) :
    projLinearMap 𝕜' I F n E i (singleLinearMap 𝕜' I F n E i s) = s := by
  ext x
  simp

/-- The component at `i` of the inclusion of a section of another summand is zero. -/
@[simp]
theorem projLinearMap_singleLinearMap_of_ne {i j : ι} (hij : i ≠ j) (s : Cₛ^n⟮I; F j, E j⟯) :
    projLinearMap 𝕜' I F n E i (singleLinearMap 𝕜' I F n E j s) = 0 := by
  ext x
  simp [Pi.single_eq_of_ne hij]

variable (𝕜' I F E n) in
/-- **The sections of a finite direct sum are the direct sum of the sections of the summands**: the
inclusions and projections of sections satisfy the identities of a biproduct. -/
theorem isPiDecomposition_singleLinearMap_projLinearMap :
    LinearMap.IsPiDecomposition (singleLinearMap 𝕜' I F n E) (projLinearMap 𝕜' I F n E) where
  comp_self i := LinearMap.ext (projLinearMap_singleLinearMap_self i)
  comp_of_ne _ _ hij := LinearMap.ext (projLinearMap_singleLinearMap_of_ne hij)
  sum_comp := by
    ext s x i : 3
    simp [ContMDiffSection.coe_sum, Finset.sum_apply]

/-! ### Multiplication by functions -/

section SMulFunction

variable (f : C^n⟮I, B; 𝓘(𝕜, 𝕜'), 𝕜'⟯)

omit [DecidableEq ι] in
/-- Multiplication by `𝕜'`-valued functions commutes with the projections of sections. -/
@[simp]
theorem projLinearMap_smul_function (i : ι) (s : Cₛ^n⟮I; ∀ i, F i, fun x ↦ ∀ i, E i x⟯) :
    projLinearMap 𝕜' I F n E i (f • s) = f • projLinearMap 𝕜' I F n E i s := by
  ext x
  simp

/-- Multiplication by `𝕜'`-valued functions commutes with the inclusions of sections. -/
@[simp]
theorem singleLinearMap_smul_function (i : ι) (s : Cₛ^n⟮I; F i, E i⟯) :
    singleLinearMap 𝕜' I F n E i (f • s) = f • singleLinearMap 𝕜' I F n E i s := by
  ext x : 1
  simp [Pi.single_smul]

end SMulFunction

end ContMDiffSection
