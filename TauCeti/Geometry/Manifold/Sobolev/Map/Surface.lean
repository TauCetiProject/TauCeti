/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Isothermal
public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.Atlas
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus
import TauCeti.Geometry.Manifold.Sobolev.Map.Atlas
import TauCeti.Geometry.Manifold.Sobolev.Map.Diffeomorph

/-!
# Sobolev maps from surfaces

The library has two first-order Sobolev classes of maps from a surface `Σ` to a manifold `N`.

* The class used for holomorphic curves: a continuous `u : Σ → N` is tested in the holomorphic
  charts of a Riemann surface, or in the isothermal charts of a surface with an almost complex
  structure `j`, against the planar class `TauCeti.MemWkpLoc p _ 1`. For a Riemann surface this is
  `TauCeti.MemWkpLocMap J p 1 u`, with weak differentials `TauCeti.HasWeakMFDeriv J u du`.
* The class `TauCeti.IsSobolevMap 𝓘(ℝ, ℂ) J p u` of maps between real manifolds, tested in the
  charts of the underlying real surface, with weak differentials `TauCeti.HasWeakMFDerivMap`.

This file proves that they agree, for a smooth boundaryless target `N`, which may be
infinite-dimensional.

* `TauCeti.memWkpLocMap_one_iff_isSobolevMap`: for a Riemann surface, `MemWkpLocMap J p 1` is
  `IsSobolevMap 𝓘(ℝ, ℂ) J p`. The weak differentials are compared in
  `TauCeti.hasWeakMFDeriv_iff_hasWeakMFDerivMap`.
* `TauCeti.isSobolevMap_iff_forall_isIsothermalChart` and
  `TauCeti.hasWeakMFDerivMap_iff_forall_isIsothermalChart`: for a smooth almost complex structure
  `j` on a real surface, both the class and the weak differentials may be tested in the isothermal
  charts of `j` and the smooth charts of `N`.
* `TauCeti.IsothermalSurface.memWkpLocMap_comp_homeomorph_iff` and
  `TauCeti.IsothermalSurface.hasWeakMFDeriv_comp_homeomorph_iff`: the same comparison through the
  Riemann surface `TauCeti.IsothermalSurface j`.

In particular the class does not depend on `j`. Every exponent is allowed, because both classes ask
for continuity. For `p > 2` continuity is automatic for maps that are Sobolev in charts (Morrey),
and this is the range in which the class is used for holomorphic curves.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {X E' H' N : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {u : X → N} {p : ℝ≥0∞}

omit [J.Boundaryless] [ChartedSpace H' N] [IsManifold J ∞ N] in
/-- The first-order planar class of the representative of a continuous map in charts `φ` and `ψ`,
written on the target of `φ` and on the interior of the target of `φ.extend 𝓘(ℝ, ℂ)`. -/
private theorem memWkpLoc_one_iff_memW1pLoc_extend (hu : Continuous u)
    (φ : OpenPartialHomeomorph X ℂ) (ψ : OpenPartialHomeomorph N H') :
    MemWkpLoc p (φ.target ∩ φ.symm ⁻¹' (u ⁻¹' ψ.source)) 1 (ψ.extend J ∘ u ∘ φ.symm) ↔
      MemW1pLoc p ⟨interior ((φ.extend 𝓘(ℝ, ℂ)).target ∩
          (φ.extend 𝓘(ℝ, ℂ)).symm ⁻¹' (u ⁻¹' ψ.source)), isOpen_interior⟩
        (ψ.extend J ∘ u ∘ (φ.extend 𝓘(ℝ, ℂ)).symm) := by
  have hO := φ.isOpen_inter_preimage_symm (ψ.open_source.preimage hu)
  simp only [← memWkpLoc_one_iff_memW1pLoc, Opens.coe_mk,
    OpenPartialHomeomorph.extend_modelWithCornersSelf,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, hO.interior_eq]

omit [NormedSpace ℝ E'] in
/-- Two statements that both imply that `E'` is complete are equivalent once they are equivalent
for complete `E'`. A weak derivative with values in `E'` implies completeness, so this removes the
assumption `[CompleteSpace E']` from the comparisons below. -/
private theorem iff_of_imp_completeSpace {a b : Prop} (ha : a → CompleteSpace E')
    (hb : b → CompleteSpace E') (h : CompleteSpace E' → (a ↔ b)) : a ↔ b :=
  ⟨fun ha' ↦ (h (ha ha')).1 ha', fun hb' ↦ (h (hb hb')).2 hb'⟩

/-! ### Riemann surfaces -/

/-- **Maps from a Riemann surface.** For a Riemann surface `X` without boundary, the local Sobolev
class `W^{1,p}_loc(X, N)` tested in holomorphic charts is the class of Sobolev maps between
manifolds, for `X` seen as a real surface. -/
theorem memWkpLocMap_one_iff_isSobolevMap [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] :
    MemWkpLocMap J p 1 u ↔ IsSobolevMap 𝓘(ℝ, ℂ) J p u := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero ‹_›
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact iff_of_true (memWkpLocMap_iff.2 ⟨continuous_of_discreteTopology,
      fun φ _ _ _ ↦ isEmptyElim (φ.symm 0)⟩)
      (isSobolevMap_iff.2 ⟨continuous_of_discreteTopology, isEmptyElim⟩)
  refine iff_of_imp_completeSpace (fun h ↦ ((memWkpLocMap_iff.1 h).2 _
    (IsManifold.chart_mem_maximalAtlas x₀) _
    (IsManifold.chart_mem_maximalAtlas (u x₀))).completeSpace)
    (fun h ↦ (h.memW1pLoc x₀).completeSpace) fun _ ↦ ?_
  rw [memWkpLocMap_iff_chartAt le_rfl,
    isSobolevMap_iff_of_iUnion_source_eq_univ IsManifold.chart_mem_maximalAtlas
      (iUnion_source_chartAt ℂ X) IsManifold.chart_mem_maximalAtlas (iUnion_source_chartAt H' N)]
  exact and_congr_right fun hu ↦ forall₂_congr fun x y ↦
    memWkpLoc_one_iff_memW1pLoc_extend hu (chartAt ℂ x) (chartAt H' y)

/-! ### Surfaces with an almost complex structure -/

section Isothermal

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
  (j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) X)
  {du : (x : X) → TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace J (u x)}

omit [J.Boundaryless] in
/-- The smooth charts of a manifold cover it. -/
private theorem iUnion_source_maximalAtlas :
    ⋃ ψ : IsManifold.maximalAtlas J ∞ N, ψ.val.source = univ :=
  iUnion_eq_univ_iff.2 fun y ↦
    ⟨⟨chartAt H' y, IsManifold.chart_mem_maximalAtlas y⟩, mem_chart_source H' y⟩

/-- The isothermal charts of an almost complex structure cover the surface. -/
private theorem iUnion_source_isIsothermalChart :
    ⋃ φ : {φ : OpenPartialHomeomorph X ℂ // IsIsothermalChart j φ}, φ.val.source = univ :=
  iUnion_eq_univ_iff.2 fun x ↦
    let ⟨φ, hφ, hx⟩ := j.exists_isIsothermalChart x
    ⟨⟨φ, hφ⟩, hx⟩

/-- **Testing in isothermal charts.** Let `j` be a smooth almost complex structure on a real
surface `X`. A map `u : X → N` is in `W^{1,p}_loc(X, N)` exactly when it is continuous and its
representative in every isothermal chart `φ` of `j` and every smooth chart `ψ` of `N` is in the
planar class `W^{1,p}_loc` on the part of the target of `φ` that `u` maps into the source
of `ψ`. -/
theorem isSobolevMap_iff_forall_isIsothermalChart :
    IsSobolevMap 𝓘(ℝ, ℂ) J p u ↔ Continuous u ∧
      ∀ φ, IsIsothermalChart j φ → ∀ ψ ∈ IsManifold.maximalAtlas J ∞ N,
        MemWkpLoc p (φ.target ∩ φ.symm ⁻¹' (u ⁻¹' ψ.source)) 1 (ψ.extend J ∘ u ∘ φ.symm) := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact iff_of_true (isSobolevMap_iff.2 ⟨continuous_of_discreteTopology, isEmptyElim⟩)
      ⟨continuous_of_discreteTopology, fun φ _ _ _ ↦ isEmptyElim (φ.symm 0)⟩
  obtain ⟨φ₀, hφ₀, -⟩ := j.exists_isIsothermalChart x₀
  refine iff_of_imp_completeSpace (fun h ↦ (h.memW1pLoc x₀).completeSpace)
    (fun h ↦ (h.2 φ₀ hφ₀ _ (IsManifold.chart_mem_maximalAtlas (u x₀))).completeSpace) fun _ ↦ ?_
  rw [isSobolevMap_iff_of_iUnion_source_eq_univ
    (e := fun φ : {φ : OpenPartialHomeomorph X ℂ // IsIsothermalChart j φ} ↦ φ.val)
    (fun φ ↦ φ.property.mem_maximalAtlas) (iUnion_source_isIsothermalChart j)
    (e' := fun ψ : IsManifold.maximalAtlas J ∞ N ↦ ψ.val)
    (fun ψ ↦ IsManifold.maximalAtlas_subset_of_le (by simp) ψ.property)
    iUnion_source_maximalAtlas]
  simp only [Subtype.forall]
  exact and_congr_right fun hu ↦ forall₂_congr fun φ _ ↦ forall₂_congr fun ψ _ ↦
    (memWkpLoc_one_iff_memW1pLoc_extend hu φ ψ).symm

/-- **Weak differentials in isothermal charts.** Let `j` be a smooth almost complex structure on a
real surface `X`. For a continuous `u : X → N`, `du` is a weak differential of `u` exactly when its
expression in every isothermal chart `φ` of `j` and every smooth chart `ψ` of `N` is a weak
derivative of the representative of `u`. -/
theorem hasWeakMFDerivMap_iff_forall_isIsothermalChart (hu : Continuous u) :
    HasWeakMFDerivMap 𝓘(ℝ, ℂ) J u du ↔
      ∀ φ, IsIsothermalChart j φ → ∀ ψ ∈ IsManifold.maximalAtlas J ∞ N,
        HasWeakFDerivOn volume (Opens.interior (φ.target ∩ φ.symm ⁻¹' (u ⁻¹' ψ.source)))
          (ψ.extend J ∘ u ∘ φ.symm) (chartTangentHom 𝓘(ℝ, ℂ) J φ ψ u du) := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact iff_of_true (hasWeakMFDerivMap_iff.2 isEmptyElim)
      fun φ _ _ _ ↦ isEmptyElim (φ.symm 0)
  obtain ⟨φ₀, hφ₀, -⟩ := j.exists_isIsothermalChart x₀
  refine iff_of_imp_completeSpace (fun h ↦ (hasWeakMFDerivMap_iff.1 h x₀).completeSpace)
    (fun h ↦ (h φ₀ hφ₀ _ (IsManifold.chart_mem_maximalAtlas (u x₀))).completeSpace) fun _ ↦ ?_
  rw [hasWeakMFDerivMap_iff_of_iUnion_source_eq_univ hu
    (e := fun φ : {φ : OpenPartialHomeomorph X ℂ // IsIsothermalChart j φ} ↦ φ.val)
    (fun φ ↦ φ.property.mem_maximalAtlas) (iUnion_source_isIsothermalChart j)
    (e' := fun ψ : IsManifold.maximalAtlas J ∞ N ↦ ψ.val)
    (fun ψ ↦ IsManifold.maximalAtlas_subset_of_le (by simp) ψ.property)
    iUnion_source_maximalAtlas]
  simp only [Subtype.forall, OpenPartialHomeomorph.extend_modelWithCornersSelf,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm]
  -- The two sides differ only in writing the open set as `Opens.interior s` or as
  -- `⟨interior s, isOpen_interior⟩`, which agree by the definition of `Opens.interior`.
  rfl

namespace IsothermalSurface

/-- **Maps from a surface with an almost complex structure.** Let `j` be a smooth almost complex
structure on a real surface `X`. A map `u : X → N` is in `W^{1,p}_loc(X, N)` exactly when, on the
Riemann surface `IsothermalSurface j` whose charts are the isothermal charts of `j`, it is in the
local Sobolev class tested in holomorphic charts. In particular this class does not depend
on `j`. -/
theorem memWkpLocMap_comp_homeomorph_iff :
    MemWkpLocMap J p 1 (u ∘ homeomorph j) ↔ IsSobolevMap 𝓘(ℝ, ℂ) J p u := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 (IsothermalSurface j) := IsManifold.of_le (n := ω) (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) 1 (IsothermalSurface j) :=
    IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero ‹_›
  rw [memWkpLocMap_one_iff_isSobolevMap, ← coe_diffeomorph,
    (diffeomorph j).isSobolevMap_comp_diffeomorph_iff (by simp)]

/-- **Weak differentials on a surface with an almost complex structure.** Let `j` be a smooth
almost complex structure on a real surface `X`. The family `du` is a weak differential of the
continuous map `u : X → N` exactly when, on the Riemann surface `IsothermalSurface j`, its
composite with the differential of the identity map `IsothermalSurface j → X` is a weak
differential tested in holomorphic charts. -/
theorem hasWeakMFDeriv_comp_homeomorph_iff :
    HasWeakMFDeriv J (u ∘ homeomorph j) (fun x ↦ (du (homeomorph j x)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homeomorph j) x)) ↔
      Continuous u ∧ HasWeakMFDerivMap 𝓘(ℝ, ℂ) J u du := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 (IsothermalSurface j) := IsManifold.of_le (n := ω) (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) 1 (IsothermalSurface j) :=
    IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero ‹_›
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · have : IsEmpty (IsothermalSurface j) := (homeomorph j).toEquiv.isEmpty
    exact iff_of_true (hasWeakMFDeriv_iff.2 ⟨continuous_of_discreteTopology,
      fun φ _ _ _ ↦ isEmptyElim (φ.symm 0)⟩)
      ⟨continuous_of_discreteTopology, hasWeakMFDerivMap_iff.2 isEmptyElim⟩
  refine iff_of_imp_completeSpace (fun h ↦
    ((hasWeakMFDeriv_iff.1 h).2 _ (IsManifold.chart_mem_maximalAtlas ((homeomorph j).symm x₀)) _
      (IsManifold.chart_mem_maximalAtlas (u x₀))).completeSpace)
    (fun h ↦ (hasWeakMFDerivMap_iff.1 h.2 x₀).completeSpace) fun _ ↦ ?_
  rw [hasWeakMFDeriv_iff_hasWeakMFDerivMap, (homeomorph j).comp_continuous_iff']
  refine and_congr_right fun hu ↦ ?_
  rw [← coe_diffeomorph]
  exact (diffeomorph j).hasWeakMFDerivMap_comp_diffeomorph_iff (by simp) hu

end IsothermalSurface

end Isothermal

end TauCeti
