/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Monodromy

/-!
# Global primitives of `1`-forms on simply connected domains

On a simply connected `C¹` manifold every `1`-form `φ` with local primitives has a global
primitive given from a basepoint by `TauCeti.monodromyIntegral`
(`TauCeti.exists_isPrimitiveOn_univ_and_eq_monodromyIntegral_of_simplyConnectedSpace`), and the
same holds on any simply connected open subset (`TauCeti.exists_isPrimitiveOn_of_isSimplyConnected`)
and any open subset whose connected components are simply connected
(`TauCeti.exists_isPrimitiveOn_of_isSimplyConnected_connectedComponentIn`), together with the
normed-space specializations for covector fields with `TauCeti.HasLocalPotentials`.

## Main declarations

* `TauCeti.exists_isPrimitiveOn_univ_and_eq_monodromyIntegral_of_simplyConnectedSpace`: the
  global primitive vanishing at a basepoint is given by `TauCeti.monodromyIntegral`.
* `TauCeti.exists_isPrimitiveOn_of_isSimplyConnected` and
  `TauCeti.exists_isPrimitiveOn_of_isSimplyConnected_connectedComponentIn`: global primitives on
  simply connected open subsets and on open subsets with simply connected components.
* `TauCeti.HasLocalPotentials.exists_hasFDerivAt_of_simplyConnected` and
  `TauCeti.HasLocalPotentials.exists_hasFDerivAt_of_isSimplyConnected_connectedComponentIn`:
  normed-space specializations for covector fields with `TauCeti.HasLocalPotentials`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11, section *Conservative
  Covector Fields*.
* Allen Hatcher, *Algebraic Topology*, Proposition 1.33 (the lifting criterion).
-/

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a simply connected `C¹` manifold, a `1`-form with local primitives has a global primitive
vanishing at a chosen basepoint `x₀`, given at every point `x` by `TauCeti.monodromyIntegral`
along any path from `x₀` to `x`. -/
theorem exists_isPrimitiveOn_univ_and_eq_monodromyIntegral_of_simplyConnectedSpace
    [IsManifold I 1 M] [SimplyConnectedSpace M] {φ : RoughForm I M F 1}
    (hφ : HasLocalPrimitives φ) (x₀ : M) :
    ∃ g : M → F, IsPrimitiveOn φ g univ ∧ g x₀ = 0 ∧
      ∀ (x : M) (γ : Path x₀ x), g x = monodromyIntegral φ γ := by
  obtain ⟨g, hg, hval⟩ :=
    (exists_isPrimitiveOn_univ_and_eq_monodromyIntegral_iff hφ x₀).mpr fun γ ↦ by
      rw [monodromyIntegral_eq_of_homotopic
        (SimplyConnectedSpace.paths_homotopic γ (Path.refl x₀)), monodromyIntegral_refl]
  exact ⟨g, hg, by rw [hval x₀ (.refl x₀), monodromyIntegral_refl], hval⟩

/-- **`1`-forms with local primitives on simply connected manifolds have global primitives.** On a
simply connected `C¹` manifold over any real model with corners, a `1`-form `φ` with local
primitives (`TauCeti.HasLocalPrimitives`) is the differential of a function differentiable on the
whole manifold. Nothing else is assumed of `φ`, and neither finite dimensionality, the Hausdorff
property nor completeness of the coefficients is needed. -/
theorem exists_isPrimitiveOn_univ_of_simplyConnectedSpace [IsManifold I 1 M]
    [SimplyConnectedSpace M] {φ : RoughForm I M F 1} (hφ : HasLocalPrimitives φ) :
    ∃ g : M → F, IsPrimitiveOn φ g univ := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨g, hg, -⟩ :=
    exists_isPrimitiveOn_univ_and_eq_monodromyIntegral_of_simplyConnectedSpace hφ x₀
  exact ⟨g, hg⟩

/-- A `1`-form with local primitives on an open subset `U` of a `C¹` manifold has a primitive on
`U` whenever every connected component of `U` is simply connected. -/
theorem exists_isPrimitiveOn_of_isSimplyConnected_connectedComponentIn [IsManifold I 1 M]
    {φ : RoughForm I M F 1} {U : Set M} (hU : IsOpen U)
    (hUsc : ∀ x ∈ U, IsSimplyConnected (connectedComponentIn U x))
    (hφ : HasLocalPrimitivesOn φ U) :
    ∃ g : M → F, IsPrimitiveOn φ g U := by
  let U' : TopologicalSpace.Opens M := ⟨U, hU⟩
  let φ' : RoughForm I U' F 1 := mpullback I I (Subtype.val : U' → M) φ
  have hloc : HasLocalPrimitives φ' :=
    (hasLocalPrimitives_mpullback_subtypeVal_iff (U := U') φ).mpr hφ
  have hloop : ∀ (x : U') (γ : Path x x), monodromyIntegral φ' γ = 0 := by
    intro x γ
    let C : Set M := connectedComponentIn U x
    have : SimplyConnectedSpace C := (hUsc x x.property).simplyConnectedSpace
    have hmem (t : unitInterval) : (γ t : M) ∈ C := by
      have hsub : range (fun s : unitInterval ↦ (γ s : M)) ⊆ C :=
        (isPreconnected_range
          (continuous_subtypeVal.comp γ.continuous)).subset_connectedComponentIn
            ⟨0, by simp⟩ (by rintro _ ⟨s, rfl⟩; exact (γ s).property)
      exact hsub ⟨t, rfl⟩
    let xC : C := ⟨x, mem_connectedComponentIn x.property⟩
    let γC : Path xC xC :=
      Path.codRestrict (s := C) (x := xC) (y := xC) (γ.map continuous_subtypeVal) hmem
    let hincl : Continuous (Set.inclusion (connectedComponentIn_subset U x)) :=
      continuous_inclusion _
    have hhom : γ.Homotopic (Path.refl x) := by
      have hC : γC.Homotopic (Path.refl xC) := SimplyConnectedSpace.paths_homotopic _ _
      have h1 : γC.map hincl = γ := Path.ext (funext fun t ↦ Subtype.ext
        (Path.codRestrict_coe (s := C) (x := xC) (y := xC) (γ.map continuous_subtypeVal) hmem t))
      have h2 : (Path.refl xC).map hincl = Path.refl x := Path.map_refl _ xC
      simpa only [h1, h2] using hC.map ⟨Set.inclusion (connectedComponentIn_subset U x), hincl⟩
    rw [monodromyIntegral_eq_of_homotopic hhom, monodromyIntegral_refl]
  obtain ⟨g, hg⟩ :=
    (exists_isPrimitiveOn_univ_iff_forall_monodromyIntegral_loop_eq_zero hloc).mpr hloop
  exact ⟨Function.extend (Subtype.val : U' → M) g 0, by simpa [U'] using hg.of_mpullback_subtypeVal⟩

/-- A `1`-form with local primitives on a simply connected open subset `U` of a `C¹` manifold has
a primitive on `U`. -/
theorem exists_isPrimitiveOn_of_isSimplyConnected [IsManifold I 1 M]
    {φ : RoughForm I M F 1} {U : Set M} (hU : IsOpen U) (hUsc : IsSimplyConnected U)
    (hφ : HasLocalPrimitivesOn φ U) :
    ∃ g : M → F, IsPrimitiveOn φ g U :=
  exists_isPrimitiveOn_of_isSimplyConnected_connectedComponentIn hU
    (fun _ hx ↦
      (hUsc.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx).symm ▸ hUsc)
    hφ

/-- A covector field with local `C¹` potentials (`TauCeti.HasLocalPotentials`) on an open subset
`s ⊆ E` whose connected components are all simply connected has a global Fréchet primitive on `s`.
-/
theorem HasLocalPotentials.exists_hasFDerivAt_of_isSimplyConnected_connectedComponentIn
    {s : Set E} {α : E → E →L[ℝ] F} (hα : HasLocalPotentials s α)
    (hsc : ∀ x ∈ s, IsSimplyConnected (connectedComponentIn s x)) :
    ∃ g : E → F, ∀ x ∈ s, HasFDerivAt g (α x) x := by
  obtain ⟨g, hg⟩ := exists_isPrimitiveOn_of_isSimplyConnected_connectedComponentIn hα.isOpen hsc
    hα.hasLocalPrimitivesOn
  exact ⟨g, (isPrimitiveOn_ofSubsingleton_iff.mp hg).2⟩

/-- A covector field with local `C¹` potentials (`TauCeti.HasLocalPotentials`) on a simply
connected open subset `s ⊆ E` has a global Fréchet primitive on `s`. -/
theorem HasLocalPotentials.exists_hasFDerivAt_of_simplyConnected
    {s : Set E} {α : E → E →L[ℝ] F} (hα : HasLocalPotentials s α) (hsc : IsSimplyConnected s) :
    ∃ g : E → F, ∀ x ∈ s, HasFDerivAt g (α x) x := by
  obtain ⟨g, hg⟩ := exists_isPrimitiveOn_of_isSimplyConnected hα.isOpen hsc hα.hasLocalPrimitivesOn
  exact ⟨g, (isPrimitiveOn_ofSubsingleton_iff.mp hg).2⟩

end TauCeti
