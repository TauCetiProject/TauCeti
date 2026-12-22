/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Map
import TauCeti.Geometry.Manifold.DeRham.Integration.Exact

/-!
# Degrees of composites through the cohomology of the outer map

Let `u : M → Y` be a smooth map from a compact oriented boundaryless `k`-manifold and
`g, h : Y → N` smooth maps to a connected oriented boundaryless `k`-manifold. If `g` and `h` pull
back de Rham classes of degree `k` in the same way, then `g ∘ u` and `h ∘ u` have the same degree
(`TauCeti.degree_comp_eq_degree_comp_of_deRhamCohomology_map_eq`). Indeed, for a compactly
supported top form `θ` on `N` of integral one, the degree formula
`∫_M (g ∘ u)^*θ = deg(g ∘ u) ∫_N θ` (`TauCeti.integralTopForm_mpullback_eq_degree_mul`) computes
each degree, and the two integrands `u^*(g^*θ)` and `u^*(h^*θ)` differ by the pullback of the exact
form `g^*θ - h^*θ`, which integrates to zero over the closed manifold `M`
(`TauCeti.integralTopForm_mpullback_eq_zero_of_mem_exactForms`).

By the de Rham theorem the hypothesis can be read on real singular homology: if `g` and `h` push
forward classes of `Hₖ(Y; ℝ)` in the same way, then `g ∘ u` and `h ∘ u` have the same degree
(`TauCeti.degree_comp_eq_degree_comp_of_singularHomologyMap_eq`). The same holds after a further
smooth map `p` on the left: if `g` and `h` induce the same map on `Hₖ(·; ℝ)`, then `p ∘ g ∘ u` and
`p ∘ h ∘ u` have the same degree
(`TauCeti.degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq`). For instance, if a
smooth self-map `φ` of a product `N × N'` acts trivially on `Hₖ(N × N'; ℝ)`, then the composites
`pr₁ ∘ φ ∘ u` and `pr₁ ∘ u` have the same degree for every map `u` of a closed `k`-manifold.

## Main results

* `TauCeti.degree_comp_eq_degree_comp_of_deRhamCohomology_map_eq`: the degree of `g ∘ u` only
  depends on the map induced by `g` on de Rham cohomology in the top degree of `N`.
* `TauCeti.degree_comp_eq_degree_comp_of_singularHomologyMap_eq`: the same for the map induced by
  `g` on real singular homology.
* `TauCeti.degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq`: the degree of
  `p ∘ g ∘ u` only depends on the map induced by `g` on real singular homology.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §4 (the degree through top compactly supported cohomology).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti

section Degree

variable {E H M E' H' N E'' H'' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
  [ConnectedSpace N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace Y] [ChartedSpace H'' Y]
  [IsManifold I'' ∞ Y] {k : ℕ}

/-- **The degree of a composite only depends on the cohomology map of the outer map.** Let
`u : M → Y` be a smooth map from a compact oriented boundaryless `k`-manifold, and let
`g, h : Y → N` be smooth maps to a connected oriented boundaryless `k`-manifold which induce the
same map `H^k_dR(N) → H^k_dR(Y)`. Then `g ∘ u` and `h ∘ u` have the same degree. -/
theorem degree_comp_eq_degree_comp_of_deRhamCohomology_map_eq
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k)) {g h : Y → N}
    (hg : ContMDiff I'' J ∞ g) (hh : ContMDiff I'' J ∞ h)
    (hgh : deRhamCohomology.map g hg k = deRhamCohomology.map h hh k) {u : M → Y}
    (hu : ContMDiff I I'' ∞ u) :
    degree o o' (g ∘ u) = degree o o' (h ∘ u) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty N)
  obtain ⟨θ, -, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o' y
    Filter.univ_mem
  obtain ⟨hθc, hθcl⟩ := (mem_compactlySupportedClosedForms J).1 θ.property
  rw [mem_compactlySupportedForms] at hθc
  -- The degree formula computes the degree of `f ∘ u` as the integral of `u^*(f^*θ)`.
  have hdeg (f : Y → N) (hf : ContMDiff I'' J ∞ f) :
      integralTopForm o (SmoothForm.mpullback u hu (SmoothForm.mpullback f hf θ.val)).val =
        degree o o' (f ∘ u) := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.coe_mpullback,
      integralTopForm_mpullback_eq_degree_mul o o' (hf.comp hu) (hf.comp hu).continuous.isProperMap
        θ.val.isSmoothForm hθc, hθ, mul_one]
  -- The pullbacks `g^*θ` and `h^*θ` have the same class, so they differ by an exact form.
  have hex : SmoothForm.mpullback g hg θ.val - SmoothForm.mpullback h hh θ.val ∈
      exactForms I'' Y k := by
    have hcls := LinearMap.congr_fun hgh (deRhamCohomology.mk J k ⟨θ.val, hθcl⟩)
    rw [deRhamCohomology.map_mk, deRhamCohomology.map_mk, deRhamCohomology.mk_eq_mk_iff] at hcls
    simpa only [closedForms.coe_mpullback] using hcls
  have hsplit : SmoothForm.mpullback u hu (SmoothForm.mpullback g hg θ.val) =
      SmoothForm.mpullback u hu (SmoothForm.mpullback h hh θ.val) +
        SmoothForm.mpullback u hu
          (SmoothForm.mpullback g hg θ.val - SmoothForm.mpullback h hh θ.val) := by
    rw [map_sub, add_sub_cancel]
  have hzero := integralTopForm_mpullback_eq_zero_of_mem_exactForms o hu hex
  rw [← SmoothForm.coe_mpullback u hu] at hzero
  have hint := congrArg (fun φ : SmoothForm I M ℝ k ↦ integralTopForm o φ.val) hsplit
  simp only [SmoothForm.add_toRoughForm] at hint
  rw [integralTopForm_add_of_compactSpace o ((SmoothForm.isSmoothForm _).of_le (by simp))
    ((SmoothForm.isSmoothForm _).of_le (by simp)), hzero, add_zero, hdeg g hg, hdeg h hh] at hint
  exact_mod_cast hint

end Degree

section SingularHomology

variable {E H M E' H' N E'' H'' Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
  [ConnectedSpace N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace Y] [ChartedSpace H'' Y]
  [IsManifold I'' ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {E''' H''' Y' : Type} [NormedAddCommGroup E'''] [NormedSpace ℝ E'''] [TopologicalSpace H''']
  {I''' : ModelWithCorners ℝ E''' H'''} [TopologicalSpace Y'] [ChartedSpace H''' Y'] {k : ℕ}

/-- **The degree of a composite only depends on the homology map of the outer map.** Let
`u : M → Y` be a smooth map from a compact oriented boundaryless `k`-manifold to a Hausdorff
`σ`-compact manifold, and let `g, h : Y → N` be smooth maps to a connected oriented boundaryless
`k`-manifold which induce the same map `Hₖ(Y; ℝ) → Hₖ(N; ℝ)` on real singular homology. Then
`g ∘ u` and `h ∘ u` have the same degree. -/
theorem degree_comp_eq_degree_comp_of_singularHomologyMap_eq
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k)) {g h : Y → N}
    (hg : ContMDiff I'' J ∞ g) (hh : ContMDiff I'' J ∞ h)
    (hgh : ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.ofHom ⟨g, hg.continuous⟩) =
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.ofHom ⟨h, hh.continuous⟩)) {u : M → Y} (hu : ContMDiff I I'' ∞ u) :
    degree o o' (g ∘ u) = degree o o' (h ∘ u) :=
  degree_comp_eq_degree_comp_of_deRhamCohomology_map_eq o o' hg hh
    ((deRhamCohomology.map_eq_map_iff hg hh k).2 hgh) hu

/-- **Post-composing does not affect the comparison of degrees.** Let `u : M → Y` be a smooth map
from a compact oriented boundaryless `k`-manifold to a Hausdorff `σ`-compact manifold, let
`g, h : Y → Y'` be smooth maps which induce the same map `Hₖ(Y; ℝ) → Hₖ(Y'; ℝ)` on real singular
homology, and let `p : Y' → N` be a smooth map to a connected oriented boundaryless `k`-manifold.
Then `p ∘ g ∘ u` and `p ∘ h ∘ u` have the same degree. For instance, `p` can be a projection of a
product `Y' = N × N'`. -/
theorem degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k)) {p : Y' → N}
    (hp : ContMDiff I''' J ∞ p) {g h : Y → Y'} (hg : ContMDiff I'' I''' ∞ g)
    (hh : ContMDiff I'' I''' ∞ h)
    (hgh : ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.ofHom ⟨g, hg.continuous⟩) =
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.ofHom ⟨h, hh.continuous⟩)) {u : M → Y} (hu : ContMDiff I I'' ∞ u) :
    degree o o' (p ∘ g ∘ u) = degree o o' (p ∘ h ∘ u) :=
  degree_comp_eq_degree_comp_of_singularHomologyMap_eq o o' (hp.comp hg) (hp.comp hh)
    (by rw [TopCat.ofHom_comp (f := ⟨g, hg.continuous⟩) (g := ⟨p, hp.continuous⟩),
      TopCat.ofHom_comp (f := ⟨h, hh.continuous⟩) (g := ⟨p, hp.continuous⟩), Functor.map_comp,
      Functor.map_comp, hgh]) hu

end SingularHomology

end TauCeti
