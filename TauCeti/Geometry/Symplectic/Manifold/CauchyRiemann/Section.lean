/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ContinuousW1p
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Tautological
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart.Overlap

/-!
# The universal Cauchy–Riemann section over a manifold of almost complex structures

Let `M` be a boundaryless manifold and `Ω` an open subset with compact closure of a
finite-dimensional real normed space `U` with an endomorphism `j`. In the chart of `M` at a point
`x`, the maps of class `W^{1,p} ∩ C⁰` from `Ω` to the chart domain are the elements `u` of
`TauCeti.ContinuousW1p` with values in the chart target, and an almost complex structure `J` on `M`
gives the section `u ↦ Du ∘ j - J_x(u) ∘ Du`, where `J_x` is `J` read in the chart.

For a jointly `C^n` family of almost complex structures `J_a` on `M`, with parameter `a` in a
boundaryless manifold `P`, possibly of infinite dimension, the section
`(a, u) ↦ Du ∘ j - (J_a)_x(u) ∘ Du` is `C^n` in both variables together
(`TauCeti.ContMDiffAlmostComplexStructureFamily.contMDiffOn_cauchyRiemannSection`).

If `M` is compact and `P` is a Banach manifold of `C^k` almost complex structures, `k` finite, with
a global Cayley chart, then the family over `P` whose value at `J` is `J` is jointly `C^k`. So the
universal section `(J, u) ↦ Du ∘ j - J_x(u) ∘ Du` is `C^k`
(`TauCeti.IsCayleySlice.contMDiffOn_cauchyRiemannSection`). This applies to the structures tamed by
a symplectic form (`TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_tames`), to those
compatible with it (`TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_compatible`), and to
those which also agree with a fixed structure on a set (`TauCeti.IsCayleySlice.restrict_fixedOn`).

The sections in two charts at `x` and `y` correspond: if the values of `u` lie in the overlap and
`τ` is the transition map, then the section in the chart at `y` of `τ ∘ u` is `dτ(u)` composed with
the section in the chart at `x` of `u`
(`TauCeti.ContMDiffAlmostComplexStructure.coeFn_cauchyRiemannSection_inChart_superposition`). In
particular its zeros do not depend on the chart
(`TauCeti.ContMDiffAlmostComplexStructure.cauchyRiemannSection_inChart_superposition_eq_zero_iff`).

The loss of regularity in this theory is therefore not in the section, for maps of class `W^{1,p}`,
but in the transition maps `u ↦ τ ∘ u`, which are `C^n` for `τ` of class `C^{n + 1}`
(`TauCeti.ContinuousW1p.contDiffAt_superposition`).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (the Cauchy–Riemann section and its linearization) and Section 3.2 (the universal section over
  the almost complex structures of finite regularity).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold TauCeti.EndomorphismField
  TauCeti.ContMDiffAlmostComplexStructure

namespace TauCeti

open ContinuousW1p WeakDerivStep
open ContinuousMap (closureToLp extendZero_of_mem)

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] {μ : Measure U} [μ.IsAddHaarMeasure] {Ω : Opens U}
  [CompactSpace (closure (Ω : Set U))] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### Two charts of the target -/

namespace ContMDiffAlmostComplexStructure

variable [CompleteSpace E] {n : ℕ∞} (J : ContMDiffAlmostComplexStructure I n M)

omit [I.Boundaryless] [CompleteSpace E] in
private theorem continuous_inChart_coordChange_comp {X : Type*} [TopologicalSpace X] {x y : M}
    {g : X → E} (hg : Continuous g)
    (h : ∀ t, g t ∈ ((extChartAt I x).symm ≫ extChartAt I y).source) :
    Continuous fun t ↦ J.inChart y ((extChartAt I y ∘ (extChartAt I x).symm) (g t)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by exact_mod_cast le_top)
  exact J.continuous_inChart_comp
    ((contDiffOn_ext_coord_change (n := 1) y x).continuousOn.comp_continuous hg h)
    fun t ↦ (extChartAt I y).map_source (h t).2

/-- **The Cauchy–Riemann sections in two charts.** If the values of `u` lie in the domain of the
transition map `τ` from the chart at `x` to the chart at `y`, then the section in the chart at `y`
of `τ ∘ u` is `dτ(u)` composed with the section in the chart at `x` of `u`. -/
theorem coeFn_cauchyRiemannSection_inChart_superposition (j : U →L[ℝ] U) {x y : M}
    {u : ContinuousW1p μ Ω p E}
    (hu : ∀ z, prev _ u z ∈ ((extChartAt I x).symm ≫ extChartAt I y).source) :
    cauchyRiemannSection j (J.inChart y)
        (superposition (extChartAt I y ∘ (extChartAt I x).symm) u)
      =ᵐ[μ.restrict (Ω : Set U)] fun z ↦
        (fderiv ℝ (extChartAt I y ∘ (extChartAt I x).symm) ((prev _ u).extendZero z)).comp
          (cauchyRiemannSection j (J.inChart x) u z) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by exact_mod_cast le_top)
  have hτ (z) := contDiffAt_ext_coord_change (n := 1) y x (hu z)
  refine coeFn_cauchyRiemannSection_superposition j hτ
    (J.continuous_inChart_comp (prev _ u).continuous fun z ↦ (hu z).1)
    (J.continuous_inChart_coordChange_comp (prev _ u).continuous hu)
    fun z ↦ (J.fderiv_extChartAt_comp_extChartAt_symm_comp_inChart (hu z)).symm

/-- **The zeros of the Cauchy–Riemann section do not depend on the chart** of the target. -/
theorem cauchyRiemannSection_inChart_superposition_eq_zero_iff (j : U →L[ℝ] U) {x y : M}
    {u : ContinuousW1p μ Ω p E}
    (hu : ∀ z, prev _ u z ∈ ((extChartAt I x).symm ≫ extChartAt I y).source) :
    cauchyRiemannSection j (J.inChart y)
        (superposition (extChartAt I y ∘ (extChartAt I x).symm) u) = 0 ↔
      cauchyRiemannSection j (J.inChart x) u = 0 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by exact_mod_cast le_top)
  have hτ (z) := contDiffAt_ext_coord_change (n := 1) y x (hu z)
  refine cauchyRiemannSection_superposition_eq_zero_iff j hτ
    (J.continuous_inChart_comp (prev _ u).continuous fun z ↦ (hu z).1)
    (J.continuous_inChart_coordChange_comp (prev _ u).continuous hu)
    (fun z ↦ (J.fderiv_extChartAt_comp_extChartAt_symm_comp_inChart (hu z)).symm) fun z ↦ ?_
  -- The derivative of the transition map is the tangent coordinate change, which is invertible.
  have hz := hu z
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hz
  rw [← (extChartAt I x).right_inv hz.1, fderiv_extChartAt_comp_extChartAt_symm]
  exact Function.LeftInverse.injective
    (tangentCoordChange_tangentCoordChange ((extChartAt I x).map_target hz.1) hz.2)

end ContMDiffAlmostComplexStructure

/-! ### Families of almost complex structures -/

namespace ContMDiffAlmostComplexStructureFamily

variable [CompleteSpace E] {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless] [TopologicalSpace P]
  [ChartedSpace HP P] {n : ℕ∞} [IsManifold IP n P]

/-- **The Cauchy–Riemann section of a jointly `C^n` family of almost complex structures is `C^n`**
in the parameter and the map together, in every chart of the target. The parameter space may be a
boundaryless manifold of infinite dimension. -/
theorem contMDiffOn_cauchyRiemannSection (J : ContMDiffAlmostComplexStructureFamily I M IP P n)
    (j : U →L[ℝ] U) (x : M) :
    ContMDiffOn (IP.prod 𝓘(ℝ, ContinuousW1p μ Ω p E))
      𝓘(ℝ, Lp (U →L[ℝ] E) p (μ.restrict (Ω : Set U))) n
      (fun q : P × ContinuousW1p μ Ω p E ↦
        cauchyRiemannSection j ((J.freeze q.1).inChart x) q.2)
      (univ ×ˢ mapsToSet (extChartAt I x).target) := by
  rintro ⟨a, u⟩ ⟨-, hu⟩
  -- In the chart of `P` at `a` the family is a `C^n` map on an open subset of a normed space.
  have hopen : IsOpen (extChartAt (IP.prod I) (a, x)).target := isOpen_extChartAt_target _
  have hsec : ContDiffAt ℝ n (fun q : EP × ContinuousW1p μ Ω p E ↦
      cauchyRiemannSection j (fun y ↦ J.inChart (a, x) (q.1, y)) q.2) (extChartAt IP a a, u) :=
    contDiffAt_cauchyRiemannSection n j fun z ↦
      (J.contDiffOn_inChart (a, x)).contDiffAt <| hopen.mem_nhds <| by
        rw [extChartAt_prod_target]
        exact ⟨mem_extChartAt_target a, mem_mapsToSet.1 hu z⟩
  have hchart : ContMDiffAt (IP.prod 𝓘(ℝ, ContinuousW1p μ Ω p E))
      𝓘(ℝ, EP × ContinuousW1p μ Ω p E) n
      (fun q : P × ContinuousW1p μ Ω p E ↦ (extChartAt IP a q.1, q.2)) (a, u) :=
    (contMDiffAt_extChartAt.comp (a, u) contMDiffAt_fst).prodMk_space contMDiffAt_snd
  refine ((hsec.contMDiffAt.comp (a, u) hchart).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(continuous_fst.tendsto (a, u)).eventually
    ((chartAt HP a).open_source.mem_nhds (mem_chart_source HP a))] with q hq
  have h : (fun y ↦ J.inChart (a, x) (extChartAt IP a q.1, y)) = (J.freeze q.1).inChart x :=
    funext fun y ↦ J.inChart_extChartAt_mk (a, x) hq y
  simp only [Function.comp_apply, h]

end ContMDiffAlmostComplexStructureFamily

/-! ### Manifolds of almost complex structures -/

variable [FiniteDimensional ℝ E] [CompactSpace M] {k : ℕ}
  {A₀ : EndomorphismField I (k : ℕ∞) M} {W : Submodule ℝ (EndomorphismField I (k : ℕ∞) M)}
  {Q : ContMDiffAlmostComplexStructure I (k : ℕ∞) M → Prop}

/-- **The universal Cauchy–Riemann section is `C^k`** on the product of a Banach manifold of `C^k`
almost complex structures, `k` finite, with the elements of `W^{1,p} ∩ C⁰` with values in a chart of
the target. -/
theorem IsCayleySlice.contMDiffOn_cauchyRiemannSection
    (h : IsCayleySlice A₀ W fun J : {J // Q J} ↦ J.val.toEndomorphism) (j : U →L[ℝ] U) (x : M) :
    letI := h.chartedSpace
    ContMDiffOn (𝓘(ℝ, W).prod 𝓘(ℝ, ContinuousW1p μ Ω p E))
      𝓘(ℝ, Lp (U →L[ℝ] E) p (μ.restrict (Ω : Set U))) k
      (fun q : {J // Q J} × ContinuousW1p μ Ω p E ↦
        cauchyRiemannSection j (q.1.val.inChart x) q.2)
      (univ ×ˢ mapsToSet (extChartAt I x).target) := by
  let _ := h.chartedSpace
  have := h.isManifold
  have : IsManifold 𝓘(ℝ, W) ((k : ℕ∞) : ℕ∞ω) {J // Q J} := .of_le (n := ω) le_top
  have key := h.tautologicalFamily.contMDiffOn_cauchyRiemannSection (μ := μ) (Ω := Ω) (p := p) j x
  simp only [h.freeze_tautologicalFamily] at key
  exact key.of_le (by simp)

end TauCeti
