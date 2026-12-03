/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CutoffReading
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# Pseudodifferential operators between bundles on the `W^{k,p}` sections

Let `M` be a compact manifold modelled on `ℝⁿ`, `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres `V` and `W`, and `A`, `B` finite bundle atlases of `E` and
`F`. The Sobolev spaces `W^{k,p}(E)` and `W^{l,p}(F)` of `TauCeti.SobolevSection` consist of the
sections whose real coordinates in the charts of the atlas have weak derivatives through order `k`,
respectively `l`, in `Lᵖ`. This file shows that a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`) acts on
these spaces, losing `m` orders, for `1 < p < ∞`:

* `TauCeti.exists_norm_ofContMDiffSection_le_of_mem_sectionClassicalPseudodifferentialOperators`:
  for natural numbers `k`, `l` with `l + m ≤ k` there is a constant `C` such that every smooth
  section `u` of `E` satisfies `‖P u‖_{W^{l,p}(F)} ≤ C ‖u‖_{W^{k,p}(E)}`;
* `TauCeti.sobolevSectionExtension`: the resulting bounded operator
  `W^{k,p}(E) → W^{l,p}(F)`, the extension of `P` by continuity from the smooth sections, which are
  dense in `W^{k,p}(E)` (`TauCeti.SobolevSection.denseRange_ofContMDiffSection_comp_ofLE`). It
  agrees with `P` on smooth sections (`TauCeti.sobolevSectionExtension_ofContMDiffSection`) and is
  the only continuous linear map doing so (`TauCeti.eq_sobolevSectionExtension`).

## The argument

The pseudodifferential operator `P` loses `m` orders in the norms of `H^{s,p}` read through cutoffs
in charts
(`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`, in
the namespace `TauCeti`).
Read in the charts of the atlases, with cutoffs adapted to them
(`TauCeti.FiniteBundleAtlas.exists_sum_cutoffPullback_eq_one_and_tsupport_subset_image` and
`TauCeti.FiniteBundleAtlas.exists_eq_one_image_and_eq_one_dom`), these norms at integer orders are
comparable on smooth sections with the `W^{k,p}` norms
(`TauCeti.SobolevSection.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_ofContMDiffSection` and
`TauCeti.SobolevSection.exists_norm_ofContMDiffSection_le_sum_norm_toBesselPotentialSpaceCLM`):

`‖P u‖_{W^{l,p}} ≲ ‖P u‖_{H^{l,p}} ≲ ‖u‖_{H^{l + m,p}} ≤ ‖u‖_{H^{k,p}} ≲ ‖u‖_{W^{k,p}}`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` estimates of pseudodifferential operators).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, §7.2 (function spaces on
  manifolds, defined through charts and a partition of unity).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ENNReal Manifold ContDiff Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **Pseudodifferential operators between bundles are bounded on the `W^{k,p}` sections.** Let
`P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` and `1 < p < ∞`. For
natural numbers `k` and `l` with `l + m ≤ k` there is a constant `C` such that every smooth section
`u` of `E` satisfies `‖P u‖_{W^{l,p}(F)} ≤ C ‖u‖_{W^{k,p}(E)}`, for the Sobolev spaces of the finite
bundle atlases `A` of `E` and `B` of `F`. -/
theorem exists_norm_ofContMDiffSection_le_of_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (hkl : l + m ≤ k) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SobolevSection.ofContMDiffSection B volume p l
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out (P u))‖ ≤
        C * ‖SobolevSection.ofContMDiffSection A volume p k
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)‖ := by
  -- Readings of sections of `F` in the charts of `B`, equal to the chart coordinates on the chart
  -- images, bound the `W^{l,p}` norm.
  obtain ⟨φ, χ, hφ, hχ, hχ1⟩ := B.exists_eq_one_image_and_eq_one_dom
  obtain ⟨C₁, hC₁⟩ :=
    SobolevSection.exists_norm_ofContMDiffSection_le_sum_norm_toBesselPotentialSpaceCLM
      B hp hp_top l φ hφ χ hχ hχ1 (Module.finBasis ℂ W)
  -- Readings of sections of `E` through a partition subordinate to `A` are bounded by the
  -- `W^{k,p}` norm.
  obtain ⟨ψ, ρ, hψ, hψ1, hρ, hρψ⟩ := A.exists_sum_cutoffPullback_eq_one_and_tsupport_subset_image
  obtain ⟨C₃, hC₃⟩ :=
    SobolevSection.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_ofContMDiffSection
      A hp hp_top k ψ hψ ρ hρ hρψ fun j ↦ ((Module.finBasis ℂ V).coord j).toContinuousLinearMap
  -- `P` loses `m` orders between these readings.
  obtain ⟨C₂, hC₂⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
      (fun i ↦ IsManifold.chart_mem_maximalAtlas (B.center i)) φ (fun i ↦ B.triv i) χ hχ
      (fun j ↦ ((Module.finBasis ℂ W).coord j).toContinuousLinearMap)
      (fun i ↦ IsManifold.chart_mem_maximalAtlas (A.center i)) ψ hψ1 (fun i ↦ A.triv i) ρ hρ hρψ
      (Module.finBasis ℂ V) hp hp_top (l + m)
  rw [add_sub_cancel_right] at hC₂
  refine ⟨max C₁ 0 * (max C₂ 0 * max C₃ 0), fun u ↦ ?_⟩
  -- The source readings in `H^{l + m,p}` are bounded by those in `H^{k,p}`.
  have hY : ∑ i, ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM ((l : ℝ) + m) p
      ((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (ψ i)
        ((A.triv i).cutoffFrameCoeff (ρ i) (hρ i)
          ((Module.finBasis ℂ V).coord j).toContinuousLinearMap u))‖ ≤
      ∑ i, ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) p
      ((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (ψ i)
        ((A.triv i).cutoffFrameCoeff (ρ i) (hρ i)
          ((Module.finBasis ℂ V).coord j).toContinuousLinearMap u))‖ :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hkl]
      exact BesselPotentialSpace.norm_inclusion_apply_le hkl _
  refine ((hC₁ (P u)).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
    (by positivity))).trans ?_
  rw [mul_assoc (max C₁ 0)]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
  refine ((hC₂ u).trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hY.trans ((hC₃ u).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))) (le_max_right _ _)

variable (P) in
/-- The Sobolev class in `W^{l,p}(F)` of `P u`, as a real-linear map of the smooth section `u`. -/
private def ofContMDiffSectionComp (l : ℕ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℝ] SobolevSection B volume p l where
  toFun u := SobolevSection.ofContMDiffSection B volume p l
    (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out (P u))
  map_add' u v := by rw [map_add, map_add, map_add]
  map_smul' c u := by
    -- Real multiples of sections are multiples by real complex numbers.
    have h : c • u = (c : ℂ) • u :=
      ContMDiffSection.ext fun x ↦ RCLike.real_smul_eq_coe_smul (K := ℂ) c (u x)
    have h' : (c : ℂ) • P u = c • P u :=
      ContMDiffSection.ext fun x ↦ (RCLike.real_smul_eq_coe_smul (K := ℂ) c (P u x)).symm
    rw [h, map_smul, h', map_smul, map_smul, RingHom.id_apply]

omit [T2Space M] [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem ofContMDiffSectionComp_apply (l : ℕ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ofContMDiffSectionComp B P (p := p) l u = SobolevSection.ofContMDiffSection B volume p l
      (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out (P u)) :=
  (rfl)

variable (P) in
/-- **The extension of a pseudodifferential operator to the `W^{k,p}` sections.** The continuous
linear map `W^{k,p}(E) → W^{l,p}(F)` extending `P` by continuity from the smooth sections. When `P`
is a classical pseudodifferential operator of order `m` with `l + m ≤ k` and `1 < p < ∞`, it agrees
with `P` on smooth sections (`TauCeti.sobolevSectionExtension_ofContMDiffSection`). -/
def sobolevSectionExtension (k l : ℕ) :
    SobolevSection A volume p k →L[ℝ] SobolevSection B volume p l :=
  (ofContMDiffSectionComp B P l).extendOfNorm
    ((SobolevSection.ofContMDiffSection A volume p k).comp
      (ContMDiffSection.ofLE (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (V := E) ENat.LEInfty.out))

/-- The bound of
`exists_norm_ofContMDiffSection_le_of_mem_sectionClassicalPseudodifferentialOperators` for the
linear maps whose extension is `TauCeti.sobolevSectionExtension`. -/
private theorem exists_norm_ofContMDiffSectionComp_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (hkl : l + m ≤ k) :
    ∃ C, ∀ u, ‖ofContMDiffSectionComp B P (p := p) l u‖ ≤
      C * ‖(SobolevSection.ofContMDiffSection A volume p k).comp
        (ContMDiffSection.ofLE (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (V := E)
          ENat.LEInfty.out) u‖ :=
  exists_norm_ofContMDiffSection_le_of_mem_sectionClassicalPseudodifferentialOperators A B hP hp
    hp_top hkl

omit [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)] [VectorBundle ℂ V E] in
/-- The smooth sections are dense in `W^{k,p}(E)`, stated for the map whose extension is
`TauCeti.sobolevSectionExtension`. -/
private theorem denseRange_ofContMDiffSection_comp_ofLE {k : ℕ} (hp_top : p ≠ ⊤) :
    DenseRange ((SobolevSection.ofContMDiffSection A volume p k).comp
      (ContMDiffSection.ofLE (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (V := E)
        ENat.LEInfty.out)) :=
  SobolevSection.denseRange_ofContMDiffSection_comp_ofLE A volume p k hp_top

/-- **The extension agrees with `P` on smooth sections.** For a classical pseudodifferential
operator `P` of order `m`, `l + m ≤ k` and `1 < p < ∞`, the extension `W^{k,p}(E) → W^{l,p}(F)`
sends the Sobolev class of a smooth section `u` to that of `P u`. -/
theorem sobolevSectionExtension_ofContMDiffSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (hkl : l + m ≤ k) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sobolevSectionExtension A B P k l (SobolevSection.ofContMDiffSection A volume p k
        (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)) =
      SobolevSection.ofContMDiffSection B volume p l
        (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out (P u)) := by
  have hb := exists_norm_ofContMDiffSectionComp_le A B hP hp hp_top hkl
  have hd := denseRange_ofContMDiffSection_comp_ofLE A (k := k) hp_top
  have h := LinearMap.extendOfNorm_eq hd hb u
  rw [LinearMap.comp_apply, ofContMDiffSectionComp_apply] at h
  exact h

/-- **Uniqueness of the extension.** For a classical pseudodifferential operator `P` of order `m`,
`l + m ≤ k` and `1 < p < ∞`, a continuous linear map `W^{k,p}(E) → W^{l,p}(F)` sending the Sobolev
class of every smooth section `u` to that of `P u` is the extension of `P`. -/
theorem eq_sobolevSectionExtension (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m ≤ k)
    (T : SobolevSection A volume p k →L[ℝ] SobolevSection B volume p l)
    (hT : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T (SobolevSection.ofContMDiffSection A volume p k
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)) =
        SobolevSection.ofContMDiffSection B volume p l
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out (P u))) :
    T = sobolevSectionExtension A B P k l := by
  obtain ⟨C, hC⟩ := exists_norm_ofContMDiffSectionComp_le A B hP hp hp_top hkl
  have hd := denseRange_ofContMDiffSection_comp_ofLE A (k := k) hp_top
  exact (LinearMap.extendOfNorm_unique hd C hC T (LinearMap.ext hT)).symm

end TauCeti
