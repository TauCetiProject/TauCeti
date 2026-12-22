/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CutoffReading
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Exponent
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Cutoff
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
* `TauCeti.sectionWkpExtension`: the resulting bounded operator
  `W^{k,p}(E) → W^{l,p}(F)`, the extension of `P` by continuity from the smooth sections, which are
  dense in `W^{k,p}(E)` (`TauCeti.SobolevSection.denseRange_ofContMDiffSection_comp_ofLE`). It
  agrees with `P` on smooth sections (`TauCeti.sectionWkpExtension_ofContMDiffSection`) and is
  the only continuous linear map doing so (`TauCeti.eq_sectionWkpExtension`).

By this uniqueness the extensions inherit the algebraic structure of the operators and are
compatible with the maps between the Sobolev spaces:

* `TauCeti.sectionWkpExtension_comp`, `TauCeti.sectionWkpExtension_id`,
  `TauCeti.sectionWkpExtension_sub`: the extension of `R ∘ P` is the composition of the
  extensions, that of the identity is the identity, and that of a difference is the difference;
* `TauCeti.lowerOrdersL_comp_sectionWkpExtension`, `TauCeti.sectionWkpExtension_comp_lowerOrdersL`:
  the extensions commute with forgetting derivatives, of the output or of the input;
* `TauCeti.ofExponentLEL_comp_sectionWkpExtension`: the extensions at the exponents `q ≤ p`
  commute with the inclusion `W^{k,p} ⊆ W^{k,q}`.

The composition and commutation statements also come applied to an element:
`TauCeti.sectionWkpExtension_comp_apply`, `TauCeti.lowerOrdersL_sectionWkpExtension_apply`,
`TauCeti.sectionWkpExtension_lowerOrdersL_apply` and
`TauCeti.ofExponentLEL_sectionWkpExtension_apply`.

These are the steps of the elliptic regularity theorems on the `W^{k,p}` scale, which read the
parametrix identity `u = Q_l (P_k u) - (Q ∘ P - 1)_k u` through these maps.

## The argument

The pseudodifferential operator `P` loses `m` orders in the norms of `H^{s,p}` read through cutoffs
in charts
(`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`, in
the namespace `TauCeti`).
Read in the charts of the atlases, with cutoffs adapted to them
(`TauCeti.FiniteBundleAtlas.exists_cutoffs` and `TauCeti.FiniteBundleAtlas.exists_cutoff_eq_one`),
these norms at integer orders are comparable on smooth sections with the `W^{k,p}` norms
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
  choose φ χ hφ hχ hχ1 using B.exists_cutoff_eq_one
  obtain ⟨C₁, hC₁⟩ :=
    SobolevSection.exists_norm_ofContMDiffSection_le_sum_norm_toBesselPotentialSpaceCLM
      B hp hp_top l φ hφ χ hχ hχ1 (Module.finBasis ℂ W)
  -- Readings of sections of `E` through a partition subordinate to `A` are bounded by the
  -- `W^{k,p}` norm.
  obtain ⟨ψ, ρ, hψ, hψ1, hρ, hρ1⟩ := A.exists_cutoffs
  have hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((A.chart i).symm y) = 1 :=
    fun i y hy ↦ hρ1 i _ (A.symm_mem_dom (hψ i hy))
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
  -- Chain `‖P u‖_{W^{l,p}} ≤ C₁ X ≤ C₁ C₂ Y ≤ C₁ C₂ Z ≤ C₁ C₂ C₃ ‖u‖_{W^{k,p}}` through the target
  -- readings `X`, the source readings `Y` in `H^{l + m,p}` and `Z` in `H^{k,p}`, with the
  -- constants made nonnegative.
  have hchain {a X Y Z w : ℝ} (hX : 0 ≤ X) (hY₀ : 0 ≤ Y) (hw : 0 ≤ w) (h₁ : a ≤ C₁ * X)
      (h₂ : X ≤ C₂ * Y) (h₃ : Y ≤ Z) (h₄ : Z ≤ C₃ * w) :
      a ≤ max C₁ 0 * (max C₂ 0 * max C₃ 0) * w :=
    calc a ≤ max C₁ 0 * X := h₁.trans (by gcongr; exact le_max_left _ _)
      _ ≤ max C₁ 0 * (max C₂ 0 * Y) := by gcongr; exact h₂.trans (by gcongr; exact le_max_left _ _)
      _ ≤ max C₁ 0 * (max C₂ 0 * Z) := by gcongr
      _ ≤ max C₁ 0 * (max C₂ 0 * (max C₃ 0 * w)) := by
          gcongr
          exact h₄.trans (by gcongr; exact le_max_left _ _)
      _ = max C₁ 0 * (max C₂ 0 * max C₃ 0) * w := by ring
  exact hchain (by positivity) (by positivity) (norm_nonneg _) (hC₁ (P u)) (hC₂ u) hY (hC₃ u)

variable (P) in
/-- **The extension of a pseudodifferential operator to the `W^{k,p}` sections.** The continuous
linear map `W^{k,p}(E) → W^{l,p}(F)` extending `P` by continuity from the smooth sections. When `P`
is a classical pseudodifferential operator of order `m` with `l + m ≤ k` and `1 < p < ∞`, it agrees
with `P` on smooth sections (`TauCeti.sectionWkpExtension_ofContMDiffSection`). -/
def sectionWkpExtension (k l : ℕ) :
    SobolevSection A volume p k →L[ℝ] SobolevSection B volume p l :=
  (((SobolevSection.ofContMDiffSection B volume p l).comp
      (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out)).comp (P.restrictScalars ℝ)).extendOfNorm
    ((SobolevSection.ofContMDiffSection A volume p k).comp
      (ContMDiffSection.ofLE (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (V := E) ENat.LEInfty.out))

/-- **The extension agrees with `P` on smooth sections.** For a classical pseudodifferential
operator `P` of order `m`, `l + m ≤ k` and `1 < p < ∞`, the extension `W^{k,p}(E) → W^{l,p}(F)`
sends the Sobolev class of a smooth section `u` to that of `P u`. -/
theorem sectionWkpExtension_ofContMDiffSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (hkl : l + m ≤ k) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionWkpExtension A B P k l (SobolevSection.ofContMDiffSection A volume p k
        (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)) =
      SobolevSection.ofContMDiffSection B volume p l
        (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out (P u)) := by
  have h := LinearMap.extendOfNorm_eq
      (f := ((SobolevSection.ofContMDiffSection B volume p l).comp
        (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out)).comp (P.restrictScalars ℝ))
    (SobolevSection.denseRange_ofContMDiffSection_comp_ofLE A volume p k hp_top)
    (exists_norm_ofContMDiffSection_le_of_mem_sectionClassicalPseudodifferentialOperators A B hP hp
      hp_top hkl) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply] at h
  exact h

/-- **Uniqueness of the extension.** For a classical pseudodifferential operator `P` of order `m`,
`l + m ≤ k` and `1 < p < ∞`, a continuous linear map `W^{k,p}(E) → W^{l,p}(F)` sending the Sobolev
class of every smooth section `u` to that of `P u` is the extension of `P`. -/
theorem eq_sectionWkpExtension (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m ≤ k)
    (T : SobolevSection A volume p k →L[ℝ] SobolevSection B volume p l)
    (hT : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T (SobolevSection.ofContMDiffSection A volume p k
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)) =
        SobolevSection.ofContMDiffSection B volume p l
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out (P u))) :
    T = sectionWkpExtension A B P k l := by
  obtain ⟨C, hC⟩ :=
    exists_norm_ofContMDiffSection_le_of_mem_sectionClassicalPseudodifferentialOperators A B hP hp
      hp_top hkl
  exact (LinearMap.extendOfNorm_unique
      (f := ((SobolevSection.ofContMDiffSection B volume p l).comp
        (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out)).comp (P.restrictScalars ℝ))
    (SobolevSection.denseRange_ofContMDiffSection_comp_ofLE A volume p k hp_top) C hC T
    (LinearMap.ext hT)).symm

/-! ### Compatibility of the extensions -/

section Compatibility

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  (C : FiniteBundleAtlas (CoordinateSpace n) M U G)

/-- **The extensions compose.** For classical pseudodifferential operators `P : Γ(E) → Γ(F)` and
`R : Γ(F) → Γ(G)` of orders `m` and `m'`, `1 < p < ∞` and natural numbers with `l + m ≤ k` and
`j + m' ≤ l`, the extension of `R ∘ P` to `W^{k,p}(E) → W^{j,p}(G)` is the composition of the
extensions `W^{k,p}(E) → W^{l,p}(F)` of `P` and `W^{l,p}(F) → W^{j,p}(G)` of `R`. -/
theorem sectionWkpExtension_comp
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯} {m' : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l j : ℕ} (hkl : l + m ≤ k) (hlj : j + m' ≤ l) :
    (sectionWkpExtension B C R l j (p := p)).comp (sectionWkpExtension A B P k l) =
      sectionWkpExtension A C (R ∘ₗ P) k j :=
  eq_sectionWkpExtension A C (comp_mem_sectionClassicalPseudodifferentialOperators hR hP) hp
    hp_top (by linarith) _ fun u ↦ by
      rw [ContinuousLinearMap.comp_apply,
        sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl,
        sectionWkpExtension_ofContMDiffSection B C hR hp hp_top hlj, LinearMap.comp_apply]

/-- **The extensions compose**, applied to an element: for `u ∈ W^{k,p}(E)`, the extension of `R`
applied to the extension of `P` applied to `u` is the extension of `R ∘ P` applied to `u`. -/
theorem sectionWkpExtension_comp_apply
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯} {m' : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l j : ℕ} (hkl : l + m ≤ k) (hlj : j + m' ≤ l) (u : SobolevSection A volume p k) :
    sectionWkpExtension B C R l j (sectionWkpExtension A B P k l u) =
      sectionWkpExtension A C (R ∘ₗ P) k j u :=
  DFunLike.congr_fun (sectionWkpExtension_comp A B C hR hP hp hp_top hkl hlj) u

/-- **The extension of the identity is the identity.** For `1 < p < ∞`, the extension of the
identity of `Γ(E)` to `W^{k,p}(E) → W^{k,p}(E)` is the identity. -/
@[simp]
theorem sectionWkpExtension_id (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) :
    sectionWkpExtension A A LinearMap.id k k (p := p) = ContinuousLinearMap.id ℝ _ :=
  (eq_sectionWkpExtension A A id_mem_sectionClassicalPseudodifferentialOperators hp hp_top
    (by simp) _ fun _ ↦ rfl).symm

/-- **The extension of a difference is the difference of the extensions.** For classical
pseudodifferential operators `P` and `P'` of order `m`, `1 < p < ∞` and `l + m ≤ k`, the extension
of `P - P'` to `W^{k,p}(E) → W^{l,p}(F)` is the difference of the extensions of `P` and `P'`. -/
theorem sectionWkpExtension_sub
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (hkl : l + m ≤ k) :
    sectionWkpExtension A B (P - P') k l (p := p) =
      sectionWkpExtension A B P k l - sectionWkpExtension A B P' k l :=
  (eq_sectionWkpExtension A B (sub_mem hP hP') hp hp_top hkl _ fun u ↦ by
    rw [sub_apply, sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl,
      sectionWkpExtension_ofContMDiffSection A B hP' hp hp_top hkl, LinearMap.sub_apply, map_sub,
      map_sub]).symm

end Compatibility

/-- **The extensions commute with forgetting derivatives of the output.** For a classical
pseudodifferential operator `P` of order `m`, `1 < p < ∞` and `l + d + m ≤ k`, forgetting the `d`
highest derivatives of the extension `W^{k,p}(E) → W^{l+d,p}(F)` of `P` gives its extension
`W^{k,p}(E) → W^{l,p}(F)`. -/
theorem lowerOrdersL_comp_sectionWkpExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (d : ℕ) (hkl : ((l + d : ℕ) : ℝ) + m ≤ k) :
    (B.sectionChartData.lowerOrdersL volume p l d).comp (sectionWkpExtension A B P k (l + d)) =
      sectionWkpExtension A B P k l :=
  eq_sectionWkpExtension A B hP hp hp_top (by push_cast at hkl; linarith) _ fun u ↦ by
    rw [ContinuousLinearMap.comp_apply,
      sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl]
    simp only [ContMDiffSection.ofLE_eq_mk, SobolevSection.lowerOrdersL_ofContMDiffSection,
      ContMDiffSection.coeFn_mk]

/-- **The extensions commute with forgetting derivatives of the output**, applied to an element:
for `u ∈ W^{k,p}(E)`, forgetting the `d` highest derivatives of the extension
`W^{k,p}(E) → W^{l+d,p}(F)` of `P` applied to `u` gives the extension `W^{k,p}(E) → W^{l,p}(F)`
applied to `u`. -/
theorem lowerOrdersL_sectionWkpExtension_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (d : ℕ) (hkl : ((l + d : ℕ) : ℝ) + m ≤ k) (u : SobolevSection A volume p k) :
    B.sectionChartData.lowerOrdersL volume p l d (sectionWkpExtension A B P k (l + d) u) =
      sectionWkpExtension A B P k l u :=
  DFunLike.congr_fun (lowerOrdersL_comp_sectionWkpExtension A B hP hp hp_top d hkl) u

/-- **The extensions commute with forgetting derivatives of the input.** For a classical
pseudodifferential operator `P` of order `m`, `1 < p < ∞` and `l + m ≤ k`, the extension
`W^{k,p}(E) → W^{l,p}(F)` of `P` applied after forgetting the `d` highest derivatives of an element
of `W^{k+d,p}(E)` is the extension `W^{k+d,p}(E) → W^{l,p}(F)` of `P`. -/
theorem sectionWkpExtension_comp_lowerOrdersL
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (d : ℕ) (hkl : l + m ≤ k) :
    (sectionWkpExtension A B P k l).comp (A.sectionChartData.lowerOrdersL volume p k d) =
      sectionWkpExtension A B P (k + d) l :=
  eq_sectionWkpExtension A B hP hp hp_top (by push_cast; linarith) _ fun u ↦ by
    have h := sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl u
    simp only [ContMDiffSection.ofLE_eq_mk] at h ⊢
    rw [ContinuousLinearMap.comp_apply, SobolevSection.lowerOrdersL_ofContMDiffSection]
    simpa only [ContMDiffSection.coeFn_mk] using h

/-- **The extensions commute with forgetting derivatives of the input**, applied to an element:
for `u ∈ W^{k+d,p}(E)`, the extension `W^{k,p}(E) → W^{l,p}(F)` of `P` applied to `u` with its `d`
highest derivatives forgotten is the extension `W^{k+d,p}(E) → W^{l,p}(F)` applied to `u`. -/
theorem sectionWkpExtension_lowerOrdersL_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (d : ℕ) (hkl : l + m ≤ k) (u : SobolevSection A volume p (k + d)) :
    sectionWkpExtension A B P k l (A.sectionChartData.lowerOrdersL volume p k d u) =
      sectionWkpExtension A B P (k + d) l u :=
  DFunLike.congr_fun (sectionWkpExtension_comp_lowerOrdersL A B hP hp hp_top d hkl) u

/-- **The extensions commute with lowering the exponent.** For a classical pseudodifferential
operator `P` of order `m`, `1 < q ≤ p < ∞` and `l + m ≤ k`, lowering the exponent from `p` to `q`
after the extension `W^{k,p}(E) → W^{l,p}(F)` of `P` gives its extension
`W^{k,q}(E) → W^{l,q}(F)` after lowering the exponent. -/
theorem ofExponentLEL_comp_sectionWkpExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hp_top : p ≠ ⊤) (hqp : q ≤ p) {k l : ℕ} (hkl : l + m ≤ k) :
    (B.sectionChartData.ofExponentLEL volume l hqp).comp (sectionWkpExtension A B P k l) =
      (sectionWkpExtension A B P k l).comp (A.sectionChartData.ofExponentLEL volume k hqp) := by
  have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top hp_top hqp
  refine DFunLike.coe_injective <|
    (SobolevSection.denseRange_ofContMDiffSection_comp_ofLE A volume p k hp_top).equalizer
      (by fun_prop) (by fun_prop) (funext fun u ↦ ?_)
  simp only [Function.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionWkpExtension_ofContMDiffSection A B hP (hq.trans_le hqp) hp_top hkl,
    SobolevSection.ofExponentLEL_ofContMDiffSection,
    sectionWkpExtension_ofContMDiffSection A B hP hq hq_top hkl]

/-- **The extensions commute with lowering the exponent**, applied to an element: for
`u ∈ W^{k,p}(E)` and `1 < q ≤ p < ∞`, the extension `W^{k,p}(E) → W^{l,p}(F)` of `P` applied to `u`
and read in `W^{l,q}(F)` is the extension `W^{k,q}(E) → W^{l,q}(F)` applied to `u` read in
`W^{k,q}(E)`. -/
theorem ofExponentLEL_sectionWkpExtension_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hp_top : p ≠ ⊤) (hqp : q ≤ p) {k l : ℕ} (hkl : l + m ≤ k)
    (u : SobolevSection A volume p k) :
    B.sectionChartData.ofExponentLEL volume l hqp (sectionWkpExtension A B P k l u) =
      sectionWkpExtension A B P k l (A.sectionChartData.ofExponentLEL volume k hqp u) :=
  DFunLike.congr_fun (ofExponentLEL_comp_sectionWkpExtension A B hP hq hp_top hqp hkl) u

end TauCeti
