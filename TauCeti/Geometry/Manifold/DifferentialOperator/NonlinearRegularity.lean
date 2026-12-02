/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.LocalRegularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.Embedding
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection

/-!
# Smoothness of solutions of quadratic elliptic equations on four-manifolds

Let `M` be a manifold without boundary of dimension four, `W` and `W₂` smooth vector bundles over
`M`, `D : Γ(W) → Γ(W₂)` a differential operator of order `r ≥ 1` and `Q : W × W → W₂` a smooth
fibrewise bilinear map. The operator `D` acts on distributional sections of `W` through its formal
transpose, a differential operator `P : Γ(W₂ →L |Λ|) → Γ(W →L |Λ|)` between the dual-density
bundles on which the distributional sections act: `D T = T ∘ P`
(`TauCeti.BundleTest.localOperatorDualCLM`). This file proves that every solution `f` of the
quadratic equation

`D f = Q (f, f)`

with `f ∈ W^{1,3}` is smooth wherever `D` is elliptic
(`TauCeti.BundleDistribution.notMem_singularSupport_ofSection_of_localOperatorDualCLM_eq`). Here
`f` is a locally integrable section, the equation is imposed in the sense of distributions,
`localOperatorDualCLM P (ofSection f) = ofSection (y ↦ Q y (f y) (f y))`, and `f ∈ W^{1,3}` means
that the distributional section of `f` is `H^{1,3}` near every point of the open set considered
(`TauCeti.BundleTest.IsLocallyMemSobolevAt`). On a compact manifold this is membership in the
Bessel-potential space `H^{1,3}(M, W)` of a square chart partition
(`TauCeti.SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt`), which is
`W^{1,3}(M, W)` since the order is an integer. If `D` is elliptic everywhere, then near every
point `f` is the distributional section of a smooth section
(`TauCeti.BundleDistribution.singularSupport_ofSection_eq_empty_of_localOperatorDualCLM_eq`,
`TauCeti.BundleDistribution.notMem_singularSupport_iff_exists_notMem_dsupport_sub_ofSection`).

The exponent `3` is below the dimension, so `W^{1,3}` is not an algebra and `Q (f, f)` is a priori
only in `L^{3/2}`. The bootstrap uses the exponents `3 → 12 → 6`:

* the Sobolev embedding `H^{1,3} ⊆ L^{12}` (`1 / 12 = 1 / 3 - 1 / 4`) and Hölder's inequality
  (`1 / 6 = 1 / 12 + 1 / 12`) put `Q (f, f)` in `L^6` near every point
  (`TauCeti.BundleTest.IsLocallyMemSobolevAt.of_add_of_inv_eq`,
  `TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_zero`);
* elliptic regularity on `H^{s,6}`
  (`TauCeti.IsSectionEllipticAt.isLocallyMemSobolevAt_of_localOperatorDualCLM`) then puts `f` in
  `H^{r,6} ⊆ H^{1,6}` near every point;
* since `6 > 4`, `H^{k,6}` is closed under bilinear products for `k ≥ 1`
  (`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin`), so `f ∈ H^{k,6}` puts
  `Q (f, f)` in `H^{k,6}`, and elliptic regularity returns `f ∈ H^{k + r,6}`;
* `H^{k,6}` near a point gives `H^{k,2} = H^k` near it
  (`TauCeti.BundleTest.IsLocallyMemSobolevAt.of_le_exponent`), and a distributional section which
  is `H^k` near every point of a neighbourhood of `x` for every `k` is smooth near `x`
  (`TauCeti.BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt`).

The Euclidean model of this argument, for a pseudodifferential operator on `ℝ⁴`, is
`TauCeti.Symbol.IsEllipticAbove.exists_contDiff_ae_eq_smul_of_eq_bilin`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture II, (5.1)–(5.8) (the bootstrap for nonlinear elliptic equations).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.12 (the Sobolev exponents).
-/

public section

noncomputable section

open Set Filter Bundle Module
open scoped ENNReal NNReal Manifold ContDiff Topology CompactConvergenceCLM

namespace TauCeti.BundleDistribution

open BundleTest

local instance : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((6 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((12 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace 4) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace 4)]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [TopologicalSpace (TotalSpace G₂ W₂)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂]
  [ContMDiffVectorBundle ∞ G₂ W₂ 𝓘(ℝ, CoordinateSpace 4)]
  [∀ x, IsTopologicalAddGroup (W₂ x)] [∀ x, ContinuousSMul ℝ (W₂ x)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G₂ →L[ℝ] ℝ,
      fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 4) M x⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G →L[ℝ] ℝ,
      fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 4) M x⟯} {r : ℕ}

/-- **The quadratic term of a `W^{1,3}` section is `L^6`.** In dimension four, if the
distributional section of `f` is `H^{1,3}` near `x`, then that of `y ↦ Q y (f y) (f y)` is `L^6`
near `x`: `H^{1,3} ⊆ L^{12}` and `1 / 6 = 1 / 12 + 1 / 12`. -/
private theorem isLocallyMemSobolevAt_zero_six_ofSection_bilin
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G →L[ℝ] G →L[ℝ] G₂,
      fun x ↦ W x →L[ℝ] W x →L[ℝ] W₂ x⟯)
    {f : (x : M) → W x} (hf : LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace 4) G f) {x : M}
    (hfx : IsLocallyMemSobolevAt 1 (3 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) x) :
    IsLocallyMemSobolevAt 0 (6 : ℝ≥0)
      (ofSection 𝓘(ℝ, CoordinateSpace 4) G₂ fun y ↦ Q y (f y) (f y)) x := by
  have h₁₂ : ((12 : ℝ≥0)⁻¹ + 12⁻¹ : ℝ≥0) = 6⁻¹ := by norm_num
  have : ENNReal.HolderTriple ((12 : ℝ≥0) : ℝ≥0∞) ((12 : ℝ≥0) : ℝ≥0∞) ((6 : ℝ≥0) : ℝ≥0∞) :=
    ⟨by exact_mod_cast h₁₂⟩
  have h12 : IsLocallyMemSobolevAt 0 (12 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) x :=
    IsLocallyMemSobolevAt.of_add_of_inv_eq (p := 3) one_pos (by norm_num)
      (by simp only [finrank_euclideanSpace_fin]; norm_num) (by rwa [zero_add])
  exact isLocallyMemSobolevAt_ofSection_bilin_zero (by norm_num) ENNReal.coe_ne_top
    ENNReal.coe_ne_top Q hf hf h12 h12

/-- **The bootstrap.** Let `D`, of order `r ≥ 1`, act through its formal transpose `P`, elliptic at
every point of `U`, and let `f` be a locally integrable solution of `D f = Q (f, f)` which is
`H^{1,3}` near every point of `U`. Then `f` is `H^{k + 1,6}` near every point of `U`, for every
`k`. -/
private theorem isLocallyMemSobolevAt_six_of_localOperatorDualCLM_eq (hr : r ≠ 0)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 4), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G₂ →L[ℝ] ℝ,
        fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 4) M x⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G →L[ℝ] ℝ,
        fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 4) M x⟯ r)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G →L[ℝ] G →L[ℝ] G₂,
      fun x ↦ W x →L[ℝ] W x →L[ℝ] W₂ x⟯)
    {f : (x : M) → W x} (hf : LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace 4) G f)
    (heq : localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) =
      ofSection 𝓘(ℝ, CoordinateSpace 4) G₂ fun y ↦ Q y (f y) (f y))
    {U : Set M} (hσ : ∀ x ∈ U, IsSectionEllipticAt ⟨P, hP⟩ x)
    (hf13 : ∀ x ∈ U, IsLocallyMemSobolevAt 1 (3 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) x)
    (k : ℕ) {x : M} (hx : x ∈ U) :
    IsLocallyMemSobolevAt (k + 1 : ℕ) (6 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) x := by
  -- Elliptic regularity: `f` is `H^{s + 1,6}` wherever `Q (f, f) = D f` is `H^{s,6}`.
  have hreg {y : M} (hy : y ∈ U) {s : ℝ} (h : IsLocallyMemSobolevAt s (6 : ℝ≥0)
      (ofSection 𝓘(ℝ, CoordinateSpace 4) G₂ fun y ↦ Q y (f y) (f y)) y) :
      IsLocallyMemSobolevAt (s + 1) (6 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) y :=
    ((hσ y hy).isLocallyMemSobolevAt_of_localOperatorDualCLM (by norm_num) ENNReal.coe_ne_top hP
      (by rwa [heq])).of_le (by gcongr; exact_mod_cast Nat.one_le_iff_ne_zero.2 hr)
  induction k generalizing x with
  | zero => simpa using hreg hx (isLocallyMemSobolevAt_zero_six_ofSection_bilin Q hf (hf13 x hx))
  | succ k ih =>
    have h := hreg hx (isLocallyMemSobolevAt_ofSection_bilin (by norm_num)
      (by simp only [finrank_euclideanSpace_fin]; push_cast; linarith [k.cast_nonneg (α := ℝ)])
      Q hf hf (ih hx) (ih hx))
    push_cast at h ⊢
    exact h

/-- **Solutions of quadratic elliptic equations on four-manifolds are smooth.** Let `M` have
dimension four, let `D : Γ(W) → Γ(W₂)` be a differential operator of order `r ≥ 1` acting on
distributional sections through its formal transpose `P`, so that `D T = T ∘ P`, and let `Q` be a
smooth fibrewise bilinear map `W × W → W₂`. Let `f` be a locally integrable section of `W` with
`D f = Q (f, f)` in the sense of distributions. If, on an open set `U`, the operator `P` is elliptic
and `f` is `W^{1,3}` (its distributional section is `H^{1,3}` near every point of `U`), then `f`
is smooth on `U`: no point of `U` lies in the singular support of its distributional section. -/
theorem notMem_singularSupport_ofSection_of_localOperatorDualCLM_eq (hr : r ≠ 0)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 4), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G₂ →L[ℝ] ℝ,
        fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 4) M x⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G →L[ℝ] ℝ,
        fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 4) M x⟯ r)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G →L[ℝ] G →L[ℝ] G₂,
      fun x ↦ W x →L[ℝ] W x →L[ℝ] W₂ x⟯)
    {f : (x : M) → W x} (hf : LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace 4) G f)
    (heq : localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) =
      ofSection 𝓘(ℝ, CoordinateSpace 4) G₂ fun y ↦ Q y (f y) (f y))
    {U : Set M} (hU : IsOpen U) (hσ : ∀ x ∈ U, IsSectionEllipticAt ⟨P, hP⟩ x)
    (hf13 : ∀ x ∈ U, IsLocallyMemSobolevAt 1 (3 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) x)
    {x : M} (hx : x ∈ U) :
    x ∉ singularSupport 𝓘(ℝ, CoordinateSpace 4) (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) := by
  rw [notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt]
  filter_upwards [hU.mem_nhds hx] with y hy s
  -- `H^{⌈s⌉ + 1,6}` near `y` gives `H^{⌈s⌉ + 1,2}` near `y`, hence `H^s`.
  have h := (isLocallyMemSobolevAt_six_of_localOperatorDualCLM_eq hr hP Q hf heq hσ hf13 ⌈s⌉₊
    hy).of_le_exponent (q := 2) (by norm_num) ENNReal.coe_ne_top (by norm_num)
  refine (isLocallyMemSobolevAt_two_iff.1 h).mono ?_
  push_cast
  linarith [Nat.le_ceil s]

/-- **Solutions of quadratic elliptic equations on four-manifolds are smooth everywhere.** Let `M`
have dimension four, let `D : Γ(W) → Γ(W₂)` be an elliptic differential operator of order `r ≥ 1`
acting on distributional sections through its formal transpose `P`, and let `Q` be a smooth
fibrewise bilinear map `W × W → W₂`. Every locally integrable `W^{1,3}` solution `f` of
`D f = Q (f, f)` is smooth: the singular support of its distributional section is empty, so that
near every point it is the distributional section of a smooth section
(`TauCeti.BundleDistribution.notMem_singularSupport_iff_exists_notMem_dsupport_sub_ofSection`). -/
theorem singularSupport_ofSection_eq_empty_of_localOperatorDualCLM_eq (hr : r ≠ 0)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 4), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G₂ →L[ℝ] ℝ,
        fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 4) M x⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G →L[ℝ] ℝ,
        fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 4) M x⟯ r)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); G →L[ℝ] G →L[ℝ] G₂,
      fun x ↦ W x →L[ℝ] W x →L[ℝ] W₂ x⟯)
    {f : (x : M) → W x} (hf : LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace 4) G f)
    (heq : localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) =
      ofSection 𝓘(ℝ, CoordinateSpace 4) G₂ fun y ↦ Q y (f y) (f y))
    (hσ : IsSectionElliptic ⟨P, hP⟩)
    (hf13 : ∀ x, IsLocallyMemSobolevAt 1 (3 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) x) :
    singularSupport 𝓘(ℝ, CoordinateSpace 4) (ofSection 𝓘(ℝ, CoordinateSpace 4) G f) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x ↦ notMem_singularSupport_ofSection_of_localOperatorDualCLM_eq
    hr hP Q hf heq isOpen_univ (fun y _ ↦ isSectionElliptic_iff.1 hσ y) (fun y _ ↦ hf13 y)
    (mem_univ x)

end TauCeti.BundleDistribution
