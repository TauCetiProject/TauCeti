/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.Product
import TauCeti.Data.ENNReal.Holder
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.Embedding
import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection

/-!
# Regularity of solutions of quadratic elliptic systems on four-manifolds

Let `M` be a σ-compact manifold of dimension four without boundary, for instance a compact one,
let `E`, `F` be smooth complex vector bundles over `M` with finite-dimensional model fibres, let
`D : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `1`, for instance
an elliptic first-order differential operator, and let `Q : E × E → F` be a smooth fibrewise real
bilinear map, a smooth section of `Hom(E, Hom(E, F))`. This file proves that every solution `f` of
the quadratic equation

`D f = Q (f, f)`, where `Q (f, f) (x) = Q x (f x, f x)`,

which is locally `W^{1,3}`, is smooth. The section `f` is locally integrable, and the equation is
imposed in the sense of distributional sections: `D` acts on the distributional section of `f`
(`TauCeti.BundleDistribution.ofSection`) through its density transpose
(`ContinuousLinearMap.extendBundleDistributionCLM`), and the result is asked to be the
distributional section of `Q (f, f)`. The regularity of `f` is local `H^{s,p}` regularity of its
distributional section (`TauCeti.BundleTest.IsLocallyMemSobolevAt`); `H^{1,3}` is `W^{1,3}`.

* `isLocallyMemSobolevAt_ofSection_of_extendBundleDistributionCLM_eq_bilin` (in the namespace
  `TauCeti.IsSectionClassicalElliptic`): `f` is `H^{k,6}` near every point, for every natural
  number `k`;
* `TauCeti.IsSectionClassicalElliptic.exists_ofSection_eq_of_extendBundleDistributionCLM_eq_bilin`:
  `f` is a smooth section, in the sense that its distributional section is that of a smooth
  section `u` of `E`; so `f` agrees with `u` almost everywhere in every chart
  (`TauCeti.BundleDistribution.localRep_ae_eq_of_ofSection_eq`).

The exponent `3` is below the dimension, so `W^{1,3}` is not an algebra and `Q (f, f)` is a priori
only an `L^{3/2}` section. The equation is still subcritical (the critical space is `W^{1,2}`, which
lies in `L^4`), and the Sobolev embedding starts a bootstrap with the exponents `3 → 12 → 6`:

* the local Sobolev embedding `H^{1,3} ⊆ L^{12}` (`1 / 12 = 1 / 3 - 1 / 4`,
  `TauCeti.BundleTest.IsLocallyMemSobolevAt.of_add_of_inv_eq`) and Hölder's inequality
  (`1 / 6 = 1 / 12 + 1 / 12`,
  `TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_zero`) put `Q (f, f)` in
  `L^6` near every point;
* local elliptic regularity of distributional sections
  (`TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_of_extendBundleDistributionCLM`) then
  puts `f` in `H^{1,6}` near every point;
* since `6 > 4`, `H^{k,6}`, `k ≥ 1`, is closed under smooth fibrewise bilinear maps near every
  point (`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_bilin_of_one_le`), so
  `f ∈ H^{k,6}` puts `Q (f, f)` in `H^{k,6}`, and elliptic regularity puts `f` in `H^{k + 1,6}`;
* finally `H^{k,6} ⊆ H^{k,2} = H^k` near every point, for every `k`, so the distributional section
  of `f` has empty singular support
  (`TauCeti.BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt`), and it
  is the distributional section of a smooth section
  (`TauCeti.BundleDistribution.singularSupport_eq_empty_iff_exists_contMDiffSection`).

The same bootstrap for systems on open subsets of `ℝ⁴` is
`TauCeti.Symbol.IsEllipticAbove.exists_contDiff_ae_eq_smul_of_eq_bilin`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture II, (5.1)–(5.8) (the bootstrap for nonlinear elliptic equations).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.12 (the Sobolev exponents).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold ENNReal NNReal CompactConvergenceCLM

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest BundleDistribution

local instance : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((6 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((12 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace 4) M] [T2Space M]
  [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace 4) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace 4)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace 4)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); V →L[ℝ] V →L[ℝ] W,
    fun x ↦ E x →L[ℝ] E x →L[ℝ] F x⟯}
  {f : (x : M) → E x}

omit [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [VectorBundle ℂ V E] [∀ x, Module ℂ (F x)]
  [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F] in
/-- **The first step of the bootstrap.** If `f ∈ H^{1,3}` near every point, then `Q (f, f)` is `L^6`
near every point: `f ∈ L^{12}` by the Sobolev embedding, and `1 / 6 = 1 / 12 + 1 / 12`. -/
private theorem isLocallyMemSobolevAt_ofSection_bilin_zero_six
    (hf : LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace 4) V f)
    (h13 : ∀ x, IsLocallyMemSobolevAt 1 (3 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) V f) x)
    (x : M) :
    IsLocallyMemSobolevAt 0 (6 : ℝ≥0)
      (ofSection 𝓘(ℝ, CoordinateSpace 4) W fun y ↦ Q y (f y) (f y)) x := by
  have h12 : IsLocallyMemSobolevAt 0 (12 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) V f) x :=
    IsLocallyMemSobolevAt.of_add_of_inv_eq (δ := 1) (p := 3) (q := 12) one_pos (by norm_num)
      (by simp only [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
      (by rw [zero_add]; exact h13 x)
  exact isLocallyMemSobolevAt_ofSection_bilin_zero (by norm_num) ENNReal.coe_ne_top
    ENNReal.coe_ne_top Q hf hf h12 h12

/-- **Bootstrap for quadratic elliptic systems on four-manifolds.** On a σ-compact manifold of
dimension four, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `1`, and `Q : E × E → F` a smooth fibrewise real bilinear map. If a locally integrable section
`f` of `E` is `W^{1,3} = H^{1,3}` near every point and solves `P f = Q (f, f)` in the sense of
distributional sections, then `f` is `H^{k,6}` near every point, for every natural number `k`. -/
theorem isLocallyMemSobolevAt_ofSection_of_extendBundleDistributionCLM_eq_bilin
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hf : LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace 4) V f)
    (h13 : ∀ x, IsLocallyMemSobolevAt 1 (3 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) V f) x)
    (heq : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (ofSection 𝓘(ℝ, CoordinateSpace 4) V f) =
      ofSection 𝓘(ℝ, CoordinateSpace 4) W fun x ↦ Q x (f x) (f x))
    (k : ℕ) (x : M) :
    IsLocallyMemSobolevAt k (6 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) V f) x := by
  have hp : 1 < ((6 : ℝ≥0) : ℝ≥0∞) := by norm_num
  -- Elliptic regularity: if `Q (f, f)` is `H^{j,6}` near `y`, then `f` is `H^{j + 1,6}` near `y`.
  have hreg (j : ℝ) (y : M)
      (h : IsLocallyMemSobolevAt j (6 : ℝ≥0)
        (ofSection 𝓘(ℝ, CoordinateSpace 4) W fun x ↦ Q x (f x) (f x)) y) :
      IsLocallyMemSobolevAt (j + 1) (6 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) V f) y :=
    hPe.isLocallyMemSobolevAt_of_extendBundleDistributionCLM hP hp ENNReal.coe_ne_top
      (by rwa [heq, add_sub_cancel_right])
  -- By induction, `f` is `H^{j + 1,6}` near every point: the base case is the first step of the
  -- bootstrap, and `H^{j + 1,6}` is closed under `Q` since `(j + 1) 6 > 4`.
  have hind (j : ℕ) (y : M) :
      IsLocallyMemSobolevAt (j + 1 : ℕ) (6 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) V f) y := by
    induction j generalizing y with
    | zero => simpa using hreg 0 y (isLocallyMemSobolevAt_ofSection_bilin_zero_six hf h13 y)
    | succ j ih =>
      have hj : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      have hjp : (finrank ℝ (CoordinateSpace 4) : ℝ) < (j + 1 : ℕ) * ((6 : ℝ≥0) : ℝ) := by
        simp only [finrank_euclideanSpace, Fintype.card_fin, NNReal.coe_ofNat]
        push_cast
        linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      have := hreg _ y (isLocallyMemSobolevAt_ofSection_bilin_of_one_le (by norm_num) hj hjp Q
        hf hf (ih y) (ih y))
      exact_mod_cast this
  exact (hind k x).of_le (by exact_mod_cast k.le_succ)

/-- **Smoothness of solutions of quadratic elliptic systems on four-manifolds.** On a σ-compact
manifold of dimension four, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `1`, and `Q : E × E → F` a smooth fibrewise real bilinear map. If a locally
integrable section `f` of `E` is `W^{1,3} = H^{1,3}` near every point and solves `P f = Q (f, f)` in
the sense of distributional sections, then `f` is smooth: its distributional section is that of a
smooth section of `E`. -/
theorem exists_ofSection_eq_of_extendBundleDistributionCLM_eq_bilin
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hf : LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace 4) V f)
    (h13 : ∀ x, IsLocallyMemSobolevAt 1 (3 : ℝ≥0) (ofSection 𝓘(ℝ, CoordinateSpace 4) V f) x)
    (heq : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (ofSection 𝓘(ℝ, CoordinateSpace 4) V f) =
      ofSection 𝓘(ℝ, CoordinateSpace 4) W fun x ↦ Q x (f x) (f x)) :
    ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); V, E⟯,
      ofSection 𝓘(ℝ, CoordinateSpace 4) V f = ofSection 𝓘(ℝ, CoordinateSpace 4) V u := by
  refine singularSupport_eq_empty_iff_exists_contMDiffSection.1 <|
    Set.eq_empty_of_forall_notMem fun x ↦
      notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt.2 <|
        Filter.Eventually.of_forall fun y s ↦ ?_
  -- `f` is `H^{k,6}`, hence `H^k`, near `y` for `k = ⌈s⌉₊ ≥ s`.
  have h := hPe.isLocallyMemSobolevAt_ofSection_of_extendBundleDistributionCLM_eq_bilin hP hf h13
    heq ⌈s⌉₊ y
  exact (isLocallyMemSobolevAt_two_iff.1 (h.of_le_exponent ENNReal.one_lt_two ENNReal.coe_ne_top
    (by norm_num))).mono (Nat.le_ceil s)

end TauCeti.IsSectionClassicalElliptic
