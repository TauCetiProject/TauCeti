/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.ChangeOfVariables
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Components of a functional on bundle tests in a chart and a frame

Let `V → M` be a smooth real vector bundle over a smooth manifold modelled on a
finite-dimensional real inner product space `E`, and let `T` be a continuous real-linear functional
on the bundle tests `TauCeti.BundleTest I F V`, with real or complex values. In a smooth chart `c`
and a bundle frame `t` over its source, `T` has a local representative on the chart target
(`Bundle.Trivialization.chartDistributionCLM`). Its **component along** `v : F`
(`Bundle.Trivialization.chartComponent`) is the complex distribution `φ ↦ T (φ • v)` on the chart
target, the test function `φ • v` being extended to a bundle test through the chart and the frame.

This file computes how the components change with the chart and the frame. For two charts `c`,
`c'` with smooth inverses and frames `t`, `t'`, near a point of the source of the chart transition
`κ = c ∘ c'⁻¹`, the component along `v` in `(t', c')` is

`S'_v = ∑ⱼ gⱼ κ^* S_{bⱼ}`, with `gⱼ = |det Dκ| · bⱼ*(G(c'⁻¹ ·) v)`,

where `S_{bⱼ}` are the components in `(t, c)` along the basis `(bⱼ) = Module.finBasis ℝ F`,
`G = t ∘ t'⁻¹` is the change of frame and `κ^*` is the pullback of distributions
(`Distribution.compCLMOfOpenPartialHomeomorph`)
(`Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`). The transition `κ` is smooth with
smooth inverse (`OpenPartialHomeomorph.contDiffOn_symm_trans_and_symm_of_contMDiffOn`), and the
coefficients `gⱼ` are smooth on the source of `κ`
(`Bundle.Trivialization.contDiffOn_abs_det_fderiv_mul_coord_coordChangeL`), so near every point
of the source of `κ` the formula holds with globally smooth coefficients
(`Bundle.Trivialization.exists_restrictCLM_chartComponent_eq_sum`). Any property of distributions
at a point that is preserved by pullback, smooth multiples and finite sums, such as local Sobolev
regularity, is therefore independent of the chart and the frame. Microlocal smoothness transfers
in the same way once covectors are transformed by the transpose of `Dκ`.

## The argument

Near `y`, a test function `φ • v` read in the chart `c'` and the frame `t'` is the bundle test
`x ↦ φ(c' x) t'⁻¹(v)`. Over the overlap of the two charts this is `t⁻¹(φ(c' x) G(x) v)`, that is,
the test function `z ↦ φ(κ⁻¹ z) G(c⁻¹ z) v` read in the chart `c` and the frame `t`. Writing `G v`
in the basis `(bⱼ)` and the composition with `κ⁻¹` as the pushforward of test densities along `κ`,
which carries the Jacobian `|det Dκ⁻¹|` (`TestFunction.pushforwardCLM`), gives the formula above.

## Main declarations

* `Bundle.Trivialization.chartComponent`: the component along `v` of the local representative of
  `T` in a chart and a frame, as a complex distribution on the chart target. The values of `T` lie
  in a field `𝕜` between `ℝ` and `ℂ`, and the components are those of `T` read as a complex
  functional (`Bundle.Trivialization.chartComponent_algebraMap_postcomp`). The components of the
  conjugate of `T` are the conjugates of those of `T`
  (`Bundle.Trivialization.chartComponent_conj_postcomp`), so when conjugation fixes the values of
  `T`, for instance for real `T`, they are fixed by complex conjugation
  (`Bundle.Trivialization.mapCLM_conj_chartComponent`).
* `Bundle.Trivialization.isVanishingOn_chartComponent`,
  `Bundle.Trivialization.dsupport_chartComponent_inter_target_subset`: the components of `T`
  vanish where `T` does, so over the chart target they are supported in the chart image of the
  support of the functional.
* `Bundle.Trivialization.isVanishingOn_of_isVanishingOn_chartDistributionCLM`: conversely, a
  functional on bundle tests vanishes over the part of a chart where its local representative
  vanishes; so a point of the support of `T` in the chart source is read in the support of the
  component along some vector of a basis of the model fibre
  (`Bundle.Trivialization.exists_mem_dsupport_chartComponent`).
* `Bundle.Trivialization.chartTestCLM_eq_sum_chartTestCLM`: the change of chart and frame for test
  functions.
* `Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`: the change of chart and frame for the
  components.
* `Bundle.Trivialization.contDiffOn_abs_det_fderiv_mul_coord_coordChangeL`: the smoothness of the
  coefficients.
* `Bundle.Trivialization.exists_restrictCLM_chartComponent_eq_sum`: the change of chart and frame
  near a point, with globally smooth coefficients.
* `Bundle.Trivialization.complexChartComponent`: for a bundle with fibre `ℂ`, the complex
  distribution `S₁ - i Sᵢ` assembled from the components along `1` and `i`. On the extension of a
  complex test function `f`, `T` is the real part of its pairing with `f`
  (`Bundle.Trivialization.re_complexPairing_complexChartComponent`), and every component is the
  real part of a complex multiple of it
  (`Bundle.Trivialization.chartComponent_eq_mapCLM_smul_complexChartComponent`).
-/

public section

noncomputable section

open Set Filter Function TopologicalSpace Complex Distribution ContinuousLinearMap
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM ComplexConjugate

/-! ### Changes of chart and frame for test functions -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  {hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source} {hct : c.source ⊆ t.baseSet}
  {t' : Trivialization F (π F V)} [MemTrivializationAtlas t'] {c' : OpenPartialHomeomorph M E}
  {hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c' c'.source} {hct' : c'.source ⊆ t'.baseSet}

/-- **Change of chart and frame for test functions.** Let `φ` be a test function supported in an
open set `B` of the source of the chart transition `κ = c ∘ c'⁻¹`, and let `gⱼ` be smooth functions
and `wⱼ` vectors of `F` with `|det Dκ| G(c'⁻¹ ·) v = ∑ⱼ gⱼ wⱼ` on `B`, where `G = t ∘ t'⁻¹` is the
change of frame. Then the bundle test `φ • v` read in `(t', c')` is the sum of the bundle tests
`(κ_* (gⱼ φ)) • wⱼ` read in `(t, c)`, where `κ_*` is the pushforward of test densities
(`TestFunction.pushforwardCLM`). -/
theorem chartTestCLM_eq_sum_chartTestCLM {ι : Type*} [Fintype ι] (v : F) (w : ι → F)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
    {g : ι → E → ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hgB : ∀ y ∈ B, |(fderiv ℝ (c'.symm.trans c) y).det| • t'.coordChangeL ℝ t (c'.symm y) v =
      ∑ j, g j y • w j) (φ : 𝓓(B, ℝ)) :
    t'.chartTestCLM c' hc' hct'
        (TestFunction.postcompCLM (toSpanSingleton ℝ v) (TestFunction.monoCLM ℝ φ)) =
      ∑ j, t.chartTestCLM c hc hct (TestFunction.postcompCLM (toSpanSingleton ℝ (w j))
        (TestFunction.pushforwardCLM (c'.symm.trans c) he he' hB hBc
          (TestFunction.smulLeftCLM _ _ _ (g j) φ))) := by
  have hφ (y : E) (hy : y ∉ (B : Set E)) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h)
  have hmono : ⇑(TestFunction.monoCLM ℝ φ : 𝓓(⟨c'.target, c'.open_target⟩, ℝ)) = φ := by
    simp [show B ≤ ⟨c'.target, c'.open_target⟩ from fun _ hy ↦ (hB hy).1]
  rw [← map_sum]
  refine BundleTest.ext fun x ↦ ?_
  by_cases hx' : x ∈ c'.source
  · rw [chartTestCLM_apply_of_mem _ _ _ _ _ hx']
    simp only [TestFunction.postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply, hmono]
    by_cases hx : x ∈ c.source
    · rw [chartTestCLM_apply_of_mem _ _ _ _ _ hx, _root_.sum_apply]
      have hκs : c' x ∈ (c'.symm.trans c).source := by
        simpa [c'.left_inv hx'] using ⟨c'.map_source hx', hx⟩
      have hκx : (c'.symm.trans c) (c' x) = c x := by simp [c'.left_inv hx']
      simp only [TestFunction.postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply,
        ← hκx, TestFunction.pushforwardCLM_apply_of_mem_source _ hκs,
        TestFunction.smulLeftCLM_apply_apply (hg _), smul_eq_mul]
      by_cases hB' : c' x ∈ B
      · have hne := abs_ne_zero.2
          ((c'.symm.trans c).det_fderiv_ne_zero_of_contDiffOn he he' (by simp) hκs)
        have hgx := hgB _ hB'
        rw [c'.left_inv hx'] at hgx
        -- The Jacobians cancel, and the `gⱼ wⱼ` reassemble `|det Dκ| G x v`.
        have hsum : ∑ j, (|(fderiv ℝ (c'.symm.trans c) (c' x)).det|⁻¹ *
            (g j (c' x) * φ (c' x))) • w j = φ (c' x) • t'.coordChangeL ℝ t x v := by
          rw [← inv_smul_smul₀ hne (t'.coordChangeL ℝ t x v), hgx, Finset.smul_sum,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, smul_smul]
          congr 1
          ring
        rw [hsum, map_smul, map_smul, t.symmL_coordChangeL ℝ t' ⟨hct' hx', hct hx⟩]
      · simp [hφ _ hB']
    · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hx]
      have hB' : c' x ∉ B := fun h ↦ hx (by simpa [c'.left_inv hx'] using (hB h).2)
      simp [hφ _ hB']
  · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hx']
    by_cases hx : x ∈ c.source
    · rw [chartTestCLM_apply_of_mem _ _ _ _ _ hx, _root_.sum_apply]
      have hκt : c x ∉ (c'.symm.trans c).target := fun h ↦
        hx' (by simpa [c.left_inv hx] using h.2)
      simp [TestFunction.pushforwardCLM_apply_of_notMem _ hκt]
    · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hx]

end Bundle.Trivialization

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

/-- The **component along `v`** of the local representative of a real or complex functional `T` on
bundle tests in the chart `c` and the frame `t`: the complex distribution `φ ↦ T (φ • v)` on the
chart target, the test function `φ • v` being extended to a bundle test through the chart and the
frame. The values of `T` lie in a field `𝕜` between `ℝ` and `ℂ`. -/
def chartComponent (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    𝓓'(⟨c.target, c.open_target⟩, ℂ) :=
  mapCLM ((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ ∘L ContinuousLinearMap.apply ℝ 𝕜 v)
    (t.chartDistributionCLM c hc hct T)

theorem chartComponent_def (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    t.chartComponent c hc hct T v =
      mapCLM ((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ ∘L ContinuousLinearMap.apply ℝ 𝕜 v)
        (t.chartDistributionCLM c hc hct T) := by
  rfl

@[simp]
theorem chartComponent_apply (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) :
    t.chartComponent c hc hct T v φ =
      algebraMap 𝕜 ℂ
        (T (t.chartTestCLM c hc hct (TestFunction.postcompCLM (toSpanSingleton ℝ v) φ))) := by
  simp [chartComponent]

@[simp]
theorem chartComponent_zero (v : F) :
    t.chartComponent c hc hct (0 : BundleTest I F V →L_c[ℝ] 𝕜) v = 0 := by
  ext φ
  simp

/-- The component along the zero vector of the model fibre vanishes. -/
@[simp]
theorem chartComponent_zero_right (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    t.chartComponent c hc hct T 0 = 0 := by
  ext φ
  have hφ : TestFunction.postcompCLM (𝕜 := ℝ) (toSpanSingleton ℝ (0 : F)) φ = 0 := by
    ext
    simp
  rw [chartComponent_apply, hφ]
  simp

@[simp]
theorem chartComponent_add (T T' : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    t.chartComponent c hc hct (T + T') v =
      t.chartComponent c hc hct T v + t.chartComponent c hc hct T' v := by
  ext φ
  simp

@[simp]
theorem chartComponent_smul (a : 𝕜) (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    t.chartComponent c hc hct (a • T) v = algebraMap 𝕜 ℂ a • t.chartComponent c hc hct T v := by
  ext φ
  simp

@[simp]
theorem chartComponent_neg (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    t.chartComponent c hc hct (-T) v = -t.chartComponent c hc hct T v := by
  ext φ
  simp

@[simp]
theorem chartComponent_sub (T T' : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    t.chartComponent c hc hct (T - T') v =
      t.chartComponent c hc hct T v - t.chartComponent c hc hct T' v := by
  ext φ
  simp

/-- If complex conjugation fixes the values of `T`, for instance those of a real functional, then
it fixes the components of `T`: they are real distributions when `T` is real. -/
@[simp]
theorem mapCLM_conj_chartComponent (h𝕜 : ∀ a : 𝕜, conj (algebraMap 𝕜 ℂ a) = algebraMap 𝕜 ℂ a)
    (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    mapCLM conjCLE.toContinuousLinearMap (t.chartComponent c hc hct T v) =
      t.chartComponent c hc hct T v := by
  ext φ
  simp [h𝕜]

/-- The components of `T` do not depend on the field `T` is taken to have values in: they do not
change when `T` is read with values in a larger field `𝕜'`, for instance as a complex
functional. -/
theorem chartComponent_algebraMap_postcomp {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    [NormedAlgebra 𝕜' ℂ] [IsScalarTower ℝ 𝕜' ℂ] [NormedAlgebra 𝕜 𝕜'] [IsScalarTower ℝ 𝕜 𝕜']
    [IsScalarTower 𝕜 𝕜' ℂ] (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    t.chartComponent c hc hct
        (((algebraMapCLM 𝕜 𝕜').restrictScalars ℝ).postcompCompactConvergenceCLM _ T) v =
      t.chartComponent c hc hct T v := by
  ext φ
  simp only [chartComponent_apply, postcompCompactConvergenceCLM_apply_apply,
    coe_restrictScalars', algebraMapCLM_apply, ← IsScalarTower.algebraMap_apply 𝕜 𝕜' ℂ]

/-- The components of the conjugate `s ↦ conj (T s)` of a complex functional are the conjugates of
its components. -/
theorem chartComponent_conj_postcomp (T : BundleTest I F V →L_c[ℝ] ℂ) (v : F) :
    t.chartComponent c hc hct
        (conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) v =
      mapCLM conjCLE.toContinuousLinearMap (t.chartComponent c hc hct T v) := by
  ext φ
  simp only [chartComponent_apply, mapCLM_apply, postcompCompactConvergenceCLM_apply_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- The component along `v` of the local representative of the point mass `δ_x ℓ`, in a chart
whose source contains `x`, is the Euclidean point mass at `c x` times `ℓ (t⁻¹ v)`. -/
theorem chartComponent_delta_of_mem {x : M} (hx : x ∈ c.source) (ℓ : V x →L[ℝ] 𝕜) (v : F) :
    t.chartComponent c hc hct (BundleTest.delta x ℓ) v =
      algebraMap 𝕜 ℂ (ℓ (t.symmL ℝ x v)) •
        mapCLM ofRealCLM (Distribution.delta (c x) : 𝓓'(⟨c.target, c.open_target⟩, ℝ)) := by
  rw [chartComponent_def, chartDistributionCLM_delta_of_mem _ _ _ _ hx]
  ext φ
  simp [mul_comm]

/-- In a chart whose source does not contain `x`, every component of the local representative of a
point mass at `x` vanishes. -/
theorem chartComponent_delta_of_notMem {x : M} (hx : x ∉ c.source) (ℓ : V x →L[ℝ] 𝕜) (v : F) :
    t.chartComponent c hc hct (BundleTest.delta x ℓ) v = 0 := by
  rw [chartComponent_def, chartDistributionCLM_delta_of_notMem _ _ _ _ hx, map_zero]

/-- The components along a basis of the model fibre determine all components: the component along
`v` is the combination of those along `b i` with the coordinates of `v`. -/
theorem chartComponent_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)
    (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    t.chartComponent c hc hct T v = ∑ i, (b.repr v i : ℂ) • t.chartComponent c hc hct T (b i) := by
  ext φ
  simp only [chartComponent_def, mapCLM_apply, sum_apply, smul_apply, smul_eq_mul,
    ← Complex.real_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul]

variable {t c hc hct} in
/-- If over an open set `B` the local representative of `S` is `g` times that of `T`, then so are
its components. -/
theorem restrictCLM_chartComponent_eq_smulLeftCLM {S T : BundleTest I F V →L_c[ℝ] 𝕜} {B : Opens E}
    {g : E → ℝ} (_hg : ContDiff ℝ ∞ g)
    (h : (restrictCLM (t.chartDistributionCLM c hc hct S) : 𝓓'(B, F →L[ℝ] 𝕜)) =
      Distribution.smulLeftCLM _ _ _ g (restrictCLM (t.chartDistributionCLM c hc hct T))) (v : F) :
    (restrictCLM (t.chartComponent c hc hct S v) : 𝓓'(B, ℂ)) =
      Distribution.smulLeftCLM _ _ _ g (restrictCLM (t.chartComponent c hc hct T v)) := by
  ext φ
  have h := congr($h φ v)
  simp only [restrictCLM_apply, chartDistributionCLM_apply_apply,
    Distribution.smulLeftCLM_apply_apply] at h
  simp [h]

/-- If a functional `T` on bundle tests vanishes on a set `U`, then its components in a chart `c`
and a frame `t` vanish on the part `c.target ∩ c⁻¹ ⁻¹' U` of the chart target read from `U`. -/
theorem isVanishingOn_chartComponent {T : BundleTest I F V →L_c[ℝ] 𝕜} {U : Set M}
    (hTU : BundleTest.IsVanishingOn ⇑T U) (v : F) :
    IsVanishingOn (t.chartComponent c hc hct T v) (c.target ∩ c.symm ⁻¹' U) := by
  intro φ hφ
  rw [chartComponent_apply, BundleTest.isVanishingOn_iff.1 hTU _ ?_, map_zero]
  have h := tsupport_chartTestSection (n := ⊤) t c hc hct
    (TestFunction.postcompCLM (toSpanSingleton ℝ v) φ)
  rw [ContMDiffSection.tsupport_def] at h
  rw [coe_chartTestCLM, h]
  rintro _ ⟨z, hz, rfl⟩
  exact (hφ (TestFunction.tsupport_postcompCLM_subset _ φ hz)).2

/-- Over the chart target, the support of a component of `T` lies in the image under the chart of
the support of `T`. -/
theorem dsupport_chartComponent_inter_target_subset (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) :
    Distribution.dsupport (t.chartComponent c hc hct T v) ∩ c.target ⊆
      c.symm ⁻¹' BundleTest.dsupport T := by
  rintro z ⟨hzT, hzc⟩
  by_contra hx
  obtain ⟨U, hU, hxU, hTU⟩ := BundleTest.notMem_dsupport_iff.1 hx
  exact (Distribution.notMem_dsupport_iff z).2 ⟨_, isVanishingOn_chartComponent t c hc hct hTU v,
    c.isOpen_inter_preimage_symm hU, hzc, hxU⟩ hzT

/-! ### Changes of chart and frame -/

section Transition

variable {t c hc hct}
variable {t' : Trivialization F (π F V)} [MemTrivializationAtlas t']
  {c' : OpenPartialHomeomorph M E}
  {hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c' c'.source} {hct' : c'.source ⊆ t'.baseSet}

/-- **Change of chart and frame for the components.** Let `B` be an open set in the source of the
chart transition `κ = c ∘ c'⁻¹`, and `gⱼ` smooth functions equal on `B` to
`|det Dκ| · bⱼ*(G(c'⁻¹ ·) v)`, where `G = t ∘ t'⁻¹` is the change of frame and `(bⱼ)` the basis
`Module.finBasis ℝ F`. Then on `B` the component along `v` in `(t', c')` is `∑ⱼ gⱼ κ^* S_{bⱼ}`,
where `S_{bⱼ}` are the components in `(t, c)` and `κ^*` is the pullback of distributions. -/
theorem restrictCLM_chartComponent_eq_sum (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
    {g : Fin (Module.finrank ℝ F) → E → ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hgB : ∀ j, ∀ y ∈ B, g j y = |(fderiv ℝ (c'.symm.trans c) y).det| *
      (Module.finBasis ℝ F).coord j (t'.coordChangeL ℝ t (c'.symm y) v)) :
    (restrictCLM (t'.chartComponent c' hc' hct' T v) : 𝓓'(B, ℂ)) =
      ∑ j, smulLeftCLM _ _ _ (g j) (compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
        (t.chartComponent c hc hct T (Module.finBasis ℝ F j))) := by
  ext φ
  simp only [restrictCLM_apply, chartComponent_apply, _root_.sum_apply, smulLeftCLM_apply_apply,
    compCLMOfOpenPartialHomeomorph_apply]
  rw [← map_sum, ← map_sum,
    chartTestCLM_eq_sum_chartTestCLM (hc := hc) (hct := hct) v (Module.finBasis ℝ F) he he' hB hBc
      hg (fun y hy ↦ by
        simp only [hgB _ y hy, mul_smul, ← Finset.smul_sum, Module.Basis.coord_apply,
          Module.Basis.sum_repr]) φ]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
include hct hct' in
/-- The coefficient `z ↦ |det Dκ(z)| bⱼ*(G(c'⁻¹ z) v)` of the change of chart and frame is smooth
on the source of the transition `κ = c ∘ c'⁻¹`, where `G = t ∘ t'⁻¹` is the change of frame. -/
theorem contDiffOn_abs_det_fderiv_mul_coord_coordChangeL
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    (hcs' : ContMDiffOn 𝓘(ℝ, E) I ∞ c'.symm c'.target) (v : F) (j : Fin (Module.finrank ℝ F)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ |(fderiv ℝ (c'.symm.trans c) z).det| *
      (Module.finBasis ℝ F).coord j (t'.coordChangeL ℝ t (c'.symm z) v))
      (c'.symm.trans c).source := by
  set κ := c'.symm.trans c
  have hdet := κ.contDiffOn_abs_det_fderiv_of_contDiffOn (m := ⊤) (by simp) he he'
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ (t'.coordChangeL ℝ t (c'.symm z) : F →L[ℝ] F))
      κ.source :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_coordChangeL (IB := I) t' t).comp
      (hcs'.mono fun z hz ↦ hz.1) fun z hz ↦
        ⟨hct' (c'.map_target hz.1), hct hz.2⟩)
  have hcoord := (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j)).contDiff
    (n := (⊤ : ℕ∞))
  exact hdet.mul (hcoord.comp_contDiffOn (hG.clm_apply contDiffOn_const))

/-- **Change of chart and frame near a point.** Every point `y` of the source of the chart
transition `κ = c ∘ c'⁻¹` has an open neighbourhood `B` in the source of `κ` and smooth functions
`gⱼ` on `E` such that on `B` the component along `v` in `(t', c')` is `∑ⱼ gⱼ κ^* S_{bⱼ}`, where
`S_{bⱼ}` are the components in `(t, c)` along the basis `(bⱼ) = Module.finBasis ℝ F` and `κ^*` is
the pullback of distributions. On `B`, `gⱼ = |det Dκ| · bⱼ*(G(c'⁻¹ ·) v)` for the change of frame
`G = t ∘ t'⁻¹` (`Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`). -/
theorem exists_restrictCLM_chartComponent_eq_sum
    (hcs' : ContMDiffOn 𝓘(ℝ, E) I ∞ c'.symm c'.target)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    (T : BundleTest I F V →L_c[ℝ] 𝕜) (v : F) {y : E} (hy : y ∈ (c'.symm.trans c).source) :
    ∃ (B : Opens E) (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
      (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
      (g : Fin (Module.finrank ℝ F) → E → ℝ) (_ : ∀ j, ContDiff ℝ ∞ (g j)), y ∈ B ∧
      (restrictCLM (t'.chartComponent c' hc' hct' T v) : 𝓓'(B, ℂ)) =
        ∑ j, smulLeftCLM _ _ _ (g j) (compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
          (t.chartComponent c hc hct T (Module.finBasis ℝ F j))) := by
  -- A neighbourhood `B` of `y` with compact closure in the source of the transition.
  obtain ⟨W, hWo, hyW, hWs, hWc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    (c'.symm.trans c).open_source (singleton_subset_iff.2 hy)
  have hB : W ⊆ (c'.symm.trans c).source := subset_closure.trans hWs
  -- Globally smooth coefficients agreeing with those of the change of chart and frame on `B`.
  choose g hg _ _ _ hgf using fun j ↦
    (contDiffOn_abs_det_fderiv_mul_coord_coordChangeL (hct := hct) (hct' := hct') he he' hcs' v
      j).exists_contDiff_eventuallyEq_on_isCompact hWc (c'.symm.trans c).open_source hWs
  exact ⟨⟨W, hWo⟩, hB, fun z hz ↦ ((c'.symm.trans c).map_source (hB hz)).1, g, hg,
    singleton_subset_iff.1 hyW, restrictCLM_chartComponent_eq_sum T v he he' hB _ hg
      fun j z hz ↦ (hgf j z (subset_closure hz)).eq_of_nhds⟩

end Transition

end Bundle.Trivialization

/-! ### Vanishing read in a chart -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

/-- **Vanishing is read in a chart.** If the local representative of a functional `T` on bundle
tests in a smooth chart `c` with smooth inverse and a frame `t` vanishes on an open subset `B` of
the chart target, then `T` vanishes on the part `c.source ∩ c ⁻¹' B` of the chart source. This is
the converse of `Bundle.Trivialization.isVanishingOn_chartComponent`. -/
theorem isVanishingOn_of_isVanishingOn_chartDistributionCLM
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) {T : BundleTest I F V →L_c[ℝ] W}
    {B : Set E} (hB : IsOpen B)
    (hT : Distribution.IsVanishingOn (t.chartDistributionCLM c hc hct T) B) :
    BundleTest.IsVanishingOn ⇑T (c.source ∩ c ⁻¹' B) := by
  refine BundleTest.isVanishingOn_iff.2 fun Φ hΦ ↦ ?_
  -- `Φ` is the chart extension of a test function `Φ'` supported in `B`.
  obtain ⟨N, -, hΦN, L, hL, hLB, Ψ, hΨ⟩ := t.exists_chartTestCLM_chartLocalizationCLM_eq hc hcs hct
    hB (BundleTest.isCompact_tsupport Φ) hΦ
  have hΦ' := hΨ Φ hΦN
  set Φ' : 𝓓(⟨c.target, c.open_target⟩, F) := TestFunction.ofSupportedIn hL (Ψ Φ)
  have hΦ'B : tsupport Φ' ⊆ B := by
    rw [TestFunction.coe_ofSupportedIn]
    exact (ContDiffMapSupportedIn.tsupport_subset _).trans hLB
  -- In a basis, `Φ'` splits into real test functions supported in `B` times vectors of `F`.
  rw [← hΦ', ← TestFunction.sum_postcompCLM_toSpanSingleton_coord (Module.finBasis ℝ F) Φ',
    map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← chartDistributionCLM_apply_apply,
    hT _ ((TestFunction.tsupport_postcompCLM_subset _ Φ').trans hΦ'B), zero_apply]

end Bundle.Trivialization

/-! ### Supports read in a chart -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

/-- A point `x` of the chart source lies in the support of `T` only if `c x` lies in the support of
the component of `T` along some vector `b i` of a basis of the model fibre. This is the converse of
`Bundle.Trivialization.dsupport_chartComponent_inter_target_subset`: over the chart target, the
union of the supports of the components along a basis is the chart image of the support of `T`. -/
theorem exists_mem_dsupport_chartComponent {ι : Type*} (b : Module.Basis ι ℝ F)
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) {T : BundleTest I F V →L_c[ℝ] 𝕜} {x : M}
    (hx : x ∈ c.source) (hT : x ∈ BundleTest.dsupport T) :
    ∃ i, c x ∈ Distribution.dsupport (t.chartComponent c hc hct T (b i)) := by
  have := Module.Finite.finite_basis b
  by_contra! h
  choose B hB hBo hxB using fun i ↦ (Distribution.notMem_dsupport_iff _).1 (h i)
  -- All components vanish on the open neighbourhood `⋂ i, B i` of `c x`, hence so does `T`.
  refine BundleTest.notMem_dsupport_iff.2 ⟨c.source ∩ c ⁻¹' ⋂ i, B i,
    c.isOpen_inter_preimage (isOpen_iInter_of_finite hBo), ⟨hx, mem_iInter.2 hxB⟩,
    t.isVanishingOn_of_isVanishingOn_chartDistributionCLM hc hct hcs
      (isOpen_iInter_of_finite hBo) fun φ hφ ↦ coe_injective (b.ext fun i ↦ ?_)⟩ hT
  have hφ' := hB i φ (hφ.trans (iInter_subset _ i))
  rw [chartComponent_apply, map_eq_zero] at hφ'
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, chartDistributionCLM_apply_apply,
    zero_apply]
  exact hφ'

end Bundle.Trivialization

/-! ### The complex component of a functional on a bundle with fibre `ℂ` -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace ℂ V)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V I] [IsManifold I ∞ M]
  (t : Trivialization ℂ (π ℂ V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

/-- The **complex component** of the local representative of a real functional `T` on bundle
tests of a bundle with fibre `ℂ`, in the chart `c` and the frame `t`: the complex distribution
`S₁ - i Sᵢ` on the chart target assembled from the components `S₁`, `Sᵢ` of `T` along `1` and `i`.
On the extension of a complex test function `f`, `T` is the real part of its pairing with `f`
(`Bundle.Trivialization.re_complexPairing_complexChartComponent`), and the component of `T` along
`v` is the real part of `v (S₁ - i Sᵢ)`
(`Bundle.Trivialization.chartComponent_eq_mapCLM_smul_complexChartComponent`). -/
def complexChartComponent (T : BundleTest I ℂ V →L_c[ℝ] ℝ) : 𝓓'(⟨c.target, c.open_target⟩, ℂ) :=
  t.chartComponent c hc hct T 1 + (-Complex.I) • t.chartComponent c hc hct T Complex.I

theorem complexChartComponent_def (T : BundleTest I ℂ V →L_c[ℝ] ℝ) :
    t.complexChartComponent c hc hct T =
      t.chartComponent c hc hct T 1 + (-Complex.I) • t.chartComponent c hc hct T Complex.I := by
  rfl

@[simp]
theorem complexChartComponent_apply (T : BundleTest I ℂ V →L_c[ℝ] ℝ)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) :
    t.complexChartComponent c hc hct T φ =
      t.chartComponent c hc hct T 1 φ - Complex.I * t.chartComponent c hc hct T Complex.I φ := by
  simp only [complexChartComponent, add_apply, smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]

/-- A real functional `T` on the extension of a complex test function `f` through the chart and
the frame is the real part of the pairing of `f` with the complex component of `T`. -/
theorem re_complexPairing_complexChartComponent (T : BundleTest I ℂ V →L_c[ℝ] ℝ)
    (f : 𝓓(⟨c.target, c.open_target⟩, ℂ)) :
    ((t.complexChartComponent c hc hct T).complexPairing f).re = T (t.chartTestCLM c hc hct f) := by
  -- `f = (re f) • 1 + (im f) • i`.
  have hf : f = TestFunction.postcompCLM (toSpanSingleton ℝ (1 : ℂ))
      (TestFunction.postcompCLM (𝕜 := ℝ) reCLM f) +
      TestFunction.postcompCLM (toSpanSingleton ℝ Complex.I)
        (TestFunction.postcompCLM (𝕜 := ℝ) imCLM f) := by
    ext y
    simp
  conv_rhs => rw [hf]
  simp [complexPairing_apply]

/-- Every component of a real functional `T` is the real part of a complex multiple of its complex
component: the component along `v` is `Re (v (S₁ - i Sᵢ))`. -/
theorem chartComponent_eq_mapCLM_smul_complexChartComponent (T : BundleTest I ℂ V →L_c[ℝ] ℝ)
    (v : ℂ) :
    t.chartComponent c hc hct T v =
      mapCLM (ofRealCLM ∘L reCLM) (v • t.complexChartComponent c hc hct T) := by
  ext χ
  -- `χ v = (re v) (χ • 1) + (im v) (χ • i)`.
  have hχ : TestFunction.postcompCLM (toSpanSingleton ℝ v) χ =
      v.re • TestFunction.postcompCLM (toSpanSingleton ℝ (1 : ℂ)) χ +
        v.im • TestFunction.postcompCLM (toSpanSingleton ℝ Complex.I) χ := by
    ext y
    apply Complex.ext <;> simp [mul_comm]
  simp [hχ]

end Bundle.Trivialization

/-! ### Line bundles -/

namespace Bundle.Trivialization

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace ℝ V)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V I]
  (t : Trivialization ℝ (π ℝ V)) [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)

/-- For a bundle with model fibre `ℝ`, the component of `T` along `v` is `v` times its component
along `1`: `Bundle.Trivialization.chartComponent_eq_sum` for the basis `1` of `ℝ`. -/
theorem chartComponent_eq_smul_chartComponent_one {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] (T : BundleTest I ℝ V →L_c[ℝ] 𝕜) (v : ℝ) :
    t.chartComponent c hc hct T v = (v : ℂ) • t.chartComponent c hc hct T 1 := by
  simpa using t.chartComponent_eq_sum c hc hct (Module.Basis.singleton (Fin 1) ℝ) T v

end Bundle.Trivialization
