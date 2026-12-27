/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# Multiplication of bundle tests and their functionals by smooth functions

Let `V → M` be a smooth real vector bundle and `f` a smooth real function on `M`. Multiplying a
bundle test `s` by `f` gives the bundle test `x ↦ f x • s x`, and this is a continuous linear map
for the test topology (`TauCeti.BundleTest.smulLeftCLM`). Its transpose sends a continuous linear
functional `T` on bundle tests to the functional `f T : s ↦ T (f s)`
(`TauCeti.BundleTest.smulLeftDualCLM`). For a distributional section `u` of a bundle
(`TauCeti.BundleDistribution`) this is the product `f u`: on a section `u` the pairing with a test
is the integral of the density `x ↦ s x (u x)`, and moving `f` from `s` to `u` does not change
it. Multiplication by cutoff functions is how distributions on manifolds are localized.

In a smooth chart `c` with a frame `t` over its source, multiplication by `f` is multiplication by
`f ∘ c⁻¹` in coordinates. Since `f ∘ c⁻¹` is only defined on the chart target, the statements use
a smooth function `g` on the model space agreeing with it where it matters: the chart extension of
a test function `φ` multiplied by `f` is the chart extension of `g φ` when `g = f ∘ c⁻¹` on the
support of `φ` (`Bundle.Trivialization.smulLeftCLM_chartTestCLM`), and over an open set `B` on
which `g = f ∘ c⁻¹`, the local representative of `f T` is `g` times the local representative of
`T` (`Bundle.Trivialization.restrictCLM_chartDistributionCLM_smulLeftDualCLM`). Near every point
of the chart target such a `g` exists
(`Bundle.Trivialization.exists_forall_restrictCLM_chartDistributionCLM_smulLeftDualCLM`). This is
how regularity properties of `f T` are read off from those of `T` chart by chart.

## Main declarations

* `TauCeti.BundleTest.smulLeftCLM`: multiplication of bundle tests by a smooth function, and
  `TauCeti.BundleTest.sum_smulLeftCLM_eq_self`: a test is the sum of its products with finitely
  many functions whose sum is one on its support, and
  `TauCeti.BundleTest.smulLeftCLM_eq_self_of_forall_ne_zero`: a function equal to one wherever a
  test does not vanish fixes it, and
  `TauCeti.BundleTest.smulLeftCLM_comp_comp_smulLeftCLM_eq_zero`: an operator cut off by functions
  supported where it vanishes is zero, and
  `TauCeti.BundleTest.smulLeftCLM_comp_comp_smulLeftCLM_eq_zero_of_disjoint`: a local operator cut
  off by functions with disjoint supports is zero.
* `TauCeti.BundleTest.smulLeftDualCLM`: the product `f T` of a functional on bundle tests with a
  smooth function, `TauCeti.BundleTest.smulLeftDualCLM_postcomp`: it commutes with composing `T`
  with a continuous linear map, `TauCeti.BundleTest.smulLeftDualCLM_delta`: `f δ_x ℓ = f(x) δ_x ℓ`,
  and
  `TauCeti.BundleTest.exists_smulLeftDualCLM_eq_sub`: a functional cut off near a point differs
  from itself by a functional supported away from that point.
* `Bundle.Trivialization.smulLeftCLM_chartTestCLM`,
  `Bundle.Trivialization.smulLeftCLM_chartTestCLM_congr`: multiplication of chart extensions of
  test functions.
* `Bundle.Trivialization.restrictCLM_chartDistributionCLM_smulLeftDualCLM`,
  `Bundle.Trivialization.exists_forall_restrictCLM_chartDistributionCLM_smulLeftDualCLM`: the local
  representative of `f T`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §2.1 (multiplication of distributions by smooth functions) and §6.3
  (distributions on manifolds).
-/

public noncomputable section

open Bundle Set Function TopologicalSpace ContMDiffSection ContinuousLinearMap
open scoped ContDiff Manifold Distributions CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-! ### Multiplication of tests -/

/-- Multiplication of bundle tests by a smooth real function `f`, sending a test `s` to the test
`x ↦ f x • s x`, as a continuous linear map for the test topology. -/
def smulLeftCLM (f : C^∞⟮I, M; ℝ⟯) : BundleTest I F V →L[ℝ] BundleTest I F V where
  toLinearMap := (ofCompactlySupported I F V).toLinearMap ∘ₗ
    (smulLinearMap f).restrict (fun _ hs ↦ smul_function_mem_compactlySupported f hs) ∘ₗ
    (ofCompactlySupported I F V).symm.toLinearMap
  cont := by
    let := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x)
      (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩) fun _ ↦ subset_rfl
    refine (continuous_iff_continuous_comp _).2 fun K ↦ ?_
    -- Multiplication by `f` maps the stage of sections supported in `K` to itself, continuously
    -- for the frame topology.
    refine ((continuous_ofSupportedIn K).comp
      (((continuous_smul_function_frameTopology _ _ _ f).comp continuous_subtypeVal).subtype_mk
        fun s ↦ smul_function_mem_supportedIn f s.property)).congr fun s ↦ ?_
    simp [LinearMap.restrict_apply, Subtype.ext_iff]

@[simp]
theorem smulLeftCLM_apply (f : C^∞⟮I, M; ℝ⟯) (s : BundleTest I F V) (x : M) :
    smulLeftCLM f s x = f x • s x := by
  simp [smulLeftCLM, LinearMap.restrict_apply]

/-- Multiplying a bundle test by a smooth function `f` gives a test supported in the supports of
`f` and of the test. -/
theorem tsupport_smulLeftCLM_subset (f : C^∞⟮I, M; ℝ⟯) (s : BundleTest I F V) :
    closure {x | smulLeftCLM f s x ≠ 0} ⊆ tsupport f ∩ closure {x | s x ≠ 0} := by
  simpa [ContMDiffSection.tsupport_def, ContMDiffSection.smul_apply] using
    tsupport_smul_function_subset f ((ofCompactlySupported I F V).symm s).val

/-- Multiplying by the constant function `1` does nothing. -/
@[simp]
theorem smulLeftCLM_one :
    smulLeftCLM (1 : C^∞⟮I, M; ℝ⟯) = ContinuousLinearMap.id ℝ (BundleTest I F V) := by
  ext s x
  simp

/-- Multiplying by `g` and then by `f` is multiplying by `f g`. -/
@[simp]
theorem smulLeftCLM_smulLeftCLM (f g : C^∞⟮I, M; ℝ⟯) (s : BundleTest I F V) :
    smulLeftCLM f (smulLeftCLM g s) = smulLeftCLM (f * g) s := by
  ext x
  simp [smul_smul]

/-- Multiplying a bundle test by a function equal to `1` wherever the test does not vanish does
nothing. -/
theorem smulLeftCLM_eq_self_of_forall_ne_zero {f : C^∞⟮I, M; ℝ⟯} {s : BundleTest I F V}
    (hs : ∀ x, s x ≠ 0 → f x = 1) : smulLeftCLM f s = s := by
  ext x
  by_cases hx : s x = 0
  · simp [hx]
  · simp [hs x hx]

/-- Multiplication by a sum of functions is the sum of the multiplications. -/
theorem smulLeftCLM_add (f g : C^∞⟮I, M; ℝ⟯) :
    smulLeftCLM (f + g) = (smulLeftCLM f + smulLeftCLM g : BundleTest I F V →L[ℝ] _) := by
  ext s x
  simp [add_smul]

/-- Multiplying tests by a smooth real function commutes with the scalars of a normed field
extension `𝕜` of `ℝ` acting on the bundle. -/
@[simp]
theorem smulLeftCLM_smul_of_normedAlgebra {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [∀ x, Module 𝕜 (V x)]
    [∀ x, IsScalarTower ℝ 𝕜 (V x)] [VectorBundle 𝕜 F V] (ρ : C^∞⟮I, M; ℝ⟯) (a : 𝕜)
    (s : BundleTest I F V) : smulLeftCLM ρ (a • s) = a • smulLeftCLM ρ s :=
  BundleTest.ext fun x ↦ by simp [smul_comm (ρ x) a]

/-- A bundle test is the sum of its products with finitely many functions whose sum is one on its
support. -/
theorem sum_smulLeftCLM_eq_self {κ : Type*} (t : Finset κ) {χ : κ → C^∞⟮I, M; ℝ⟯}
    {s : BundleTest I F V} (hs : ∀ x ∈ closure {x | s x ≠ 0}, ∑ k ∈ t, χ k x = 1) :
    ∑ k ∈ t, smulLeftCLM (χ k) s = s := by
  ext x
  rw [sum_apply]
  by_cases hx : x ∈ closure {x | s x ≠ 0}
  · simp_rw [smulLeftCLM_apply, ← Finset.sum_smul, hs x hx, one_smul]
  · simp [Bundle.apply_eq_zero_of_notMem_closure hx]

section Local

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : N → Type*} [∀ y, AddCommGroup (U y)] [∀ y, Module ℝ (U y)]
  [∀ y, TopologicalSpace (U y)] [TopologicalSpace (TotalSpace G U)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U J]

/-- **An operator cut off to where it vanishes is zero.** If `A s` vanishes on `O₁` for every test
`s` supported in `O₂`, and `f` and `g` are supported in `O₁` and `O₂`, then `f A g = 0`. -/
theorem smulLeftCLM_comp_comp_smulLeftCLM_eq_zero
    {A : BundleTest J G U →L[ℝ] BundleTest I F V} {O₁ : Set M} {O₂ : Set N}
    (hA : ∀ s : BundleTest J G U, closure {y | s y ≠ 0} ⊆ O₂ → ∀ x ∈ O₁, A s x = 0)
    {f : C^∞⟮I, M; ℝ⟯} {g : C^∞⟮J, N; ℝ⟯} (hf : tsupport f ⊆ O₁) (hg : tsupport g ⊆ O₂) :
    smulLeftCLM f ∘L A ∘L smulLeftCLM g = 0 := by
  refine ContinuousLinearMap.ext fun s ↦ BundleTest.ext fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smulLeftCLM_apply,
    _root_.zero_apply, BundleTest.zero_apply]
  by_cases hx : x ∈ tsupport f
  · rw [hA _ (((tsupport_smulLeftCLM_subset g s).trans inter_subset_left).trans hg) x (hf hx),
      smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

end Local

section Disjoint

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace G U)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U I]

open Filter Topology in
/-- **A local operator cut off to disjoint supports is zero.** If `A` is local, as differential
operators are, so that `A s` vanishes at every point near which `s` vanishes, and `f` and `g` have
disjoint supports, then `f A g = 0`. -/
theorem smulLeftCLM_comp_comp_smulLeftCLM_eq_zero_of_disjoint
    {A : BundleTest I G U →L[ℝ] BundleTest I F V}
    (hloc : ∀ (s : BundleTest I G U) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) → A s x = 0)
    {f g : C^∞⟮I, M; ℝ⟯} (hfg : Disjoint (tsupport f) (tsupport g)) :
    smulLeftCLM f ∘L A ∘L smulLeftCLM g = 0 :=
  smulLeftCLM_comp_comp_smulLeftCLM_eq_zero (fun s hs x hx ↦ hloc s x <| by
    -- A test supported in `tsupport g` vanishes near each point off `tsupport g`.
    filter_upwards [(_root_.isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
    exact not_not.1 fun h ↦ hy (hs (subset_closure h))) hfg.subset_compl_right subset_rfl

end Disjoint

/-! ### Multiplication of functionals -/

section Dual

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℝ W]

/-- The product `f T` of a continuous linear functional `T` on bundle tests with a smooth real
function `f`, defined by `(f T) s = T (f s)`: the transpose of multiplication of tests by `f`
(`TauCeti.BundleTest.smulLeftCLM`), as a continuous linear map for the topology of uniform
convergence on compact sets of tests. On the distributional sections of a bundle
(`TauCeti.BundleDistribution`) it extends the pointwise product of a section with `f`. -/
def smulLeftDualCLM (f : C^∞⟮I, M; ℝ⟯) :
    (BundleTest I F V →L_c[ℝ] W) →L[ℝ] BundleTest I F V →L_c[ℝ] W :=
  (smulLeftCLM f).precompCompactConvergenceCLM W

@[simp]
theorem smulLeftDualCLM_apply (f : C^∞⟮I, M; ℝ⟯) (T : BundleTest I F V →L_c[ℝ] W)
    (s : BundleTest I F V) : smulLeftDualCLM f T s = T (smulLeftCLM f s) :=
  (rfl)

/-- Multiplying a functional by the constant function `1` does nothing. -/
@[simp]
theorem smulLeftDualCLM_one (T : BundleTest I F V →L_c[ℝ] W) :
    smulLeftDualCLM (1 : C^∞⟮I, M; ℝ⟯) T = T := by
  ext s
  simp

/-- Multiplying a functional by `g` and then by `f` is multiplying it by `f g`. -/
@[simp]
theorem smulLeftDualCLM_smulLeftDualCLM (f g : C^∞⟮I, M; ℝ⟯) (T : BundleTest I F V →L_c[ℝ] W) :
    smulLeftDualCLM f (smulLeftDualCLM g T) = smulLeftDualCLM (f * g) T := by
  ext s
  simp [mul_comm]

/-- Multiplication of functionals by a sum of functions is the sum of the multiplications. -/
theorem smulLeftDualCLM_add (f g : C^∞⟮I, M; ℝ⟯) :
    smulLeftDualCLM (f + g) =
      (smulLeftDualCLM f + smulLeftDualCLM g : (BundleTest I F V →L_c[ℝ] W) →L[ℝ] _) := by
  ext T s
  simp [smulLeftCLM_add]

/-- Multiplication of functionals by a finite sum of functions is the sum of the multiplications. -/
theorem smulLeftDualCLM_sum {ι : Type*} (s : Finset ι) (f : ι → C^∞⟮I, M; ℝ⟯) :
    smulLeftDualCLM (∑ i ∈ s, f i) =
      (∑ i ∈ s, smulLeftDualCLM (f i) : (BundleTest I F V →L_c[ℝ] W) →L[ℝ] _) :=
  map_sum (AddMonoidHom.mk' (fun g : C^∞⟮I, M; ℝ⟯ ↦
    (smulLeftDualCLM g : (BundleTest I F V →L_c[ℝ] W) →L[ℝ] _)) smulLeftDualCLM_add) f s

/-- Multiplying a functional by a smooth function commutes with composing it with a continuous
linear map. -/
theorem smulLeftDualCLM_postcomp {W' : Type*} [AddCommGroup W'] [Module ℝ W'] [TopologicalSpace W']
    [IsTopologicalAddGroup W'] [ContinuousConstSMul ℝ W'] (f : C^∞⟮I, M; ℝ⟯) (L : W →L[ℝ] W')
    (T : BundleTest I F V →L_c[ℝ] W) :
    smulLeftDualCLM f (L.postcompCompactConvergenceCLM _ T) =
      L.postcompCompactConvergenceCLM _ (smulLeftDualCLM f T) := by
  ext s
  simp only [smulLeftDualCLM_apply, postcompCompactConvergenceCLM_apply_apply]

/-- A smooth multiple of a point mass is a point mass: `f δ_x ℓ = f(x) δ_x ℓ`. -/
@[simp]
theorem smulLeftDualCLM_delta (f : C^∞⟮I, M; ℝ⟯) (x : M) (ℓ : V x →L[ℝ] W) :
    smulLeftDualCLM f (delta x ℓ) = f x • delta (I := I) (F := F) x ℓ := by
  ext s
  simp

/-- **Cutting off a functional near a point.** For an open set `O ∋ x` of a Hausdorff manifold
modelled on a finite-dimensional space, there is a smooth function `ρ` with compact support in `O`
and equal to `1` near `x`: then `ρ T` and `T` differ by `(1 - ρ) T`, and `x` lies outside the
support of `1 - ρ`. -/
theorem exists_smulLeftDualCLM_eq_sub [FiniteDimensional ℝ E] [T2Space M] {O : Set M}
    (hO : IsOpen O) {x : M} (hx : x ∈ O) (T : BundleTest I F V →L_c[ℝ] W) :
    ∃ ρ : C^∞⟮I, M; ℝ⟯, IsCompact (tsupport ρ) ∧ tsupport ρ ⊆ O ∧
      ρ x ≠ 0 ∧ x ∉ tsupport ⇑(1 - ρ) ∧ smulLeftDualCLM ρ T = T - smulLeftDualCLM (1 - ρ) T := by
  obtain ⟨ρ, hρ, hρ1, hρc, hρs, -⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset I hO
      (singleton_subset_iff.2 hx)
  rw [nhdsSet_singleton] at hρ1
  let ρ' : C^∞⟮I, M; ℝ⟯ := ⟨ρ, hρ⟩
  refine ⟨ρ', hρc.isCompact, hρs, by simp [ρ', hρ1.self_of_nhds],
    notMem_tsupport_iff_eventuallyEq.2 (hρ1.mono fun y hy ↦ ?_), ?_⟩
  · rw [ContMDiffMap.coe_sub]
    simp [ρ', hy]
  · rw [eq_sub_iff_add_eq, ← _root_.add_apply, ← smulLeftDualCLM_add, add_sub_cancel,
      smulLeftDualCLM_one]

end Dual

end TauCeti.BundleTest

/-! ### Multiplication in charts -/

namespace Bundle.Trivialization

open TauCeti TauCeti.BundleTest

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)
  {g : E → ℝ}

/-- Multiplying the chart extension of a test function `φ` on the chart target by a smooth
function `f` gives the chart extension of `g φ`, for any smooth `g` equal to `f ∘ c⁻¹` where `φ`
does not vanish. -/
theorem smulLeftCLM_chartTestCLM (f : C^∞⟮I, M; ℝ⟯) (φ : 𝓓(⟨c.target, c.open_target⟩, F))
    (hg : ContDiff ℝ ∞ g) (hgφ : EqOn g (f ∘ c.symm) (support φ)) :
    smulLeftCLM f (t.chartTestCLM c hc hct φ) =
      t.chartTestCLM c hc hct (TestFunction.smulLeftCLM _ _ _ g φ) := by
  ext x
  by_cases hx : x ∈ c.source
  · rw [smulLeftCLM_apply, chartTestCLM_apply_of_mem _ _ _ _ _ hx,
      chartTestCLM_apply_of_mem _ _ _ _ _ hx, TestFunction.smulLeftCLM_apply_apply hg, map_smul]
    by_cases hφ : φ (c x) = 0
    · simp [hφ]
    · rw [hgφ hφ, comp_apply, c.left_inv hx]
  · simp [chartTestCLM_apply_of_notMem _ _ _ _ _ hx]

/-- Multiplied by a smooth function `f`, the chart extensions of two test functions on the chart
target agree if the test functions agree on the image of the support of `f`. -/
theorem smulLeftCLM_chartTestCLM_congr (f : C^∞⟮I, M; ℝ⟯)
    {φ₁ φ₂ : 𝓓(⟨c.target, c.open_target⟩, F)} (h : ∀ x ∈ support f, φ₁ (c x) = φ₂ (c x)) :
    smulLeftCLM f (t.chartTestCLM c hc hct φ₁) = smulLeftCLM f (t.chartTestCLM c hc hct φ₂) := by
  ext x
  rw [smulLeftCLM_apply, smulLeftCLM_apply]
  by_cases hx : x ∈ c.source
  · by_cases hfx : f x = 0
    · simp [hfx]
    rw [chartTestCLM_apply_of_mem _ _ _ _ _ hx, chartTestCLM_apply_of_mem _ _ _ _ _ hx, h x hfx]
  · simp [chartTestCLM_apply_of_notMem _ _ _ _ _ hx]

variable [FiniteDimensional ℝ F] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The local representative of a smooth multiple.** Over an open set `B` of the model space on
which the smooth function `g` equals `f ∘ c⁻¹`, the local representative of `f T` in the chart `c`
and the frame `t` is `g` times the local representative of `T`. -/
theorem restrictCLM_chartDistributionCLM_smulLeftDualCLM (f : C^∞⟮I, M; ℝ⟯)
    (T : BundleTest I F V →L_c[ℝ] W) {B : Opens E} (hg : ContDiff ℝ ∞ g)
    (hgB : EqOn g (f ∘ c.symm) B) :
    (Distribution.restrictCLM (t.chartDistributionCLM c hc hct (smulLeftDualCLM f T)) :
        𝓓'(B, F →L[ℝ] W)) =
      Distribution.smulLeftCLM _ _ _ g
        (Distribution.restrictCLM (t.chartDistributionCLM c hc hct T)) := by
  ext φ v
  simp only [Distribution.restrictCLM_apply, Distribution.smulLeftCLM_apply_apply,
    chartDistributionCLM_apply_apply, smulLeftDualCLM_apply]
  congr 1
  rw [smulLeftCLM_chartTestCLM t c hc hct f _ hg]
  · congr 1
    ext y
    by_cases hB : B ≤ ⟨c.target, c.open_target⟩ <;> simp [hg, hB, smul_smul]
  · -- The test function vanishes outside the support of `φ`, which lies in `B`.
    intro y hy
    refine hgB (φ.tsupport_subset (subset_tsupport _ fun hφ ↦ hy ?_))
    by_cases hB : B ≤ ⟨c.target, c.open_target⟩ <;> simp [hB, hφ]

/-- **Smooth multiples near a point of a chart.** Near every point `y` of the target of a smooth
chart `c` with smooth inverse there are an open neighbourhood `B` of `y` in the chart target and a
smooth function `g` on the model space with `g y = f (c⁻¹ y)`, such that over `B` the local
representative of `f T` is `g` times the local representative of `T`, for every functional `T`. -/
theorem exists_forall_restrictCLM_chartDistributionCLM_smulLeftDualCLM [FiniteDimensional ℝ E]
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (f : C^∞⟮I, M; ℝ⟯) {y : E}
    (hy : y ∈ c.target) :
    ∃ (B : Opens E) (g : E → ℝ) (_ : ContDiff ℝ ∞ g), y ∈ B ∧ B ≤ ⟨c.target, c.open_target⟩ ∧
      g y = f (c.symm y) ∧ ∀ T : BundleTest I F V →L_c[ℝ] W,
        (Distribution.restrictCLM (t.chartDistributionCLM c hc hct (smulLeftDualCLM f T)) :
          𝓓'(B, F →L[ℝ] W)) =
        Distribution.smulLeftCLM _ _ _ g
          (Distribution.restrictCLM (t.chartDistributionCLM c hc hct T)) := by
  -- Extend `f ∘ c⁻¹` from a neighbourhood of `y` with compact closure in the chart target.
  obtain ⟨B, hBo, hyB, hBs, hBc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    c.open_target (singleton_subset_iff.2 hy)
  have hfc : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn hcs)
  obtain ⟨g, hg, -, -, -, hgf⟩ :=
    hfc.exists_contDiff_eventuallyEq_on_isCompact hBc c.open_target hBs
  have hgB : EqOn g (f ∘ c.symm) B := fun z hz ↦ (hgf z (subset_closure hz)).eq_of_nhds
  exact ⟨⟨B, hBo⟩, g, hg, singleton_subset_iff.1 hyB, fun z hz ↦ hBs (subset_closure hz),
    hgB (singleton_subset_iff.1 hyB), fun T ↦
      t.restrictCLM_chartDistributionCLM_smulLeftDualCLM c hc hct f T hg hgB⟩

end Bundle.Trivialization
