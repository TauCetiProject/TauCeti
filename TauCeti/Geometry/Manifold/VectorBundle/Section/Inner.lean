/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.Complex
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Pointwise inner products of sections of Riemannian bundles

Let `V` be a real vector bundle over a manifold `M` whose fibres carry inner products. Two sections
`s` and `t` of `V` have a pointwise inner product `x ↦ ⟪s x, t x⟫`. If one of them has compact
support, so does this function, and for a continuous Riemannian bundle it is continuous, hence
integrable for every measure that is finite on compact sets. For a `C^n` Riemannian bundle, pairing
with a fixed `C^n` section `τ` is a map `t ↦ ⟪t, τ⟫` from `C^n` sections to `C^n` functions, linear
over `C^n(M)` (`ContMDiffSection.innerSection`). If `V` is a complex bundle, the complex-linear
extension `⟪s x, r x⟫_ℂ = ⟪s x, r x⟫ - i ⟪s x, i r x⟫` of `⟪s x, ·⟫` is a complex-valued `C^n`
function (`ContMDiffSection.complexInner`), complex-linear in `r`
(`ContMDiffSection.complexInnerSection`); when multiplication by `i` preserves the inner products,
it is the Hermitian metric whose real part they are.

Over a compact manifold, a complex bundle of finite rank has a finite *Parseval frame*: finitely
many smooth sections `s k` with `y = ∑ₖ ⟪s k x, y⟫_ℂ • s k x` for every vector `y` of every fibre
(`TauCeti.exists_sum_extendRCLike_innerₗ_smul_eq`). Every smooth section `u` is then the finite
sum `∑ₖ ⟪s k, u⟫_ℂ • s k` of the frame sections with smooth coefficients
(`ContMDiffSection.sum_complexInnerSection_smul_eq`), which reduces operators
between bundles to finitely many operators on complex-valued functions.

For a locally finite measure that is positive on open sets of a Hausdorff σ-compact manifold, the
pairing `∫ ⟪s, u⟫ dμ` with compactly supported smooth sections `s` separates smooth sections
(`ContMDiffSection.eq_zero_of_forall_integral_inner_eq_zero`): pairing `u` with `φ u` for compactly
supported smooth functions `φ` shows that the continuous function `⟪u, u⟫` vanishes.

## Main results

* `ContMDiffSection.innerSection`: pairing with a fixed section, linear over the smooth functions.
* `ContMDiffSection.complexInnerSection`: the complex pairing with a fixed section of a complex
  bundle, complex-linear.
* `ContMDiffSection.integrable_inner`: the pointwise inner product of two sections, one of which
  has compact support, is integrable; `ContMDiff.integrable_inner_bundle` is its form for sections
  given as functions.
* `ContMDiffSection.eq_zero_of_forall_integral_inner_eq_zero`: the fundamental lemma for sections,
  a smooth section pairing to zero with every compactly supported smooth section vanishes.
* `TauCeti.exists_sum_extendRCLike_innerₗ_smul_eq`: a complex bundle of finite rank over a compact
  manifold has a finite Parseval frame of smooth sections.
* `ContMDiffSection.sum_complexInnerSection_smul_eq`: the expansion `u = ∑ₖ ⟪s k, u⟫_ℂ • s k` of a
  section in a Parseval frame.
-/

public section

open MeasureTheory Bundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞ω}

omit [VectorBundle ℝ F V] in
/-- The pointwise inner product of two sections, one of which has compact support, has compact
support. -/
theorem hasCompactSupport_inner {s t : Cₛ^n⟮I; F, V⟯}
    (h : IsCompact s.tsupport ∨ IsCompact t.tsupport) :
    HasCompactSupport fun x ↦ ⟪s x, t x⟫ := by
  rcases h with h | h
  · exact .intro' h s.isClosed_tsupport fun x hx ↦ by simp [s.eq_zero_of_notMem_tsupport hx]
  · exact .intro' h t.isClosed_tsupport fun x hx ↦ by simp [t.eq_zero_of_notMem_tsupport hx]

section InnerSection

variable [IsContMDiffRiemannianBundle I n F V]

/-- Pairing with a fixed `C^n` section `τ` of a `C^n` Riemannian bundle, `t ↦ ⟪t, τ⟫`, as a map
from `C^n` sections to `C^n` functions, linear over the `C^n` functions. -/
def innerSection (τ : Cₛ^n⟮I; F, V⟯) : Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; ℝ⟯] C^n⟮I, M; ℝ⟯ where
  toFun t := ⟨fun x ↦ ⟪t x, τ x⟫, t.contMDiff.inner_bundle τ.contMDiff⟩
  -- On the right, the functions built by the anonymous constructor elaborate as subtype elements,
  -- which `ContMDiffMap.coe_add` and `ContMDiffMap.coe_mul` do not match, so the pointwise sum and
  -- product of the two sides are identified by unfolding.
  map_add' t₁ t₂ := by
    ext x
    simp only [coe_add, Pi.add_apply, ContMDiffMap.coeFn_mk, inner_add_left]
    rfl
  map_smul' g t := by
    ext x
    simp only [smul_apply, ContMDiffMap.coeFn_mk, RingHom.id_apply, real_inner_smul_left]
    rfl

@[simp]
theorem innerSection_apply (τ t : Cₛ^n⟮I; F, V⟯) (x : M) : innerSection τ t x = ⟪t x, τ x⟫ :=
  (rfl)

end InnerSection

variable [IsContinuousRiemannianBundle F V]

/-- The pointwise inner product of two continuous sections of a continuous Riemannian bundle is
continuous. -/
theorem continuous_inner (s t : Cₛ^n⟮I; F, V⟯) : Continuous fun x ↦ ⟪s x, t x⟫ :=
  s.contMDiff.continuous.inner_bundle t.contMDiff.continuous

/-- The pointwise inner product of two sections of a continuous Riemannian bundle, one of which has
compact support, is integrable for a measure that is finite on compact sets. -/
theorem integrable_inner [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ]
    {s t : Cₛ^n⟮I; F, V⟯} (h : IsCompact s.tsupport ∨ IsCompact t.tsupport) :
    Integrable (fun x ↦ ⟪s x, t x⟫) μ :=
  (continuous_inner s t).integrable_of_hasCompactSupport (hasCompactSupport_inner h)

/-- The pointwise inner product of two `C^n` sections of a continuous Riemannian bundle, given as
functions, one of which has compact support, is integrable for a measure that is finite on compact
sets. This is `ContMDiffSection.integrable_inner` for sections that are not bundled. -/
theorem _root_.ContMDiff.integrable_inner_bundle [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {s t : Π x, V x} (hs : CMDiff n (T% s))
    (ht : CMDiff n (T% t))
    (h : IsCompact (closure {x | s x ≠ 0}) ∨ IsCompact (closure {x | t x ≠ 0})) :
    Integrable (fun x ↦ ⟪s x, t x⟫) μ :=
  integrable_inner (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)
    (by simpa only [tsupport_def, coeFn_mk] using h)

/-- **The fundamental lemma for sections.** For a locally finite measure that is positive on open
sets of a Hausdorff σ-compact manifold, a smooth section of a continuous Riemannian bundle that
pairs to zero with every compactly supported smooth section vanishes. -/
theorem eq_zero_of_forall_integral_inner_eq_zero [MeasurableSpace M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BorelSpace M] {μ : Measure M}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {u : Cₛ^∞⟮I; F, V⟯}
    (h : ∀ s : Cₛ^∞⟮I; F, V⟯, IsCompact s.tsupport → ∫ x, ⟪s x, u x⟫ ∂μ = 0) : u = 0 := by
  have hcont := continuous_inner u u
  -- The continuous function `⟪u, u⟫` has zero integral against every test function `φ`, since
  -- this integral is the pairing of `u` with the compactly supported section `φ u`.
  have hae : ∀ᵐ x ∂μ, ⟪u x, u x⟫ = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hcont.locallyIntegrable
      fun φ hφ hφc ↦ ?_
    let ψ : C^∞⟮I, M; ℝ⟯ := ⟨φ, hφ⟩
    have hc := smul_function_mem_compactlySupported_of_hasCompactSupport ψ hφc u
    rw [← h _ (mem_compactlySupported.1 hc)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_apply, real_inner_smul_left, smul_eq_mul]
    simp only [ψ, ContMDiffMap.coeFn_mk]
  have hu := (hcont.ae_eq_iff_eq μ continuous_const).1 hae
  exact ext fun x ↦ inner_self_eq_zero.1 (congr_fun hu x)

end ContMDiffSection

/-! ### The complex pairing of sections of complex bundles -/

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {n : ℕ∞ω} [IsContMDiffRiemannianBundle I n F V]

/-- The complex pairing `x ↦ ⟪s x, r x⟫_ℂ = ⟪s x, r x⟫ - i ⟪s x, i r x⟫` of two `C^n` sections of
a complex bundle whose fibres carry real inner products, the complex-linear extension of
`⟪s x, ·⟫` (`Module.Dual.extendRCLike`), as a complex-valued `C^n` function. When multiplication
by `i` preserves the inner products, it is the Hermitian metric whose real part they are
(`TauCeti.extendRCLike_innerₗ_smul_left`, `TauCeti.conj_extendRCLike_innerₗ`). -/
noncomputable def complexInner (s r : Cₛ^n⟮I; F, V⟯) : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s x)) (r x), by
    have h₁ := s.contMDiff.inner_bundle r.contMDiff
    have h₂ := s.contMDiff.inner_bundle (Complex.I • r).contMDiff
    refine ((Complex.ofRealCLM.contMDiff.comp h₁).sub
      ((contMDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contMDiff.comp h₂))).congr
      fun x ↦ ?_
    simp [TauCeti.extendRCLike_innerₗ_apply]⟩

@[simp]
theorem complexInner_apply (s r : Cₛ^n⟮I; F, V⟯) (x : M) :
    complexInner s r x = Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s x)) (r x) :=
  (rfl)

/-- Pairing with a fixed `C^n` section `s` of a complex bundle, `r ↦ (x ↦ ⟪s x, r x⟫_ℂ)`
(`ContMDiffSection.complexInner`), as a complex-linear map from `C^n` sections to complex-valued
`C^n` functions. -/
noncomputable def complexInnerSection (s : Cₛ^n⟮I; F, V⟯) :
    Cₛ^n⟮I; F, V⟯ →ₗ[ℂ] C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun := complexInner s
  map_add' r r' := by
    ext x
    simp
  map_smul' c r := by
    ext x
    simp [ContMDiffMap.complex_smul_apply]

@[simp]
theorem complexInnerSection_apply (s r : Cₛ^n⟮I; F, V⟯) (x : M) :
    complexInnerSection s r x = Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s x)) (r x) :=
  (rfl)

/-- **Expansion of sections in a Parseval frame.** If sections `s k` satisfy
`y = ∑ₖ ⟪s k x, y⟫_ℂ • s k x` for every vector `y` of every fibre, then every section `u` is the
finite sum `∑ₖ ⟪s k, u⟫_ℂ • s k` of the `s k` with complex-valued `C^n` coefficients. Such
frames exist over a compact manifold (`TauCeti.exists_sum_extendRCLike_innerₗ_smul_eq`). -/
theorem sum_complexInnerSection_smul_eq {ι : Type*} [Fintype ι] {s : ι → Cₛ^n⟮I; F, V⟯}
    (hs : ∀ x (y : V x), ∑ k, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s k x)) y • s k x = y)
    (u : Cₛ^n⟮I; F, V⟯) : ∑ k, complexInnerSection (s k) u • s k = u :=
  ext fun x ↦ by
    simp only [coe_sum, Finset.sum_apply, smul_apply_of_normedAlgebra, complexInnerSection_apply,
      hs]

end ContMDiffSection

/-! ### Finite Parseval frames over a compact manifold -/

section Parseval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- **Finite Parseval frames.** Let `V` be a smooth vector bundle of finite rank over a compact
Hausdorff finite-dimensional manifold `M`, whose fibres are complex vector spaces and carry smooth
real inner products.
There are finitely many smooth sections `s k` of `V` such that every vector `y` of every fibre
`V x` is

`y = ∑ₖ ⟪s k x, y⟫_ℂ • s k x`,

for the complex-linear extensions `⟪v, y⟫_ℂ = ⟪v, y⟫ - i ⟪v, i y⟫` of `⟪v, ·⟫`. -/
theorem TauCeti.exists_sum_extendRCLike_innerₗ_smul_eq :
    ∃ (N : ℕ) (s : Fin N → Cₛ^∞⟮I; F, V⟯), ∀ x (y : V x),
      ∑ k, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s k x)) y • s k x = y := by
  -- Real orthonormal frames `e x` near every point `x`, and functions `gᵢ` supported in finitely
  -- many of these neighbourhoods with `∑ᵢ gᵢ² = 1`. The frame is `(2^{-1/2} gᵢ e (c i) a)`.
  choose N hN _ e he using fun x : M ↦ TauCeti.exists_nhds_orthonormal_sections
    (I := I) (n := ∞) (F := F) (V := V) x
  obtain ⟨ι, _, c, g, hg, hg1⟩ := isCompact_univ.exists_sum_sq_eq_one I (U := N) fun x _ ↦ hN x
  let t : ι × Fin (Module.finrank ℝ F) → Cₛ^∞⟮I; F, V⟯ :=
    fun p ↦ (Real.sqrt 2⁻¹ • g p.1) • e (c p.1) p.2
  refine ⟨Fintype.card (ι × Fin (Module.finrank ℝ F)),
    fun k ↦ t ((Fintype.equivFin _).symm k), fun x y ↦ ?_⟩
  rw [(Fintype.equivFin _).symm.sum_comp
    (fun p ↦ Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (t p x)) y • t p x)]
  -- Both sides have the same image under every complex-linear functional `l`, by the expansion
  -- of `l` in the orthonormal frames.
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l ↦ ?_)
  rw [map_sub, sub_eq_zero, map_sum, Fintype.sum_prod_type,
    ← TauCeti.sum_sum_mul_extendRCLike_innerₗ_eq (hg1 x (Set.mem_univ x))
      (fun i hi ↦ he (c i) x ((hg i).2 (subset_tsupport _ hi))) l y]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : ((Real.sqrt 2⁻¹ : ℝ) : ℂ) ^ 2 = 2⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [t, ContMDiffSection.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [TauCeti.extendRCLike_innerₗ_apply, TauCeti.extendRCLike_innerₗ_apply]
  simp only [real_inner_smul_left, LinearMap.map_smul_of_tower, Complex.real_smul]
  push_cast
  linear_combination (g i x : ℂ) ^ 2 * l (e (c i) a x) *
    ((⟪e (c i) a x, y⟫ : ℂ) - Complex.I * (⟪e (c i) a x, Complex.I • y⟫ : ℂ)) * h2

end Parseval
