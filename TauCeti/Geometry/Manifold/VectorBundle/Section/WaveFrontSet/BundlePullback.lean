/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.HomMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# Pulling distributional sections of vector bundles back along smooth maps

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, `V → Y` a smooth real vector bundle of finite rank and `T` a distributional
section of `V` (`TauCeti.BundleDistribution`). If no covector of the wave front set of `T` lies in
the normal set of `f`, that is, no `(f x, η)` in `WF(T)` has `η ∘ D f(x) = 0`, then `T` has a
pullback `f^* T` (`TauCeti.BundleDistribution.bundlePullback`), a distributional section of the
pullback bundle `f*V` over `X`, whose fibre over `x` is `V (f x)`. This is Hörmander's pullback of
distributions (Hörmander I, Theorem 8.2.4) for distributions with values in a vector bundle; the
scalar pullback is `TauCeti.BundleDistribution.pullback`.

The pullback is determined by contracting with smooth sections `σ` of the dual bundle
`Hom(V, ℝ)`. Such a contraction `⟨T, σ⟩` is a scalar distribution, the action of the bundle map
`σ : V → ℝ` on distributional sections (`TauCeti.BundleTest.precompHomDualCLM`), and it satisfies
the same wave front condition (`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_precompHomDualCLM`).
Writing `f^* σ` for the section `x ↦ σ (f x)` of the dual of `f*V`
(`ContMDiffSection.pullbackDual`), the pullback is the unique distributional section of `f*V` with

`⟨f^* T, f^* σ⟩ = f^* ⟨T, σ⟩`

for every `σ` (`TauCeti.BundleDistribution.precompHomDualCLM_pullbackDual_bundlePullback`,
`TauCeti.BundleDistribution.eq_bundlePullback_iff`). Its wave front set obeys Hörmander's bound
(`TauCeti.BundleDistribution.waveFrontSet_bundlePullback_subset`)

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`,

it is linear, and it extends the pullback `x ↦ u (f x)` of continuous sections `u` of `V`
(`TauCeti.BundleDistribution.bundlePullback_ofSection`).

## The construction

Near a point `y₀` of `Y`, cut off a frame `t⁻¹ bᵢ` of `V` and its dual frame `bᵢ* ∘ t` by the
same bump function `ψ`, equal to `1` near `y₀` and supported in the base set of `t`. This gives
smooth sections `eᵢ` of `V` and `σᵢ` of its dual with `∑ᵢ σᵢ(y)(v) eᵢ(y) = χ(y) v` for all `y` and
`v`, where `χ = ψ²` (`TauCeti.exists_sum_dual_apply_smul_eq_smul`). On the open set where `χ ∘ f`
is `1`, the pullback is the sum of the scalar pullbacks `f^* ⟨T, σᵢ⟩` multiplied by the sections
`f^* eᵢ` of `f*V`, that is, the image of `f^* ⟨T, σᵢ⟩` under the bundle map `ℝ → f*V`,
`r ↦ r f^* eᵢ` (`ContMDiffSection.toSpanSingleton`). The key identity is that this local
expression, applied to a scalar test `g` tensored with `f^* τ` for a smooth dual section `τ`, is
`f^* ⟨T, τ⟩ ((χ ∘ f) g)`: the scalar pullback commutes with multiplication by smooth functions
(`TauCeti.BundleDistribution.pullback_smulLeftDualCLM`) and with finite sums
(`TauCeti.BundleDistribution.pullback_sum`), and `∑ᵢ ⟨τ, eᵢ⟩ σᵢ = χ τ`. Since every test of `f*V`
supported where `χ ∘ f = 1` is the sum of its contractions with the `f^* eᵢ` tensored with the
`f^* σᵢ`, the local expressions built from two frames agree wherever both apply, and they glue to a
distributional section on `X` (`TauCeti.BundleTest.glue`).

Contractions and the products with sections are bundle maps, operators of order `0`, which do not
enlarge wave front sets (`TauCeti.BundleTest.waveFrontSet_precompHomDualCLM_subset`), so the wave
front bound follows from the scalar one near every point.

## Main declarations

* `ContMDiffSection.toSpanSingleton`, `ContMDiffSection.pullbackDual`: a section as a bundle map
  from the trivial line, and the pullback of a section of the dual bundle.
* `TauCeti.exists_sum_dual_apply_smul_eq_smul`: cut-off frames with their dual frames.
* `TauCeti.BundleDistribution.bundlePullback`: the pullback `f^* T`.
* `TauCeti.BundleDistribution.precompHomDualCLM_pullbackDual_bundlePullback`,
  `TauCeti.BundleDistribution.eq_bundlePullback_iff`: the characterization
  `⟨f^* T, f^* σ⟩ = f^* ⟨T, σ⟩`.
* `TauCeti.BundleDistribution.bundlePullback_add`, `TauCeti.BundleDistribution.bundlePullback_smul`:
  linearity.
* `TauCeti.BundleDistribution.bundlePullback_ofSection`: agreement with the pullback of continuous
  sections.
* `TauCeti.BundleDistribution.isMicrolocallySmoothAt_bundlePullback`,
  `TauCeti.BundleDistribution.waveFrontSet_bundlePullback_subset`: the wave front set of `f^* T`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.4 and §8.2 after it (the pullback on a manifold and for sections of
  vector bundles), and §6.3 (distributions with values in vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Proposition 5.1.
-/

public noncomputable section

open Bundle Set Function TopologicalSpace Filter
open scoped ContDiff Manifold Topology CompactConvergenceCLM

section Sections

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

namespace ContMDiffSection

/-- A smooth section `e` of a vector bundle `V`, read as the smooth bundle homomorphism
`ℝ → V`, `r ↦ r e`, from the trivial line bundle. -/
def toSpanSingleton [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [ContMDiffVectorBundle ∞ F V I] (e : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; ℝ →L[ℝ] F, fun x ↦ Trivial M ℝ x →L[ℝ] V x⟯ where
  toFun x := ContinuousLinearMap.toSpanSingleton ℝ (e x)
  contMDiff_toFun := (TauCeti.Manifold.contMDiff_hom_iff _).2 fun _ hg ↦
    (Bundle.Trivial.contMDiff_mk_iff.1 hg).2.smul_section e.contMDiff

@[simp]
theorem toSpanSingleton_apply [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [ContMDiffVectorBundle ∞ F V I] (e : Cₛ^∞⟮I; F, V⟯) (x : M) :
    e.toSpanSingleton x = ContinuousLinearMap.toSpanSingleton ℝ (e x) :=
  (rfl)

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [IsManifold I' ∞ N] [FiniteDimensional ℝ F] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ F V I]

/-- The pullback `x ↦ σ (g x)` of a smooth section `σ` of the dual bundle `Hom(V, ℝ)` along a smooth
map `g`, a smooth section of the dual `Hom(g*V, ℝ)` of the pullback bundle. -/
def pullbackDual (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (g : C^∞⟮I', N; I, M⟯) :
    Cₛ^∞⟮I'; F →L[ℝ] ℝ, fun x ↦ ((g : C(N, M)) *ᵖ V) x →L[ℝ] Trivial N ℝ x⟯ where
  toFun x := σ (g x)
  contMDiff_toFun := (TauCeti.Manifold.contMDiff_hom_iff (V := (g : C(N, M)) *ᵖ V)
    (W := Trivial N ℝ) _).2 fun _ hs ↦ Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
      (Bundle.Trivial.contMDiff_mk_iff.1 ((σ.contMDiff.comp g.contMDiff).clm_bundle_apply
        ((Bundle.Pullback.contMDiff_iff (g : C(N, M)) g.contMDiff).1 hs).2)).2⟩

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I ∞ M] in
theorem pullbackDual_apply (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (g : C^∞⟮I', N; I, M⟯) (x : N) :
    σ.pullbackDual g x = σ (g x) :=
  (rfl)

end ContMDiffSection

end Sections

namespace TauCeti

section Frame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- **Cut-off frames with their dual frames.** Near every point `x₀` there are finitely many smooth
sections `eᵢ` of `V` and `σᵢ` of its dual with `∑ᵢ σᵢ(x)(v) eᵢ(x) = χ(x) v` everywhere, for a smooth
function `χ` equal to `1` on a neighbourhood of `x₀`: cut off a frame of a trivialization at `x₀`
and its dual frame by the same bump function `ψ`, so that `χ = ψ²`. -/
theorem exists_sum_dual_apply_smul_eq_smul (x₀ : M) :
    ∃ (N : Set M) (χ : C^∞⟮I, M; ℝ⟯)
      (σ : Fin (Module.finrank ℝ F) → Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
      (e : Fin (Module.finrank ℝ F) → Cₛ^∞⟮I; F, V⟯),
      IsOpen N ∧ x₀ ∈ N ∧ (∀ x ∈ N, χ x = 1) ∧ ∀ x (v : V x), ∑ i, σ i x v • e i x = χ x • v := by
  let t := trivializationAt F V x₀
  let b := Module.finBasis ℝ F
  -- A bump function equal to `1` near `x₀` and supported in the base set of `t`.
  obtain ⟨φ, hφ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
    (t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀))).ex_mem
  let ψ : C^∞⟮I, M; ℝ⟯ := ⟨φ, φ.contMDiff⟩
  have hψ : tsupport ψ ⊆ t.baseSet := hφ
  let t' := trivializationAt (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] Trivial M ℝ x) x₀
  have hψ' : tsupport ψ ⊆ t'.baseSet := by
    simpa [t', hom_trivializationAt_baseSet] using hψ
  obtain ⟨N, hN, hNo, hx₀⟩ := eventually_nhds_iff.1 φ.eventuallyEq_one
  refine ⟨N, ⟨fun x ↦ ψ x * ψ x, ψ.contMDiff.mul ψ.contMDiff⟩,
    fun i ↦ t'.cutoffFrameSection ψ hψ' (b.coord i).toContinuousLinearMap,
    fun i ↦ t.cutoffFrameSection ψ hψ (b i), hNo, hx₀, fun x hx ↦ ?_, fun x v ↦ ?_⟩
  · have h1 : ψ x = 1 := hN x hx
    simp [h1]
  by_cases hx : x ∈ t.baseSet
  · -- The dual frame reads `v` through `t`: `σᵢ(x)(v) = ψ(x) bᵢ*(t v)`.
    have hσ : ∀ i, (t'.cutoffFrameSection ψ hψ' (b.coord i).toContinuousLinearMap) x v =
        ψ x * b.coord i (t.continuousLinearMapAt ℝ x v) := by
      intro i
      have hx' : x ∈ t'.baseSet := by simpa [t', hom_trivializationAt_baseSet] using hx
      rw [Bundle.Trivialization.cutoffFrameSection_apply,
        ← Trivialization.symmL_apply (R := ℝ) t' hx']
      simp only [t', hom_trivializationAt, Bundle.Trivialization.continuousLinearMap_symmL]
      simp [t]
    simp only [Bundle.Trivialization.cutoffFrameSection_apply] at hσ ⊢
    simp only [hσ, smul_smul, ContMDiffMap.coeFn_mk]
    calc ∑ i, (ψ x * b.coord i (t.continuousLinearMapAt ℝ x v) * ψ x) • t.symm x (b i)
        = (ψ x * ψ x) • t.symmL ℝ x
            (∑ i, b.repr (t.continuousLinearMapAt ℝ x v) i • b i) := by
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, Trivialization.symmL_apply (R := ℝ) t hx, smul_smul,
            Module.Basis.coord_apply]
          ring_nf
      _ = (ψ x * ψ x) • v := by
          rw [b.sum_repr, Trivialization.symmL_continuousLinearMapAt (R := ℝ) t hx]
  · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ h)
    simp [hψx]

end Frame

namespace BundleDistribution

variable {E E' X Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E') ∞ Y] [T2Space Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E')]
  {T : BundleDistribution 𝓘(ℝ, E') Y F V} {f : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, E'), Y⟯}

/-- The pairing `y ↦ σ y (e y)` of a smooth section of the dual of `V` with a smooth section of `V`,
a smooth function. -/
private def pairing (σ : Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯)
    (e : Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯) : C^∞⟮𝓘(ℝ, E'), Y; ℝ⟯ :=
  ⟨fun y ↦ σ y (e y), (Bundle.Trivial.contMDiff_mk_iff.1 (σ.contMDiff.clm_bundle_apply
    e.contMDiff)).2⟩

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ Y] [T2Space Y] [FiniteDimensional ℝ F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E')] in
@[simp]
private theorem pairing_apply (σ : Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯)
    (e : Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯) (y : Y) : pairing σ e y = σ y (e y) :=
  (rfl)

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ Y] [T2Space Y] in
/-- Contracting a scalar test with the dual section `f^* σ` and then with the section `f^* e` of
the pullback bundle multiplies it by the pairing of `σ` and `e`, composed with `f`. -/
private theorem precompHomCLM_toSpanSingleton_precompHomCLM_pullbackDual
    (σ : Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯)
    (e : Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯)
    (g : BundleTest 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial X ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) X x)) :
    BundleTest.precompHomCLM ℝ (DensityBundle 𝓘(ℝ, E) X) (e.pullback f).toSpanSingleton
        (BundleTest.precompHomCLM ℝ (DensityBundle 𝓘(ℝ, E) X) (σ.pullbackDual f) g) =
      BundleTest.smulLeftCLM ((pairing σ e).comp f) g := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun r ↦ ?_
  simp only [BundleTest.precompHomCLM_apply, BundleTest.smulLeftCLM_apply,
    ContMDiffSection.toSpanSingleton_apply, ContMDiffSection.pullbackDual_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul,
    smul_apply]
  -- A linear map out of the trivial line is determined by its value on `1`.
  have hG : ∀ c : ℝ, g x c = c • g x 1 := fun c ↦ by
    rw [← map_smul, smul_eq_mul, mul_one]
  -- The fibres of `f*V` and of the trivial line at `x` are `V (f x)` and `ℝ` only after unfolding
  -- `Bundle.Pullback` and `Bundle.Trivial`, so these rewrites go through `erw`.
  erw [ContinuousLinearMap.comp_apply, ContMDiffSection.pullback_apply, hG, hG r]
  simp only [smul_smul, ContMDiffMap.comp_apply, pairing_apply]
  -- The fibre of the trivial line at `x` is `ℝ`, with its own multiplication.
  exact congrArg (· • g x 1) (mul_comm _ _)

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ Y] [T2Space Y] in
/-- **Tests in a cut-off frame.** If `∑ᵢ σᵢ(y)(v) eᵢ(y) = χ(y) v`, then every test `s` of the
`f*V`-dual densities, multiplied by `χ ∘ f`, is the sum over `i` of its contraction with `f^* eᵢ`,
a scalar test, tensored with `f^* σᵢ`. -/
private theorem sum_precompHomCLM_pullbackDual_precompHomCLM_toSpanSingleton {ι : Type*}
    [Fintype ι] {χ : C^∞⟮𝓘(ℝ, E'), Y; ℝ⟯}
    {σ : ι → Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯}
    {e : ι → Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯} (he : ∀ y (v : V y), ∑ i, σ i y v • e i y = χ y • v)
    (s : DualDensityTest 𝓘(ℝ, E) X F ((f : C(X, Y)) *ᵖ V)) :
    ∑ i, BundleTest.precompHomCLM ℝ (DensityBundle 𝓘(ℝ, E) X) ((σ i).pullbackDual f)
        (BundleTest.precompHomCLM ℝ (DensityBundle 𝓘(ℝ, E) X) ((e i).pullback f).toSpanSingleton
          s) =
      BundleTest.smulLeftCLM (χ.comp f) s := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [BundleTest.sum_apply, sum_apply, BundleTest.precompHomCLM_apply,
    BundleTest.smulLeftCLM_apply, smul_apply, ContMDiffMap.comp_apply]
  -- Each term is `s x` applied to `σᵢ(f x)(w) eᵢ(f x)`. The fibre of `f*V` at `x` is `V (f x)` only
  -- after unfolding `Bundle.Pullback`, so the rewrites go through `erw`.
  have hterm : ∀ i, (((s x).comp (((e i).pullback f).toSpanSingleton x)).comp
      ((σ i).pullbackDual f x)) w = s x (σ i (f x) w • e i (f x)) := fun i ↦ by
    erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContMDiffSection.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContMDiffSection.pullback_apply, ContMDiffSection.pullbackDual_apply]
    rfl
  simp only [hterm]
  refine (map_sum (s x) (fun i ↦ σ i (f x) w • e i (f x)) Finset.univ).symm.trans ?_
  erw [he (f x) w]
  exact map_smul (s x) (χ (f x)) w

omit [T2Space Y] [FiniteDimensional ℝ F] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] in
/-- **Dual sections in a cut-off frame.** If `∑ᵢ σᵢ(y)(v) eᵢ(y) = χ(y) v`, then contracting a
functional on the `V`-dual density tests with the dual sections `⟨τ, eᵢ⟩ σᵢ` and adding up is
contracting it with `τ` and multiplying by `χ`. -/
private theorem sum_smulLeftDualCLM_pairing_precompHomDualCLM {ι : Type*} [Fintype ι]
    {χ : C^∞⟮𝓘(ℝ, E'), Y; ℝ⟯}
    {σ : ι → Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯}
    {e : ι → Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯} (he : ∀ y (v : V y), ∑ i, σ i y v • e i y = χ y • v)
    (τ : Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯)
    (T : BundleDistribution 𝓘(ℝ, E') Y F V) :
    ∑ i, BundleTest.smulLeftDualCLM (pairing τ (e i))
        (BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E') Y) ℝ (σ i) T) =
      BundleTest.smulLeftDualCLM χ
        (BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E') Y) ℝ τ T) := by
  ext g
  simp only [sum_apply, BundleTest.smulLeftDualCLM_apply,
    BundleTest.precompHomDualCLM_apply, ← map_sum]
  congr 1
  refine BundleTest.ext fun y ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [BundleTest.sum_apply, sum_apply, BundleTest.precompHomCLM_apply,
    BundleTest.smulLeftCLM_apply, ContinuousLinearMap.comp_apply, smul_apply, pairing_apply]
  -- A linear map out of the trivial line is determined by its value on `1`.
  have hG : ∀ c : ℝ, g y c = c • g y 1 := fun c ↦ by
    rw [← map_smul, smul_eq_mul, mul_one]
  have hsum : ∑ i, τ y (e i y) * σ i y v = χ y * τ y v := by
    rw [← smul_eq_mul (χ y), ← map_smul, ← he y v, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  -- The arguments of `g y` lie in the trivial line `Trivial Y ℝ y`, which is `ℝ` only after
  -- unfolding, so the rewrites go through `erw`.
  erw [Finset.sum_congr rfl fun i _ ↦ congrArg (τ y (e i y) • ·) (hG (σ i y v)), hG (τ y v)]
  simp only [smul_smul, ← Finset.sum_smul, hsum]

variable [LindelofSpace Y] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E'] in
/-- **The wave front condition for contractions.** If no covector of the wave front set of `T`
lies in the normal set of `f`, the same holds for the contraction `⟨T, σ⟩` of `T` with a smooth
section `σ` of the dual bundle, a scalar distribution, so that `⟨T, σ⟩` has a pullback along
`f`. -/
theorem comp_mfderiv_ne_zero_precompHomDualCLM
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0)
    (σ : Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯) :
    ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E')
        (BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E') Y) ℝ σ T), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0 :=
  fun p hp ↦ h p (BundleTest.waveFrontSet_precompHomDualCLM_subset σ T hp)

omit [LindelofSpace Y] in
/-- Pullbacks of equal scalar distributions are equal, whatever the proofs of the wave front
condition. -/
private theorem pullback_congr_eq {S S' : BundleDistribution 𝓘(ℝ, E') Y ℝ (Trivial Y ℝ)}
    (hSS' : S = S')
    (hS : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') S, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0)
    (hS' : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') S', ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) :
    S.pullback f hS = S'.pullback f hS' := by
  subst hSS'
  rfl

variable (T f) in
/-- The pullback of `T` built from a cut-off frame `eᵢ` of `V` and its dual frame `σᵢ`: the sum of
the scalar pullbacks `f^* ⟨T, σᵢ⟩` multiplied by the sections `f^* eᵢ` of `f*V`. -/
private def framePullback
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) {ι : Type*} [Fintype ι]
    (σ : ι → Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯)
    (e : ι → Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯) : BundleDistribution 𝓘(ℝ, E) X F ((f : C(X, Y)) *ᵖ V) :=
  ∑ i, BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E) X) ℝ ((e i).pullback f).toSpanSingleton
    (pullback (BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E') Y) ℝ (σ i) T) f
      (comp_mfderiv_ne_zero_precompHomDualCLM h (σ i)))

/-- The frame pullback of `T`, applied to a scalar test `g` tensored with `f^* τ`, is the scalar
pullback `f^* ⟨T, τ⟩` applied to `(χ ∘ f) g`. -/
private theorem framePullback_precompHomCLM_pullbackDual
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) {ι : Type*} [Fintype ι]
    {χ : C^∞⟮𝓘(ℝ, E'), Y; ℝ⟯}
    {σ : ι → Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯}
    {e : ι → Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯} (he : ∀ y (v : V y), ∑ i, σ i y v • e i y = χ y • v)
    (τ : Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯)
    (g : BundleTest 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial X ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) X x)) :
    framePullback T f h σ e
        (BundleTest.precompHomCLM ℝ (DensityBundle 𝓘(ℝ, E) X) (τ.pullbackDual f) g) =
      pullback (BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E') Y) ℝ τ T) f
        (comp_mfderiv_ne_zero_precompHomDualCLM h τ) (BundleTest.smulLeftCLM (χ.comp f) g) := by
  simp only [framePullback, sum_apply, BundleTest.precompHomDualCLM_apply,
    precompHomCLM_toSpanSingleton_precompHomCLM_pullbackDual, ← BundleTest.smulLeftDualCLM_apply]
  -- Move the functions `⟨τ, eᵢ⟩ ∘ f` inside the pullbacks and add up.
  have hT' : ∀ i, ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') (BundleTest.smulLeftDualCLM
      (pairing τ (e i)) (BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E') Y) ℝ (σ i) T)),
      ∀ x, f x = p.proj → p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0 := fun i p hp ↦
    comp_mfderiv_ne_zero_precompHomDualCLM h (σ i) p
      (BundleTest.waveFrontSet_smulLeftDualCLM_subset _ _ hp).1
  have hsum : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') (∑ i, BundleTest.smulLeftDualCLM
      (pairing τ (e i)) (BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E') Y) ℝ (σ i) T)),
      ∀ x, f x = p.proj → p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0 := by
    rw [sum_smulLeftDualCLM_pairing_precompHomDualCLM he τ T]
    exact fun p hp ↦ comp_mfderiv_ne_zero_precompHomDualCLM h τ p
      (BundleTest.waveFrontSet_smulLeftDualCLM_subset _ _ hp).1
  simp_rw [← pullback_smulLeftDualCLM]
  rw [← sum_apply, ← pullback_sum Finset.univ hT' hsum,
    pullback_congr_eq (sum_smulLeftDualCLM_pairing_precompHomDualCLM he τ T) hsum
      (fun p hp ↦ comp_mfderiv_ne_zero_precompHomDualCLM h τ p
        (BundleTest.waveFrontSet_smulLeftDualCLM_subset _ _ hp).1),
    pullback_smulLeftDualCLM χ (comp_mfderiv_ne_zero_precompHomDualCLM h τ),
    BundleTest.smulLeftDualCLM_apply]

/-- **Independence of the frame.** Two frame pullbacks of `T` agree on the tests supported where
both cutoff functions are `1`. -/
private theorem framePullback_apply_eq
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {χ χ' : C^∞⟮𝓘(ℝ, E'), Y; ℝ⟯}
    {σ : ι → Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯}
    {e : ι → Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯} (he : ∀ y (v : V y), ∑ i, σ i y v • e i y = χ y • v)
    {σ' : κ → Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯}
    {e' : κ → Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯} (he' : ∀ y (v : V y), ∑ k, σ' k y v • e' k y = χ' y • v)
    {s : DualDensityTest 𝓘(ℝ, E) X F ((f : C(X, Y)) *ᵖ V)}
    (hχ : ∀ x ∈ closure {x | s x ≠ 0}, χ (f x) = 1)
    (hχ' : ∀ x ∈ closure {x | s x ≠ 0}, χ' (f x) = 1) :
    framePullback T f h σ e s = framePullback T f h σ' e' s := by
  -- Expand `s` in the second frame.
  have hs := sum_precompHomCLM_pullbackDual_precompHomCLM_toSpanSingleton he' s
  rw [show BundleTest.smulLeftCLM (χ'.comp f) s = s by
    simpa using BundleTest.sum_smulLeftCLM_eq_self {()} (s := s) (χ := fun _ ↦ χ'.comp f)
      (by simpa using hχ')] at hs
  conv_lhs => rw [← hs]
  rw [map_sum]
  simp only [framePullback_precompHomCLM_pullbackDual h he]
  simp only [framePullback, sum_apply, BundleTest.precompHomDualCLM_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  -- The cutoff `χ ∘ f` is `1` on the support of each contraction of `s`.
  simpa using BundleTest.sum_smulLeftCLM_eq_self {()} (χ := fun _ ↦ χ.comp f)
    (s := BundleTest.precompHomCLM ℝ (DensityBundle 𝓘(ℝ, E) X) ((e' k).pullback f).toSpanSingleton
      s) (by
    simpa using fun x hx ↦ hχ x (BundleTest.closure_precompHomCLM_ne_zero_subset
      ((e' k).pullback f).toSpanSingleton s hx))

variable (E' F V) in
/-- A cut-off frame of `V` near `y₀`, with its dual frame and the square `χ` of the cutoff. -/
private structure CutoffFrame (y₀ : Y) where
  N : Set Y
  χ : C^∞⟮𝓘(ℝ, E'), Y; ℝ⟯
  σ : Fin (Module.finrank ℝ F) → Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯
  e : Fin (Module.finrank ℝ F) → Cₛ^∞⟮𝓘(ℝ, E'); F, V⟯
  isOpen : IsOpen N
  mem : y₀ ∈ N
  eq_one : ∀ y ∈ N, χ y = 1
  sum_eq : ∀ y (v : V y), ∑ i, σ i y v • e i y = χ y • v

variable (E' F V) in
/-- A choice of cut-off frame of `V` at every point. -/
private def cutoffFrame (y₀ : Y) : CutoffFrame E' F V y₀ :=
  Classical.choice <| by
    obtain ⟨N, χ, σ, e, h₁, h₂, h₃, h₄⟩ :=
      exists_sum_dual_apply_smul_eq_smul (I := 𝓘(ℝ, E')) (F := F) (V := V) y₀
    exact ⟨⟨N, χ, σ, e, h₁, h₂, h₃, h₄⟩⟩

variable (F V f) in
/-- The preimages under `f` of the sets on which the chosen cutoffs are `1`, an open cover of
`X`. -/
private def frameCover (y₀ : Y) : Opens X :=
  ⟨f ⁻¹' (cutoffFrame E' F V y₀).N, (cutoffFrame E' F V y₀).isOpen.preimage f.contMDiff.continuous⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] [LindelofSpace Y] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] in
private theorem iSup_frameCover : ⨆ y₀, frameCover F V f y₀ = ⊤ :=
  eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨f x, (cutoffFrame E' F V (f x)).mem⟩

variable (T f) in
/-- **The pullback of a distributional section of a vector bundle along a smooth map**
(Hörmander I, Theorem 8.2.4 and §8.2 after it). Let `T` be a distributional section of a vector
bundle `V → Y` such that no covector `(f x, η)` of its wave front set satisfies `η ∘ D f(x) = 0`.
Then `f^* T` is the distributional section of the pullback bundle `f*V` over `X` characterized by
`⟨f^* T, f^* σ⟩ = f^* ⟨T, σ⟩` for every smooth section `σ` of the dual bundle of `V`, where on the
right `f^*` is the pullback of scalar distributions
(`TauCeti.BundleDistribution.precompHomDualCLM_pullbackDual_bundlePullback`,
`TauCeti.BundleDistribution.eq_bundlePullback_iff`). -/
def bundlePullback
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) :
    BundleDistribution 𝓘(ℝ, E) X F ((f : C(X, Y)) *ᵖ V) :=
  BundleTest.glue (U := frameCover F V f)
    (T := fun y₀ ↦ framePullback T f h (cutoffFrame E' F V y₀).σ (cutoffFrame E' F V y₀).e)
    iSup_frameCover fun y₀ y₁ _ hs ↦ framePullback_apply_eq h (cutoffFrame E' F V y₀).sum_eq
      (cutoffFrame E' F V y₁).sum_eq (fun _ hx ↦ (cutoffFrame E' F V y₀).eq_one _ (hs hx).1)
      (fun _ hx ↦ (cutoffFrame E' F V y₁).eq_one _ (hs hx).2)

/-- On the tests supported in a member of the frame cover, the pullback is the frame pullback. -/
private theorem bundlePullback_apply_of_tsupport_subset
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) (y₀ : Y)
    {s : DualDensityTest 𝓘(ℝ, E) X F ((f : C(X, Y)) *ᵖ V)}
    (hs : closure {x | s x ≠ 0} ⊆ frameCover F V f y₀) :
    T.bundlePullback f h s =
      framePullback T f h (cutoffFrame E' F V y₀).σ (cutoffFrame E' F V y₀).e s :=
  BundleTest.glue_apply_of_tsupport_subset _ _ y₀ hs

/-- **The defining property of the pullback**: for every smooth section `σ` of the dual of `V`,
the contraction of `f^* T` with the pulled back section `f^* σ` is the pullback of the scalar
distribution `⟨T, σ⟩`, `⟨f^* T, f^* σ⟩ = f^* ⟨T, σ⟩`. -/
theorem precompHomDualCLM_pullbackDual_bundlePullback
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0)
    (σ : Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯) :
    BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E) X) ℝ (σ.pullbackDual f)
        (T.bundlePullback f h) =
      pullback (BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E') Y) ℝ σ T) f
        (comp_mfderiv_ne_zero_precompHomDualCLM h σ) := by
  refine BundleTest.eq_of_forall_tsupport_subset (U := frameCover F V f) iSup_frameCover
    fun y₀ g hg ↦ ?_
  rw [BundleTest.precompHomDualCLM_apply, bundlePullback_apply_of_tsupport_subset h y₀
    ((BundleTest.closure_precompHomCLM_ne_zero_subset _ g).trans hg),
    framePullback_precompHomCLM_pullbackDual h (cutoffFrame E' F V y₀).sum_eq]
  -- The cutoff `χ ∘ f` is `1` on the support of `g`.
  congr 1
  simpa using BundleTest.sum_smulLeftCLM_eq_self {()} (s := g)
    (χ := fun _ ↦ (cutoffFrame E' F V y₀).χ.comp f)
    (by simpa using fun x hx ↦ (cutoffFrame E' F V y₀).eq_one _ (hg hx))

/-- **Characterization of the pullback.** A distributional section `S` of `f*V` is `f^* T` exactly
when `⟨S, f^* σ⟩ = f^* ⟨T, σ⟩` for every smooth section `σ` of the dual of `V`. -/
theorem eq_bundlePullback_iff
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0)
    {S : BundleDistribution 𝓘(ℝ, E) X F ((f : C(X, Y)) *ᵖ V)} :
    S = T.bundlePullback f h ↔
      ∀ σ : Cₛ^∞⟮𝓘(ℝ, E'); F →L[ℝ] ℝ, fun y ↦ V y →L[ℝ] Trivial Y ℝ y⟯,
        BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E) X) ℝ (σ.pullbackDual f) S =
          pullback (BundleTest.precompHomDualCLM ℝ (DensityBundle 𝓘(ℝ, E') Y) ℝ σ T) f
            (comp_mfderiv_ne_zero_precompHomDualCLM h σ) := by
  refine ⟨fun hS σ ↦ hS ▸ precompHomDualCLM_pullbackDual_bundlePullback h σ, fun hS ↦ ?_⟩
  rw [bundlePullback, BundleTest.eq_glue_iff]
  intro y₀ s hs
  -- Expand `s` in the frame at `y₀`, on whose cover member it is supported.
  have hs' := sum_precompHomCLM_pullbackDual_precompHomCLM_toSpanSingleton
    (cutoffFrame E' F V y₀).sum_eq s
  rw [show BundleTest.smulLeftCLM ((cutoffFrame E' F V y₀).χ.comp f) s = s by
    simpa using BundleTest.sum_smulLeftCLM_eq_self {()} (s := s)
      (χ := fun _ ↦ (cutoffFrame E' F V y₀).χ.comp f)
      (by simpa using fun x hx ↦ (cutoffFrame E' F V y₀).eq_one _ (hs hx))] at hs'
  conv_lhs => rw [← hs']
  simp only [map_sum, ← BundleTest.precompHomDualCLM_apply, hS]
  simp [framePullback, sum_apply]

/-- The pullback is additive. -/
theorem bundlePullback_add {S : BundleDistribution 𝓘(ℝ, E') Y F V}
    (hS : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') S, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0)
    (hT : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) :
    (S + T).bundlePullback f (fun p hp ↦
      (mem_of_subset_of_mem (BundleTest.waveFrontSet_add_subset S T) hp).elim (hS p) (hT p)) =
      S.bundlePullback f hS + T.bundlePullback f hT := by
  refine ((eq_bundlePullback_iff _).2 fun σ ↦ ?_).symm
  rw [map_add, precompHomDualCLM_pullbackDual_bundlePullback,
    precompHomDualCLM_pullbackDual_bundlePullback, ← pullback_add]
  exact pullback_congr_eq (map_add _ S T).symm _ _

/-- The pullback is homogeneous. -/
theorem bundlePullback_smul (a : ℝ)
    (hT : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) :
    (a • T).bundlePullback f (fun p hp ↦
      hT p (mem_of_subset_of_mem (BundleTest.waveFrontSet_smul_subset a T) hp)) =
      a • T.bundlePullback f hT := by
  refine ((eq_bundlePullback_iff _).2 fun σ ↦ ?_).symm
  rw [map_smul, precompHomDualCLM_pullbackDual_bundlePullback, ← pullback_smul]
  exact pullback_congr_eq (map_smul _ a T).symm _ _

/-- **Agreement with the pullback of sections.** For a continuous section `u` of `V` whose
distributional section satisfies the wave front condition, for instance a smooth one, the pullback
along `f` of the distributional section of `u` is the distributional section of the pulled back
section `x ↦ u (f x)` of `f*V`. -/
theorem bundlePullback_ofSection [SigmaCompactSpace X] [SigmaCompactSpace Y] {u : (y : Y) → V y}
    (hu : Continuous fun y ↦ TotalSpace.mk' F y (u y))
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') (ofSection 𝓘(ℝ, E') F u), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) :
    (ofSection 𝓘(ℝ, E') F u).bundlePullback f h =
      ofSection 𝓘(ℝ, E) F (W := (f : C(X, Y)) *ᵖ V) fun x ↦ u (f x) := by
  -- The pulled back section is continuous: its projection and its lift to `V` are.
  have hfu : Continuous fun x ↦ TotalSpace.mk' F (E := (f : C(X, Y)) *ᵖ V) x (u (f x)) :=
    (inducing_pullbackTotalSpaceEmbedding F V (f : C(X, Y))).continuous_iff.2
      (continuous_id.prodMk (hu.comp f.contMDiff.continuous))
  refine ((eq_bundlePullback_iff h).2 fun σ ↦ ?_).symm
  have hσu : Continuous fun y ↦ σ y (u y) :=
    continuous_snd.comp ((Trivial.homeomorphProd Y ℝ).continuous.comp
      (σ.contMDiff.continuous.clm_bundle_apply hu))
  rw [BundleTest.precompHomDualCLM_ofSection _ hfu,
    pullback_congr_eq (BundleTest.precompHomDualCLM_ofSection σ hu) _
      (by rw [← BundleTest.precompHomDualCLM_ofSection σ hu]
          exact comp_mfderiv_ne_zero_precompHomDualCLM h σ),
    pullback_ofSection hσu]
  rfl

variable [LindelofSpace X]

/-- **The wave front set of the pullback, pointwise** (Hörmander I, Theorem 8.2.4). Let `ξ ≠ 0` be
a covector at `x ∈ X`. If `T` is microlocally smooth at every covector `η` at `f x` with
`η ∘ D f(x) = ξ`, then `f^* T` is microlocally smooth at `ξ`. -/
theorem isMicrolocallySmoothAt_bundlePullback
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0)
    {x : X} {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hT : ∀ η : TangentSpace 𝓘(ℝ, E') (f x) →L[ℝ] ℝ, η ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x = ξ →
      BundleTest.IsMicrolocallySmoothAt T (f x) η) :
    BundleTest.IsMicrolocallySmoothAt (T.bundlePullback f h) x ξ := by
  -- Near `x`, `f^* T` is the frame pullback at `f x`, a sum of sections of `f*V` times scalar
  -- pullbacks; the difference vanishes near `x`.
  let D := cutoffFrame E' F V (f x)
  rw [← add_sub_cancel (framePullback T f h D.σ D.e) (T.bundlePullback f h)]
  refine BundleTest.IsMicrolocallySmoothAt.add ?_ ?_
  · refine BundleTest.IsMicrolocallySmoothAt.sum _ fun i _ ↦ ?_
    refine BundleTest.IsMicrolocallySmoothAt.precompHomDualCLM _ ?_
    exact isMicrolocallySmoothAt_pullback _ hξ fun η hη ↦ (hT η hη).precompHomDualCLM (D.σ i)
  · have hD : x ∉ BundleTest.dsupport (T.bundlePullback f h - framePullback T f h D.σ D.e) :=
      BundleTest.notMem_dsupport_iff.2 ⟨frameCover F V f (f x), (frameCover F V f (f x)).isOpen,
        D.mem, BundleTest.isVanishingOn_iff.2 fun s hs ↦ by
          simp [bundlePullback_apply_of_tsupport_subset h (f x) hs, D]⟩
    exact BundleTest.isMicrolocallySmoothAt_of_notMem_dsupport hD ξ

/-- **The wave front set of the pullback** (Hörmander I, Theorem 8.2.4). Every covector `ξ` at `x`
in the wave front set of `f^* T` is `η ∘ D f(x)` for a covector `η` at `f x` in the wave front set
of `T`:

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`. -/
theorem waveFrontSet_bundlePullback_subset
    (h : ∀ p ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T, ∀ x, f x = p.proj →
      p.snd ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x ≠ 0) :
    BundleTest.waveFrontSet 𝓘(ℝ, E) (T.bundlePullback f h) ⊆
      {p | ∃ η : TangentSpace 𝓘(ℝ, E') (f p.proj) →L[ℝ] ℝ,
        TotalSpace.mk (f p.proj) η ∈ BundleTest.waveFrontSet 𝓘(ℝ, E') T ∧
          η ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f p.proj = p.snd} := by
  intro p hp
  obtain ⟨hne, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns (isMicrolocallySmoothAt_bundlePullback h hne fun η hη ↦ ?_)
  by_contra hη'
  refine hcon ⟨η, BundleTest.mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hne ?_, hη'⟩, hη⟩
  have h0' : η = 0 := h0
  rw [← hη, h0', ContinuousLinearMap.zero_comp]

end BundleDistribution

end TauCeti
