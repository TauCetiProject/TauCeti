/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Pushforward
public import TauCeti.Geometry.Manifold.ContMDiffMap.ChartPreimage
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization

/-!
# The wave front set of a pushforward of distribution densities

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, and let `T` be a continuous linear functional on the tests
`TauCeti.BundleTest I G (Bundle.Trivial X G)`, the compactly supported smooth maps `X → G` for a
finite-dimensional `G`: for `G = ℝ`, a distribution density on `X`. Its values lie in a field `𝕜`
between `ℝ` and `ℂ`, so that real and complex distribution densities are treated together; the
complex case does not follow from the real one, since the wave front set of a real-valued functional
is symmetric under `ξ ↦ -ξ` (`TauCeti.BundleTest.mk_neg_mem_waveFrontSet_iff`) and that of a
complex-valued one need not be. Such a functional is pushed forward along `f` with a compactly
supported smooth cutoff `χ`, as `f_* (χ T) : s ↦ T (χ (s ∘ f))`
(`TauCeti.BundleTest.cutoffPushforwardCLM`), and, when `f` is proper on the support of `T`, without
a cutoff (`TauCeti.BundleTest.pushforward`). This file proves Hörmander's bound for their wave front
sets (`TauCeti.BundleTest.waveFrontSet`):

`WF(f_* (χ T)) ⊆ {(f x, η) | x ∈ supp χ ∩ supp T, η ∘ D f(x) = 0 or (x, η ∘ D f(x)) ∈ WF(T)}`.

Covectors are pulled back along the differential `D f(x) = mfderiv I J f x`, and the covectors
`η ≠ 0` with `η ∘ D f(x) = 0`, which occur at the critical points of `f`, cannot be omitted: along
a constant map the pushforward of a smooth density is a point mass, whose wave front set is all of
the nonzero covectors at the point (`Distribution.waveFrontSet_cutoffPushforwardCLM_const`, in
coordinates). When `D f(x)` is surjective on `supp χ ∩ supp T`, or on `supp T` for the pushforward
without a cutoff, they do not occur.

The same bound holds for distribution densities with values in a vector bundle. For a smooth vector
bundle `V → Y` with finite-dimensional fibre, a functional `T` on the tests of the pullback bundle
`f*V` over `X` is pushed forward to a functional on the tests of `V`, as
`f_* (χ T) : s ↦ T (χ f^*s)` (`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`) and, when `f` is
proper on the support of `T`, as `TauCeti.BundleTest.Pullback.pushforward`. For `V = B*` these are
the `𝕜`-valued distribution densities with values in `f*B` and in `B`, that is, in `f*B ⊗_ℝ 𝕜` and
in `B ⊗_ℝ 𝕜`. Their wave front sets obey the same bound
(`TauCeti.BundleTest.Pullback.waveFrontSet_cutoffPushforwardCLM_subset`,
`TauCeti.BundleTest.Pullback.waveFrontSet_pushforward_subset`), also with the fixed cones
`f_* (Γ, supp χ)` and `f_* (Γ, C)`.

## The argument

The statement is local in `Y`. Fix a chart `c'` at `y`. The points of `supp χ ∩ supp T` over `y`
form a compact set, which a finite smooth partition of unity `ρ` splits among charts `c` of `X`
whose sources `f` maps into the source of `c'`. The piece `(1 - ∑ ρ) χ` of the cutoff vanishes near
all these points
(`HasCompactSupport.exists_tsupport_subset_notMem_image_tsupport_one_sub_sum_mul`), so its
pushforward vanishes near `y`
(`TauCeti.BundleTest.dsupport_cutoffPushforwardCLM_subset`) and is microlocally smooth there
(`TauCeti.BundleTest.isMicrolocallySmoothAt_of_notMem_dsupport`). For a piece supported in the
source of a chart `c`, the components of `f_* (ρ χ T)` in `c'` are the Euclidean pushforwards of the
components of `T` in `c` along `Φ = c' ∘ f ∘ c⁻¹`, with the cutoff `(ρ χ) ∘ c⁻¹`, so the Euclidean
theorem `Distribution.IsMicrolocallySmoothAt.cutoffPushforwardCLM` applies to them. Covectors
match: the transpose of `DΦ` takes `η` read in `c'` to `η ∘ D f(x)` read in `c`
(`OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm`). The supports correspond as
well (`Bundle.Trivialization.dsupport_chartComponent_inter_target_subset`).

For bundle values, the frame of `f*V` over the source of `c` is the pullback `f*t'` of a frame `t'`
of `V` over the source of `c'`. It reads the fibre `(f*V)_x = V_(f x)` as `t'` reads `V_(f x)`
(`Bundle.Trivialization.pullback_symmL_apply`), so the components of `f_* (ρ χ T)` in `c'` and `t'`
are again the Euclidean pushforwards of the components of `T` in `c` and `f*t'`. The passage from
the charts to the manifold only uses that the pushforwards `Q χ T` with cutoffs satisfy
`Q (ψ χ) T = Q χ (ψ T)` and `supp (Q χ T) ⊆ f (supp χ ∩ supp T)`, so the two cases share it.

## Main results

* `TauCeti.BundleTest.IsMicrolocallySmoothAt.cutoffPushforwardCLM`: if for every
  `x ∈ supp χ ∩ supp T` with `f x = y` the covector `η ∘ D f(x)` is nonzero and `T` is microlocally
  smooth at it, then `f_* (χ T)` is microlocally smooth at `(y, η)`.
* `TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset`: the wave front bound above.
* `ContMDiffMap.covectorPushforward`: the cone
  `f_* (Γ, K) = {(f x, η) | x ∈ K, (x, η ∘ D f(x)) ∈ Γ, or η ≠ 0 and η ∘ D f(x) = 0}`, and
  `TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`: the bound above
  with the cone `f_* (Γ, supp χ)`, which does not depend on `T`, when the wave front set of `T` lies
  in `Γ`.
* `ContMDiffMap.covectorPushforward_comp`: `(g ∘ f)_* (Γ, K) = g_* (f_* (Γ, K), f(K))`.
* `TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset_of_surjective`: when `D f(x)` is
  surjective on `supp χ ∩ supp T`, the bound
  `WF(f_* (χ T)) ⊆ {(f x, η) | x ∈ supp χ ∩ supp T, (x, η ∘ D f(x)) ∈ WF(T)}`.
* `TauCeti.BundleTest.waveFrontSet_pushforward_subset`: the same bound for the pushforward `f_* T`
  along a map proper on the support of `T`, with `x` ranging over the support of `T`,
  `TauCeti.BundleTest.waveFrontSet_pushforward_subset_of_surjective`: the bound without the
  covectors `η ∘ D f(x) = 0` when `D f(x)` is surjective on the support of `T`, and
  `TauCeti.BundleTest.waveFrontSet_pushforward_subset_covectorPushforward`: the bound with the
  cone `f_* (Γ, C)` when `T` is supported in `C` and its wave front set lies in `Γ`.
* `TauCeti.BundleTest.Pullback.isMicrolocallySmoothAt_cutoffPushforwardCLM`,
  `TauCeti.BundleTest.Pullback.waveFrontSet_cutoffPushforwardCLM_subset`,
  `TauCeti.BundleTest.Pullback.waveFrontSet_cutoffPushforwardCLM_subset_of_surjective`,
  `TauCeti.BundleTest.Pullback.waveFrontSet_pushforward_subset`,
  `TauCeti.BundleTest.Pullback.waveFrontSet_pushforward_subset_of_surjective`,
  `TauCeti.BundleTest.Pullback.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`,
  `TauCeti.BundleTest.Pullback.waveFrontSet_pushforward_subset_covectorPushforward`: the same
  results for the pushforward of functionals on the tests of a pullback bundle `f*V`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward) and §8.2 (the wave front set
  on a manifold, after Theorem 8.2.4).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, §3 (pushforward
  along maps proper on the support).
-/

public section

noncomputable section

open Set Filter Function TopologicalSpace Complex Distribution ContinuousLinearMap
open scoped Manifold ContDiff Distributions Topology InnerProduct CompactConvergenceCLM

/-! ### The pushforward of a set of covectors -/

namespace ContMDiffMap

open Bundle

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]
  {n : ℕ∞ω} {f : C^n⟮I, X; J, Y⟯} {K : Set X} {Γ : Set (TauCeti.CotangentBundle I X)}

variable (f K Γ) in
/-- The **pushforward `f_* (Γ, K)` of a set `Γ` of covectors of `X` over a set `K`** along `f`: the
covectors `η` at points `f x`, `x ∈ K`, whose pullback `η ∘ D f(x)` lies in `Γ`, together with the
nonzero covectors `η` at such points with `η ∘ D f(x) = 0`. For smooth `f`, by Hörmander's bound, it
contains the wave front set of the pushforward `f_* (χ T)` whenever `supp χ ⊆ K` and the wave front
set of `T` lies in `Γ`
(`TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`).
This is the manifold version of `TauCeti.covectorPushforward`. -/
def covectorPushforward : Set (TauCeti.CotangentBundle J Y) :=
  {p | ∃ x ∈ K, f x = p.proj ∧ (TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ Γ ∨
    (p.snd ≠ 0 ∧ p.snd ∘L mfderiv I J f x = 0))}

@[simp]
theorem mem_covectorPushforward {p : TauCeti.CotangentBundle J Y} :
    p ∈ f.covectorPushforward K Γ ↔ ∃ x ∈ K, f x = p.proj ∧
      (TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ Γ ∨
        (p.snd ≠ 0 ∧ p.snd ∘L mfderiv I J f x = 0)) :=
  Iff.rfl

/-- `f_* (Γ, K)` is monotone in `K` and in `Γ`. -/
theorem covectorPushforward_mono {K' : Set X} {Γ' : Set (TauCeti.CotangentBundle I X)}
    (hK : K ⊆ K') (hΓ : Γ ⊆ Γ') : f.covectorPushforward K Γ ⊆ f.covectorPushforward K' Γ' :=
  fun _ ⟨x, hx, hxp, h⟩ ↦ ⟨x, hK hx, hxp, h.imp_left fun h ↦ hΓ h⟩

/-- The pushforward of a cone of covectors is a cone. -/
theorem smul_mem_covectorPushforward
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
    {p : TauCeti.CotangentBundle J Y} (hp : p ∈ f.covectorPushforward K Γ) {t : ℝ} (ht : 0 < t) :
    TotalSpace.mk p.proj (t • p.snd) ∈ f.covectorPushforward K Γ := by
  obtain ⟨x, hx, hxp, h⟩ := hp
  refine ⟨x, hx, hxp, h.imp (fun h ↦ ?_) fun h ↦ ⟨smul_ne_zero ht.ne' h.1, ?_⟩⟩
  · exact hcone _ h t ht
  · exact (congrArg (t • ·) h.2).trans (smul_zero t)

/-- If `Γ` contains no zero covector, neither does `f_* (Γ, K)`. -/
theorem ne_zero_of_mem_covectorPushforward (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
    {p : TauCeti.CotangentBundle J Y} (hp : p ∈ f.covectorPushforward K Γ) : p.snd ≠ 0 := by
  obtain ⟨x, -, -, h | h⟩ := hp
  · intro hp0
    exact hΓ0 _ h ((congrArg (· ∘L mfderiv I J f x) hp0).trans (ContinuousLinearMap.zero_comp _))
  · exact h.1

/-- The covectors of `f_* (Γ, K)` lie over `f(K)`. -/
theorem proj_mem_image_of_mem_covectorPushforward {p : TauCeti.CotangentBundle J Y}
    (hp : p ∈ f.covectorPushforward K Γ) : p.proj ∈ f '' K :=
  let ⟨x, hx, hxp, _⟩ := mem_covectorPushforward.1 hp
  ⟨x, hx, hxp⟩

/-- **Pushing covectors forward is functorial** for `C^n` maps, `n ≠ 0`:
`(g ∘ f)_* (Γ, K) = g_* (f_* (Γ, K), f(K))`, since `ζ ∘ D (g ∘ f)(x) = (ζ ∘ D g(f x)) ∘ D f(x)`. -/
theorem covectorPushforward_comp {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {L : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z]
    [ChartedSpace H'' Z] (hn : n ≠ 0) (g : C^n⟮J, Y; L, Z⟯) (f : C^n⟮I, X; J, Y⟯) (K : Set X)
    (Γ : Set (TauCeti.CotangentBundle I X)) :
    (g.comp f).covectorPushforward K Γ =
      g.covectorPushforward (f '' K) (f.covectorPushforward K Γ) := by
  -- The base point `z` of `ζ` is kept general, so that the chain rule rewrites the conditions.
  have hcomp (x : X) {z : Z} (ζ : TangentSpace L z →L[ℝ] ℝ) :
      ζ ∘L mfderiv I L (g.comp f) x = (ζ ∘L mfderiv J L g (f x)) ∘L mfderiv I J f x := by
    rw [ContMDiffMap.mfderiv_comp hn g f x]
    exact (ContinuousLinearMap.comp_assoc _ _ _).symm
  ext ⟨z, ζ⟩
  simp only [mem_covectorPushforward, hcomp]
  constructor
  · rintro ⟨x, hx, hz, h⟩
    refine ⟨f x, ⟨x, hx, rfl⟩, hz, ?_⟩
    by_cases h0 : ζ ∘L mfderiv J L g (f x) = 0
    · by_cases hζ : ζ = 0
      · exact Or.inl ⟨x, hx, rfl, Or.inl (h.resolve_right fun h ↦ h.1 hζ)⟩
      · exact Or.inr ⟨hζ, h0⟩
    · exact Or.inl ⟨x, hx, rfl, h.imp_right fun h ↦ ⟨h0, h.2⟩⟩
  · rintro ⟨y, hy, hz, ⟨x, hx, rfl, h⟩ | ⟨hζ, h0⟩⟩
    · exact ⟨x, hx, hz, h.imp_right fun h ↦ ⟨fun hζ ↦ h.1 ((congrArg
        (· ∘L mfderiv J L g (f x)) hζ).trans (ContinuousLinearMap.zero_comp _)), h.2⟩⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, hz, Or.inr ⟨hζ, by rw [h0, ContinuousLinearMap.zero_comp]⟩⟩

/-- The covectors of an open subset `U` whose image in `T*X` lies in `Γ`, pushed forward along the
inclusion of `U`, lie in `Γ`. -/
theorem covectorPushforward_subtypeVal_subset (U : Opens X) (C : Set U) :
    covectorPushforward (subtypeVal U : C^n⟮I, U; I, X⟯) C
      (TauCeti.CotangentBundle.openInclusion U ⁻¹' Γ) ⊆ Γ := by
  rintro ⟨y, η⟩ hp
  obtain ⟨x, -, rfl, h⟩ := mem_covectorPushforward.1 hp
  -- `subtypeVal U` coerces to `Subtype.val` by `rfl` (`coe_subtypeVal`); rewriting the coercion
  -- itself would also rewrite the base point of the covector, on which `η`'s type depends.
  rw [show mfderiv I I (subtypeVal U : U → X) x = _ from
    TauCeti.Manifold.mfderiv_subtype_val x] at h
  have hη : TauCeti.CotangentBundle.openInclusion U (TotalSpace.mk x
      (η ∘L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap)) =
        TotalSpace.mk (x : X) η :=
    TauCeti.CotangentBundle.ext (TauCeti.CotangentBundle.proj_openInclusion U _) fun v ↦
      (TauCeti.CotangentBundle.openInclusion_snd_apply U _ v).trans
        (congrArg η ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).apply_symm_apply v))
  rcases h with h | ⟨h0, h⟩
  · rwa [mem_preimage, hη] at h
  · refine absurd ?_ h0
    have := (TauCeti.CotangentBundle.openInclusion_snd_eq_zero_iff U (z := TotalSpace.mk x
      (η ∘L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap))).2 h
    rwa [hη] at this

end ContMDiffMap

namespace TauCeti.BundleTest

open Bundle Bundle.Trivialization InnerProductSpace

variable {E H X E' H' Y G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

section Chart

variable {c : OpenPartialHomeomorph X E} {c' : OpenPartialHomeomorph Y E'}
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
  (hc' : ContMDiffOn J 𝓘(ℝ, E') ∞ c' c'.source)
  (hcs' : ContMDiffOn 𝓘(ℝ, E') J ∞ c'.symm c'.target)
  (f : C^∞⟮I, X; J, Y⟯)

include hc hcs hc' hcs' in
/-- **Microlocal smoothness of a pushforward, in charts.** Let `χ` be a cutoff supported in the
source of a chart `c` of `X` and over the source of a chart `c'` of `Y`, and let `y` lie in the
source of `c'`. Let `T` be a functional on the tests of a bundle over `X` with a frame `t`, and `S`
one on the tests of a bundle over `Y` with a frame `t'`, whose components in `c'` are the Euclidean
pushforwards of the components of `T` in `c` along `c' ∘ f ∘ c⁻¹`, with a cutoff supported in
`c (supp χ)`. If for every `x ∈ supp χ ∩ supp T` with `f x = y` the pullback `η ∘ D f(x)` is
nonzero and `T` is microlocally smooth at it, then `S` is microlocally smooth at `(y, η)`. -/
private theorem isMicrolocallySmoothAt_of_forall_chartComponent_eq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V₁ : X → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [∀ x, TopologicalSpace (V₁ x)] [TopologicalSpace (TotalSpace F V₁)]
    [FiberBundle F V₁] [VectorBundle ℝ F V₁] [ContMDiffVectorBundle ∞ F V₁ I]
    {V₂ : Y → Type*} [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)]
    [∀ y, TopologicalSpace (V₂ y)] [TopologicalSpace (TotalSpace F V₂)]
    [FiberBundle F V₂] [VectorBundle ℝ F V₂] [ContMDiffVectorBundle ∞ F V₂ J]
    {t : Trivialization F (π F V₁)} [MemTrivializationAtlas t]
    {t' : Trivialization F (π F V₂)} [MemTrivializationAtlas t']
    (hct : c.source ⊆ t.baseSet) (hct' : c'.source ⊆ t'.baseSet) {χ : C^∞⟮I, X; ℝ⟯}
    (hχc : tsupport χ ⊆ c.source ∩ f ⁻¹' c'.source) {χ' : 𝓓(f.chartPreimage c c', ℝ)}
    (hχ'L : tsupport χ' ⊆ c '' tsupport χ) {T : BundleTest I F V₁ →L_c[ℝ] 𝕜}
    {S : BundleTest J F V₂ →L_c[ℝ] 𝕜}
    (hS : ∀ v, t'.chartComponent c' hc' hct' S v =
      Distribution.cutoffPushforwardCLM χ' (c' ∘ f ∘ c.symm) (f.contDiffOn_chartPreimage hcs hc')
        (restrictCLM (t.chartComponent c hc hct T v)))
    {y : Y} (hy : y ∈ c'.source) {η : TangentSpace J y →L[ℝ] ℝ}
    (h : ∀ x ∈ tsupport χ ∩ dsupport T, f x = y →
      η ∘L mfderiv I J f x ≠ 0 ∧ IsMicrolocallySmoothAt T x (η ∘L mfderiv I J f x)) :
    IsMicrolocallySmoothAt S y η := by
  refine (isMicrolocallySmoothAt_iff _ hc' hcs' hct' hy η).2 fun v ↦ ?_
  rw [hS v]
  refine IsMicrolocallySmoothAt.cutoffPushforwardCLM (c'.map_source hy) fun z hz hzy ↦ ?_
  -- The point `z` is `c x` for some `x ∈ supp χ ∩ supp T` with `f x = y`.
  obtain ⟨x, hxχ, rfl⟩ := hχ'L hz.1
  have hxc : x ∈ c.source := (hχc hxχ).1
  have hfx : f x ∈ c'.source := (hχc hxχ).2
  have hxy : f x = y := c'.injOn hfx hy (by simpa [c.left_inv hxc] using hzy)
  have hxT : x ∈ dsupport T := by
    have hz₂ := hz.2
    rw [funext (restrictCLM_apply (t.chartComponent c hc hct T v))] at hz₂
    simpa [c.left_inv hxc] using t.dsupport_chartComponent_inter_target_subset c hc hct T v
      ⟨Distribution.dsupport_comp_monoCLM_subset _ hz₂, c.map_source hxc⟩
  subst hxy
  obtain ⟨hne, hT⟩ := h x ⟨hxχ, hxT⟩ rfl
  rw [OpenPartialHomeomorph.adjoint_fderiv_toDual_symm_comp_mfderiv_symm hxc hfx
    ((hcs.contMDiffAt (c.open_target.mem_nhds (c.map_source hxc))).mdifferentiableAt (by simp))
    (f.contMDiff.mdifferentiableAt (by simp))
    ((hc'.contMDiffAt (c'.open_source.mem_nhds hfx)).mdifferentiableAt (by simp))
    ((hcs'.contMDiffAt (c'.open_target.mem_nhds (c'.map_source hfx))).mdifferentiableAt
      (by simp)) η]
  refine ⟨mt (c.toDual_symm_comp_mfderiv_symm_eq_zero_iff hc hcs hxc).1 hne, ?_⟩
  rw [isInvariantMicrolocalRegularity_isMicrolocallySmoothAt.restrictCLM_iff f.chartPreimage_le
    (χ'.tsupport_subset hz.1)]
  exact (isMicrolocallySmoothAt_iff T hc hcs hct hxc _).1 hT v

section Scalar

variable {t : Trivialization G (π G (Trivial X G))} [MemTrivializationAtlas t]
  {t' : Trivialization G (π G (Trivial Y G))} [MemTrivializationAtlas t']
  (hct : c.source ⊆ t.baseSet) (hct' : c'.source ⊆ t'.baseSet)

include hcs in
/-- For a cutoff `χ` supported in the source of `c` and over the source of `c'`, the components of
`f_* (χ T)` in `c'` are the Euclidean pushforwards of the components of `T` in `c` along
`c' ∘ f ∘ c⁻¹`, with the cutoff `χ ∘ c⁻¹`. -/
theorem chartComponent_cutoffPushforwardCLM_eq {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ)
    (hχc : tsupport χ ⊆ c.source ∩ f ⁻¹' c'.source) {χ' : 𝓓(f.chartPreimage c c', ℝ)}
    (hχ' : ∀ z ∈ f.chartPreimage c c', χ' z = χ (c.symm z))
    (T : BundleTest I G (Trivial X G) →L_c[ℝ] 𝕜) (v : G) :
    t'.chartComponent c' hc' hct' (cutoffPushforwardCLM χ hχ f T) v =
      Distribution.cutoffPushforwardCLM χ' (c' ∘ f ∘ c.symm) (f.contDiffOn_chartPreimage hcs hc')
        (restrictCLM (t.chartComponent c hc hct T v)) := by
  obtain rfl := Bundle.Trivial.eq_trivialization X G t
  obtain rfl := Bundle.Trivial.eq_trivialization Y G t'
  ext φ
  simp only [chartComponent_apply, Distribution.cutoffPushforwardCLM_apply, restrictCLM_apply,
    cutoffPushforwardCLM_apply]
  congr 2
  refine BundleTest.ext fun x ↦ ?_
  have hχx (hx : x ∉ c.source ∩ f ⁻¹' c'.source) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχc h)
  rw [cutoffCompCLM_apply]
  by_cases hx : x ∈ c.source
  · rw [chartTestCLM_apply_of_mem _ _ _ _ _ hx]
    by_cases hfx : f x ∈ c'.source
    · have hz : c x ∈ f.chartPreimage c c' := f.map_mem_chartPreimage hx hfx
      rw [chartTestCLM_apply_of_mem _ _ _ _ _ hfx]
      simp [TestFunction.coe_monoCLM_of_le le_rfl f.chartPreimage_le,
        TestFunction.cutoffCompCLM_apply, hχ' _ hz, c.left_inv hx, smul_smul]
    · have hz : c x ∉ f.chartPreimage c c' := fun h ↦
        hfx (by simpa [c.left_inv hx] using (f.mem_chartPreimage.1 h).2)
      rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hfx]
      simp [TestFunction.coe_monoCLM_of_le le_rfl f.chartPreimage_le,
        image_eq_zero_of_notMem_tsupport fun h ↦ hz (χ'.tsupport_subset h)]
  · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hx, hχx fun h ↦ hx h.1]
    simp

end Scalar

section Bundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {t' : Trivialization F (π F V)} [MemTrivializationAtlas t'] (hct' : c'.source ⊆ t'.baseSet)
  (hcf : c.source ⊆ (t'.pullback (ContinuousMap.ofClass f)).baseSet)

include hcs in
/-- For a cutoff `χ` supported in the source of `c` and over the source of `c'`, the components in
`c'` and a frame `t'` of `V` of the pushforward `f_* (χ T)` of a functional `T` on the tests of
`f*V` are the Euclidean pushforwards along `c' ∘ f ∘ c⁻¹`, with the cutoff `χ ∘ c⁻¹`, of the
components of `T` in `c` and the pulled-back frame `f*t'`. -/
private theorem chartComponent_pullbackCutoffPushforwardCLM_eq {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) (hχc : tsupport χ ⊆ c.source ∩ f ⁻¹' c'.source)
    {χ' : 𝓓(f.chartPreimage c c', ℝ)} (hχ' : ∀ z ∈ f.chartPreimage c c', χ' z = χ (c.symm z))
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] 𝕜) (v : F) :
    t'.chartComponent c' hc' hct' (Pullback.cutoffPushforwardCLM χ hχ f T) v =
      Distribution.cutoffPushforwardCLM χ' (c' ∘ f ∘ c.symm) (f.contDiffOn_chartPreimage hcs hc')
        (restrictCLM ((t'.pullback (ContinuousMap.ofClass f)).chartComponent c hc hcf T v)) := by
  ext φ
  simp only [chartComponent_apply, Distribution.cutoffPushforwardCLM_apply, restrictCLM_apply]
  refine congrArg _ ((Pullback.cutoffPushforwardCLM_apply χ hχ f T _).trans (congrArg T ?_))
  refine BundleTest.ext (V := (ContinuousMap.ofClass f) *ᵖ V) fun x ↦ ?_
  have hχx (hx : x ∉ c.source ∩ f ⁻¹' c'.source) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχc h)
  refine (Pullback.cutoffCompCLM_apply χ hχ f _ x).trans ?_
  by_cases hx : x ∈ c.source
  · rw [chartTestCLM_apply_of_mem _ _ _ _ _ hx]
    by_cases hfx : f x ∈ c'.source
    · have hz : c x ∈ f.chartPreimage c c' := f.map_mem_chartPreimage hx hfx
      rw [chartTestCLM_apply_of_mem _ _ _ _ _ hfx]
      rw [pullback_symmL_apply]
      simp only [ContinuousMap.coe_ofClass, TestFunction.postcompCLM_apply, Function.comp_apply,
        toSpanSingleton_apply, map_smul, smul_smul,
        TestFunction.coe_monoCLM_of_le le_rfl f.chartPreimage_le,
        TestFunction.cutoffCompCLM_apply, hχ' _ hz, c.left_inv hx, smul_eq_mul]
      -- The two sides differ only in the fibre `(f*V) x = V (f x)` in which they are read.
      exact ((symmL ℝ t' (f x)).map_smul (χ x * φ (c' (f x))) v).symm
    · have hz : c x ∉ f.chartPreimage c c' := fun h ↦
        hfx (by simpa [c.left_inv hx] using (f.mem_chartPreimage.1 h).2)
      rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hfx]
      simp only [ContinuousMap.coe_ofClass, smul_zero, TestFunction.postcompCLM_apply,
        TestFunction.coe_monoCLM_of_le le_rfl f.chartPreimage_le, Function.comp_apply,
        TestFunction.cutoffCompCLM_apply,
        image_eq_zero_of_notMem_tsupport fun h ↦ hz (χ'.tsupport_subset h), smul_eq_mul, zero_mul,
        toSpanSingleton_apply, zero_smul]
      -- Both sides are zero; the zero of the fibre `(f*V) x` is the zero of `V (f x)`.
      exact (ContinuousLinearMap.map_zero
        (symmL ℝ (t'.pullback (ContinuousMap.ofClass f)) x)).symm
  · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hx, hχx fun h ↦ hx h.1, zero_smul]
    -- Both sides are zero; the zero of the fibre `(f*V) x` is the zero of `V (f x)`.
    rfl

end Bundle

end Chart

section Global

/-! ### From charts to the manifold, for a family of cutoff pushforwards -/

section Generic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : X → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [TopologicalSpace (TotalSpace F' V')]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' I]
  {f : X → Y} {T : BundleTest I F' V' →L_c[ℝ] 𝕜}

/-- **The wave front bound from microlocal smoothness.** If a functional `S` on the tests over `Y`
is microlocally smooth at `(y, η)` whenever, at every `x ∈ A` over `y`, the pullback `η ∘ D f(x)`
is nonzero and `T` is microlocally smooth at it, then every covector `(y, η)` of the wave front set
of `S` lies over a point `x ∈ A` at which `η ∘ D f(x) = 0` or `(x, η ∘ D f(x)) ∈ WF(T)`. -/
private theorem waveFrontSet_subset_of_forall_isMicrolocallySmoothAt
    {S : BundleTest J F V →L_c[ℝ] 𝕜} {A : Set X}
    (hS : ∀ y (η : TangentSpace J y →L[ℝ] ℝ), (∀ x ∈ A, f x = y →
      η ∘L mfderiv I J f x ≠ 0 ∧ IsMicrolocallySmoothAt T x (η ∘L mfderiv I J f x)) →
      IsMicrolocallySmoothAt S y η) :
    waveFrontSet J S ⊆
      {p | ∃ x ∈ A, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T)} := by
  intro p hp
  by_contra hp'
  refine (mem_waveFrontSet_iff.1 hp).2 (hS _ _ fun x hx hxy ↦ ?_)
  by_cases h0 : p.snd ∘L mfderiv I J f x = 0
  · exact absurd ⟨x, hx, hxy, Or.inl h0⟩ hp'
  exact ⟨h0, by_contra fun hT ↦ hp' ⟨x, hx, hxy, Or.inr (mem_waveFrontSet_iff.2 ⟨h0, hT⟩)⟩⟩

/-- **The wave front bound along a submersion.** If every covector `(y, η)` of the wave front set
of `S` lies over a point `x ∈ A` at which `η ∘ D f(x) = 0` or `(x, η ∘ D f(x)) ∈ WF(T)`, and the
differential of `f` is surjective at every point of `A`, then the first alternative does not
occur: the pulled-back covectors of the nonzero covectors are nonzero. -/
private theorem waveFrontSet_subset_of_surjective
    {S : BundleTest J F V →L_c[ℝ] 𝕜} {A : Set X}
    (hS : waveFrontSet J S ⊆
      {p | ∃ x ∈ A, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T)})
    (hf : ∀ x ∈ A, Surjective (mfderiv I J f x)) :
    waveFrontSet J S ⊆ {p | ∃ x ∈ A, f x = p.proj ∧
      TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T} := by
  intro p hp
  obtain ⟨x, hx, hxy, h⟩ := hS hp
  refine ⟨x, hx, hxy, h.resolve_left fun h0 ↦ (mem_waveFrontSet_iff.1 hp).1 ?_⟩
  ext w
  obtain ⟨u, rfl⟩ := hf x hx w
  exact congr($h0 u)

variable [I.Boundaryless] [J.Boundaryless]
  {Q : ∀ χ : C^∞⟮I, X; ℝ⟯, HasCompactSupport χ →
    (BundleTest I F' V' →L_c[ℝ] 𝕜) →L[ℝ] BundleTest J F V →L_c[ℝ] 𝕜}

omit [FiniteDimensional ℝ F'] [I.Boundaryless] in
/-- **Microlocal smoothness of a pushforward from its pieces over charts.** Let `Q χ` be
pushforwards with cutoffs `χ` along a continuous map `f`, with `Q (ψ χ) T = Q χ (ψ T)` and
`supp (Q χ T) ⊆ f (supp χ ∩ supp T)`, and let `O` be an open neighbourhood of `y`. Suppose that
every point of `f⁻¹(O)` has a neighbourhood `U` such that `Q χ' T` is microlocally smooth at
`(y, η)` for every cutoff `χ'` supported in `U ∩ f⁻¹(O)` and in the support of `χ`. Then `Q χ T`
is microlocally smooth at `(y, η)`.

The cutoff `χ` is split by a finite smooth partition of unity `ρ` subordinate to these
neighbourhoods on a compact neighbourhood of the points of `supp χ ∩ supp T` over `y`; the
remaining piece `(1 - ∑ ρ) χ` vanishes near these points, so `Q ((1 - ∑ ρ) χ) T` vanishes near
`y`. -/
private theorem isMicrolocallySmoothAt_of_forall_tsupport_subset (hf : Continuous f)
    (hQmul : ∀ (ψ χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ),
      Q (ψ * χ) hχ.mul_left T = Q χ hχ (smulLeftDualCLM ψ T))
    (hQsupp : ∀ (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ),
      dsupport ⇑(Q χ hχ T) ⊆ f '' (tsupport χ ∩ dsupport ⇑T))
    {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ) {y : Y} {O : Set Y} (hO : IsOpen O)
    (hyO : y ∈ O) {η : TangentSpace J y →L[ℝ] ℝ}
    (hloc : ∀ x ∈ f ⁻¹' O, ∃ U ∈ 𝓝 x, ∀ (χ' : C^∞⟮I, X; ℝ⟯) (hχ' : HasCompactSupport χ'),
      tsupport χ' ⊆ U ∩ f ⁻¹' O → tsupport χ' ⊆ tsupport χ →
        IsMicrolocallySmoothAt (Q χ' hχ' T) y η) :
    IsMicrolocallySmoothAt (Q χ hχ T) y η := by
  -- A finite family `ρ` subordinate to the neighbourhoods `U`, with a remainder `(1 - ∑ ρ) χ`
  -- vanishing near the points of `supp χ` over `y`.
  choose! U hU hUχ using hloc
  obtain ⟨n, c, ρ, hρ, hy⟩ := hχ.exists_tsupport_subset_notMem_image_tsupport_one_sub_sum_mul
    hf hO hyO (U := fun x ↦ U x ∩ f ⁻¹' O)
    fun x hx ↦ inter_mem (hU x hx) ((hO.preimage hf).mem_nhds hx)
  set σ : C^∞⟮I, X; ℝ⟯ := ∑ i, ρ i
  have hdec : Q χ hχ T = ∑ i, Q (ρ i * χ) hχ.mul_left T + Q ((1 - σ) * χ) hχ.mul_left T := by
    conv_lhs => rw [← smulLeftDualCLM_one T, ← add_sub_cancel σ 1, smulLeftDualCLM_add,
      _root_.add_apply, smulLeftDualCLM_sum, _root_.sum_apply, map_add, map_sum]
    simp only [← hQmul]
  rw [hdec]
  refine (IsMicrolocallySmoothAt.sum _ fun i _ ↦ ?_).add ?_
  · -- Each piece `ρ i χ` is supported in one of the neighbourhoods `U`.
    refine hUχ _ (hρ i).1 _ _ ?_ ?_
    · rw [ContMDiffMap.coe_mul]
      exact tsupport_mul_subset_left.trans (hρ i).2
    · rw [ContMDiffMap.coe_mul]
      exact tsupport_mul_subset_right
  · -- The remainder `(1 - ∑ ρ) χ` vanishes near the points of `supp χ` over `y`.
    refine isMicrolocallySmoothAt_of_notMem_dsupport (fun hy' ↦ hy ?_) η
    obtain ⟨x, hx, hxy⟩ := hQsupp _ hχ.mul_left hy'
    exact ⟨x, hx.1, hxy⟩

omit [I.Boundaryless] in
/-- **The wave front bound for the pushforward along a map proper on the support**, from the
microlocal smoothness of the pushforwards `Q χ T` with cutoffs. Over a compact neighbourhood of a
point `y`, the pushforward `S = f_* T` is `Q χ T` for a cutoff `χ` equal to one near the part of
the support of `T` over this neighbourhood. -/
private theorem waveFrontSet_subset_of_forall_cutoff
    {P : ∀ χ : C^∞⟮I, X; ℝ⟯, HasCompactSupport χ → BundleTest J F V →L[ℝ] BundleTest I F' V'}
    (hQ : ∀ χ hχ s, Q χ hχ T s = T (P χ hχ s)) (hT : IsProperOnSupport ⇑T f)
    {S : BundleTest J F V →L_c[ℝ] 𝕜}
    (hS : ∀ s (χ : C^∞⟮I, X; ℝ⟯) (hχc : HasCompactSupport χ),
      (∀ᶠ x in 𝓝ˢ (dsupport ⇑T ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) → S s = T (P χ hχc s))
    (hcut : ∀ (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (y : Y)
      (η : TangentSpace J y →L[ℝ] ℝ), (∀ x ∈ tsupport χ ∩ dsupport T, f x = y →
        η ∘L mfderiv I J f x ≠ 0 ∧ IsMicrolocallySmoothAt T x (η ∘L mfderiv I J f x)) →
        IsMicrolocallySmoothAt (Q χ hχ T) y η) :
    waveFrontSet J S ⊆
      {p | ∃ x ∈ dsupport T, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T)} := by
  have := J.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H' Y
  refine waveFrontSet_subset_of_forall_isMicrolocallySmoothAt fun y η h ↦ ?_
  -- Over the interior of a compact neighbourhood `K` of `y`, `f_* T` is the pushforward of `T`
  -- with a cutoff `χ` equal to one near `supp T ∩ f⁻¹(K)`.
  obtain ⟨K, hK, hKy⟩ := exists_compact_mem_nhds y
  obtain ⟨χ, hχs, hχ1, hχc, -, -⟩ :=
    (hT.isCompact hK).exists_contMDiff_one_nhds_tsupport_subset I isOpen_univ (subset_univ _)
  let χ' : C^∞⟮I, X; ℝ⟯ := ⟨χ, hχs⟩
  have hD : y ∉ dsupport ⇑(S - Q χ' hχc T) := by
    refine notMem_dsupport_iff.2 ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.2 hKy,
      isVanishingOn_iff.2 fun s hs ↦ ?_⟩
    rw [_root_.sub_apply, sub_eq_zero, hQ]
    exact hS s χ' hχc (hχ1.filter_mono (nhdsSet_mono
      (inter_subset_inter_right _ (preimage_mono (hs.trans interior_subset)))))
  rw [← sub_add_cancel S (Q χ' hχc T)]
  exact (isMicrolocallySmoothAt_of_notMem_dsupport hD _).add
    (hcut χ' hχc y η fun x hx hxy ↦ h x hx.2 hxy)

end Generic

variable [I.Boundaryless] [J.Boundaryless]

/-! ### Distribution densities -/

section Scalar

variable {f : C^∞⟮I, X; J, Y⟯} {T : BundleTest I G (Trivial X G) →L_c[ℝ] 𝕜}

/-- **Microlocal smoothness of a pushforward along a smooth map.** Let `χ` be a compactly
supported smooth function on `X`, `y ∈ Y` and `η` a covector at `y`. If for every
`x ∈ supp χ ∩ supp T` with `f x = y` the pulled-back covector `η ∘ D f(x)` is nonzero and `T` is
microlocally smooth at it, then the pushforward `f_* (χ T)` is microlocally smooth at `(y, η)`. -/
theorem IsMicrolocallySmoothAt.cutoffPushforwardCLM {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) {y : Y} {η : TangentSpace J y →L[ℝ] ℝ}
    (h : ∀ x ∈ tsupport χ ∩ dsupport T, f x = y →
      η ∘L mfderiv I J f x ≠ 0 ∧ IsMicrolocallySmoothAt T x (η ∘L mfderiv I J f x)) :
    IsMicrolocallySmoothAt (cutoffPushforwardCLM χ hχ f T) y η := by
  obtain ⟨c', hc', hcs', hct', hyc'⟩ :=
    exists_chart_source_subset_baseSet G J (Trivial Y G) (n := ∞) y
  refine isMicrolocallySmoothAt_of_forall_tsupport_subset
    (Q := fun χ hχ ↦ BundleTest.cutoffPushforwardCLM χ hχ f)
    f.contMDiff.continuous (fun ψ χ hχ ↦ (cutoffPushforwardCLM_smulLeftDualCLM ψ χ hχ f T).symm)
    (fun _ ↦ dsupport_cutoffPushforwardCLM_subset) hχ c'.open_source hyc'
    fun x _ ↦ ?_
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet G I (Trivial X G) (n := ∞) x
  refine ⟨c.source, c.open_source.mem_nhds hxc, fun χ' hχ' hχ'c hχ'χ ↦ ?_⟩
  obtain ⟨χ'', hχ'', hχ''L⟩ := f.exists_testFunction_eq_comp_symm hcs hχ' hχ'c
  exact isMicrolocallySmoothAt_of_forall_chartComponent_eq hc hcs hc' hcs' f hct hct' hχ'c hχ''L
    (chartComponent_cutoffPushforwardCLM_eq hc hcs hc' f hct hct' hχ' hχ'c hχ'' T) hyc'
    fun x hx hxy ↦ h x ⟨hχ'χ hx.1, hx.2⟩ hxy

/-- **The wave front set of a pushforward along a smooth map** (Hörmander I, Theorem 8.2.13).
Every covector `(y, η)` in the wave front set of the pushforward `f_* (χ T)` lies over a point
`x ∈ supp χ ∩ supp T` with `f x = y`, at which either `η ∘ D f(x) = 0` or `(x, η ∘ D f(x))` lies
in the wave front set of `T`. -/
theorem waveFrontSet_cutoffPushforwardCLM_subset {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (T : BundleTest I G (Trivial X G) →L_c[ℝ] 𝕜) :
    waveFrontSet J (cutoffPushforwardCLM χ hχ f T) ⊆
      {p | ∃ x ∈ tsupport χ ∩ dsupport T, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T)} :=
  waveFrontSet_subset_of_forall_isMicrolocallySmoothAt fun _ _ ↦
    IsMicrolocallySmoothAt.cutoffPushforwardCLM hχ

/-- **Pushforward along a submersion.** If the differential of `f` is surjective at every point
of `supp χ ∩ supp T`, every covector `(y, η)` in the wave front set of `f_* (χ T)` lies over a
point `x ∈ supp χ ∩ supp T` with `f x = y` and `(x, η ∘ D f(x))` in the wave front set of `T`. -/
theorem waveFrontSet_cutoffPushforwardCLM_subset_of_surjective {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ)
    (hf : ∀ x ∈ tsupport χ ∩ dsupport T, Surjective (mfderiv I J f x)) :
    waveFrontSet J (cutoffPushforwardCLM χ hχ f T) ⊆
      {p | ∃ x ∈ tsupport χ ∩ dsupport T, f x = p.proj ∧
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T} :=
  waveFrontSet_subset_of_surjective (waveFrontSet_cutoffPushforwardCLM_subset hχ f T) hf

/-- **Hörmander's bound with a fixed cone.** If the wave front set of `T` lies in `Γ`, the wave
front set of its pushforward `f_* (χ T)` lies in the cone `f_* (Γ, supp χ)`
(`ContMDiffMap.covectorPushforward`), which does not depend on `T`. -/
theorem waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) {Γ : Set (CotangentBundle I X)} (hT : waveFrontSet I T ⊆ Γ) :
    waveFrontSet J (cutoffPushforwardCLM χ hχ f T) ⊆ f.covectorPushforward (tsupport χ) Γ := by
  intro p hp
  obtain ⟨x, hx, hxp, h⟩ := waveFrontSet_cutoffPushforwardCLM_subset hχ f T hp
  exact ⟨x, hx.1, hxp, h.symm.imp (fun h ↦ hT h) fun h ↦ ⟨(mem_waveFrontSet_iff.1 hp).1, h⟩⟩

/-- **Hörmander's wave front bound for a pushforward along a map proper on the support.**
If `f` is proper on the support of `T`, every covector `(y, η)` in the wave front set of the
pushforward `f_* T` lies over a point `x ∈ supp T` with `f x = y`, at which either
`η ∘ D f(x) = 0` or `(x, η ∘ D f(x))` lies in the wave front set of `T`. -/
theorem waveFrontSet_pushforward_subset (hT : IsProperOnSupport ⇑T f) :
    waveFrontSet J (pushforward T f hT) ⊆
      {p | ∃ x ∈ dsupport T, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T)} :=
  waveFrontSet_subset_of_forall_cutoff (Q := fun χ hχ ↦ cutoffPushforwardCLM χ hχ f)
    (P := fun χ hχ ↦ cutoffCompCLM χ hχ f) (fun _ _ _ ↦ cutoffPushforwardCLM_apply ..) hT
    (fun s _ hχc hχ ↦ pushforward_apply_eq_cutoffCompCLM hT s hχc hχ)
    fun _ hχ _ _ ↦ IsMicrolocallySmoothAt.cutoffPushforwardCLM hχ

/-- **Pushforward along a submersion proper on the support.** If `f` is proper on the support of
`T` and its differential is surjective at every point of the support of `T`, every covector
`(y, η)` in the wave front set of `f_* T` lies over a point `x ∈ supp T` with `f x = y` and
`(x, η ∘ D f(x))` in the wave front set of `T`. -/
theorem waveFrontSet_pushforward_subset_of_surjective (hT : IsProperOnSupport ⇑T f)
    (hf : ∀ x ∈ dsupport T, Surjective (mfderiv I J f x)) :
    waveFrontSet J (pushforward T f hT) ⊆
      {p | ∃ x ∈ dsupport T, f x = p.proj ∧
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T} :=
  waveFrontSet_subset_of_surjective (waveFrontSet_pushforward_subset hT) hf

/-- **Hörmander's bound for a map proper on the support, with a fixed cone.** If `T` is supported
in `C` and its wave front set lies in `Γ`, the wave front set of its pushforward `f_* T` lies in
the cone `f_* (Γ, C)` (`ContMDiffMap.covectorPushforward`), which does not depend on `T`. -/
theorem waveFrontSet_pushforward_subset_covectorPushforward (hT : IsProperOnSupport ⇑T f)
    {C : Set X} (hTC : dsupport T ⊆ C) {Γ : Set (CotangentBundle I X)}
    (hTΓ : waveFrontSet I T ⊆ Γ) :
    waveFrontSet J (pushforward T f hT) ⊆ f.covectorPushforward C Γ := by
  intro p hp
  obtain ⟨x, hx, hxp, h⟩ := waveFrontSet_pushforward_subset hT hp
  exact ⟨x, hTC hx, hxp, h.symm.imp (fun h ↦ hTΓ h) fun h ↦ ⟨(mem_waveFrontSet_iff.1 hp).1, h⟩⟩

end Scalar

/-! ### Distribution densities with values in a pullback bundle -/

namespace Pullback

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {f : C^∞⟮I, X; J, Y⟯} {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] 𝕜}

/-- **Microlocal smoothness of a pushforward of bundle-valued densities.** Let `T` be a functional
on the tests of the pullback bundle `f*V`, `χ` a compactly supported smooth function on `X`,
`y ∈ Y` and `η` a covector at `y`. If for every `x ∈ supp χ ∩ supp T` with `f x = y` the
pulled-back covector `η ∘ D f(x)` is nonzero and `T` is microlocally smooth at it, then the
pushforward `f_* (χ T)` is microlocally smooth at `(y, η)`. -/
theorem isMicrolocallySmoothAt_cutoffPushforwardCLM {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) {y : Y} {η : TangentSpace J y →L[ℝ] ℝ}
    (h : ∀ x ∈ tsupport χ ∩ dsupport T, f x = y →
      η ∘L mfderiv I J f x ≠ 0 ∧ IsMicrolocallySmoothAt T x (η ∘L mfderiv I J f x)) :
    IsMicrolocallySmoothAt (cutoffPushforwardCLM χ hχ f T) y η := by
  obtain ⟨c', hc', hcs', hct', hyc'⟩ := exists_chart_source_subset_baseSet F J V (n := ∞) y
  have hO : IsOpen (f ⁻¹' c'.source) := c'.open_source.preimage f.contMDiff.continuous
  refine isMicrolocallySmoothAt_of_forall_tsupport_subset
    (Q := fun χ hχ ↦ cutoffPushforwardCLM χ hχ f)
    f.contMDiff.continuous (fun ψ χ hχ ↦ (cutoffPushforwardCLM_smulLeftDualCLM ψ χ hχ f T).symm)
    (fun _ ↦ dsupport_cutoffPushforwardCLM_subset) hχ c'.open_source hyc'
    fun x hx ↦ ?_
  -- A chart `c` at `x` whose source `f` maps into the source of `c'`, so into the base set of the
  -- frame of `V` at `y`: its pullback is a frame of `f*V` over the source of `c`.
  obtain ⟨c, hc, hcs, hcO, hxc⟩ := exists_chart_source_subset (I := I) (n := ∞) hO hx
  refine ⟨c.source, c.open_source.mem_nhds hxc, fun χ' hχ' hχ'c hχ'χ ↦ ?_⟩
  have hχ'c' : tsupport χ' ⊆ c.source ∩ f ⁻¹' c'.source :=
    fun z hz ↦ ⟨(hχ'c hz).1, hcO (hχ'c hz).1⟩
  obtain ⟨χ'', hχ'', hχ''L⟩ := f.exists_testFunction_eq_comp_symm hcs hχ' hχ'c'
  have hcf : c.source ⊆ ((trivializationAt F V y).pullback (ContinuousMap.ofClass f)).baseSet :=
    fun z hz ↦ hct' (hcO hz)
  exact isMicrolocallySmoothAt_of_forall_chartComponent_eq hc hcs hc' hcs' f hcf hct' hχ'c'
    hχ''L (chartComponent_pullbackCutoffPushforwardCLM_eq hc hcs hc' f hct' hcf hχ' hχ'c' hχ'' T)
    hyc' fun x hx hxy ↦ h x ⟨hχ'χ hx.1, hx.2⟩ hxy

/-- **The wave front set of a pushforward of bundle-valued densities** (Hörmander I, Theorem
8.2.13, with values in a bundle). For a functional `T` on the tests of the pullback bundle `f*V`,
every covector `(y, η)` in the wave front set of the pushforward `f_* (χ T)` lies over a point
`x ∈ supp χ ∩ supp T` with `f x = y`, at which either `η ∘ D f(x) = 0` or `(x, η ∘ D f(x))` lies
in the wave front set of `T`. -/
theorem waveFrontSet_cutoffPushforwardCLM_subset {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] 𝕜) :
    waveFrontSet J (cutoffPushforwardCLM χ hχ f T) ⊆
      {p | ∃ x ∈ tsupport χ ∩ dsupport T, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T)} :=
  waveFrontSet_subset_of_forall_isMicrolocallySmoothAt fun _ _ ↦
    isMicrolocallySmoothAt_cutoffPushforwardCLM hχ

/-- **Pushforward of bundle-valued densities along a submersion.** If the differential of `f` is
surjective at every point of `supp χ ∩ supp T`, every covector `(y, η)` in the wave front set of
`f_* (χ T)` lies over a point `x ∈ supp χ ∩ supp T` with `f x = y` and `(x, η ∘ D f(x))` in the
wave front set of `T`. -/
theorem waveFrontSet_cutoffPushforwardCLM_subset_of_surjective {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ)
    (hf : ∀ x ∈ tsupport χ ∩ dsupport T, Surjective (mfderiv I J f x)) :
    waveFrontSet J (cutoffPushforwardCLM χ hχ f T) ⊆
      {p | ∃ x ∈ tsupport χ ∩ dsupport T, f x = p.proj ∧
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T} :=
  waveFrontSet_subset_of_surjective (waveFrontSet_cutoffPushforwardCLM_subset hχ f T) hf

/-- **Hörmander's wave front bound for a pushforward of bundle-valued densities along a map proper
on the support.** If `f` is proper on the support of a functional `T` on the tests of `f*V`, every
covector `(y, η)` in the wave front set of the pushforward `f_* T` lies over a point `x ∈ supp T`
with `f x = y`, at which either `η ∘ D f(x) = 0` or `(x, η ∘ D f(x))` lies in the wave front set
of `T`. -/
theorem waveFrontSet_pushforward_subset (hT : IsProperOnSupport ⇑T f) :
    waveFrontSet J (pushforward T hT) ⊆
      {p | ∃ x ∈ dsupport T, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T)} :=
  waveFrontSet_subset_of_forall_cutoff (Q := fun χ hχ ↦ cutoffPushforwardCLM χ hχ f)
    (P := fun χ hχ ↦ cutoffCompCLM χ hχ f) (fun _ _ _ ↦ cutoffPushforwardCLM_apply ..) hT
    (fun s _ hχc hχ ↦ pushforward_apply_eq_cutoffCompCLM hT s hχc hχ)
    fun _ hχ _ _ ↦ isMicrolocallySmoothAt_cutoffPushforwardCLM hχ

/-- **Pushforward of bundle-valued densities along a submersion proper on the support.** If `f`
is proper on the support of a functional `T` on the tests of `f*V` and its differential is
surjective at every point of the support of `T`, every covector `(y, η)` in the wave front set of
`f_* T` lies over a point `x ∈ supp T` with `f x = y` and `(x, η ∘ D f(x))` in the wave front set
of `T`. -/
theorem waveFrontSet_pushforward_subset_of_surjective (hT : IsProperOnSupport ⇑T f)
    (hf : ∀ x ∈ dsupport T, Surjective (mfderiv I J f x)) :
    waveFrontSet J (pushforward T hT) ⊆
      {p | ∃ x ∈ dsupport T, f x = p.proj ∧
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T} :=
  waveFrontSet_subset_of_surjective (waveFrontSet_pushforward_subset hT) hf

/-- **Hörmander's bound for bundle-valued densities, with a fixed cone.** If the wave front set of
a functional `T` on the tests of `f*V` lies in `Γ`, the wave front set of its pushforward
`f_* (χ T)` lies in the cone `f_* (Γ, supp χ)` (`ContMDiffMap.covectorPushforward`), which does not
depend on `T`. -/
theorem waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) {Γ : Set (CotangentBundle I X)} (hT : waveFrontSet I T ⊆ Γ) :
    waveFrontSet J (cutoffPushforwardCLM χ hχ f T) ⊆ f.covectorPushforward (tsupport χ) Γ := by
  intro p hp
  obtain ⟨x, hx, hxp, h⟩ := waveFrontSet_cutoffPushforwardCLM_subset hχ f T hp
  exact ⟨x, hx.1, hxp, h.symm.imp (fun h ↦ hT h) fun h ↦ ⟨(mem_waveFrontSet_iff.1 hp).1, h⟩⟩

/-- **Hörmander's bound for bundle-valued densities along a map proper on the support, with a fixed
cone.** If a functional `T` on the tests of `f*V` is supported in `C` and its wave front set lies
in `Γ`, the wave front set of its pushforward `f_* T` lies in the cone `f_* (Γ, C)`
(`ContMDiffMap.covectorPushforward`), which does not depend on `T`. -/
theorem waveFrontSet_pushforward_subset_covectorPushforward (hT : IsProperOnSupport ⇑T f)
    {C : Set X} (hTC : dsupport T ⊆ C) {Γ : Set (CotangentBundle I X)}
    (hTΓ : waveFrontSet I T ⊆ Γ) :
    waveFrontSet J (pushforward T hT) ⊆ f.covectorPushforward C Γ := by
  intro p hp
  obtain ⟨x, hx, hxp, h⟩ := waveFrontSet_pushforward_subset hT hp
  exact ⟨x, hTC hx, hxp, h.symm.imp (fun h ↦ hTΓ h) fun h ↦ ⟨(mem_waveFrontSet_iff.1 hp).1, h⟩⟩

end Pullback

end Global

end TauCeti.BundleTest
