/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.ChartDistance.Transition
public import TauCeti.Geometry.Manifold.Gluing.Basic
import TauCeti.Analysis.Calculus.ContDiff.Compactness
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Smooth atlases from limits of chart distances

The realized metric space is covered by open parametrizations. Smoothness of the
limiting transitions follows from compact derivative bounds on the actual source
transitions, wherever these are eventually defined and smooth.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

/-- If source transition representatives converge pointwise to the limit transition, are locally
eventually smooth and have compact derivative bounds, then the limit transition is smooth at
each overlap point. There, the first derivatives of the representatives converge to its
derivative. -/
theorem exists_contMDiffAt_transition_and_tendsto_fderiv_of_tendsto {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Z]
    {U V : Opens E} {c₁ : U → Z} {c₂ : V → Z}
    (hc₁ : Continuous c₁) (hc₂ : Topology.IsOpenEmbedding c₂)
    (f : ℕ → E → E)
    (hlim : ∀ (x : U) (y : V), c₁ x = c₂ y →
      Tendsto (fun k ↦ f k x) atTop (𝓝 (y : E)))
    (hsmooth : ∀ (x : U), c₁ x ∈ range c₂ →
      ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧
        ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f k) V)
    (hbound : ∀ (K : Set E), IsCompact K →
      K ⊆ (Subtype.val : U → E) '' (c₁ ⁻¹' range c₂) → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B) :
    ∀ (x : U) (y : V), c₁ x = c₂ y →
      ∃ T : U → V, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c₂ ∘ T =ᶠ[𝓝 x] c₁ ∧
        ∀ v : E, Tendsto (fun k ↦ fderiv ℝ (f k) x v) atTop
          (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T x v)) := by
  intro x y hxy
  have : Nonempty V := ⟨y⟩
  let q := hc₂.toOpenPartialHomeomorph c₂
  let S := c₁ ⁻¹' range c₂
  have hS : IsOpen S := hc₂.isOpen_range.preimage hc₁
  have hx : x ∈ S := ⟨y, hxy.symm⟩
  obtain ⟨g, hgcomp, hgderiv⟩ :=
    TauCeti.Manifold.exists_fderiv_eq_mfderiv_of_opens (𝕜 := ℝ) (q.symm ∘ c₁) x
  have hgval (w : U) : g w = (q.symm (c₁ w) : E) := (congrFun hgcomp w).symm
  have hg_at : ContDiffAt ℝ ∞ g (x : E) ∧
      ∀ v, Tendsto (fun k ↦ fderiv ℝ (f k) x v) atTop (𝓝 (fderiv ℝ g x v)) := by
    apply contDiffAt_and_tendsto_fderiv_of_iteratedFDeriv_bound (f := f)
      (Ω := (Subtype.val : U → E) '' S) (x := (x : E))
    · rintro _ ⟨w, hw, rfl⟩
      rw [hgval]
      exact hlim w _ (hc₂.toOpenPartialHomeomorph_right_inv c₂ hw).symm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨V, hV, hwV, hs⟩ := hsmooth w hw
      have hΩ := (U).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hS
      refine ⟨V ∩ _, inter_subset_right, hV.inter hΩ, ⟨hwV, ⟨w, hw, rfl⟩⟩, ?_⟩
      exact hs.mono fun _ hn ↦ hn.mono inter_subset_left
    · exact hbound
    · exact ⟨x, hx, rfl⟩
  obtain ⟨hg, hjets⟩ := hg_at
  refine ⟨q.symm ∘ c₁, ?_, ?_, ?_⟩
  · apply (ContMDiffAt.subtypeVal_comp_iff (V) _ x).mp
    rw [hgcomp]
    exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (U := U) (x := x)).mpr hg.contMDiffAt
  · filter_upwards [hS.mem_nhds hx] with w hw
    exact hc₂.toOpenPartialHomeomorph_right_inv c₂ hw
  · intro v
    simpa only [hgderiv v] using hjets v

/-- Convergence of chart distances gives smooth limit transitions when the target source charts are
eventually open embeddings with a positive lower distance bound and preconnected balls. The
transition representatives must eventually agree with the source chart inverses on overlaps and
be locally smooth with compact derivative bounds there. At each limit overlap point their values
converge, and their first derivatives converge to the limit derivative. -/
theorem exists_contMDiffAt_transition_and_tendsto_fderiv_of_chartDistances {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace Z]
    {U V : Opens E} {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)]
    {c₁ : U → Z} {c₂ : V → Z} {e₁ : ∀ n, U → Y n} {e₂ : ∀ n, V → Y n} {a : ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Topology.IsOpenEmbedding c₂)
    (he : ∀ᶠ n in atTop, Topology.IsOpenEmbedding (e₂ n)) (ha : 0 < a)
    (hconn : ∀ (y : V) r, ∀ᶠ n in atTop, IsPreconnected (ball (e₂ n y) r))
    (hlow : ∀ᶠ n in atTop, ∀ x y, a * dist x y ≤ dist (e₂ n x) (e₂ n y))
    (hdist : TendstoLocallyUniformly
      (fun n (p : U × V) ↦ dist (e₁ n p.1) (e₂ n p.2))
      (fun p ↦ dist (c₁ p.1) (c₂ p.2)) atTop)
    (f : ℕ → E → E)
    (hrep : ∀ᶠ n in atTop, ∀ (x : U) (y : V),
      e₁ n x = e₂ n y → f n x = (y : E))
    (hsmooth : ∀ (x : U), c₁ x ∈ range c₂ →
      ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧
        ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f k) V)
    (hbound : ∀ (K : Set E), IsCompact K →
      K ⊆ (Subtype.val : U → E) '' (c₁ ⁻¹' range c₂) → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B) :
    ∀ (x : U) (y : V), c₁ x = c₂ y →
      Tendsto (fun k ↦ f k x) atTop (𝓝[V] (y : E)) ∧
      ∃ T : U → V, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c₂ ∘ T =ᶠ[𝓝 x] c₁ ∧
        ∀ v : E, Tendsto (fun k ↦ fderiv ℝ (f k) x v) atTop
          (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T x v)) := by
  let : LocallyCompactSpace (V) := (V).isOpen.locallyCompactSpace
  have hlim (x : U) (y : V) (hxy : c₁ x = c₂ y) :
      Tendsto (fun k ↦ f k x) atTop (𝓝 (y : E)) := by
    have : Nonempty V := ⟨y⟩
    let S (n : ℕ) (w : U) := Function.invFun (e₂ n) (e₁ n w)
    have hS : ∀ᶠ n in atTop, ∀ (w : U) (v : V), e₁ n w = e₂ n v → S n w = v :=
      he.mono fun n hn w v hwv ↦ by
        simpa only [S, hwv] using Function.leftInverse_invFun hn.injective v
    have hx : x ∈ c₁ ⁻¹' range c₂ := ⟨y, hxy.symm⟩
    have hTy : (hc₂.toOpenPartialHomeomorph c₂).symm (c₁ x) = y :=
      hc₂.injective ((hc₂.toOpenPartialHomeomorph_right_inv c₂ hx).trans hxy)
    have h := tendstoLocallyUniformlyOn_chartTransition hc₁ hc₂ he
      ha hdist hlow hconn S hS
    have hpoint := continuous_subtypeVal.continuousAt.tendsto.comp (h.tendsto_at hx)
    obtain ⟨V, hV, K, _, hK⟩ := exists_nhds_eventually_mem_sourceChart_image
      hxy ha hc₁ hdist (he.and hlow) (hconn y)
    change Tendsto (fun n ↦ (S n x : E)) atTop
      (𝓝 ((hc₂.toOpenPartialHomeomorph c₂).symm (c₁ x) : E)) at hpoint
    rw [hTy] at hpoint
    apply hpoint.congr'
    filter_upwards [hK, hrep] with n hn hnrep
    obtain ⟨w, _, hw⟩ := hn x (mem_of_mem_nhds hV)
    have hval : e₂ n (S n x) = e₁ n x := Function.invFun_eq ⟨w, hw⟩
    exact (hnrep x (S n x) hval.symm).symm
  intro x y hxy
  exact ⟨V.isOpen.nhdsWithin_eq y.property ▸ hlim x y hxy,
    exists_contMDiffAt_transition_and_tendsto_fderiv_of_tendsto
      hc₁ hc₂ f hlim hsmooth hbound x y hxy⟩

/-- If the chart distances converge, the target source charts are eventually open embeddings
with a positive lower distance bound and preconnected balls, and the source transition
representatives are compatible with the charts and have locally smooth, bounded derivatives,
then the two limit charts admit a smooth transition at each overlap point. -/
theorem exists_contMDiffAt_transition_of_chartDistances {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace Z]
    {U V : Opens E} {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)]
    {c₁ : U → Z} {c₂ : V → Z} {e₁ : ∀ n, U → Y n} {e₂ : ∀ n, V → Y n} {a : ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Topology.IsOpenEmbedding c₂)
    (he : ∀ᶠ n in atTop, Topology.IsOpenEmbedding (e₂ n)) (ha : 0 < a)
    (hconn : ∀ (y : V) r, ∀ᶠ n in atTop, IsPreconnected (ball (e₂ n y) r))
    (hlow : ∀ᶠ n in atTop, ∀ x y, a * dist x y ≤ dist (e₂ n x) (e₂ n y))
    (hdist : TendstoLocallyUniformly
      (fun n (p : U × V) ↦ dist (e₁ n p.1) (e₂ n p.2))
      (fun p ↦ dist (c₁ p.1) (c₂ p.2)) atTop)
    (f : ℕ → E → E)
    (hrep : ∀ᶠ n in atTop, ∀ (x : U) (y : V),
      e₁ n x = e₂ n y → f n x = (y : E))
    (hsmooth : ∀ (x : U), c₁ x ∈ range c₂ →
      ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧
        ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f k) V)
    (hbound : ∀ (K : Set E), IsCompact K →
      K ⊆ (Subtype.val : U → E) '' (c₁ ⁻¹' range c₂) → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B) :
    ∀ (x : U) (y : V), c₁ x = c₂ y →
      ∃ T : U → V, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c₂ ∘ T =ᶠ[𝓝 x] c₁ := by
  intro x y hxy
  obtain ⟨_, T, hT, heq, _⟩ :=
    exists_contMDiffAt_transition_and_tendsto_fderiv_of_chartDistances
      hc₁ hc₂ he ha hconn hlow hdist f hrep hsmooth hbound x y hxy
  exact ⟨T, hT, heq⟩

/-- Realized chart distances determine a smooth atlas when source charts are eventually open
embeddings with positive lower distance bounds and preconnected balls, and their transition
representatives are locally eventually smooth with compact derivative bounds. -/
theorem isManifold_of_tendstoLocallyUniformly_chartDistances {ι E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace Z]
    {U : ι → Opens E} {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)]
    {c : ∀ i, U i → Z} {e : ∀ n i, U i → Y n} {a : ι → ℝ}
    (hc : ∀ i, Topology.IsOpenEmbedding (c i)) (hcover : ∀ z, ∃ i x, c i x = z)
    (he : ∀ i, ∀ᶠ n in atTop, Topology.IsOpenEmbedding (e n i)) (ha : ∀ i, 0 < a i)
    (hconn : ∀ i (y : U i) r, ∀ᶠ n in atTop, IsPreconnected (ball (e n i y) r))
    (hlow : ∀ i, ∀ᶠ n in atTop, ∀ x y, a i * dist x y ≤ dist (e n i x) (e n i y))
    (hdist : ∀ i j, TendstoLocallyUniformly
      (fun n (p : U i × U j) ↦ dist (e n i p.1) (e n j p.2))
      (fun p ↦ dist (c i p.1) (c j p.2)) atTop)
    (f : ι → ι → ℕ → E → E)
    (hrep : ∀ i j, ∀ᶠ n in atTop, ∀ (x : U i) (y : U j),
      e n i x = e n j y → f i j n x = (y : E))
    (hsmooth : ∀ i j (x : U i), c i x ∈ range (c j) →
      ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧
        ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f i j k) V)
    (hbound : ∀ i j (K : Set E), IsCompact K →
      K ⊆ (Subtype.val : U i → E) '' (c i ⁻¹' range (c j)) → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f i j k) x‖ ≤ B) :
    letI := chartedSpaceOfIsOpenEmbedding (H := E) hc hcover
    IsManifold 𝓘(ℝ, E) ∞ Z :=
  isManifold_chartedSpaceOfIsOpenEmbedding hc hcover fun i j ↦
    exists_contMDiffAt_transition_of_chartDistances (hc i).continuous (hc j) (he j) (ha j) (hconn j)
      (hlow j) (hdist i j) (f i j) (hrep i j) (hsmooth i j) (hbound i j)

end TauCeti
