/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import TauCeti.Analysis.Convex.SingularSet.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.OrthogonalLine.HausdorffDimension
public import TauCeti.MeasureTheory.MeasurableSpace.Selection

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Difference-of-convex hypersurfaces and Zajíček's theorem

A set `S ⊆ E` in a real inner product space is a *`c - c` hypersurface*
(`TauCeti.IsDifferenceOfConvexHypersurface`) if, relative to some unit vector `v : E`, it is the
graph `range (fun w : (ℝ ∙ v)ᗮ => (w : E) + (f w - g w) • v)` of the difference of two globally
convex real functions `f, g : (ℝ ∙ v)ᗮ → ℝ`. Every hyperplane is a `c - c` hypersurface, and in
dimension one the `c - c` hypersurfaces are precisely the singletons. In finite dimension, every
`c - c` hypersurface is closed, locally covered by countably many globally Lipschitz graphs over
`(ℝ ∙ v)ᗮ`, has Hausdorff codimension at least one, and is null for every additive Haar measure.

**Zajíček's structure theorem** characterizes the sets of non-differentiability points of convex
functions on a finite-dimensional real inner product space `E`: a subset `A ⊆ E` is contained in
the non-differentiability locus `{x | ¬ DifferentiableAt ℝ u x}` of some globally convex
`u : E → ℝ` if and only if `A` is covered by countably many `c - c` hypersurfaces
(`exists_convexOn_not_differentiableAt_iff_countable_isDifferenceOfConvexHypersurface`).

From Zajíček's theorem and the Minkowski gauge of a convex body, the frontier of every convex set
in `E` is covered by countably many `c - c` hypersurfaces
(`Convex.exists_countable_cover_isDifferenceOfConvexHypersurface_frontier`), and hence the same
holds for the singular set (boundary of the effective domain or non-differentiability locus inside
its interior) of any proper extended-real convex function `f : E → EReal`. Consequently, every
measure vanishing on `c - c` hypersurfaces sees `f` finite near almost every point of its
effective domain and differentiable there
(`ae_eventually_ne_top_and_differentiableAt_of_null_isDifferenceOfConvexHypersurface`).

## Main definitions

* `TauCeti.IsDifferenceOfConvexHypersurface S`: `S` is a graph of a difference of two globally
  convex real functions over `(ℝ ∙ v)ᗮ` for some unit vector `v`.
* `TauCeti.subgradientEnvelope f K`: the pointwise supremum of supporting affine minorants of a
  convex function `f : E → EReal` along a subset `K`, yielding a globally convex, globally Lipschitz
  extension from compact subsets of the interior of the effective domain.

## Main statements

* `TauCeti.isDifferenceOfConvexHypersurface_real_iff`: on `ℝ`, `c - c` hypersurfaces are singletons.
* `TauCeti.IsDifferenceOfConvexHypersurface.isClosed`, `.exists_lipschitzWith_graphs_cover`,
  `.dimH_add_one_le`, `.dimH_le`, and `.measure_eq_zero_of_isAddHaarMeasure`: basic topological,
  Lipschitz-cover, Hausdorff-dimension, and Haar-null properties in finite dimensions.
* `TauCeti.exists_convexOn_not_differentiableAt_iff_countable_isDifferenceOfConvexHypersurface`:
  **Zajíček's theorem** (Ambrosio–Gigli, Theorem 1.24).
* `Convex.exists_countable_cover_isDifferenceOfConvexHypersurface_frontier` and
  `TauCeti.exists_countable_cover_isDifferenceOfConvexHypersurface_singularSet`: countable `c - c`
  hypersurface coverings of convex frontiers and extended-real convex singular sets.
* `TauCeti.ae_eventually_ne_top_and_differentiableAt_of_null_isDifferenceOfConvexHypersurface`:
  almost-everywhere interiority and differentiability under measures null on `c - c`
  hypersurfaces.
* `ConvexOn.exists_measurable_mem_subdifferential`: Borel measurable selection of a subgradient
  field for a globally convex real function on a finite-dimensional real inner product space.

## References

* L. Zajíček, *On the differentiation of convex functions in finite and infinite dimensional
  spaces*, Czechoslovak Mathematical Journal 29 (1979), 340–348.
* L. Ambrosio and N. Gigli, *A user's guide to optimal transport*, Lecture Notes in Math. 2062,
  Springer, 2013, Definition 1.23 and Theorem 1.24.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace TauCeti

section Definition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A set `S ⊆ E` is a **`c - c` hypersurface** (difference-of-convex hypersurface) if there is
a unit vector `v : E` and two globally convex functions `f, g : (ℝ ∙ v)ᗮ → ℝ` such that `S` is
the graph `{(w : E) + (f w - g w) • v | w ∈ (ℝ ∙ v)ᗮ}` over the orthogonal hyperplane. -/
def IsDifferenceOfConvexHypersurface (S : Set E) : Prop :=
  ∃ (v : E), ‖v‖ = 1 ∧ ∃ (f g : (ℝ ∙ v)ᗮ → ℝ), ConvexOn ℝ univ f ∧ ConvexOn ℝ univ g ∧
    S = range fun w : (ℝ ∙ v)ᗮ => (w : E) + (f w - g w) • v

/-- Definitional characterization of a `c - c` hypersurface. -/
theorem isDifferenceOfConvexHypersurface_iff (S : Set E) :
    IsDifferenceOfConvexHypersurface S ↔
      ∃ (v : E), ‖v‖ = 1 ∧ ∃ (f g : (ℝ ∙ v)ᗮ → ℝ), ConvexOn ℝ univ f ∧ ConvexOn ℝ univ g ∧
        S = range fun w : (ℝ ∙ v)ᗮ => (w : E) + (f w - g w) • v :=
  Iff.rfl

/-- The graph of a difference of two globally convex functions over the orthogonal hyperplane of a
unit vector is a `c - c` hypersurface. -/
theorem isDifferenceOfConvexHypersurface_range_sub {v : E} (hv : ‖v‖ = 1)
    {f g : (ℝ ∙ v)ᗮ → ℝ} (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) :
    IsDifferenceOfConvexHypersurface (range fun w : (ℝ ∙ v)ᗮ => (w : E) + (f w - g w) • v) :=
  ⟨v, hv, f, g, hf, hg, rfl⟩

/-- Every affine hyperplane `{x : E | ⟪x, v⟫ = c}` with `‖v‖ = 1` is a `c - c` hypersurface. -/
theorem isDifferenceOfConvexHypersurface_hyperplane {v : E} (hv : ‖v‖ = 1) (c : ℝ) :
    IsDifferenceOfConvexHypersurface {x : E | ⟪x, v⟫ = c} := by
  refine ⟨v, hv, fun _ => c, fun _ => 0, convexOn_const c convex_univ,
    convexOn_const 0 convex_univ, ?_⟩
  ext x
  simp only [mem_ofPred_eq, sub_zero, mem_range]
  refine ⟨fun hx => ⟨((orthogonalLineEquiv v hv).symm x).1, ?_⟩, fun ⟨w, hw⟩ => ?_⟩
  · have h := (orthogonalLineEquiv v hv).apply_symm_apply x
    rw [← Prod.eta (p := (orthogonalLineEquiv v hv).symm x), orthogonalLineEquiv_apply,
      orthogonalLineEquiv_symm_snd, real_inner_comm, hx] at h
    exact h
  · rw [← hw, inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property,
      zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]

/-- No subset of a subsingleton space is a `c - c` hypersurface, since there is no unit vector. -/
theorem not_isDifferenceOfConvexHypersurface_of_subsingleton [Subsingleton E] (S : Set E) :
    ¬ IsDifferenceOfConvexHypersurface S := by
  rintro ⟨v, hv, -⟩
  simp [Subsingleton.elim v 0] at hv

/-- Every `c - c` hypersurface is nonempty. -/
theorem IsDifferenceOfConvexHypersurface.nonempty {S : Set E}
    (hS : IsDifferenceOfConvexHypersurface S) : S.Nonempty := by
  obtain ⟨v, _, f, g, _, _, rfl⟩ := hS
  exact ⟨_, 0, rfl⟩

/-- On `ℝ`, the `c - c` hypersurfaces are precisely the singletons. -/
theorem isDifferenceOfConvexHypersurface_real_iff {S : Set ℝ} :
    IsDifferenceOfConvexHypersurface S ↔ ∃ a : ℝ, S = {a} := by
  constructor
  · rintro ⟨v, hv, f, g, _, _, rfl⟩
    refine ⟨(f 0 - g 0) * v, ?_⟩
    ext x
    simp only [mem_range, mem_singleton_iff]
    refine ⟨fun ⟨w, hw⟩ => ?_, fun hx => ⟨0, by simp [hx]⟩⟩
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hv])
    have h0 : (w : ℝ) = 0 := by
      have hp := Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property
      simp only [RCLike.inner_apply, conj_trivial, mul_eq_zero] at hp
      exact hp.resolve_left hv0
    have hw0 : w = 0 := Subtype.ext h0
    simpa [hw0] using hw.symm
  · rintro ⟨a, rfl⟩
    simpa [real_inner_comm] using
      isDifferenceOfConvexHypersurface_hyperplane (E := ℝ) (v := 1) norm_one a

/-- Linear isometry equivalences preserve `c - c` hypersurfaces. -/
theorem IsDifferenceOfConvexHypersurface.image_linearIsometryEquiv {S : Set E}
    (hS : IsDifferenceOfConvexHypersurface S) (e : E ≃ₗᵢ[ℝ] F) :
    IsDifferenceOfConvexHypersurface (e '' S) := by
  obtain ⟨v, hv, f, g, hf, hg, rfl⟩ := hS
  have hev : ‖e v‖ = 1 := by simpa [e.norm_map] using hv
  let L : (ℝ ∙ e v)ᗮ →ₗᵢ[ℝ] (ℝ ∙ v)ᗮ :=
    e.symm.toLinearIsometry.orthogonalComplementSingletonMap (e.symm_apply_apply v)
  let R : (ℝ ∙ v)ᗮ →ₗᵢ[ℝ] (ℝ ∙ e v)ᗮ := e.toLinearIsometry.orthogonalComplementSingletonMap rfl
  have hL_coe (u : (ℝ ∙ e v)ᗮ) : (L u : E) = e.symm u := by
    dsimp only [L]
    exact (LinearIsometry.coe_orthogonalComplementSingletonMap_apply _ _ u).trans
      (by simp)
  have hR_coe (u : (ℝ ∙ v)ᗮ) : (R u : F) = e u := by
    dsimp only [R]
    exact (LinearIsometry.coe_orthogonalComplementSingletonMap_apply _ _ u).trans
      (by simp)
  have hLR (w : (ℝ ∙ v)ᗮ) : L (R w) = w :=
    Subtype.ext (by rw [hL_coe, hR_coe, e.symm_apply_apply])
  refine ⟨e v, hev, f ∘ L, g ∘ L, hf.comp_linearMap L.toLinearMap,
    hg.comp_linearMap L.toLinearMap, ?_⟩
  ext y
  simp only [mem_image, mem_range, Function.comp_apply]
  refine ⟨fun ⟨x, ⟨w, hwx⟩, hxy⟩ => ⟨R w, ?_⟩,
    fun ⟨w', hw'⟩ => ⟨e.symm y, ⟨L w', ?_⟩, e.apply_symm_apply y⟩⟩
  · rw [← hxy, ← hwx, map_add, map_smul, hLR, hR_coe]
  · rw [← hw', map_add, map_smul, e.symm_apply_apply v, hL_coe]

end Definition

section FiniteDimensionalProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimension, every `c - c` hypersurface is closed. -/
theorem IsDifferenceOfConvexHypersurface.isClosed {S : Set E}
    (hS : IsDifferenceOfConvexHypersurface S) : IsClosed S := by
  obtain ⟨v, hv, f, g, hf, hg, rfl⟩ := hS
  have hc : Continuous (f - g) :=
    (continuousOn_univ.1 (hf.continuousOn isOpen_univ)).sub
      (continuousOn_univ.1 (hg.continuousOn isOpen_univ))
  exact isClosed_range_add_smul_of_continuous hv hc

/-- In finite dimension, every `c - c` hypersurface is Borel measurable. -/
theorem IsDifferenceOfConvexHypersurface.measurableSet [MeasurableSpace E] [OpensMeasurableSpace E]
    {S : Set E} (hS : IsDifferenceOfConvexHypersurface S) : MeasurableSet S :=
  hS.isClosed.measurableSet

/-- Every `c - c` hypersurface in a finite-dimensional real inner product space is covered by
countably many globally Lipschitz graphs over the orthogonal complement of a unit vector. -/
theorem IsDifferenceOfConvexHypersurface.exists_lipschitzWith_graphs_cover {S : Set E}
    (hS : IsDifferenceOfConvexHypersurface S) :
    ∃ (v : E) (K : ℕ → ℝ≥0) (g : ℕ → (ℝ ∙ v)ᗮ → ℝ), ‖v‖ = 1 ∧ (∀ n, LipschitzWith (K n) (g n)) ∧
      S ⊆ ⋃ n : ℕ, range fun w : (ℝ ∙ v)ᗮ => (w : E) + g n w • v := by
  classical
  obtain ⟨v, hv, f, g, hf, hg, rfl⟩ := hS
  have hf_cont : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hg_cont : Continuous g := continuousOn_univ.1 (hg.continuousOn isOpen_univ)
  have hex (n : ℕ) : ∃ (K : ℝ≥0) (h : (ℝ ∙ v)ᗮ → ℝ),
      LipschitzWith K h ∧ ∀ w ∈ ball (0 : (ℝ ∙ v)ᗮ) n, h w = f w - g w := by
    have hfb : Bornology.IsBounded (f '' ball (0 : (ℝ ∙ v)ᗮ) (n + 1)) :=
      ((isCompact_closedBall (0 : (ℝ ∙ v)ᗮ) (n + 1)).image hf_cont).isBounded.subset
        (image_mono ball_subset_closedBall)
    have hgb : Bornology.IsBounded (g '' ball (0 : (ℝ ∙ v)ᗮ) (n + 1)) :=
      ((isCompact_closedBall (0 : (ℝ ∙ v)ᗮ) (n + 1)).image hg_cont).isBounded.subset
        (image_mono ball_subset_closedBall)
    obtain ⟨K₁, hK₁⟩ :=
      (hf.subset (subset_univ _) (convex_ball _ _)).exists_lipschitzOnWith_of_isBounded
        (lt_add_one (n : ℝ)) hfb
    obtain ⟨K₂, hK₂⟩ :=
      (hg.subset (subset_univ _) (convex_ball _ _)).exists_lipschitzOnWith_of_isBounded
        (lt_add_one (n : ℝ)) hgb
    obtain ⟨h, hhL, hheq⟩ := (hK₁.sub hK₂).extend_real
    exact ⟨K₁ + K₂, h, hhL, fun w hw => (hheq hw).symm⟩
  choose K h hhL hheq using hex
  refine ⟨v, K, h, hv, hhL, ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
  exact mem_iUnion.mpr ⟨n, w, by simp [hheq n w (mem_ball_zero_iff.2 hn)]⟩

/-- In finite dimension, every `c - c` hypersurface satisfies `dimH S + 1 ≤ finrank ℝ E`. -/
theorem IsDifferenceOfConvexHypersurface.dimH_add_one_le {S : Set E}
    (hS : IsDifferenceOfConvexHypersurface S) :
    dimH S + 1 ≤ (finrank ℝ E : ℝ≥0∞) := by
  obtain ⟨v, K, g, hv, hg, hcov⟩ := hS.exists_lipschitzWith_graphs_cover
  refine (add_le_add_left (dimH_mono hcov) 1).trans ?_
  rw [dimH_iUnion, ENNReal.iSup_add]
  exact iSup_le fun n => dimH_range_add_smul_add_one_le hv (hg n)

/-- In finite dimension, every `c - c` hypersurface has Hausdorff dimension at most
`finrank ℝ E - 1`. -/
theorem IsDifferenceOfConvexHypersurface.dimH_le {S : Set E}
    (hS : IsDifferenceOfConvexHypersurface S) :
    dimH S ≤ ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  simpa only [ENNReal.natCast_sub, Nat.cast_one] using
    ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top hS.dimH_add_one_le

/-- The graph of a continuous function has measure zero under any product of an additive Haar
measure and Lebesgue measure. -/
private theorem prod_addHaar_volume_graph_eq_zero {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {h : W → ℝ} (hc : Continuous h) :
    ((Measure.addHaar : Measure W).prod (volume : Measure ℝ)) h.graph = 0 := by
  rw [Measure.prod_apply hc.isClosed_graph.measurableSet]
  simp only [Function.graph]
  convert lintegral_zero with w
  simp

/-- Every `c - c` hypersurface has measure zero for every additive Haar measure on a
finite-dimensional real inner product space. -/
theorem IsDifferenceOfConvexHypersurface.measure_eq_zero_of_isAddHaarMeasure
    [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {S : Set E} (hS : IsDifferenceOfConvexHypersurface S) : ρ S = 0 := by
  obtain ⟨v, hv, f, g, hf, hg, rfl⟩ := hS
  have hc : Continuous (f - g) :=
    (continuousOn_univ.1 (hf.continuousOn isOpen_univ)).sub
      (continuousOn_univ.1 (hg.continuousOn isOpen_univ))
  let Φ : E ≃L[ℝ] (ℝ ∙ v)ᗮ × ℝ := (orthogonalLineEquiv v hv).symm
  let ρ' : Measure ((ℝ ∙ v)ᗮ × ℝ) := ρ.map Φ
  have : ρ'.IsAddHaarMeasure := Φ.isAddHaarMeasure_map ρ
  let μprod : Measure ((ℝ ∙ v)ᗮ × ℝ) := (Measure.addHaar : Measure (ℝ ∙ v)ᗮ).prod volume
  let K₀ : TopologicalSpace.PositiveCompacts ((ℝ ∙ v)ᗮ × ℝ) :=
    ⟨⟨closedBall 0 1, isCompact_closedBall 0 1⟩,
      ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩⟩
  have hK₀_pos : μprod K₀ ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior μprod K₀.interior_nonempty).ne'
  have hG_haar : Measure.addHaarMeasure K₀ (f - g).graph = 0 := by
    have hG_prod : μprod (f - g).graph = 0 := prod_addHaar_volume_graph_eq_zero hc
    rw [Measure.addHaarMeasure_unique μprod K₀, smul_apply, smul_eq_mul, mul_eq_zero] at hG_prod
    exact hG_prod.resolve_left hK₀_pos
  have hG_eq : Φ ⁻¹' (f - g).graph = range fun w : (ℝ ∙ v)ᗮ => (w : E) + (f w - g w) • v := by
    ext x
    simp only [Φ, mem_preimage, Function.graph, mem_ofPred_eq, Pi.sub_apply, mem_range]
    refine ⟨fun hx => ⟨(Φ x).1, ?_⟩, ?_⟩
    · have h := (orthogonalLineEquiv v hv).apply_symm_apply x
      rw [← Prod.eta (p := Φ x), orthogonalLineEquiv_apply, ← hx] at h
      exact h
    · rintro ⟨w, rfl⟩
      rw [← orthogonalLineEquiv_apply v hv w (f w - g w),
        ContinuousLinearEquiv.symm_apply_apply]
  have hρ'_G : ρ' (f - g).graph = 0 := by
    rw [Measure.addHaarMeasure_unique ρ' K₀, smul_apply, smul_eq_mul, hG_haar, mul_zero]
  simpa [ρ', hG_eq, Measure.map_apply Φ.continuous.measurable hc.isClosed_graph.measurableSet]
    using hρ'_G

end FiniteDimensionalProperties

section SubgradientEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **subgradient envelope** of `f : E → EReal` along `K : Set E`: the pointwise supremum of
all supporting affine minorants `(f z).toReal + ⟪x - z, p⟫` with `z ∈ K` and `p ∈ ∂f(z)`. -/
def subgradientEnvelope (f : E → EReal) (K : Set E) (x : E) : ℝ :=
  sSup {t : ℝ | ∃ z ∈ K, ∃ p ∈ subdifferential (innerₗ E) f z,
    t = (f z).toReal + ⟪x - z, p⟫}

/-- In finite dimension, local boundedness of subgradients and continuity of `f` on compact sets
of the effective domain ensure nonemptiness and upper boundedness of the subgradient-envelope
family. -/
private theorem subgradientEnvelope_nonempty_bddAbove {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {K : Set E} (hKne : K.Nonempty) (hKc : IsCompact K) (hKD : K ⊆ interior {x | f x ≠ ⊤}) :
    ∃ R : ℝ≥0, (∀ z ∈ K, ∀ p ∈ subdifferential (innerₗ E) f z, ‖p‖ ≤ R) ∧
      ∀ x : E,
        {t : ℝ | ∃ z ∈ K, ∃ p ∈ subdifferential (innerₗ E) f z,
          t = (f z).toReal + ⟪x - z, p⟫}.Nonempty ∧
        BddAbove {t : ℝ | ∃ z ∈ K, ∃ p ∈ subdifferential (innerₗ E) f z,
          t = (f z).toReal + ⟪x - z, p⟫} := by
  obtain ⟨R₀, hR₀⟩ := exists_norm_le_of_mem_subdifferential hf hbot hKc hKD
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    ((convexOn_toReal hf hbot).continuousOn_interior.mono hKD)
  obtain ⟨D, hD⟩ := hKc.exists_bound_of_continuousOn continuousOn_id
  let R : ℝ≥0 := ⟨max R₀ 0, le_max_right _ _⟩
  refine ⟨R, fun z hz p hp => (hR₀ z hz p hp).trans (le_max_left _ _), fun x => ?_⟩
  obtain ⟨z₀, hz₀⟩ := hKne
  obtain ⟨p₀, hp₀⟩ := nonempty_subdifferential_of_mem_interior hf hbot (hKD hz₀)
  refine ⟨⟨_, z₀, hz₀, p₀, hp₀, rfl⟩, M + (‖x‖ + D) * R, ?_⟩
  rintro _ ⟨z, hz, p, hp, rfl⟩
  have hfz : (f z).toReal ≤ M := (le_abs_self _).trans (by simpa using hM z hz)
  have hzp : ⟪x - z, p⟫ ≤ (‖x‖ + D) * R := by
    refine (real_inner_le_norm _ _).trans ?_
    have hD0 : 0 ≤ D := (norm_nonneg z₀).trans (hD z₀ hz₀)
    have hzD : ‖z‖ ≤ D := hD z hz
    have hxz : ‖x - z‖ ≤ ‖x‖ + D := by linarith [norm_sub_le x z]
    exact mul_le_mul hxz ((hR₀ z hz p hp).trans (le_max_left _ _)) (norm_nonneg p)
      (by linarith [norm_nonneg x])
  linarith

/-- On a compact nonempty subset of the interior of the effective domain, the subgradient envelope
is globally convex. -/
theorem convexOn_subgradientEnvelope {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {K : Set E} (hKne : K.Nonempty) (hKc : IsCompact K) (hKD : K ⊆ interior {x | f x ≠ ⊤}) :
    ConvexOn ℝ univ (subgradientEnvelope f K) := by
  obtain ⟨_, _, hnb⟩ := subgradientEnvelope_nonempty_bddAbove hf hbot hKne hKc hKD
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  refine csSup_le (hnb (a • x + b • y)).1 ?_
  rintro _ ⟨z, hz, p, hp, rfl⟩
  have hax : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    calc
      a • x + b • y - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by module
  have hle_x : (f z).toReal + ⟪x - z, p⟫ ≤ subgradientEnvelope f K x :=
    le_csSup (hnb x).2 ⟨z, hz, p, hp, rfl⟩
  have hle_y : (f z).toReal + ⟪y - z, p⟫ ≤ subgradientEnvelope f K y :=
    le_csSup (hnb y).2 ⟨z, hz, p, hp, rfl⟩
  rw [hax, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [smul_eq_mul]
  calc
    (f z).toReal + (a * ⟪x - z, p⟫ + b * ⟪y - z, p⟫)
        = (a + b) * (f z).toReal + a * ⟪x - z, p⟫ + b * ⟪y - z, p⟫ := by
          rw [hab, one_mul, add_assoc]
    _ = a * ((f z).toReal + ⟪x - z, p⟫) + b * ((f z).toReal + ⟪y - z, p⟫) := by ring
    _ ≤ a * subgradientEnvelope f K x + b * subgradientEnvelope f K y := by gcongr

/-- On the reference set `K`, the subgradient envelope agrees with `(f ·).toReal`. -/
theorem subgradientEnvelope_eq_toReal {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {K : Set E} (hKc : IsCompact K) (hKD : K ⊆ interior {x | f x ≠ ⊤})
    {x : E} (hx : x ∈ K) :
    subgradientEnvelope f K x = (f x).toReal := by
  obtain ⟨_, _, hnb⟩ := subgradientEnvelope_nonempty_bddAbove hf hbot ⟨x, hx⟩ hKc hKD
  refine le_antisymm (csSup_le (hnb x).1 ?_) ?_
  · rintro _ ⟨z, -, p, hp, rfl⟩
    simpa only [innerₗ_apply_apply] using
      toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hp (interior_subset (hKD hx))
  · obtain ⟨p, hp⟩ := nonempty_subdifferential_of_mem_interior hf hbot (hKD hx)
    refine le_csSup (hnb x).2 ⟨x, hx, p, hp, ?_⟩
    simp

/-- The subgradient envelope along a nonempty compact subset of the interior of the effective
domain is globally Lipschitz. -/
theorem exists_lipschitzWith_subgradientEnvelope {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {K : Set E} (hKne : K.Nonempty) (hKc : IsCompact K) (hKD : K ⊆ interior {x | f x ≠ ⊤}) :
    ∃ R : ℝ≥0, LipschitzWith R (subgradientEnvelope f K) := by
  obtain ⟨R, hR, hnb⟩ := subgradientEnvelope_nonempty_bddAbove hf hbot hKne hKc hKD
  refine ⟨R, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hone (u v : E) : subgradientEnvelope f K u - subgradientEnvelope f K v ≤ R * dist u v := by
    refine sub_le_iff_le_add.2 (csSup_le (hnb u).1 ?_)
    rintro _ ⟨z, hz, p, hp, rfl⟩
    have huv : (f z).toReal + ⟪u - z, p⟫ = ((f z).toReal + ⟪v - z, p⟫) + ⟪u - v, p⟫ := by
      have hsub : u - z = (v - z) + (u - v) := by abel
      rw [hsub, inner_add_left]
      ring
    have h1 : (f z).toReal + ⟪v - z, p⟫ ≤ subgradientEnvelope f K v :=
      le_csSup (hnb v).2 ⟨z, hz, p, hp, rfl⟩
    have h2 : ⟪u - v, p⟫ ≤ (R : ℝ) * dist u v := by
      rw [dist_eq_norm, mul_comm]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hR z hz p hp) (norm_nonneg _))
    linarith
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hone x y, by simpa only [dist_comm] using hone y x⟩

/-- Specialization of `subgradientEnvelope` to a globally convex real function on a closed ball:
it yields a globally convex, globally Lipschitz function agreeing with `f` on `closedBall 0 R`. -/
theorem _root_.ConvexOn.exists_lipschitzWith_eqOn_closedBall {f : E → ℝ} (hf : ConvexOn ℝ univ f)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ (K : ℝ≥0) (f' : E → ℝ), ConvexOn ℝ univ f' ∧ LipschitzWith K f' ∧
      EqOn f' f (closedBall 0 R) := by
  let fE : E → EReal := fun x => (f x : EReal)
  have hfE : Convex ℝ {p : E × ℝ | fE p.1 ≤ p.2} := by
    simpa only [fE, EReal.coe_le_coe_iff, mem_univ, true_and] using
      convexOn_iff_convex_epigraph.1 hf
  have hbot : ∀ x, fE x ≠ ⊥ := fun x => EReal.coe_ne_bot (f x)
  have hD : closedBall (0 : E) R ⊆ interior {x | fE x ≠ ⊤} := by simp [fE]
  have hne : (closedBall (0 : E) R).Nonempty := ⟨0, mem_closedBall_self hR⟩
  obtain ⟨K, hK⟩ :=
    exists_lipschitzWith_subgradientEnvelope hfE hbot hne (isCompact_closedBall 0 R) hD
  refine ⟨K, subgradientEnvelope fE (closedBall 0 R),
    convexOn_subgradientEnvelope hfE hbot hne (isCompact_closedBall 0 R) hD, hK, fun x hx => ?_⟩
  simpa [fE] using subgradientEnvelope_eq_toReal hfE hbot (isCompact_closedBall 0 R) hD hx

end SubgradientEnvelope

section Zajicek

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise infimum of a jointly convex real function on `W × ℝ` that is bounded below on each
vertical fiber is convex on `W`. -/
private theorem convexOn_sInf_fiber {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {F : W × ℝ → ℝ} (hF : ConvexOn ℝ univ F)
    (hbdd : ∀ w : W, BddBelow (range fun τ : ℝ => F (w, τ))) :
    ConvexOn ℝ univ (fun w => sInf (range fun τ : ℝ => F (w, τ))) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab => ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  set g : W → ℝ := fun w => sInf (range fun τ : ℝ => F (w, τ))
  have step1 (τ₂ : ℝ) : g (a • w₁ + b • w₂) - b * F (w₂, τ₂) ≤ a * g w₁ := by
    rw [mul_comm a (g w₁), ← div_le_iff₀ ha_pos]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨τ₁, rfl⟩
    rw [div_le_iff₀ ha_pos, mul_comm (F (w₁, τ₁)) a]
    have hc := (csInf_le (hbdd _) ⟨a * τ₁ + b * τ₂, rfl⟩).trans
      (by simpa [smul_eq_mul] using hF.2 (mem_univ (w₁, τ₁)) (mem_univ (w₂, τ₂)) ha hb hab)
    linarith
  have step2 : g (a • w₁ + b • w₂) - a * g w₁ ≤ b * g w₂ := by
    rw [mul_comm b (g w₂), ← div_le_iff₀ hb_pos]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨τ₂, rfl⟩
    rw [div_le_iff₀ hb_pos, mul_comm (F (w₂, τ₂)) b]
    linarith [step1 τ₂]
  simp only [smul_eq_mul]
  linarith

/-- Truncated convex coercive extension `z ↦ max (u z) (C * ‖z‖ - D)` and its fiberwise infimal
slice `w ↦ sInf_τ (u' (w + τ v) - c * τ)`: convexity and vertical lower bound. -/
private theorem convexOn_sInf_coercive_slice
    {u : E → ℝ} (hu : ConvexOn ℝ univ u) {v : E} (hv : ‖v‖ = 1) {C : ℝ} (R : ℝ) (hC : 0 ≤ C) :
    ∃ (u' : E → ℝ), ConvexOn ℝ univ u' ∧ (∀ z, u z ≤ u' z) ∧
      (∀ z ∈ closedBall (0 : E) (R + 1), u' z = u z) ∧
      ∀ c : ℝ, |c| ≤ C →
        (∀ w : (ℝ ∙ v)ᗮ, BddBelow (range fun τ : ℝ => u' ((w : E) + τ • v) - c * τ)) ∧
        ConvexOn ℝ univ
          (fun w : (ℝ ∙ v)ᗮ => sInf (range fun τ : ℝ => u' ((w : E) + τ • v) - c * τ)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    ((hu.continuousOn isOpen_univ).mono (subset_univ _))
  let D : ℝ := C * (R + 1) + M
  let u' : E → ℝ := fun z => max (u z) (C * ‖z‖ - D)
  have hu' : ConvexOn ℝ univ u' :=
    hu.sup (((convexOn_norm convex_univ).smul hC).sub (concaveOn_const D convex_univ))
  have hu'_eq : ∀ z ∈ closedBall (0 : E) (R + 1), u' z = u z := fun z hz => by
    have h1 : -M ≤ u z := (abs_le.1 (by simpa using hM z hz)).1
    have hz' : ‖z‖ ≤ R + 1 := mem_closedBall_zero_iff.1 hz
    have h2 : C * ‖z‖ - D ≤ -M := by dsimp only [D]; nlinarith
    exact max_eq_left (h2.trans h1)
  have hbdd (c : ℝ) (hc : |c| ≤ C) (w : (ℝ ∙ v)ᗮ) :
      BddBelow (range fun τ : ℝ => u' ((w : E) + τ • v) - c * τ) := by
    refine ⟨-D, ?_⟩
    rintro _ ⟨τ, rfl⟩
    have hτ : |τ| ≤ ‖(w : E) + τ • v‖ := by
      rw [← sq_le_sq₀ (abs_nonneg τ) (norm_nonneg _), sq_abs, norm_add_smul_sq v hv w τ]
      linarith [sq_nonneg ‖w‖]
    have hcτ : c * τ ≤ C * ‖(w : E) + τ • v‖ :=
      (le_abs_self _).trans <| (abs_mul c τ).symm ▸ mul_le_mul hc hτ (abs_nonneg τ) hC
    linarith [le_max_right (u ((w : E) + τ • v)) (C * ‖(w : E) + τ • v‖ - D)]
  refine ⟨u', hu', fun z => le_max_left _ _, hu'_eq, fun c hc => ⟨hbdd c hc, ?_⟩⟩
  refine convexOn_sInf_fiber (W := (ℝ ∙ v)ᗮ)
    (F := fun p : (ℝ ∙ v)ᗮ × ℝ => u' ((p.1 : E) + p.2 • v) - c * p.2) ?_ (hbdd c hc)
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  have hcomb : ((a • p + b • q).1 : E) + (a • p + b • q).2 • v =
      a • ((p.1 : E) + p.2 • v) + b • ((q.1 : E) + q.2 • v) := by
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
    module
  have h1 := hu'.2 (mem_univ ((p.1 : E) + p.2 • v)) (mem_univ ((q.1 : E) + q.2 • v)) ha hb hab
  rw [← hcomb] at h1
  simp only [smul_eq_mul, Prod.smul_snd, Prod.snd_add] at h1 ⊢
  linarith

/-- Given a globally convex `u : E → ℝ`, a unit vector `v`, `r < s`, and `R ≥ 0`, every point in
`ball 0 R` admitting two subgradients whose `v`-components lie below `r` and above `s` belongs to
a single `c - c` hypersurface. -/
private theorem exists_isDifferenceOfConvexHypersurface_of_subdifferential_inner_lt
    {u : E → ℝ} (hu : ConvexOn ℝ univ u) {v : E} (hv : ‖v‖ = 1) {r s : ℝ} (R : ℝ)
    (hrs : r < s) :
    ∃ S : Set E, IsDifferenceOfConvexHypersurface S ∧
      ∀ x ∈ ball (0 : E) R, ∀ p q : E,
        p ∈ subdifferential (innerₗ E) (fun z => (u z : EReal)) x →
        q ∈ subdifferential (innerₗ E) (fun z => (u z : EReal)) x →
        ⟪p, v⟫ < r → s < ⟪q, v⟫ → x ∈ S := by
  let C : ℝ := max |r| |s| + 1
  obtain ⟨u', _, hu_le, hu'_eq, hslice⟩ :=
    convexOn_sInf_coercive_slice hu hv R (by positivity : 0 ≤ C)
  let A : ℝ → (ℝ ∙ v)ᗮ → ℝ := fun c w => sInf (range fun τ : ℝ => u' ((w : E) + τ • v) - c * τ)
  have hrC : |r| ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hsC : |s| ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  let k : ℝ := (s - r)⁻¹
  have hk : 0 < k := inv_pos.2 (sub_pos.2 hrs)
  refine ⟨range fun w : (ℝ ∙ v)ᗮ => (w : E) + (k * A r w - k * A s w) • v,
    isDifferenceOfConvexHypersurface_range_sub hv
      ((hslice r hrC).2.smul hk.le) ((hslice s hsC).2.smul hk.le),
    fun x hx p q hp hq hpr hsq => ?_⟩
  have hx' : x ∈ closedBall (0 : E) (R + 1) :=
    ball_subset_closedBall (ball_subset_ball (lt_add_one R).le hx)
  have hsub {y : E} (hy : y ∈ subdifferential (innerₗ E) (fun z => (u z : EReal)) x) (z : E) :
      u' x + ⟪z - x, y⟫ ≤ u' z := by
    rw [hu'_eq x hx']
    exact ((mem_subdifferential_coe_iff (innerₗ E) u).1 hy z).trans (hu_le z)
  let w : (ℝ ∙ v)ᗮ := ((orthogonalLineEquiv v hv).symm x).1
  let t : ℝ := ((orthogonalLineEquiv v hv).symm x).2
  have hwt : (w : E) + t • v = x := by
    have h := (orthogonalLineEquiv v hv).apply_symm_apply x
    rwa [← Prod.eta (p := (orthogonalLineEquiv v hv).symm x), orthogonalLineEquiv_apply] at h
  have hAval (c : ℝ) (hc : |c| ≤ C) (hrc : ⟪p, v⟫ < c) (hcs : c < ⟪q, v⟫) :
      A c w = u' x - c * t := by
    refine le_antisymm (csInf_le ((hslice c hc).1 w) ⟨t, by simp [hwt]⟩)
      (le_csInf (range_nonempty _) ?_)
    rintro _ ⟨τ, rfl⟩
    have hdiff : ((w : E) + τ • v) - x = (τ - t) • v := by rw [← hwt]; module
    rcases le_total t τ with hle | hle
    · have h1 := hsub hq ((w : E) + τ • v)
      rw [hdiff, real_inner_smul_left, real_inner_comm] at h1
      nlinarith [mul_le_mul_of_nonneg_left hcs.le (sub_nonneg.2 hle)]
    · have h1 := hsub hp ((w : E) + τ • v)
      rw [hdiff, real_inner_smul_left, real_inner_comm] at h1
      nlinarith [mul_le_mul_of_nonpos_right hrc.le (sub_nonpos.2 hle)]
  refine ⟨w, ?_⟩
  dsimp only
  rw [hAval r hrC hpr (hrs.trans hsq), hAval s hsC (hpr.trans hrs) hsq]
  have hsr : k * (u' x - r * t) - k * (u' x - s * t) = t := by
    dsimp only [k]; field_simp [(sub_pos.2 hrs).ne']; ring
  rw [hsr, hwt]

/-- **Forward direction of Zajíček's theorem.** For any globally convex function `u : E → ℝ` on a
finite-dimensional real inner product space `E`, the set `{x | ¬ DifferentiableAt ℝ u x}` is
covered by countably many `c - c` hypersurfaces. -/
theorem _root_.ConvexOn.exists_countable_cover_isDifferenceOfConvexHypersurface_not_differentiableAt
    {u : E → ℝ} (hu : ConvexOn ℝ univ u) :
    ∃ C : Set (Set E), C.Countable ∧ (∀ S ∈ C, IsDifferenceOfConvexHypersurface S) ∧
      {x : E | ¬ DifferentiableAt ℝ u x} ⊆ ⋃₀ C := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let I := {i : Fin (finrank ℝ E) × ℚ × ℚ × ℕ // i.2.1 < i.2.2.1}
  have hex (i : I) : ∃ S : Set E, IsDifferenceOfConvexHypersurface S ∧
      ∀ x ∈ ball (0 : E) (i.val.2.2.2 : ℕ), ∀ p q : E,
        p ∈ subdifferential (innerₗ E) (fun z => (u z : EReal)) x →
        q ∈ subdifferential (innerₗ E) (fun z => (u z : EReal)) x →
        ⟪p, b i.val.1⟫ < (i.val.2.1 : ℝ) → (i.val.2.2.1 : ℝ) < ⟪q, b i.val.1⟫ → x ∈ S :=
    exists_isDifferenceOfConvexHypersurface_of_subdifferential_inner_lt hu (b.orthonormal.1 i.val.1)
      (i.val.2.2.2 : ℕ) (by exact_mod_cast i.property)
  choose S hS hScover using hex
  refine ⟨range S, countable_range S, fun _ ⟨i, hi⟩ => hi ▸ hS i, fun x hx => ?_⟩
  let uE : E → EReal := fun z => (u z : EReal)
  have huE : Convex ℝ {p : E × ℝ | uE p.1 ≤ p.2} := by
    simpa only [uE, EReal.coe_le_coe_iff, mem_univ, true_and] using
      convexOn_iff_convex_epigraph.1 hu
  have hnot : ¬ (subdifferential (innerₗ E) uE x).Subsingleton := fun hsub =>
    hx ((differentiableAt_toReal_iff_subsingleton_subdifferential huE
      (fun _ => EReal.coe_ne_bot _) (by simp [uE])).2 hsub)
  simp only [Set.Subsingleton, not_forall] at hnot
  obtain ⟨p, hp, q, hq, hpq⟩ := hnot
  have hex_k : ∃ k : Fin (finrank ℝ E), ⟪p, b k⟫ ≠ ⟪q, b k⟫ := by
    by_contra! hall
    apply hpq (b.repr.injective ?_)
    ext k
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm, hall k, real_inner_comm]
  obtain ⟨k, hk⟩ := hex_k
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · obtain ⟨r, hpr, hrq⟩ := exists_rat_btwn hlt
    obtain ⟨s, hrs, hsq⟩ := exists_rat_btwn hrq
    exact mem_sUnion.mpr ⟨S ⟨(k, r, s, N), by exact_mod_cast hrs⟩, ⟨_, rfl⟩,
      hScover ⟨(k, r, s, N), by exact_mod_cast hrs⟩ x (mem_ball_zero_iff.2 hN) p q hp hq hpr hsq⟩
  · obtain ⟨r, hqr, hrp⟩ := exists_rat_btwn hlt
    obtain ⟨s, hrs, hsp⟩ := exists_rat_btwn hrp
    exact mem_sUnion.mpr ⟨S ⟨(k, r, s, N), by exact_mod_cast hrs⟩, ⟨_, rfl⟩,
      hScover ⟨(k, r, s, N), by exact_mod_cast hrs⟩ x (mem_ball_zero_iff.2 hN) q p hq hp hqr hsp⟩

/-- Single `c - c` hypersurface potential: a nonnegative globally convex real function whose
symmetric second difference along `v` equals `h` at every point of `S`. -/
private theorem exists_convexOn_nonneg_secondDiff_eq {S : Set E}
    (hS : IsDifferenceOfConvexHypersurface S) :
    ∃ (v : E) (u : E → ℝ), ‖v‖ = 1 ∧ ConvexOn ℝ univ u ∧ (∀ x, 0 ≤ u x) ∧
      ∀ x ∈ S, ∀ h : ℝ, 0 < h → u (x + h • v) + u (x - h • v) - 2 * u x = h := by
  obtain ⟨v, hv, f, g, hf, hg, rfl⟩ := hS
  let Φ : E ≃L[ℝ] (ℝ ∙ v)ᗮ × ℝ := (orthogonalLineEquiv v hv).symm
  let u₀ : E → ℝ := fun x => max (f (Φ x).1) (g (Φ x).1 + (Φ x).2)
  have hu₀ : ConvexOn ℝ univ u₀ := by
    refine (hf.comp_linearMap (LinearMap.fst ℝ (ℝ ∙ v)ᗮ ℝ |>.comp Φ.toLinearMap)).sup ?_
    exact (hg.comp_linearMap (LinearMap.fst ℝ (ℝ ∙ v)ᗮ ℝ |>.comp Φ.toLinearMap)).add
      ((LinearMap.snd ℝ (ℝ ∙ v)ᗮ ℝ |>.comp Φ.toLinearMap).convexOn convex_univ)
  let u₀E : E → EReal := fun x => (u₀ x : EReal)
  have hu₀E : Convex ℝ {p : E × ℝ | u₀E p.1 ≤ p.2} := by
    simpa only [u₀E, EReal.coe_le_coe_iff, mem_univ, true_and] using
      convexOn_iff_convex_epigraph.1 hu₀
  obtain ⟨p, hp⟩ := nonempty_subdifferential_of_mem_interior (x := (0 : E)) hu₀E
    (fun _ => EReal.coe_ne_bot _) (by simp [u₀E])
  let u : E → ℝ := fun x => u₀ x - u₀ 0 - ⟪x, p⟫
  refine ⟨v, u, hv, ?_, fun x => ?_, ?_⟩
  · exact (hu₀.sub (concaveOn_const (u₀ 0) convex_univ)).sub
      (((innerSL ℝ p).toLinearMap.concaveOn convex_univ).congr fun x _ =>
        by simp [real_inner_comm])
  · have hsub := (mem_subdifferential_coe_iff (innerₗ E) u₀).1 hp x
    simp only [innerₗ_apply_apply, sub_zero] at hsub
    dsimp only [u]
    linarith
  · rintro _ ⟨w, rfl⟩ h hh
    have hΦ (t : ℝ) : Φ ((w : E) + (f w - g w + t) • v) = (w, f w - g w + t) := by
      rw [← orthogonalLineEquiv_apply v hv w (f w - g w + t)]
      exact ContinuousLinearEquiv.symm_apply_apply _ _
    have hx₀ : Φ ((w : E) + (f w - g w) • v) = (w, f w - g w) := by simpa using hΦ 0
    have hxp : Φ ((w : E) + (f w - g w) • v + h • v) = (w, f w - g w + h) := by
      rw [add_assoc, ← add_smul, hΦ]
    have hxm : Φ ((w : E) + (f w - g w) • v - h • v) = (w, f w - g w - h) := by
      rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, ← sub_eq_add_neg]
      simpa [sub_eq_add_neg] using hΦ (-h)
    have h2 : u ((w : E) + (f w - g w) • v + h • v) +
        u ((w : E) + (f w - g w) • v - h • v) - 2 * u ((w : E) + (f w - g w) • v) =
        u₀ ((w : E) + (f w - g w) • v + h • v) +
        u₀ ((w : E) + (f w - g w) • v - h • v) - 2 * u₀ ((w : E) + (f w - g w) • v) := by
      dsimp only [u]; rw [inner_add_left, inner_sub_left]; ring
    rw [h2]
    dsimp only [u₀]
    rw [hx₀, hxp, hxm, show g w + (f w - g w) = f w by ring, max_self,
      show g w + (f w - g w + h) = f w + h by ring, max_eq_right (by linarith),
      show g w + (f w - g w - h) = f w - h by ring, max_eq_left (by linarith)]
    ring

omit [FiniteDimensional ℝ E] in
/-- A function whose symmetric second difference along `v` is eventually at least `c * h` (`c > 0`)
as `h → 0⁺` cannot be differentiable at `x`. -/
private theorem not_differentiableAt_of_secondDiff_ge {u : E → ℝ} {x v : E} {c : ℝ} (hc : 0 < c)
    (hdiff : ∀ᶠ h in 𝓝[>] (0 : ℝ), c * h ≤ u (x + h • v) + u (x - h • v) - 2 * u x) :
    ¬ DifferentiableAt ℝ u x := by
  rintro ⟨L, hL⟩
  have h1 : Tendsto (fun h : ℝ => (u (x + h • v) - u x) * h⁻¹) (𝓝[>] 0) (𝓝 (L v)) := by
    have hd := (by simpa using hL : HasFDerivAt u L (x + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    simpa [slope_def_field, mul_comm, div_eq_mul_inv] using hd.tendsto_slope_zero_right
  have h2 : Tendsto (fun h : ℝ => (u (x - h • v) - u x) * h⁻¹) (𝓝[>] 0) (𝓝 (L (-v))) := by
    have hd := (by simpa using hL : HasFDerivAt u L (x + (0 : ℝ) • (-v))).comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x)
    simpa [slope_def_field, mul_comm, div_eq_mul_inv, smul_neg, sub_eq_add_neg] using
      hd.tendsto_slope_zero_right
  have hsum : Tendsto (fun h : ℝ => (u (x + h • v) + u (x - h • v) - 2 * u x) * h⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    have hadd := h1.add h2
    rw [map_neg, add_neg_cancel] at hadd
    exact hadd.congr (fun h => by ring)
  have hc_le : ∀ᶠ h in 𝓝[>] (0 : ℝ), c ≤ (u (x + h • v) + u (x - h • v) - 2 * u x) * h⁻¹ := by
    filter_upwards [hdiff, self_mem_nhdsWithin] with h hh (hpos : 0 < h)
    calc
      c = (c * h) * h⁻¹ := by field_simp [hpos.ne']
      _ ≤ (u (x + h • v) + u (x - h • v) - 2 * u x) * h⁻¹ :=
        mul_le_mul_of_nonneg_right hh (inv_nonneg.2 hpos.le)
  have hle0 : c ≤ 0 := ge_of_tendsto hsum hc_le
  linarith

/-- Weighted infinite sum of nonnegative convex functions bounded on `closedBall 0 (k + 1)` by
`M k`, giving a globally convex sum with `c k > 0`. -/
private theorem exists_summable_convex_combination {uk : ℕ → E → ℝ}
    (hconv : ∀ k, ConvexOn ℝ univ (uk k)) (hnonneg : ∀ k x, 0 ≤ uk k x) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧ (∀ x, Summable fun k => c k * uk k x) ∧
      ConvexOn ℝ univ (fun x => ∑' k, c k * uk k x) := by
  have hbound (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall (0 : E) (k + 1), uk k x ≤ M := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (k + 1)).exists_bound_of_continuousOn
      (((hconv k).continuousOn isOpen_univ).mono (subset_univ _))
    exact ⟨max M₀ 0, le_max_right _ _, fun x hx =>
      ((le_abs_self _).trans (by simpa using hM₀ x hx)).trans (le_max_left _ _)⟩
  choose M hM0 hM using hbound
  let c : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k / (M k + 1)
  have hc_pos (k : ℕ) : 0 < c k := by positivity [hM0 k]
  have hsum (x : E) : Summable (fun k => c k * uk k x) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine Summable.of_norm_bounded_eventually (g := fun k : ℕ => (2 : ℝ)⁻¹ ^ k)
      (by simpa only [one_div] using summable_geometric_two) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with k hk
    have hx : x ∈ closedBall (0 : E) (k + 1) := by
      rw [mem_closedBall_zero_iff]
      exact hN.le.trans (le_trans (Nat.cast_le.2 hk) (le_add_of_nonneg_right zero_le_one))
    rw [Real.norm_of_nonneg (mul_nonneg (hc_pos k).le (hnonneg k x))]
    calc
      c k * uk k x ≤ c k * M k := mul_le_mul_of_nonneg_left (hM k x hx) (hc_pos k).le
      _ ≤ (2 : ℝ)⁻¹ ^ k := by
        dsimp only [c]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hM0 k])]
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) k]
  refine ⟨c, hc_pos, hsum, convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hpt (k : ℕ) : c k * uk k (a • x + b • y) ≤ a * (c k * uk k x) + b * (c k * uk k y) := by
    have hk := (hconv k).2 (mem_univ x) (mem_univ y) ha hb hab
    have h1 := mul_le_mul_of_nonneg_left hk (hc_pos k).le
    simp only [smul_eq_mul] at h1 ⊢; linarith
  calc
    ∑' k, c k * uk k (a • x + b • y)
        ≤ ∑' k, (a * (c k * uk k x) + b * (c k * uk k y)) :=
          (hsum _).tsum_le_tsum hpt (((hsum x).mul_left a).add ((hsum y).mul_left b))
    _ = a • (∑' k, c k * uk k x) + b • (∑' k, c k * uk k y) := by
        rw [Summable.tsum_add ((hsum x).mul_left a) ((hsum y).mul_left b),
          tsum_mul_left, tsum_mul_left]; simp [smul_eq_mul]

/-- **Converse direction of Zajíček's theorem.** Every countable union of `c - c` hypersurfaces in
a finite-dimensional real inner product space lies in the non-differentiability locus of some
globally convex real function. -/
theorem exists_convexOn_subset_not_differentiableAt_of_countable_cover
    {C : Set (Set E)} (hC : C.Countable) (hCS : ∀ S ∈ C, IsDifferenceOfConvexHypersurface S) :
    ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ ⋃₀ C ⊆ {x | ¬ DifferentiableAt ℝ u x} := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨0, convexOn_const 0 convex_univ, by simp⟩
  obtain ⟨F, rfl⟩ := hC.exists_eq_range hCne
  have hex (k : ℕ) : ∃ (v : E) (uk : E → ℝ), ‖v‖ = 1 ∧ ConvexOn ℝ univ uk ∧ (∀ x, 0 ≤ uk x) ∧
      ∀ x ∈ F k, ∀ h : ℝ, 0 < h → uk (x + h • v) + uk (x - h • v) - 2 * uk x = h :=
    exists_convexOn_nonneg_secondDiff_eq (hCS (F k) ⟨k, rfl⟩)
  choose v uk _ hconv hnonneg hsec using hex
  obtain ⟨c, hc_pos, hsum, hu⟩ := exists_summable_convex_combination hconv hnonneg
  refine ⟨fun x => ∑' k, c k * uk k x, hu, ?_⟩
  rintro x ⟨S, ⟨k₀, rfl⟩, hx⟩
  refine not_differentiableAt_of_secondDiff_ge (v := v k₀) (hc_pos k₀) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hnonneg_term (k : ℕ) :
      0 ≤ c k * (uk k (x + h • v k₀) + uk k (x - h • v k₀) - 2 * uk k x) := by
    have hmid := (hconv k).2 (mem_univ (x + h • v k₀)) (mem_univ (x - h • v k₀))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (x + h • v k₀) + (1 / 2 : ℝ) • (x - h • v k₀) = x := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hmid
    exact mul_nonneg (hc_pos k).le (by linarith)
  have hs_diff : Summable fun k =>
      c k * (uk k (x + h • v k₀) + uk k (x - h • v k₀) - 2 * uk k x) := by
    convert ((hsum (x + h • v k₀)).add (hsum (x - h • v k₀))).sub ((hsum x).mul_left 2) using 1
    ext k; ring
  have hdiff_eq : (∑' k, c k * uk k (x + h • v k₀)) + (∑' k, c k * uk k (x - h • v k₀)) -
      2 * (∑' k, c k * uk k x) =
      ∑' k, c k * (uk k (x + h • v k₀) + uk k (x - h • v k₀) - 2 * uk k x) := by
    rw [← (hsum _).tsum_add (hsum _), ← (hsum x).tsum_mul_left,
      ← (((hsum _).add (hsum _)).tsum_sub ((hsum x).mul_left 2))]
    congr 1 with k; ring
  calc
    c k₀ * h = c k₀ * (uk k₀ (x + h • v k₀) + uk k₀ (x - h • v k₀) - 2 * uk k₀ x) := by
        rw [hsec k₀ x hx h hh]
    _ ≤ ∑' k, c k * (uk k (x + h • v k₀) + uk k (x - h • v k₀) - 2 * uk k x) :=
        hs_diff.le_tsum k₀ (fun k _ => hnonneg_term k)
    _ = (∑' k, c k * uk k (x + h • v k₀)) + (∑' k, c k * uk k (x - h • v k₀)) -
          2 * (∑' k, c k * uk k x) := hdiff_eq.symm

/-- **Zajíček's structure theorem for convex functions** (Zajíček 1979; Ambrosio–Gigli,
Theorem 1.24). A subset `A` of a finite-dimensional real inner product space is contained in the
non-differentiability locus of a globally convex real function if and only if `A` can be covered
by countably many `c - c` hypersurfaces. -/
theorem exists_convexOn_not_differentiableAt_iff_countable_isDifferenceOfConvexHypersurface
    (A : Set E) :
    (∃ u : E → ℝ, ConvexOn ℝ univ u ∧ A ⊆ {x | ¬ DifferentiableAt ℝ u x}) ↔
      ∃ C : Set (Set E), C.Countable ∧ (∀ S ∈ C, IsDifferenceOfConvexHypersurface S) ∧
        A ⊆ ⋃₀ C := by
  constructor
  · rintro ⟨u, hu, hA⟩
    obtain ⟨C, hCc, hCS, hcov⟩ :=
      hu.exists_countable_cover_isDifferenceOfConvexHypersurface_not_differentiableAt
    exact ⟨C, hCc, hCS, hA.trans hcov⟩
  · rintro ⟨C, hCc, hCS, hA⟩
    obtain ⟨u, hu, hcov⟩ := exists_convexOn_subset_not_differentiableAt_of_countable_cover hCc hCS
    exact ⟨u, hu, hA.trans hcov⟩

end Zajicek

section FrontierAndSingularSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When a convex set `C` has nonempty interior, its frontier is contained in the
non-differentiability locus of `x ↦ max (gauge (C - x₀) (x - x₀)) 1` (`x₀ ∈ interior C`), hence
covered by countably many `c - c` hypersurfaces. -/
private theorem exists_countable_cover_frontier_of_interior_nonempty {C : Set E}
    (hC : Convex ℝ C) (hint : (interior C).Nonempty) :
    ∃ F : Set (Set E), F.Countable ∧ (∀ S ∈ F, IsDifferenceOfConvexHypersurface S) ∧
      frontier C ⊆ ⋃₀ F := by
  obtain ⟨x₀, hx₀⟩ := hint
  let C' : Set E := (-x₀) +ᵥ C
  have hC' : Convex ℝ C' := hC.vadd (-x₀)
  have himg (S : Set E) : (-x₀) +ᵥ S = ⇑(Homeomorph.vadd (-x₀)) '' S := by
    ext z
    simp only [mem_vadd_set, mem_image]
    exact ⟨fun ⟨y, hy, hyz⟩ => ⟨y, hy, hyz⟩, fun ⟨y, hy, hyz⟩ => ⟨y, hy, hyz⟩⟩
  have h0 : (0 : E) ∈ interior C' := by
    rw [show C' = ⇑(Homeomorph.vadd (-x₀)) '' C from himg C,
      ← (Homeomorph.vadd (-x₀)).image_interior]
    exact ⟨x₀, hx₀, by simp⟩
  have hC'_nhds : C' ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.1 h0
  have hconv_g : ConvexOn ℝ univ (gauge C') := ⟨convex_univ, fun x _ y _ a b ha hb _hab =>
    (gauge_add_le hC' (absorbent_nhds_zero hC'_nhds) _ _).trans <| by
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]⟩
  let u : E → ℝ := fun x => max (gauge C' (x - x₀)) 1
  have hu : ConvexOn ℝ univ u :=
    (hconv_g.comp_affineMap (AffineMap.id ℝ E - AffineMap.const ℝ E x₀)).sup
      (convexOn_const 1 convex_univ)
  refine (exists_convexOn_not_differentiableAt_iff_countable_isDifferenceOfConvexHypersurface
    (frontier C)).1 ⟨u, hu, fun x hx => ?_⟩
  have hy : x - x₀ ∈ frontier C' := by
    rw [show C' = ⇑(Homeomorph.vadd (-x₀)) '' C from himg C,
      ← (Homeomorph.vadd (-x₀)).image_frontier]
    exact ⟨x, hx, by simp [sub_eq_add_neg, add_comm]⟩
  have hgy : gauge C' (x - x₀) = 1 := (gauge_eq_one_iff_mem_frontier hC' hC'_nhds).2 hy
  refine not_differentiableAt_of_secondDiff_ge (v := x - x₀) zero_lt_one ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨hh0, hh1⟩
  have h1 : gauge C' (x + h • (x - x₀) - x₀) = 1 + h := by
    rw [show x + h • (x - x₀) - x₀ = (1 + h) • (x - x₀) by module,
      gauge_smul_of_nonneg (by linarith), hgy, smul_eq_mul, mul_one]
  have h2 : gauge C' (x - h • (x - x₀) - x₀) = 1 - h := by
    rw [show x - h • (x - x₀) - x₀ = (1 - h) • (x - x₀) by module,
      gauge_smul_of_nonneg (by linarith), hgy, smul_eq_mul, mul_one]
  dsimp only [u]
  rw [h1, h2, hgy, max_eq_left (by linarith), max_eq_right (by linarith), max_self]
  linarith

/-- When a nonempty convex set `C` has empty interior, it lies in a single affine hyperplane,
which is a `c - c` hypersurface covering `frontier C`. -/
private theorem exists_countable_cover_frontier_of_interior_eq_empty {C : Set E}
    (hC : Convex ℝ C) (hCne : C.Nonempty) (hint : ¬ (interior C).Nonempty) :
    ∃ F : Set (Set E), F.Countable ∧ (∀ S ∈ F, IsDifferenceOfConvexHypersurface S) ∧
      frontier C ⊆ ⋃₀ F := by
  obtain ⟨x₀, hx₀⟩ := hCne
  have htop : affineSpan ℝ C ≠ ⊤ := fun h =>
    hint ((hC.interior_nonempty_iff_affineSpan_eq_top).2 h)
  have hvsp : vectorSpan ℝ C ≠ ⊤ := by
    intro h
    apply htop
    rw [eq_top_iff]
    intro y _
    have hy : y -ᵥ x₀ ∈ (affineSpan ℝ C).direction := by
      rw [direction_affineSpan, h]
      exact Submodule.mem_top
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hy (subset_affineSpan ℝ C hx₀)
    rwa [vsub_vadd] at hmem
  have horth : (vectorSpan ℝ C)ᗮ ≠ ⊥ := fun h => hvsp (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  let v : E := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hw0
  have hv_orth : v ∈ (vectorSpan ℝ C)ᗮ := Submodule.smul_mem _ _ hw
  have hC_sub : C ⊆ {x : E | ⟪x, v⟫ = ⟪x₀, v⟫} := fun x hx => by
    have hsub := (Submodule.mem_orthogonal (vectorSpan ℝ C) v).1 hv_orth (x - x₀)
      (vsub_mem_vectorSpan ℝ hx hx₀)
    rw [inner_sub_left] at hsub
    exact sub_eq_zero.1 hsub
  have hclosed : IsClosed {x : E | ⟪x, v⟫ = ⟪x₀, v⟫} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine ⟨{{x : E | ⟪x, v⟫ = ⟪x₀, v⟫}}, countable_singleton _,
    fun _ h => h ▸ isDifferenceOfConvexHypersurface_hyperplane hv _, ?_⟩
  rw [sUnion_singleton]
  exact fun x hx => closure_minimal hC_sub hclosed (frontier_subset_closure hx)

/-- **Countable `c - c` hypersurface covering of a convex frontier.** The frontier of every convex
set in a finite-dimensional real inner product space is covered by countably many `c - c`
hypersurfaces. -/
theorem _root_.Convex.exists_countable_cover_isDifferenceOfConvexHypersurface_frontier
    {C : Set E} (hC : Convex ℝ C) :
    ∃ F : Set (Set E), F.Countable ∧ (∀ S ∈ F, IsDifferenceOfConvexHypersurface S) ∧
      frontier C ⊆ ⋃₀ F := by
  by_cases hint : (interior C).Nonempty
  · exact exists_countable_cover_frontier_of_interior_nonempty hC hint
  · rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact ⟨∅, countable_empty, fun _ h => h.elim, by simp⟩
    · exact exists_countable_cover_frontier_of_interior_eq_empty hC hCne hint

/-- **Countable `c - c` hypersurface covering of the singular set of a convex `EReal` function.**
The points of the effective domain of a convex function `f : E → EReal` (never `⊥`) where `f`
either fails to be finite on a neighbourhood or fails to be differentiable (in its real
representative) are covered by countably many `c - c` hypersurfaces. -/
theorem exists_countable_cover_isDifferenceOfConvexHypersurface_singularSet
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) :
    ∃ F : Set (Set E), F.Countable ∧ (∀ S ∈ F, IsDifferenceOfConvexHypersurface S) ∧
      {x : E | f x ≠ ⊤ ∧ ¬ ((∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) ∧
        DifferentiableAt ℝ (fun x' => (f x').toReal) x)} ⊆ ⋃₀ F := by
  classical
  let D : Set E := {x | f x ≠ ⊤}
  obtain ⟨F₀, hF₀c, hF₀S, hF₀cov⟩ :=
    (convex_setOf_ne_top hf).exists_countable_cover_isDifferenceOfConvexHypersurface_frontier
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let I := {p : ℕ × ℚ // 0 < p.2 ∧ closedBall (d p.1) p.2 ⊆ interior D}
  have hex (p : I) : ∃ Fp : Set (Set E), Fp.Countable ∧
      (∀ S ∈ Fp, IsDifferenceOfConvexHypersurface S) ∧
      {x : E | x ∈ ball (d p.val.1) p.val.2 ∧ ¬ DifferentiableAt ℝ (fun x' => (f x').toReal) x} ⊆
        ⋃₀ Fp := by
    let K : Set E := closedBall (d p.val.1) p.val.2
    have hKne : K.Nonempty := ⟨d p.val.1, mem_closedBall_self (by exact_mod_cast p.property.1.le)⟩
    have hconv_env : ConvexOn ℝ univ (subgradientEnvelope f K) :=
      convexOn_subgradientEnvelope hf hbot hKne (isCompact_closedBall _ _) p.property.2
    obtain ⟨Fp, hFpc, hFpS, hFpcov⟩ :=
      hconv_env.exists_countable_cover_isDifferenceOfConvexHypersurface_not_differentiableAt
    refine ⟨Fp, hFpc, hFpS, fun x ⟨hxb, hxd⟩ => hFpcov ?_⟩
    have heq : ∀ᶠ x' in 𝓝 x, subgradientEnvelope f K x' = (f x').toReal := by
      filter_upwards [isOpen_ball.mem_nhds hxb] with x' hx'
      exact subgradientEnvelope_eq_toReal hf hbot (isCompact_closedBall _ _) p.property.2
        (ball_subset_closedBall hx')
    exact fun hd' => hxd (hd'.congr_of_eventuallyEq (heq.mono fun _ h => h.symm))
  choose Fp hFpc hFpS hFpcov using hex
  refine ⟨F₀ ∪ ⋃ p : I, Fp p, hF₀c.union (countable_iUnion hFpc), ?_, fun x ⟨hxD, hxsing⟩ => ?_⟩
  · rintro S (hS | hS)
    · exact hF₀S S hS
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hS; exact hFpS p S hp
  · by_cases hxint : x ∈ interior D
    · obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hxint)
      obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (half_pos hr)
      obtain ⟨n, hn⟩ := hd.exists_dist_lt x (hq0 : (0 : ℝ) < q)
      have hdist : dist (d n) x < q := by rw [dist_comm]; exact hn
      have hsub : closedBall (d n) (q : ℝ) ⊆ interior D :=
        (closedBall_subset_closedBall' (by linarith)).trans hrD
      have hdiff_not : ¬ DifferentiableAt ℝ (fun x' => (f x').toReal) x :=
        fun h => hxsing ⟨mem_interior_iff_mem_nhds.1 hxint, h⟩
      have hxball : x ∈ ball (d n) (q : ℝ) := hn
      obtain ⟨S, hSF, hxS⟩ :=
        mem_sUnion.1 (hFpcov ⟨(n, q), Rat.cast_pos.1 hq0, hsub⟩ ⟨hxball, hdiff_not⟩)
      exact mem_sUnion.mpr ⟨S, Or.inr (mem_iUnion.mpr ⟨_, hSF⟩), hxS⟩
    · obtain ⟨S, hSF, hxS⟩ := mem_sUnion.1 (hF₀cov ⟨subset_closure hxD, hxint⟩)
      exact mem_sUnion.mpr ⟨S, Or.inl hSF, hxS⟩

/-- **Almost-everywhere differentiability of convex functions under measures vanishing on `c - c`
hypersurfaces.** Let `f : E → EReal` have convex real epigraph and never take `⊥` on a
finite-dimensional real inner product space `E`, and let `μ` be any measure vanishing on every
`c - c` hypersurface. Then at `μ`-almost every point of `{x | f x ≠ ⊤}`, `f` is finite on a
neighbourhood and its real representative is differentiable. -/
theorem ae_eventually_ne_top_and_differentiableAt_of_null_isDifferenceOfConvexHypersurface
    [MeasurableSpace E] {f : E → EReal} {μ : Measure E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    (hμ : ∀ S : Set E, IsDifferenceOfConvexHypersurface S → μ S = 0) :
    ∀ᵐ x ∂μ, f x ≠ ⊤ →
      (∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' => (f x').toReal) x := by
  obtain ⟨F, hFc, hFS, hFcov⟩ :=
    exists_countable_cover_isDifferenceOfConvexHypersurface_singularSet hf hbot
  have hnull : μ (⋃₀ F) = 0 := (measure_sUnion_null_iff hFc).2 fun S hS => hμ S (hFS S hS)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hfx
  by_contra hnot
  exact hx (hFcov ⟨hfx, hnot⟩)

end FrontierAndSingularSet

section MeasurableSelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a globally convex real function `f : E → ℝ` and a compact set `K : Set E`, the locus
where the subdifferential `∂f(x)` meets `K` is closed. -/
theorem _root_.ConvexOn.isClosed_setOf_subdifferential_inter_nonempty {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) {K : Set E} (hKc : IsCompact K) :
    IsClosed {x : E | (subdifferential (innerₗ E) (fun z => (f z : EReal)) x ∩ K).Nonempty} := by
  let fE : E → EReal := fun z => (f z : EReal)
  have hclosed : IsClosed {q : E × E | q.2 ∈ subdifferential (innerₗ E) fE q.1} := by
    simpa only [mem_univ, true_and] using isClosed_setOf_mem_subdifferential (f := fE)
      (fun _ => EReal.coe_ne_bot _) isClosed_univ (K := univ)
      (fun _ _ => EReal.coe_ne_top _) (by simpa [fE] using (hf.continuousOn isOpen_univ))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  rw [show {x : E | (subdifferential (innerₗ E) fE x ∩ K).Nonempty} =
      Prod.fst '' ((fun p : E × K => (p.1, (p.2 : E))) ⁻¹'
        {q : E × E | q.2 ∈ subdifferential (innerₗ E) fE q.1}) by
    ext x
    exact ⟨fun ⟨y, hy, hyK⟩ => ⟨(x, ⟨y, hyK⟩), hy, rfl⟩,
      fun ⟨p, hp, hpx⟩ => ⟨(p.2 : E), hpx ▸ hp, p.2.property⟩⟩]
  exact isClosedMap_fst_of_compactSpace _
    (hclosed.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))

/-- **Borel measurable selection of subgradients.** Every globally convex real function `f : E → ℝ`
on a finite-dimensional real inner product space admits a Borel measurable selector
`T : E → E` of its subdifferential `∂f`. -/
theorem _root_.ConvexOn.exists_measurable_mem_subdifferential {f : E → ℝ} (hf : ConvexOn ℝ univ f) :
    ∃ T : E → E, Measurable T ∧
      ∀ x, T x ∈ subdifferential (innerₗ E) (fun z => (f z : EReal)) x := by
  let fE : E → EReal := fun z => (f z : EReal)
  have hfE : Convex ℝ {p : E × ℝ | fE p.1 ≤ p.2} := by
    simpa only [fE, EReal.coe_le_coe_iff, mem_univ, true_and] using
      convexOn_iff_convex_epigraph.1 hf
  let M : E → Set E := fun x => subdifferential (innerₗ E) fE x
  have hMmeas (U : Set E) (hU : IsOpen U) : MeasurableSet {x | (M x ∩ U).Nonempty} := by
    obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    have hcov : {x | (M x ∩ U).Nonempty} =
        ⋃ n, ⋃ m, {x | (M x ∩ (C n ∩ compactCovering E m)).Nonempty} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, ← nonempty_iUnion, ← inter_iUnion,
        iUnion_compactCovering, inter_univ, ← hCU]
    rw [hcov]
    exact .iUnion fun n => .iUnion fun m =>
      (hf.isClosed_setOf_subdifferential_inter_nonempty
        ((isCompact_compactCovering E m).inter_left (hCc n))).measurableSet
  exact exists_measurable_forall_mem (M := M)
    (fun x => isClosed_subdifferential (innerₗ E)
      (fun y => continuous_inner.comp (continuous_const.prodMk continuous_id)) fE x)
    (fun x => nonempty_subdifferential_of_mem_interior hfE (fun _ => EReal.coe_ne_bot _)
      (by simp [fE])) hMmeas

end MeasurableSelection

end TauCeti

