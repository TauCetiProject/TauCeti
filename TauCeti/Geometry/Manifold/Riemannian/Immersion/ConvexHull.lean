/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# The convex hull property of minimal submanifolds of Euclidean space

Let `f : M → F` be a `C²` map of an `m`-dimensional Riemannian manifold into a
finite-dimensional real inner product space whose differential preserves inner products. Writing
`|f|²` as the sum of the squares of the coordinates `⟪f, e_k⟫` in an orthonormal basis, and using
`Δ ⟪f, e⟫ = m ⟪H, e⟫`, the Laplacian of the squared norm is

`Δ |f|² = 2m (1 + ⟪f, H⟫)`,

where `H` is the mean curvature vector. Where `f` is minimal, the linear coordinates are harmonic
and `|f|²` is strictly subharmonic, with `Δ |f|² = 2m`.

Let `K ⊆ M` be compact, and think of `K \ interior K` as its boundary. If `f` is minimal on the
interior of `K`, the weak maximum principle, with the barrier `|f|²`, shows that every linear
function bounded by `c` on `f(K \ interior K)` is bounded by `c` on `f(K)`. By the Hahn–Banach
separation theorem, `f(K)` lies in the convex hull of `f(K \ interior K)`, and a fortiori in that
of `f(frontier K)`. Taking `K` to be the whole of a compact manifold shows that no nonempty closed
manifold of positive dimension admits a minimal immersion into a Euclidean space.

## Main results

* `TauCeti.laplaceBeltrami_norm_sq_eq_mul_one_add_inner_immersionMeanCurvatureVector`:
  `Δ |f|² = 2m (1 + ⟪f, H⟫)`.
* `TauCeti.image_subset_convexHull_sdiff_interior_of_immersionMeanCurvatureVector_eq_zero` and
  `TauCeti.IsMinimalImmersion.image_subset_convexHull_frontier`: the convex hull property.
* `TauCeti.IsMinimalImmersion.le_of_forall_mem_frontier_le_of_laplaceBeltrami_nonpos`: the
  minimum principle for superharmonic functions on an open set with compact closure of a minimal
  submanifold, with no condition at the boundary of the manifold.
* `TauCeti.not_isMinimalImmersion`: a nonempty compact manifold of positive dimension has no
  minimal immersion into a Euclidean space.

## References

* T. H. Colding and W. P. Minicozzi II, *A Course in Minimal Surfaces*, Graduate Studies in
  Mathematics 121, AMS, 2011, §1.3.
-/

public section

open Bundle CovariantDerivative Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti

open TauCeti.Manifold

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : M → F}

private theorem laplaceBeltrami_sum_of_contMDiffAt {ι : Type*} (s : Finset ι)
    {g : ι → M → ℝ} {x : M} (hg : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (g i) x) :
    laplaceBeltrami I (∑ i ∈ s, g i) x = ∑ i ∈ s, laplaceBeltrami I (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, laplaceBeltrami_zero]
  | insert a s ha ih =>
    have hs (i : ι) (hi : i ∈ s) := hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      laplaceBeltrami_add_of_contMDiffAt I (hg a (Finset.mem_insert_self a s))
        (contMDiffAt_finsetSum' hs), ih hs]

/-- The Laplacian of the square of a linear coordinate `⟪f, e⟫` of an isometric immersion into a
Euclidean space. -/
private theorem laplaceBeltrami_inner_sq {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ) (e : F) :
    laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ ^ 2) x =
      2 * ∑ i, ⟪mvfderiv I f x (stdOrthonormalBasis ℝ (TangentSpace I x) i), e⟫_ℝ ^ 2 +
        2 * finrank ℝ E * (⟪f x, e⟫_ℝ *
          ⟪e, immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x⟫_ℝ) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hφ : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ⟪f y, e⟫_ℝ) x := by
    have := ContMDiffAt.comp x
      ((contDiff_id.inner ℝ (contDiff_const (c := e))).contMDiff.contMDiffAt) hf
    simpa [Function.comp_def] using this
  have hΔ : laplaceBeltrami I (fun y ↦ ⟪f y, e⟫_ℝ) x = finrank ℝ E *
      ⟪e, immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x⟫_ℝ :=
    (laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector hf hg e).trans
      (congrArg _ (real_inner_comm e _))
  rw [laplaceBeltrami_eq_sum_hessian I _ x b] at hΔ
  rw [laplaceBeltrami_eq_sum_hessian I _ x b]
  simp only [hessian_sq hφ, mvfderiv_inner_const_apply (hf.mdifferentiableAt two_ne_zero),
    Finset.sum_add_distrib, ← Finset.mul_sum, hΔ]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · ring

/-- **The Laplacian of `|f|²`.** For a `C²` map `f` of an `m`-dimensional Riemannian manifold into
a Euclidean space whose differential preserves inner products near `x`,
`Δ |f|² = 2m (1 + ⟪f, H⟫)` at `x`, where `H` is the mean curvature vector. -/
theorem laplaceBeltrami_norm_sq_eq_mul_one_add_inner_immersionMeanCurvatureVector {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ) :
    laplaceBeltrami I (fun y ↦ ‖f y‖ ^ 2) x =
      2 * finrank ℝ E * (1 +
        ⟪f x, immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x⟫_ℝ) := by
  set c := stdOrthonormalBasis ℝ F
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hfun : (fun y ↦ ‖f y‖ ^ 2) = ∑ k, fun y ↦ ⟪f y, c k⟫_ℝ ^ 2 := by
    funext y
    simp only [Finset.sum_apply, c.sum_sq_inner_left]
  have hsmooth (k) (_ : k ∈ Finset.univ) :
      ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ⟪f y, c k⟫_ℝ ^ 2) x := by
    have := ContMDiffAt.comp x
      (((contDiff_id.inner ℝ (contDiff_const (c := c k))).pow 2).contMDiff.contMDiffAt) hf
    simpa [Function.comp_def] using this
  have hnorm (i) : ∑ k, ⟪mvfderiv I f x (b i), c k⟫_ℝ ^ 2 = 1 := by
    rw [c.sum_sq_inner_left, ← real_inner_self_eq_norm_sq, ← hg.self_of_nhds (b i) (b i),
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  rw [hfun, laplaceBeltrami_sum_of_contMDiffAt _ hsmooth]
  simp only [laplaceBeltrami_inner_sq hf hg, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨V, hV⟩ : ∃ V : F,
      immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = V :=
    ⟨_, rfl⟩
  rw [hV]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ hnorm i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, c.sum_inner_mul_inner,
    show finrank ℝ (TangentSpace I x) = finrank ℝ E from rfl]
  ring

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private theorem inner_immersionMeanCurvatureVector_eq_zero {x : M}
    (h : immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0) :
    ⟪f x, immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x⟫_ℝ = 0 := by
  rw [h]
  exact inner_zero_right _

variable [I.Boundaryless]

/-- **Convex hull property.** Let `f` be a `C²` map of a boundaryless manifold of positive
dimension into a Euclidean space whose differential preserves inner products, and `K` a compact
set on whose interior the mean curvature vector of `f` vanishes. Then `f(K)` lies in the convex
hull of the image of `K \ interior K`. -/
theorem image_subset_convexHull_sdiff_interior_of_immersionMeanCurvatureVector_eq_zero
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪v, w⟫_ℝ = ⟪mvfderiv I f x v, mvfderiv I f x w⟫_ℝ)
    (hE : finrank ℝ E ≠ 0) {K : Set M} (hK : IsCompact K)
    (hmin : ∀ x ∈ interior K,
      immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0) :
    f '' K ⊆ convexHull ℝ (f '' (K \ interior K)) := by
  rintro _ ⟨x, hx, rfl⟩
  by_contra hnot
  have hcpt : IsCompact (f '' (K \ interior K)) := (hK.diff isOpen_interior).image hf.continuous
  obtain ⟨l, s, hl, hs⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    hcpt.convexHull.isClosed hnot
  set e := (InnerProductSpace.toDual ℝ F).symm l
  have hle (y : M) : l (f y) = ⟪f y, e⟫_ℝ := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have key : ⟪f x, e⟫_ℝ ≤ s := by
    refine le_of_laplaceBeltrami_nonneg_of_forall_mem_sdiff_interior_le hK
      (u := fun y ↦ ⟪f y, e⟫_ℝ) (w := fun y ↦ ‖f y‖ ^ 2)
      (hf.continuous.inner continuous_const).continuousOn
      (hf.continuous.norm.pow 2).continuousOn
      (fun y _ ↦ ((contDiff_id.inner ℝ contDiff_const).contMDiff.comp hf).contMDiffAt)
      (fun y _ ↦ ((contDiff_norm_sq ℝ).contMDiff.comp hf).contMDiffAt) (fun y hy ↦ ?_)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
    · rw [laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector (hf y)
        (.of_forall hg), hmin y hy]
      exact ((congrArg (_ * ·) (inner_zero_left e)).trans (mul_zero _)).symm.le
    · rw [laplaceBeltrami_norm_sq_eq_mul_one_add_inner_immersionMeanCurvatureVector (hf y)
        (.of_forall hg), inner_immersionMeanCurvatureVector_eq_zero (hmin y hy), add_zero,
        mul_one]
      exact mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hE))
    · rw [← hle]
      exact (hl _ (subset_convexHull ℝ _ (mem_image_of_mem f hy))).le
  exact hs.not_ge (hle x ▸ key)

/-- **Convex hull property.** The image of a compact subset `K` of a minimal submanifold of
positive dimension of a Euclidean space lies in the convex hull of `f(frontier K)`. -/
theorem IsMinimalImmersion.image_subset_convexHull_frontier
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : finrank ℝ E ≠ 0)
    {K : Set M} (hK : IsCompact K) : f '' K ⊆ convexHull ℝ (f '' frontier K) :=
  (image_subset_convexHull_sdiff_interior_of_immersionMeanCurvatureVector_eq_zero h.contMDiff
    (fun x v w ↦ (h.inner_mfderiv x v w).symm) hE hK
    fun x _ ↦ h.meanCurvatureVector_eq_zero x).trans <|
    convexHull_mono <| image_mono <| sdiff_subset_sdiff_left subset_closure

/-- **There is no closed minimal submanifold of Euclidean space.** A nonempty compact boundaryless
manifold of positive dimension admits no minimal immersion into a Euclidean space. -/
theorem not_isMinimalImmersion [CompactSpace M] [Nonempty M] (hE : finrank ℝ E ≠ 0) :
    ¬IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f := by
  intro h
  have := h.image_subset_convexHull_frontier hE isCompact_univ
  rw [frontier_univ, image_empty, convexHull_empty, subset_empty_iff, image_eq_empty] at this
  exact univ_nonempty.ne_empty this

/-- **Minimum principle on a minimal submanifold.** Let `f` be a minimal immersion of a
boundaryless manifold of positive dimension into a Euclidean space, and `U` an open set with
compact closure. If `Δ w ≤ 0` on `U` and `m ≤ w` on the frontier of `U`, then `m ≤ w` on the
closure of `U`. The proof uses the strictly subharmonic barrier `|f|²`. -/
theorem IsMinimalImmersion.le_of_forall_mem_frontier_le_of_laplaceBeltrami_nonpos
    (h : IsMinimalImmersion I (leviCivitaConnection 𝓘(ℝ, F) F) f) (hE : finrank ℝ E ≠ 0)
    {U : Set M} (hU : IsOpen U) (hUc : IsCompact (closure U))
    {w : M → ℝ} (hw : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) 2 w x) (hwc : ContinuousOn w (closure U))
    (hΔ : ∀ x ∈ U, laplaceBeltrami I w x ≤ 0)
    {m : ℝ} (hm : ∀ x ∈ frontier U, m ≤ w x) {x : M} (hx : x ∈ closure U) : m ≤ w x := by
  by_contra! hlt
  set φ : M → ℝ := fun y ↦ ‖f y‖ ^ 2
  have hφ : ContMDiff I 𝓘(ℝ) 2 φ := (contDiff_norm_sq ℝ).contMDiff.comp h.contMDiff
  have hΔφ (y : M) : laplaceBeltrami I φ y = 2 * finrank ℝ E := by
    rw [laplaceBeltrami_norm_sq_eq_mul_one_add_inner_immersionMeanCurvatureVector (h.contMDiff y)
      (.of_forall fun y v w ↦ (h.inner_mfderiv y v w).symm),
      inner_immersionMeanCurvatureVector_eq_zero (h.meanCurvatureVector_eq_zero y), add_zero,
      mul_one]
  obtain ⟨B, hB⟩ := hUc.bddAbove_image hφ.continuous.continuousOn
  have hφB (y : M) (hy : y ∈ closure U) : φ y ≤ B := hB (mem_image_of_mem φ hy)
  have hB0 : 0 ≤ B := (sq_nonneg _).trans (hφB x hx)
  set ε : ℝ := (m - w x) / (2 * (B + 1))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hεB : ε * B < m - w x := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨y, hy, hmin⟩ := hUc.exists_isMinOn ⟨x, hx⟩
    (hwc.add (hφ.continuous.continuousOn.const_smul (-ε)))
  have hyx := hmin hx
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hyx
  have hyU : y ∈ U := by
    by_contra hyU
    have := hm y (by rw [hU.frontier_eq]; exact ⟨hy, hyU⟩)
    nlinarith [mul_le_mul_of_nonneg_left (hφB y hy) hε.le, mul_nonneg hε.le (sq_nonneg ‖f x‖)]
  have hεφ : ContMDiffAt I 𝓘(ℝ) 2 ((-ε) • φ) y := (contMDiffAt_const (c := -ε)).mul (hφ y)
  have h0 := laplaceBeltrami_nonneg_of_isLocalMin ((hw y hyU).add hεφ)
    BoundarylessManifold.isInteriorPoint
    (hmin.isLocalMin (Filter.mem_of_superset (hU.mem_nhds hyU) subset_closure))
  rw [laplaceBeltrami_add_of_contMDiffAt I (hw y hyU) hεφ,
    laplaceBeltrami_smul_of_contMDiffAt I (-ε) (hφ y), hΔφ] at h0
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 (Nat.pos_of_ne_zero hE)
  nlinarith [hΔ y hyU]

end TauCeti
