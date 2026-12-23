/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Norm
import TauCeti.Geometry.Manifold.PartitionOfUnity.MVFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Smooth approximation of Lipschitz functions on Riemannian manifolds

A `K`-Lipschitz real function `f` on a Riemannian manifold has smooth approximations `g` with
`|g - f| ≤ η` for a prescribed positive continuous function `η` and `‖dg‖ ≤ K + ε` for a prescribed
`ε > 0`. If `f` is bounded, `g` can be chosen bounded. The manifold is σ-compact, which holds for
every connected Riemannian manifold, and may have boundary and corners. The metric only needs to be
continuous, and no completeness is assumed.

The proof has two parts.

* Near a point `x`, the extended chart, read in `T_x M` with its Riemannian norm, and its inverse
  have Lipschitz constant arbitrarily close to one. In this chart `f` is Lipschitz with constant
  close to `K`; it is extended to all of `T_x M` with the same constant, and mollified there without
  increasing the constant.
* The local approximations `g i` are glued with a countable smooth partition of unity `φ`. Since the
  differentials `dφ_i` sum to zero, the differential of `∑ φ i • g i` differs from the average
  `∑ φ i • dg_i` by `∑ dφ_i ⊗ (g i - f)`. The errors `|g i - f|` are chosen so small, relative to
  the bounds of the `dφ_i`, that this sum is at most `ε`.

As an application, the Riemannian distance between two points is the supremum of `|f x - f y|` over
the bounded smooth functions `f` with `‖df‖ ≤ 1`.

## Main results

* `TauCeti.Manifold.exists_contMDiff_norm_sub_le_norm_mvfderiv_le_of_local`: local smooth
  approximations with a bound on the differential glue to a global one, with an arbitrarily small
  loss in the bound.
* `LipschitzOnWith.exists_mem_nhds_forall_exists_contMDiffOn`: the local approximation.
* `LipschitzWith.exists_contMDiff_abs_sub_le_norm_mvfderiv_le`: the global approximation.
* `LipschitzWith.exists_contMDiff_isBounded_range_abs_sub_le_norm_mvfderiv_le`: the global
  approximation of a bounded function by bounded functions.
* `TauCeti.Manifold.riemannianDist_eq_sSup_smooth`: the distance formula.

## References

* D. Azagra, J. Ferrera, F. López-Mesas and Y. Rangel,
  *Smooth approximation of Lipschitz functions on Riemannian manifolds*,
  [arXiv:math/0602051](https://arxiv.org/abs/math/0602051), Theorem 1.
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold NNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace TauCeti.Manifold

section Gluing

/-- The operator norm estimate behind the gluing: a convex combination of maps of norm at most `C`,
plus rank-one maps `a i ⊗ w i`, has norm at most `C` plus the bounds of the rank-one maps. -/
private theorem norm_sum_smul_add_smulRight_le {ι V F : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Finset ι} {φ r : ι → ℝ}
    {A : ι → V →L[ℝ] F} {a : ι → V →L[ℝ] ℝ} {w : ι → F} {C : ℝ} (hφ : ∀ i ∈ s, 0 ≤ φ i)
    (hsum : ∑ i ∈ s, φ i = 1) (hA : ∀ i ∈ s, ‖A i‖ ≤ C) (hr : ∀ i ∈ s, ‖a i‖ * ‖w i‖ ≤ r i) :
    ‖∑ i ∈ s, (φ i • A i + (a i).smulRight (w i))‖ ≤ C + ∑ i ∈ s, r i := by
  calc _ ≤ ∑ i ∈ s, (φ i * C + r i) := norm_sum_le_of_le _ fun i hi ↦ by
        refine norm_add_le_of_le ?_ ((ContinuousLinearMap.norm_smulRight_apply _ _).trans_le
          (hr i hi))
        rw [norm_smul, Real.norm_of_nonneg (hφ i hi)]
        exact mul_le_mul_of_nonneg_left (hA i hi) (hφ i hi)
    _ = C + ∑ i ∈ s, r i := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Gluing smooth approximations with a bound on the differential.** Suppose that every point has
a neighbourhood on which `f` has smooth approximations `g`, with arbitrarily small error, that
satisfy `‖dg‖ ≤ C`. Then for all positive continuous functions `η` and `ε` there is a smooth
function `g` on the whole manifold with `‖g - f‖ ≤ η` and `‖dg‖ ≤ C + ε`. The bound `C` may depend
on the point, and need not be continuous. -/
theorem exists_contMDiff_norm_sub_le_norm_mvfderiv_le_of_local {f : M → F} {C η ε : M → ℝ}
    (hη : Continuous η) (hη0 : ∀ x, 0 < η x) (hε : Continuous ε) (hε0 : ∀ x, 0 < ε x)
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ δ > 0, ∃ g : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ g U ∧
      ∀ y ∈ U, ‖g y - f y‖ ≤ δ ∧ ‖mvfderiv I g y‖ ≤ C y) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧ (∀ x, ‖g x - f x‖ ≤ η x) ∧
      ∀ x, ‖mvfderiv I g x‖ ≤ C x + ε x := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- The Riemannian metric of the model space `ℝ` is smooth, hence continuous.
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ)) (n := ω) (F := ℝ) (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  choose U hU hloc using h
  choose L hL hLU hLc using fun x ↦ local_compact_nhds (hU x)
  -- A countable partition of unity whose supports lie in the interiors of the compact sets `L x`.
  obtain ⟨t, ht, hcover⟩ := countable_cover_nhds_interior hL
  have : Countable t := ht.to_subtype
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : t ↦ interior (L i)) (fun _ ↦ isOpen_interior) (by rw [← hcover, biUnion_eq_iUnion])
  -- On `L i` the differential of `φ i` is bounded, and `η` and `ε` are bounded below.
  choose B hB0 hB using fun i : t ↦ (hLc i).exists_pos_bound_norm_mfderiv (I := I) (J := 𝓘(ℝ))
    fun x _ ↦ (φ i).contMDiff.contMDiffAt.of_le (by simp)
  have hmin (i : t) : ∃ m > 0, ∀ x ∈ L i, m ≤ η x ∧ m ≤ ε x := by
    obtain ⟨m, hm, hmL⟩ := (hLc i).exists_forall_le' (hη.min hε).continuousOn
      (a := 0) fun x _ ↦ lt_min (hη0 x) (hε0 x)
    exact ⟨m, hm, fun x hx ↦ le_min_iff.1 (hmL x hx)⟩
  choose m hm0 hm using hmin
  obtain ⟨τ, hτ0, c, hτ, hc⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero t
  have hδ (i : t) : 0 < min (m i) (τ i * m i / B i) :=
    lt_min (hm0 i) (div_pos (mul_pos (hτ0 i) (hm0 i)) (hB0 i))
  choose g hg hgf using fun i : t ↦ hloc i _ (hδ i)
  have hsub (i : t) {x : M} (hx : x ∈ tsupport (φ i)) : x ∈ L i := interior_subset (hφ i hx)
  have hgsm (i : t) : ContMDiffOn I 𝓘(ℝ, F) ∞ (g i) (interior (L i)) :=
    (hg i).mono (interior_subset.trans (hLU i))
  refine ⟨fun x ↦ ∑ᶠ i, φ i x • g i x,
    hφ.contMDiff_finsum_smul (fun _ ↦ isOpen_interior) hgsm, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← mem_closedBall_iff_norm]
    refine φ.finsum_smul_mem_convex (mem_univ x) (fun i hi ↦ ?_) (convex_closedBall (f x) (η x))
    have hx := hsub i (subset_tsupport _ hi)
    rw [mem_closedBall_iff_norm]
    exact (hgf i x (hLU i hx)).1.trans ((min_le_left _ _).trans (hm i x hx).1)
  · have hmem (i : t) (hi : i ∈ φ.fintsupport x) : x ∈ tsupport (φ i) :=
      (φ.mem_fintsupport_iff x i).1 hi
    rw [φ.mvfderiv_finsum_smul_eq_sum_sub univ_mem (fun i hi ↦
      ((hgsm i).contMDiffAt (isOpen_interior.mem_nhds (hφ i (hmem i hi)))).mdifferentiableAt
        (by simp)) (f x)]
    refine (norm_sum_smul_add_smulRight_le (r := fun i ↦ τ i * ε x) (fun i _ ↦ φ.nonneg i x)
      (φ.sum_finsupport' x (mem_univ x) (φ.finsupport_subset_fintsupport x))
      (fun i hi ↦ (hgf i x (hLU i (hsub i (hmem i hi)))).2) fun i hi ↦ ?_).trans ?_
    · have hx := hsub i (hmem i hi)
      calc ‖mvfderiv I (φ i) x‖ * ‖g i x - f x‖
          ≤ B i * (τ i * m i / B i) := by
            refine mul_le_mul ?_ ((hgf i x (hLU i hx)).1.trans (min_le_right _ _))
              (norm_nonneg _) (hB0 i).le
            rw [norm_mvfderiv_eq_norm_mfderiv]
            exact hB i x hx
        _ = τ i * m i := mul_div_cancel₀ _ (hB0 i).ne'
        _ ≤ τ i * ε x := by gcongr; exact (hm i x hx).2
    · rw [← Finset.sum_mul]
      refine add_le_add_right (mul_le_of_le_one_left (hε0 x).le ?_) _
      exact_mod_cast (sum_le_hasSum _ (fun _ _ ↦ zero_le) hτ).trans hc.le

end Gluing

end TauCeti.Manifold

section Local

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Local smooth approximation of a Lipschitz function.** Let `f` be a real function which is
`K`-Lipschitz near `x` and let `K < K'`. On a neighbourhood of `x` there are smooth functions `g`
with `‖dg‖ ≤ K'` that approximate `f` with arbitrarily small error. The neighbourhood does not
depend on the error. -/
theorem LipschitzOnWith.exists_mem_nhds_forall_exists_contMDiffOn {f : M → ℝ} {K : ℝ≥0} {s : Set M}
    (hf : LipschitzOnWith K f s) {x : M} (hs : s ∈ 𝓝 x) {K' : ℝ} (hK : K < K') :
    ∃ U ∈ 𝓝 x, ∀ δ > 0, ∃ g : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g U ∧
      ∀ y ∈ U, |g y - f y| ≤ δ ∧ ‖mvfderiv I g y‖ ≤ K' := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- The distortion factor `r > 1` enters twice, through the chart and through its inverse.
  obtain ⟨r, hrK, hr⟩ : ∃ r : ℝ≥0, (K * r * r : ℝ) < K' ∧ 1 < r := by
    have hcont : Continuous fun r : ℝ≥0 ↦ (K * r * r : ℝ) := by fun_prop
    exact (((hcont.tendsto 1).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hK)) |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] 1)
  let T := trivializationAt E (fun z : M ↦ TangentSpace I z) x
  let A : E →L[ℝ] TangentSpace I x := T.symmL ℝ x
  obtain ⟨V, hV, hxV, hVs, -, p, hp, hpr⟩ :=
    TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn
      (I := I) x hr
  -- In the chart, `f` is `K * r`-Lipschitz; `u` is an extension of it to the tangent space.
  have hmaps : MapsTo p ((fun y ↦ A (extChartAt I x y)) '' (V ∩ s)) s := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hp hy.1]
    exact hy.2
  obtain ⟨u, hu, hfu⟩ :=
    (hf.comp (hpr.mono (image_mono inter_subset_left)) hmaps).extend_real
  refine ⟨V ∩ s ∩ {y | ‖A ∘L T.continuousLinearMapAt ℝ y‖ < r},
    inter_mem (inter_mem (hV.mem_nhds hxV) hs)
      (eventually_norm_symmL_trivializationAt_self_comp_lt E (fun z : M ↦ TangentSpace I z) x
        (NNReal.one_lt_coe.2 hr)), fun δ hδ ↦ ?_⟩
  obtain ⟨G, hG, hGL, hGu⟩ := hu.exists_contDiff_lipschitzWith_dist_lt hδ
  have hGA : ContDiff ℝ ∞ (G ∘ A) := hG.comp A.contDiff
  refine ⟨(G ∘ A) ∘ extChartAt I x, hGA.contMDiff.comp_contMDiffOn
    ((contMDiffOn_extChartAt (n := ∞)).mono fun y hy ↦ ?_), fun y ⟨hy, hyr⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← extChartAt_source I]
    exact hVs hy.1.1
  · have h := hfu (mem_image_of_mem _ hy)
    rw [Function.comp_apply, hp hy.1] at h
    rw [h, ← Real.dist_eq]
    exact (hGu _).le
  · have hys : y ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact hVs hy.1
    have hd : mvfderiv I ((G ∘ A) ∘ extChartAt I x) y =
        fderiv ℝ G (A (extChartAt I x y)) ∘L (A ∘L T.continuousLinearMapAt ℝ y) := by
      ext v
      rw [mvfderiv_comp_apply y (hGA.differentiable (by simp) _).mdifferentiableAt
        (mdifferentiableAt_extChartAt hys), mvfderiv_eq_fderiv,
        fderiv_comp _ (hG.differentiable (by simp) _) A.differentiableAt, A.fderiv,
        TangentBundle.continuousLinearMapAt_trivializationAt hys]
      rfl
    rw [hd]
    calc _ ≤ ‖fderiv ℝ G (A (extChartAt I x y))‖ * ‖A ∘L T.continuousLinearMapAt ℝ y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K * r) * r := by
          refine mul_le_mul ?_ hyr.le (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
          exact_mod_cast norm_fderiv_le_of_lipschitz ℝ hGL
      _ ≤ K' := hrK.le

end Local

section Global

variable {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {K : ℝ≥0}

/-- **Smooth approximation of Lipschitz functions.** Let `f` be a `K`-Lipschitz real function on a
Riemannian manifold, let `η` be a positive continuous function and let `ε > 0`. There is a smooth
function `g` with `|g - f| ≤ η` and `‖dg‖ ≤ K + ε`. -/
theorem LipschitzWith.exists_contMDiff_abs_sub_le_norm_mvfderiv_le (hf : LipschitzWith K f)
    {η : M → ℝ} (hη : Continuous η) (hη0 : ∀ x, 0 < η x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ (∀ x, |g x - f x| ≤ η x) ∧
      ∀ x, ‖mvfderiv I g x‖ ≤ K + ε := by
  obtain ⟨g, hg, hgf, hdg⟩ :=
    TauCeti.Manifold.exists_contMDiff_norm_sub_le_norm_mvfderiv_le_of_local (I := I) (f := f)
      (C := fun _ ↦ K + ε / 2) hη hη0 continuous_const (fun _ ↦ half_pos hε) fun x ↦
        (hf.lipschitzOnWith (s := univ)).exists_mem_nhds_forall_exists_contMDiffOn univ_mem
          (lt_add_of_pos_right _ (half_pos hε))
  exact ⟨g, hg, hgf, fun x ↦ (hdg x).trans_eq (by ring)⟩

/-- **Bounded smooth approximation of bounded Lipschitz functions.** The approximation in
`LipschitzWith.exists_contMDiff_abs_sub_le_norm_mvfderiv_le` of a bounded function can be taken
bounded, even when `η` is unbounded. -/
theorem LipschitzWith.exists_contMDiff_isBounded_range_abs_sub_le_norm_mvfderiv_le
    (hf : LipschitzWith K f) (hb : Bornology.IsBounded (range f)) {η : M → ℝ} (hη : Continuous η)
    (hη0 : ∀ x, 0 < η x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ Bornology.IsBounded (range g) ∧
      (∀ x, |g x - f x| ≤ η x) ∧ ∀ x, ‖mvfderiv I g x‖ ≤ K + ε := by
  obtain ⟨g, hg, hgf, hdg⟩ := hf.exists_contMDiff_abs_sub_le_norm_mvfderiv_le (I := I)
    (hη.min continuous_const) (fun x ↦ lt_min (hη0 x) one_pos) hε
  refine ⟨g, hg, hb.cthickening (δ := 1) |>.subset ?_,
    fun x ↦ (hgf x).trans (min_le_left _ _), hdg⟩
  rintro _ ⟨x, rfl⟩
  exact Metric.mem_cthickening_of_dist_le _ (f x) _ _ (mem_range_self x)
    ((hgf x).trans (min_le_right _ _))

end Global

namespace TauCeti.Manifold

section Distance

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Any number below the Riemannian distance from `x` to `y` is below `|f x - f y|` for some bounded
smooth function `f` with `‖df‖ ≤ 1`. -/
theorem exists_contMDiff_norm_mvfderiv_le_one_lt_abs_sub {x y : M} {d : ℝ} (hd : d < dist x y) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ Bornology.IsBounded (range f) ∧
      (∀ p, ‖mvfderiv I f p‖ ≤ 1) ∧ d < |f x - f y| := by
  -- Approximate the truncated distance `min (dist x ·) (dist x y)` and rescale.
  obtain ⟨ε, hε, hdε⟩ : ∃ ε > 0, (1 + ε) * d < dist x y - 2 * ε := by
    have h1 : Continuous fun ε : ℝ ↦ (1 + ε) * d := by fun_prop
    have h2 : Continuous fun ε : ℝ ↦ dist x y - 2 * ε := by fun_prop
    exact ((((h1.tendsto 0).eventually_lt (h2.tendsto 0) (by simpa using hd)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] 0) |>.imp fun _ h ↦ h.symm
  have hLip : LipschitzWith 1 fun z ↦ min (dist x z) (dist x y) :=
    (LipschitzWith.dist_right x).min_const _
  have hbdd : Bornology.IsBounded (range fun z ↦ min (dist x z) (dist x y)) :=
    (Metric.isBounded_Icc 0 (dist x y)).subset <| range_subset_iff.2 fun z ↦
      ⟨le_min dist_nonneg dist_nonneg, min_le_right _ _⟩
  obtain ⟨g, hg, hgb, hgf, hdg⟩ := hLip.exists_contMDiff_isBounded_range_abs_sub_le_norm_mvfderiv_le
    (I := I) hbdd continuous_const (fun _ ↦ hε) hε
  have hε1 : 0 < 1 + ε := by positivity
  refine ⟨fun z ↦ (1 + ε)⁻¹ • g z, (contDiff_const_smul _).contMDiff.comp hg, ?_, fun p ↦ ?_, ?_⟩
  · exact (hgb.smul₀ (1 + ε)⁻¹).subset <| range_subset_iff.2 fun z ↦
      smul_mem_smul_set (mem_range_self z)
  · rw [mvfderiv_fun_const_smul]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [norm_inv, Real.norm_of_nonneg hε1.le, inv_mul_le_one₀ hε1]
    exact_mod_cast hdg p
  · have hx := abs_le.1 (hgf x)
    have hy := abs_le.1 (hgf y)
    simp only [dist_self, min_self, min_eq_left dist_nonneg, sub_zero] at hx hy
    rw [← smul_sub, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hε1, lt_inv_mul_iff₀ hε1, abs_sub_comm]
    exact hdε.trans_le ((by linarith : _ ≤ g y - g x).trans (le_abs_self _))

/-- **The Riemannian distance is determined by the smooth functions.** The distance from `x` to `y`
is the supremum of `|f x - f y|` over the bounded smooth real functions `f` with `‖df‖ ≤ 1`
everywhere. No completeness is assumed. -/
theorem riemannianDist_eq_sSup_smooth (x y : M) :
    dist x y = sSup {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      Bornology.IsBounded (range f) ∧ (∀ p, ‖mfderiv I 𝓘(ℝ, ℝ) f p‖ ≤ 1) ∧ r = |f x - f y|} := by
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, 0, contMDiff_const, ?_, ?_, rfl⟩ ?_ ?_
  · exact (finite_range_const (c := (0 : ℝ))).isBounded
  · intro p
    rw [← norm_mvfderiv_eq_norm_mfderiv, mvfderiv_zero, ContinuousLinearMap.opNorm_zero]
    exact zero_le_one
  · rintro _ ⟨f, hf, -, hdf, rfl⟩
    have h : LipschitzWith 1 f :=
      IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le_of_pseudoMetricSpace
        (hf.of_le (by simp)) fun p v ↦ (mfderiv I 𝓘(ℝ) f p).le_of_opNorm_le (hdf p) v
    simpa [Real.dist_eq] using h.dist_le_mul x y
  · intro d hd
    obtain ⟨f, hf, hfb, hdf, hdxy⟩ := exists_contMDiff_norm_mvfderiv_le_one_lt_abs_sub I hd
    exact ⟨_, ⟨f, hf, hfb, fun p ↦ (norm_mvfderiv_eq_norm_mfderiv f p).symm.trans_le (hdf p),
      rfl⟩, hdxy⟩

end Distance

end TauCeti.Manifold
