/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Sides
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Tube
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Distance.UnitGradient
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length

/-!
# The signed distance of a hypersurface

Let `c` be a normal tube (`TauCeti.Manifold.IsNormalTube`) around a hypersurface `i : M → N` with
unit normal field `ν`: a diffeomorphism of `{(x, r) | |r| < ε x}` onto an open neighbourhood `W` of
the image `Σ` of `i`, given by the normal exponential `E (x, r) = exp_{i x} (r ν x)`. The **signed
distance** read in the tube is its collar coordinate (`TauCeti.NormalCollar.coordinate`), the second
coordinate `r_Σ : W → ℝ` of the inverse of `c`, so that `r_Σ (E (x, r)) = r`.

* `r_Σ` is smooth on `W` (`TauCeti.NormalCollar.contMDiffOn_coordinate`).
* Its gradient at `E (x, r)` is the velocity `dE(∂_r)` of the normal geodesic
  (`TauCeti.Manifold.IsNormalTube.mgradient_coordinate`). This is the Gauss lemma for
  hypersurfaces. Hence `|grad r_Σ| = 1` on `W`
  (`TauCeti.Manifold.IsNormalTube.norm_mgradient_coordinate`) and `grad r_Σ = ν` on `Σ`
  (`TauCeti.Manifold.IsNormalTube.mgradient_coordinate_apply`).
* There is an open neighbourhood `W' ⊆ W` of `Σ` on which `|r_Σ|` is the Riemannian distance of `N`
  to `Σ` (`TauCeti.Manifold.IsNormalTube.exists_isOpen_ofReal_abs_coordinate_eq`, and
  `TauCeti.Manifold.IsNormalTube.exists_isOpen_ofReal_abs_coordinate_eq_infEDist` when the
  distance of `N` is its Riemannian distance).

On `W ∖ W'` the function `r_Σ` need not be the distance to `Σ` up to sign: another part of `Σ` may
be nearer than the foot point of the normal geodesic. The sign of `r_Σ` is determined by the normal
field `ν`, not by `Σ`.

For the distance statement, `|r_Σ|` is at least the distance because the normal geodesic from `Σ` to
`E (x, r)` has length `|r|`. Conversely, a curve inside `W` from `y` to `Σ` has length at least
`|r_Σ y|`, since `|grad r_Σ| = 1`. So the two agree at the points `y` with `|r_Σ y|` less than the
distance from `y` to the complement of `W`, and these form an open neighbourhood of `Σ`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 5 (tubular neighbourhoods and Fermi coordinates) and Chapter 6 (the
  Gauss lemma).
* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.10.
-/

public section

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace TauCeti

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  [TopologicalSpace N] [ChartedSpace G N]

namespace NormalCollar

/-- If `c` is given by `F` on its source, the differential of the collar coordinate at `F p` maps
`dF (u, s)` to `s`. -/
theorem mvfderiv_coordinate_mfderiv {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞}
    {F : M × ℝ → N} (hF : EqOn c F c.source) {p : M × ℝ} (hp : p ∈ c.source)
    (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    mvfderiv J (coordinate c.toOpenPartialHomeomorph) (F p)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) J F p w) = w.2 := by
  have hc : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) J F p :=
    ((c.contMDiffOn_toFun.congr hF.symm).contMDiffAt
      (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hr := (contMDiffAt_coordinate (c := c) (hF hp ▸ c.map_source hp)).mdifferentiableAt (by simp)
  have heq : coordinate c.toOpenPartialHomeomorph ∘ F =ᶠ[𝓝 p] Prod.snd :=
    Filter.eventually_of_mem (c.open_source.mem_nhds hp) fun q hq ↦
      (congrArg (coordinate c.toOpenPartialHomeomorph) (hF hq).symm).trans (coordinate_apply hq)
  rw [← mvfderiv_comp_apply p hr hc, heq.mvfderiv_eq]
  -- `w` has type `TangentSpace _ p`, not a product type, so the formula for
  -- `ContinuousLinearMap.snd` applies only after unfolding `TangentSpace`, which `rw` and `simp`
  -- do not do.
  exact (congrArg (· w) mfderiv_snd).trans (congrFun (ContinuousLinearMap.coe_snd' ..) w)

end NormalCollar

namespace Manifold

open NormalCollar (coordinate contMDiffAt_coordinate contMDiffOn_coordinate
  mvfderiv_coordinate_mfderiv)

variable [FiniteDimensional ℝ V] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {i : M → N} {ν : (x : M) → TangentSpace J (i x)} {ε : M → ℝ}
  {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞}

namespace IsNormalTube

/-- The signed distance of `E (x, r) = exp_{i x} (r ν x)` is `r`. -/
theorem coordinate_riemannianExpAlong (h : IsNormalTube i ν ε c) {p : M × ℝ}
    (hp : p ∈ c.source) :
    coordinate c.toOpenPartialHomeomorph (riemannianExpAlong J i ν p) = p.2 := by
  rw [← h.eqOn hp]
  exact NormalCollar.coordinate_apply hp

variable [J.Boundaryless] [T2Space N]

/-- The signed distance vanishes on the hypersurface. -/
theorem coordinate_apply_eq_zero (h : IsNormalTube i ν ε c) (x : M) :
    coordinate c.toOpenPartialHomeomorph (i x) = 0 := by
  simpa using h.coordinate_riemannianExpAlong (h.mk_zero_mem_source x)

/-- In the tube, the signed distance vanishes exactly on the hypersurface. -/
theorem coordinate_eq_zero_iff (h : IsNormalTube i ν ε c) {y : N} (hy : y ∈ c.target) :
    coordinate c.toOpenPartialHomeomorph y = 0 ↔ y ∈ range i := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨⟨x, r⟩, hp, rfl⟩ := h.exists_eq_riemannianExpAlong hy
    rw [h.coordinate_riemannianExpAlong hp] at h0
    obtain rfl : r = 0 := h0
    exact ⟨x, (riemannianExpAlong_mk_zero x).symm⟩
  · rintro ⟨x, rfl⟩
    exact h.coordinate_apply_eq_zero x

/-! ### The gradient -/

section Gradient

variable [BoundarylessManifold I M]

/-- **The gradient of the signed distance.** At `E (x, r)` it is the velocity `dE(∂_r)` of the
normal geodesic through `i x`. -/
theorem mgradient_coordinate (h : IsNormalTube i ν ε c) {p : M × ℝ} (hp : p ∈ c.source) :
    mgradient J (coordinate c.toOpenPartialHomeomorph) (riemannianExpAlong J i ν p) =
      mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J i ν) p (0, (1 : ℝ)) := by
  symm
  refine eq_mgradient_iff.2 fun w ↦ ?_
  -- Write `w = dE (u, s) = dE (u, 0) + s dE (0, 1)`, and use the Gauss lemma.
  have hinv : (mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J i ν) p).IsInvertible :=
    ((c.isLocalDiffeomorphAt _ _ _ hp).congr_of_eventuallyEq
      (h.eqOn.symm.eventuallyEq_of_mem (c.open_source.mem_nhds hp))).isInvertible_mfderiv (by simp)
  obtain ⟨⟨u, s⟩, rfl⟩ := hinv.surjective w
  have hdr := mvfderiv_coordinate_mfderiv h.eqOn hp (u, s)
  rw [hdr]
  have hν1 : ContMDiff I J.tangent 1 fun x ↦ (⟨i x, ν x⟩ : TangentBundle J N) :=
    h.contMDiff.of_le (by simp)
  have hgauss := inner_mfderiv_riemannianExpAlong_eq_zero BoundarylessManifold.isInteriorPoint
    (h.contMDiff.of_le (by simp))
    (.of_forall fun y ↦ (h.norm_eq_one y).trans (h.norm_eq_one p.1).symm)
    (h.mem_orthogonalNormalSpace p.1) (h.source_subset hp) u
  have hnorm := (norm_mfderiv_riemannianExpAlong_inr hν1 (h.source_subset hp)).trans
    (h.norm_eq_one p.1)
  -- The splitting is proved for maps on `E × ℝ`: with `TangentSpace _ p` in place of this product,
  -- `rw` and `simp` do not see the componentwise operations.
  have hsplit (A : E × ℝ →L[ℝ] TangentSpace J (riemannianExpAlong J i ν p)) :
      A (u, s) = A (u, 0) + s • A (0, 1) := by
    rw [← map_smul, ← map_add]
    simp
  generalize mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J i ν) p = L at hgauss hnorm ⊢
  have hL : L (u, s) = L (u, (0 : ℝ)) + s • L (0, (1 : ℝ)) := hsplit L
  rw [hL, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hgauss, hnorm]
  norm_num

/-- **The eikonal equation**: the gradient of the signed distance has norm one on the tube. -/
theorem norm_mgradient_coordinate (h : IsNormalTube i ν ε c) {y : N} (hy : y ∈ c.target) :
    ‖mgradient J (coordinate c.toOpenPartialHomeomorph) y‖ = 1 := by
  obtain ⟨p, hp, rfl⟩ := h.exists_eq_riemannianExpAlong hy
  rw [h.mgradient_coordinate hp, norm_mfderiv_riemannianExpAlong_inr
    (h.contMDiff.of_le (by simp)) (h.source_subset hp), h.norm_eq_one]

/-- The gradient of the signed distance along the hypersurface is the unit normal `ν`. -/
theorem mgradient_coordinate_apply (h : IsNormalTube i ν ε c) (x : M) :
    mgradient J (coordinate c.toOpenPartialHomeomorph) (i x) = ν x := by
  symm
  refine eq_mgradient_iff.2 fun w ↦ ?_
  have hx := h.mgradient_coordinate (h.mk_zero_mem_source x)
  rw [mfderiv_riemannianExpAlong_inr (h.contMDiff.of_le (by simp))
    (mk_zero_mem_riemannianExpAlongDomain x)] at hx
  -- Both sides are vectors at `E (x, 0) = i x`; compare them in the tangent bundle.
  have h1 : (⟨riemannianExpAlong J i ν (x, 0),
      mgradient J (coordinate c.toOpenPartialHomeomorph) (riemannianExpAlong J i ν (x, 0))⟩ :
        TangentBundle J N) = ⟨i x, ν x⟩ := by
    rw [hx]
    have h2 (γ : ℝ → N) (hγ : γ = maximalGeodesic J N (i x) (ν x)) :
        (⟨γ 0, curveVelocity J γ 0⟩ : TangentBundle J N) = ⟨i x, ν x⟩ := by
      subst hγ
      exact TotalSpace.ext (maximalGeodesic_zero _ _)
        (heq_of_eq (curveVelocity_maximalGeodesic_zero _ _))
    exact h2 _ (riemannianExpAlong_mk x)
  rw [riemannianExpAlong_mk_zero] at h1
  rw [← inner_mgradient, ← eq_of_heq (TotalSpace.mk.inj h1).2]

/-- The differential of the signed distance has norm at most one on the tube. -/
theorem norm_mvfderiv_coordinate_apply_le (h : IsNormalTube i ν ε c) {y : N}
    (hy : y ∈ c.target) (v : TangentSpace J y) :
    ‖mvfderiv J (coordinate c.toOpenPartialHomeomorph) y v‖ ≤ ‖v‖ := by
  rw [← inner_mgradient]
  simpa [h.norm_mgradient_coordinate hy] using
    norm_inner_le_norm (𝕜 := ℝ) (mgradient J (coordinate c.toOpenPartialHomeomorph) y) v

end Gradient

/-! ### The distance to the hypersurface -/

/-- The distance from `y` in the tube to the hypersurface is at most `|r_Σ y|`. -/
theorem iInf_riemannianEDist_le (h : IsNormalTube i ν ε c) {y : N} (hy : y ∈ c.target) :
    ⨅ x, riemannianEDist J y (i x) ≤ ENNReal.ofReal |coordinate c.toOpenPartialHomeomorph y| := by
  obtain ⟨⟨x, r⟩, hp, rfl⟩ := h.exists_eq_riemannianExpAlong hy
  rw [h.coordinate_riemannianExpAlong hp]
  refine (iInf_le _ x).trans ?_
  have hr : r ∈ geodesicInterval J N (i x) (ν x) :=
    mk_mem_riemannianExpAlongDomain_iff.1 (h.source_subset hp)
  have h0 : (0 : ℝ) ∈ geodesicInterval J N (i x) (ν x) := zero_mem_geodesicInterval
  have hν : ‖ν x‖ₑ = 1 := by rw [← ofReal_norm, h.norm_eq_one, ENNReal.ofReal_one]
  rcases le_total 0 r with hr0 | hr0
  · have := riemannianEDist_riemannianExp_smul_le hr0 h0 hr
    rw [riemannianEDist_comm]
    simpa [riemannianExpAlong_def, hν, abs_of_nonneg hr0] using this
  · have := riemannianEDist_riemannianExp_smul_le hr0 hr h0
    simpa [riemannianExpAlong_def, hν, abs_of_nonpos hr0] using this

variable [BoundarylessManifold I M]

/-- At a point `y` with `|r_Σ y|` at most the distance from `y` to the complement of the tube,
`|r_Σ y|` is the distance from `y` to the hypersurface. -/
theorem ofReal_abs_coordinate_eq (h : IsNormalTube i ν ε c) {y : N} (hy : y ∈ c.target)
    (hyc : ENNReal.ofReal |coordinate c.toOpenPartialHomeomorph y| ≤
      ⨅ z ∈ c.targetᶜ, riemannianEDist J y z) :
    ENNReal.ofReal |coordinate c.toOpenPartialHomeomorph y| = ⨅ x, riemannianEDist J y (i x) := by
  refine le_antisymm (le_iInf fun x ↦ ?_) (h.iInf_riemannianEDist_le hy)
  have := min_edist_le_riemannianEDist c.open_target
    ((contMDiffOn_coordinate (c := c)).of_le (by simp))
    (fun _ hz ↦ h.norm_mvfderiv_coordinate_apply_le hz) y (i x)
  rwa [h.coordinate_apply_eq_zero, edist_dist, Real.dist_0_eq_abs, min_eq_left hyc] at this

/-- **The signed distance is the distance near the hypersurface.** There is an open neighbourhood
`W'` of the hypersurface `Σ = range i`, inside the tube, with `|r_Σ y| = d_N(y, Σ)` for every
`y ∈ W'`, where `d_N` is the Riemannian distance of `N`. -/
theorem exists_isOpen_ofReal_abs_coordinate_eq (h : IsNormalTube i ν ε c) [RegularSpace N] :
    ∃ W' : Set N, IsOpen W' ∧ range i ⊆ W' ∧ W' ⊆ c.target ∧
      ∀ y ∈ W', ENNReal.ofReal |coordinate c.toOpenPartialHomeomorph y| =
        ⨅ x, riemannianEDist J y (i x) := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
      (F := V) (V := fun y : N ↦ TangentSpace J y)
  -- The Riemannian distance induces the topology of `N`.
  let : PseudoEMetricSpace N := .ofRiemannianMetric J N
  have hinf (y : N) : ⨅ z ∈ c.targetᶜ, riemannianEDist J y z = Metric.infEDist y c.targetᶜ := by
    simp only [Metric.infEDist, IsRiemannianManifold.out (I := J)]
  refine ⟨c.target ∩
    {y | ENNReal.ofReal |coordinate c.toOpenPartialHomeomorph y| < Metric.infEDist y c.targetᶜ},
    ?_, ?_, inter_subset_left, fun y hy ↦ h.ofReal_abs_coordinate_eq hy.1 ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun y hy ↦
      Filter.inter_mem (c.open_target.mem_nhds hy.1) (ContinuousAt.eventually_lt ?_ ?_ hy.2)
    · exact ENNReal.continuous_ofReal.continuousAt.comp
        (contMDiffAt_coordinate (c := c) hy.1).continuousAt.abs
    · exact Metric.continuous_infEDist.continuousAt
  · rintro _ ⟨x, rfl⟩
    refine ⟨h.mem_target x, ?_⟩
    rw [mem_ofPred_eq, h.coordinate_apply_eq_zero, abs_zero, ENNReal.ofReal_zero,
      Metric.infEDist_pos_iff_notMem_closure, c.open_target.isClosed_compl.closure_eq]
    exact fun hx ↦ hx (h.mem_target x)
  · rw [hinf]
    exact hy.2.le

end IsNormalTube

section EMetricSpace

variable {N : Type*} [EMetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [J.Boundaryless] [BoundarylessManifold I M]

/-- If the distance of the ambient space is its Riemannian distance, then near the hypersurface the
absolute value of the signed distance is the distance `Metric.infEDist` to the hypersurface. -/
theorem IsNormalTube.exists_isOpen_ofReal_abs_coordinate_eq_infEDist {i : M → N}
    {ν : (x : M) → TangentSpace J (i x)} {ε : M → ℝ}
    {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞} (h : IsNormalTube i ν ε c) :
    ∃ W' : Set N, IsOpen W' ∧ range i ⊆ W' ∧ W' ⊆ c.target ∧
      ∀ y ∈ W', ENNReal.ofReal |coordinate c.toOpenPartialHomeomorph y| =
        Metric.infEDist y (range i) := by
  obtain ⟨W', hW', hi, hW'c, h'⟩ := h.exists_isOpen_ofReal_abs_coordinate_eq
  refine ⟨W', hW', hi, hW'c, fun y hy ↦ (h' y hy).trans ?_⟩
  simp only [Metric.infEDist, iInf_range, IsRiemannianManifold.out (I := J)]

end EMetricSpace

end Manifold

end TauCeti

end
