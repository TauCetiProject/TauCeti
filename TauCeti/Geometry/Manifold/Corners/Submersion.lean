/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Corners.Stratum
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.ImplicitFunction.Orthant
import TauCeti.Geometry.Manifold.Corners.Model
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.IsManifold.RangePreserving
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Submersions of manifolds with corners

Let `M` be a manifold with corners, modelled on the quadrant `[0, ∞)ⁿ`, let `F` be a `C^m` map,
`1 ≤ m ≤ ω`, from an open subset of `M` to a normed space `G`, and let `p` be a point of depth `k`.
Following Joyce, the condition for `F` to be a submersion at `p` compatible with the corner is that
the restriction of `F` to the depth-`k` stratum, the boundaryless manifold of dimension `n - k`
through `p`, has surjective differential at `p`. (Joyce also asks this of the differential of `F`,
which here follows.) The differential of `F` then maps the vectors tangent to the stratum onto `G`.

Under this condition there is a chart `φ` of `M` at `p` that agrees with the preferred chart in the
`k` coordinates that vanish at `p`, in which `F` is affine:
`F y = F p + dF_p (φ y - φ p)`, and in which `dF_p` is already surjective on the vectors whose
coordinates vanish wherever those of `φ p` do
(`ContMDiffOn.exists_mem_maximalAtlas_eq_mvfderiv_of_isRegularPoint_depthStratum`). So, in the
chart `φ`, the fibre of `F` near `p` is the intersection of the quadrant with an affine subspace
transverse to its faces through `p`.

In particular `F` is a `C^m` submersion at `p` in the sense of Mathlib
(`ContMDiffOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum`, where the target may be
any manifold with boundaryless model, read in a chart). This is a weaker
statement: Mathlib's `Manifold.IsSubmersionAtOfComplement` asks for charts in which `F` is a linear
projection, and does not relate the projection to the faces of the quadrant. For example, `x + y` on
`[0, ∞)²` is a submersion at the corner in Mathlib's sense, since it is linear, but the condition on
the stratum fails and the fibre through the corner is one point.

The proof applies the implicit function theorem at a point of an orthant,
`ContDiffOn.exists_openPartialHomeomorph_orthant`, in the preferred chart.

## References

* D. Joyce, *On manifolds with corners*, in Advances in Geometric Analysis, Adv. Lect. Math. 21,
  International Press, 2012, 225–258, Definition 3.2(iv) (submersions of manifolds with corners).
  [arXiv:0910.3518](https://arxiv.org/abs/0910.3518)
-/

public section

open Function Module Set
open scoped ContDiff Manifold

variable {n k : ℕ} {M G : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ∞ω} [IsManifold (𝓡c n) 1 M]
  [IsManifold (𝓡c n) m M] {F : M → G} {U : Set M} {p : (𝓡c n).depthStratum M k}

/-- If the restriction of `F` to the depth-`k` stratum is regular at `p`, then the differential of
`F` at `p` maps the vectors whose coordinates vanish wherever those of `p` do onto the target. -/
private theorem surjOn_mfderiv_of_isRegularPoint_depthStratum
    (hF : MDifferentiableAt (𝓡c n) 𝓘(ℝ, G) F p)
    (hp : TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) 𝓘(ℝ, G)
      (F ∘ (Subtype.val : (𝓡c n).depthStratum M k → M)) p) :
    SurjOn (mfderiv (𝓡c n) 𝓘(ℝ, G) F p : EuclideanSpace ℝ (Fin n) →L[ℝ] G)
      {v : EuclideanSpace ℝ (Fin n) |
        ∀ i, (chartAt (EuclideanQuadrant n) p.val p).val i = 0 → v i = 0} univ := fun w _ ↦ by
  have h := (TauCeti.isRegularPoint_comp_iff hF
    (TauCeti.isImmersion_subtypeVal_depthStratum.contMDiff.mdifferentiable one_ne_zero p)).1 hp
  obtain ⟨v, hv, hvw⟩ := h.symm ▸ Submodule.mem_top (x := w)
  exact ⟨v, (TauCeti.mem_range_mfderiv_subtypeVal_depthStratum_iff p v).1 hv, hvw⟩

/-- **The submersion theorem at a corner, in coordinates.** Let `F` be `C^m`, `m ≠ 0`, on the open
set `U`, and let its restriction to the depth-`k` stratum have surjective differential at the point
`p` of `U`. Then some chart `φ` of the `C^m` maximal atlas of `M` around `p` inside `U` agrees at
`p` with the preferred chart, agrees everywhere with it in the coordinates that vanish at `p`, and
reads `F` as an affine map with linear part the differential of `F` at `p`. This differential maps
the vectors whose coordinates vanish wherever those of `φ p` do onto `G`, so in the chart `φ` the
fibres of `F` are transverse to the faces of the quadrant through `φ p`. -/
theorem ContMDiffOn.exists_mem_maximalAtlas_eq_mvfderiv_of_isRegularPoint_depthStratum
    (hF : ContMDiffOn (𝓡c n) 𝓘(ℝ, G) m F U) (hU : IsOpen U) (hpU : p.val ∈ U) (hm : m ≠ 0)
    (hp : TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) 𝓘(ℝ, G)
      (F ∘ (Subtype.val : (𝓡c n).depthStratum M k → M)) p) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡c n) m M, p.val ∈ φ.source ∧ φ.source ⊆ U ∧
      φ p = chartAt (EuclideanQuadrant n) p.val p ∧
      (∀ y ∈ φ.source, ∀ i, (chartAt (EuclideanQuadrant n) p.val p).val i = 0 →
        (φ y).val i = (chartAt (EuclideanQuadrant n) p.val y).val i) ∧
      (∀ w : G, ∃ v : EuclideanSpace ℝ (Fin n), (∀ i, (φ p).val i = 0 → v i = 0) ∧
        mvfderiv (𝓡c n) F p v = w) ∧
      ∀ y ∈ φ.source,
        F y = F p + mvfderiv (𝓡c n) F p ((φ y).val - (φ p).val) := by
  set c := chartAt (EuclideanQuadrant n) p.val
  set D : EuclideanSpace ℝ (Fin n) →L[ℝ] G := mfderiv (𝓡c n) 𝓘(ℝ, G) F p
  have hrange : range (𝓡c n) = {z | ∀ i, 0 ≤ z i} := range_modelWithCornersEuclideanQuadrant n
  have hI : ∀ z : EuclideanQuadrant n, (𝓡c n).symm z.val = z := fun z ↦
    modelWithCornersEuclideanQuadrant_symm_apply_of_le z.property
  have hDF : ∀ v : EuclideanSpace ℝ (Fin n), mvfderiv (𝓡c n) F p v = D v :=
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := 𝓡c n) F p.val
  have hFp : MDifferentiableAt (𝓡c n) 𝓘(ℝ, G) F p :=
    (hF.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt hm
  have hsurj : SurjOn D {v | ∀ i, (c p).val i = 0 → v i = 0} univ :=
    surjOn_mfderiv_of_isRegularPoint_depthStratum hFp hp
  -- `F` in the preferred chart.
  let V : Set (EuclideanSpace ℝ (Fin n)) := (𝓡c n).symm ⁻¹' (c.target ∩ c.symm ⁻¹' U)
  have hV : IsOpen V := (c.isOpen_inter_preimage_symm hU).preimage (𝓡c n).continuous_symm
  have hpV : (c p).val ∈ V := by
    rw [mem_preimage, hI]
    exact ⟨mem_chart_target _ _, by rwa [mem_preimage, c.left_inv (mem_chart_source _ _)]⟩
  have hcont : ContDiffOn ℝ m (F ∘ (extChartAt (𝓡c n) p.val).symm) ({z | ∀ i, 0 ≤ z i} ∩ V) := by
    refine ((hF.comp (contMDiffOn_extChartAt_symm (I := 𝓡c n) (n := m) p.val |>.mono
      inter_subset_left) fun z hz ↦ hz.2).contDiffOn).mono fun z hz ↦ ⟨?_, hz.2.2⟩
    rw [extChartAt_target, hrange]
    exact ⟨hz.2.1, hz.1⟩
  -- By definition `mfderiv` is the derivative within `range (𝓡c n)` in the preferred charts.
  obtain ⟨e, hxe, heV, hex, he, hec, hec', hfix, hnorm⟩ :=
    hcont.exists_openPartialHomeomorph_orthant hm hV hpV (c p).property
      (hrange ▸ hFp.hasMFDerivAt.2) hsurj
  rw [← hrange] at he hec hec'
  obtain ⟨φ, hφ, hsource, happly⟩ := he.exists_mem_maximalAtlas_extend_eq
    (IsManifold.chart_mem_maximalAtlas p.val) hec hec'
  have hval : ∀ y ∈ φ.source, (φ y).val = e (c y).val := fun y hy ↦ by
    rw [← φ.extend_euclideanQuadrant_apply, happly y hy, c.extend_euclideanQuadrant_apply]
  have hmem : ∀ y, y ∈ φ.source ↔ y ∈ c.source ∧ (c y).val ∈ e.source := fun y ↦ by
    rw [hsource, mem_inter_iff, mem_preimage, c.extend_euclideanQuadrant_apply]
  have hpφ : p.val ∈ φ.source := (hmem _).2 ⟨mem_chart_source _ _, hxe⟩
  have hφp : (φ p).val = (c p).val := (hval p hpφ).trans hex
  refine ⟨φ, hφ, hpφ, fun y hy ↦ ?_, Subtype.ext hφp, fun y hy i hi ↦ ?_, fun w ↦ ?_,
    fun y hy ↦ ?_⟩
  · have h := (heV ((hmem y).1 hy).2).2
    rwa [mem_preimage, hI, c.left_inv ((hmem y).1 hy).1] at h
  · rw [hval y hy]
    exact hfix _ ((hmem y).1 hy).2 i hi
  · obtain ⟨v, hv, hvw⟩ := hsurj (mem_univ w)
    exact ⟨v, by rwa [hφp], (hDF v).trans hvw⟩
  · have hread : ∀ z ∈ c.source, (F ∘ (extChartAt (𝓡c n) p.val).symm) (c z).val = F z :=
      fun z hz ↦ by
        rw [extChartAt, c.extend_coe_symm, comp_apply, comp_apply, hI, c.left_inv hz]
    have h := hnorm _ ((hmem y).1 hy).2 (c y).property
    rw [hread y ((hmem y).1 hy).1, hread p (mem_chart_source _ _)] at h
    rw [hval y hy, hφp, h]
    exact congrArg (F p + ·) (hDF _).symm

omit [IsManifold (𝓡c n) 1 M] in
/-- If `f` is affine in the chart `φ`, with linear part its differential `D` at `q`, then so is its
expression in the extended chart. -/
private theorem apply_extend_symm_eq_of_forall_eq_mvfderiv {f : M → G} {q : M}
    {φ : OpenPartialHomeomorph M (EuclideanQuadrant n)} {D : EuclideanSpace ℝ (Fin n) →L[ℝ] G}
    (hD : mfderiv (𝓡c n) 𝓘(ℝ, G) f q = D)
    (hf : ∀ y ∈ φ.source, f y = f q + mvfderiv (𝓡c n) f q ((φ y).val - (φ q).val))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (φ.extend (𝓡c n)).target) :
    f ((φ.extend (𝓡c n)).symm v) = f q + D (v - (φ q).val) := by
  subst hD
  have hy : (φ.extend (𝓡c n)).symm v ∈ φ.source := by
    simpa only [φ.extend_source] using (φ.extend (𝓡c n)).map_target hv
  have hv' : (φ ((φ.extend (𝓡c n)).symm v)).val = v := by
    rw [← φ.extend_euclideanQuadrant_apply, (φ.extend (𝓡c n)).right_inv hv]
  rw [hf _ hy, hv']
  exact congrArg (f q + ·) (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := 𝓡c n) f q _)

/-- **The submersion theorem at a corner.** A `C^m` map, `m ≠ 0`, from an open subset `U` of a
manifold with corners to a manifold `N` with boundaryless model, whose restriction to the depth-`k`
stratum has surjective differential at a point `p` of `U`, is a `C^m` submersion at `p` in the sense
of Mathlib: in suitable charts it is a linear projection. The compatibility of the projection with
the faces of the quadrant is stated, for the map read in a chart of `N`, in
`ContMDiffOn.exists_mem_maximalAtlas_eq_mvfderiv_of_isRegularPoint_depthStratum`. -/
theorem ContMDiffOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum {H N : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ G H} [J.Boundaryless] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold J m N] {F : M → N}
    (hF : ContMDiffOn (𝓡c n) J m F U) (hU : IsOpen U) (hpU : p.val ∈ U) (hm : m ≠ 0)
    (hp : TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) J
      (F ∘ (Subtype.val : (𝓡c n).depthStratum M k → M)) p) :
    Manifold.IsSubmersionAtOfComplement (Fin (n - finrank ℝ G) → ℝ) (𝓡c n) J m F p := by
  -- Read `F` in the preferred chart `c` of the target, and take the normal form of `c ∘ F`.
  let c := extChartAt J (F p)
  have hc : IsLocalDiffeomorphAt J 𝓘(ℝ, G) m c (F p) :=
    TauCeti.isLocalDiffeomorphAt_extChartAt_self (F p)
  have hcF : ContMDiffOn (𝓡c n) 𝓘(ℝ, G) m (c ∘ F) (U ∩ F ⁻¹' (chartAt H (F p)).source) :=
    contMDiffOn_extChartAt.comp (hF.mono inter_subset_left) fun _ hy ↦ hy.2
  have hpc : p.val ∈ U ∩ F ⁻¹' (chartAt H (F p)).source := ⟨hpU, mem_chart_source _ _⟩
  have hUc := hF.continuousOn.isOpen_inter_preimage hU (chartAt H (F p)).open_source
  have hp' : TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) 𝓘(ℝ, G)
      ((c ∘ F) ∘ (Subtype.val : (𝓡c n).depthStratum M k → M)) p :=
    TauCeti.IsRegularPoint.comp (f := c) (hc.isRegularPoint hm) hp
  obtain ⟨φ, hφ, hpφ, -, -, -, -, hnorm⟩ :=
    hcF.exists_mem_maximalAtlas_eq_mvfderiv_of_isRegularPoint_depthStratum hUc hpc hm hp'
  -- Split the differential of `c ∘ F` into target and kernel coordinates.
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] G := mfderiv (𝓡c n) 𝓘(ℝ, G) (c ∘ F) p
  have hs : Surjective D := TauCeti.isRegularPoint_iff.1 <| hp'.of_comp
    ((hcF.contMDiffAt (hUc.mem_nhds hpc)).mdifferentiableAt hm)
    (TauCeti.isImmersion_subtypeVal_depthStratum.contMDiff.mdifferentiable one_ne_zero p)
  have : FiniteDimensional ℝ G := .of_surjective D.toLinearMap hs
  have hD : D.range = ⊤ := LinearMap.range_eq_top.2 hs
  have hker : D.ker.ClosedComplemented := D.ker_closedComplemented_of_finiteDimensional_range
  let K : D.ker ≃L[ℝ] (Fin (n - finrank ℝ G) → ℝ) := ContinuousLinearEquiv.ofFinrankEq <| by
    rw [D.toLinearMap.finrank_ker_eq_sub_of_surjective hs, finrank_euclideanSpace_fin,
      finrank_fin_fun]
  -- A translation of the chart of the target removes the constant term.
  let a : G := D (φ p).val - c (F p)
  let σ : OpenPartialHomeomorph G G := (Homeomorph.addRight a).toOpenPartialHomeomorph
  have hσ : σ ∈ IsManifold.maximalAtlas 𝓘(ℝ, G) m G :=
    σ.mem_maximalAtlas_of_contMDiffOn (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  refine .mk_of_continuousAt (hF.contMDiffAt (hU.mem_nhds hpU)).continuousAt
    ((D.implicitCoordEquiv hD hker).trans ((ContinuousLinearEquiv.refl ℝ G).prodCongr K))
    φ _ hpφ ?_ hφ
    (OpenPartialHomeomorph.trans_interiorChart_trans_trans_interiorChart_symm_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (F p)) hσ) fun v hv ↦ ?_
  · simp [σ, J.range_eq_univ]
  have h : c (F ((φ.extend (𝓡c n)).symm v)) + a = D v := by
    have h' : c (F ((φ.extend (𝓡c n)).symm v)) = c (F p) + D (v - (φ p).val) :=
      apply_extend_symm_eq_of_forall_eq_mvfderiv rfl hnorm hv
    simp only [a, h', map_sub]
    abel
  -- The extended chart of the target is `c` followed by `σ`, and `D` is the first coordinate.
  rw [comp_apply, comp_apply, comp_apply,
    OpenPartialHomeomorph.extend_trans_interiorChart_trans_trans_interiorChart_symm_apply,
    ContinuousLinearEquiv.trans_apply, D.implicitCoordEquiv_apply]
  exact h
