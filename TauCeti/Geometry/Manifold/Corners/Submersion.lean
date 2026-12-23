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
import TauCeti.Geometry.Manifold.IsManifold.RangePreserving
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Submersions of manifolds with corners

Let `M` be a manifold with corners, modelled on the quadrant `[0, ∞)ⁿ`, let `F` be a `C^m` map,
`m ≥ 1`, from an open subset of `M` to a normed space `G`, and let `p` be a point of depth `k`.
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
(`ContMDiffOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum`). This is a weaker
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

/-- A chart extended by the model with corners of the quadrant is the chart, with values in the
ambient Euclidean space. -/
private theorem OpenPartialHomeomorph.extend_euclideanQuadrant_apply {n : ℕ} {M : Type*}
    [TopologicalSpace M] (φ : OpenPartialHomeomorph M (EuclideanQuadrant n)) (y : M) :
    φ.extend (𝓡c n) y = (φ y).val := by
  rw [φ.extend_coe, comp_apply, modelWithCornersEuclideanQuadrant_apply]

variable {n k : ℕ} {M G : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ∞} [IsManifold (𝓡c n) 1 M]
  [IsManifold (𝓡c n) m M] {F : M → G} {U : Set M} {p : (𝓡c n).depthStratum M k}

omit [IsManifold (𝓡c n) 1 M] in
/-- The differential at `q` of a map `F` to a normed space is the derivative within the orthant of
`F` read in the preferred chart at `q`. -/
private theorem hasFDerivWithinAt_comp_extChartAt_symm {q : M}
    (hF : MDifferentiableAt (𝓡c n) 𝓘(ℝ, G) F q) :
    HasFDerivWithinAt (F ∘ (extChartAt (𝓡c n) q).symm)
      (mfderiv (𝓡c n) 𝓘(ℝ, G) F q : EuclideanSpace ℝ (Fin n) →L[ℝ] G) {z | ∀ i, 0 ≤ z i}
      (chartAt (EuclideanQuadrant n) q q).val := by
  -- By definition `mfderiv` is the derivative within the range of the model of the map read in the
  -- preferred charts, and the chart of `G` is the identity.
  have h : HasFDerivWithinAt (F ∘ (extChartAt (𝓡c n) q).symm)
      (mfderiv (𝓡c n) 𝓘(ℝ, G) F q : EuclideanSpace ℝ (Fin n) →L[ℝ] G) (range (𝓡c n))
      (extChartAt (𝓡c n) q q) := hF.hasMFDerivAt.2
  rwa [range_modelWithCornersEuclideanQuadrant, extChartAt,
    OpenPartialHomeomorph.extend_euclideanQuadrant_apply] at h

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
  have hm' : (m : ℕ∞ω) ≠ 0 := mod_cast hm
  set c := chartAt (EuclideanQuadrant n) p.val
  set D : EuclideanSpace ℝ (Fin n) →L[ℝ] G := mfderiv (𝓡c n) 𝓘(ℝ, G) F p
  have hrange : range (𝓡c n) = {z | ∀ i, 0 ≤ z i} := range_modelWithCornersEuclideanQuadrant n
  have hI : ∀ z : EuclideanQuadrant n, (𝓡c n).symm z.val = z := fun z ↦ by
    rw [← modelWithCornersEuclideanQuadrant_apply, (𝓡c n).left_inv]
  have hDF : ∀ v : EuclideanSpace ℝ (Fin n), mvfderiv (𝓡c n) F p v = D v :=
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := 𝓡c n) F p.val
  have hFp : MDifferentiableAt (𝓡c n) 𝓘(ℝ, G) F p :=
    (hF.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt hm'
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
  obtain ⟨e, hxe, heV, hex, he, hec, hec', hfix, hnorm⟩ :=
    hcont.exists_openPartialHomeomorph_orthant hm hV hpV (c p).property
      (hasFDerivWithinAt_comp_extChartAt_symm hFp) hsurj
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

/-- **The submersion theorem at a corner.** A `C^m` map, `m ≠ 0`, from an open subset `U` of a
manifold with corners to a normed space, whose restriction to the depth-`k` stratum has surjective
differential at a point `p` of `U`, is a `C^m` submersion at `p` in the sense of Mathlib: in
suitable charts it is a linear projection. The compatibility of the projection with the faces of the
quadrant is stated in
`ContMDiffOn.exists_mem_maximalAtlas_eq_mvfderiv_of_isRegularPoint_depthStratum`. -/
theorem ContMDiffOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum
    (hF : ContMDiffOn (𝓡c n) 𝓘(ℝ, G) m F U) (hU : IsOpen U) (hpU : p.val ∈ U) (hm : m ≠ 0)
    (hp : TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k))) 𝓘(ℝ, G)
      (F ∘ (Subtype.val : (𝓡c n).depthStratum M k → M)) p) :
    Manifold.IsSubmersionAtOfComplement (Fin (n - finrank ℝ G) → ℝ) (𝓡c n) 𝓘(ℝ, G) m F p := by
  have hFp : ContMDiffAt (𝓡c n) 𝓘(ℝ, G) m F p := hF.contMDiffAt (hU.mem_nhds hpU)
  have hFd : MDifferentiableAt (𝓡c n) 𝓘(ℝ, G) F p := hFp.mdifferentiableAt (mod_cast hm)
  obtain ⟨φ, hφ, hpφ, -, -, -, -, hnorm⟩ :=
    hF.exists_mem_maximalAtlas_eq_mvfderiv_of_isRegularPoint_depthStratum hU hpU hm hp
  -- Split the differential of `F` into target and kernel coordinates.
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] G := mfderiv (𝓡c n) 𝓘(ℝ, G) F p
  have hs : Surjective D := TauCeti.isRegularPoint_iff.1 <| hp.of_comp hFd
    (TauCeti.isImmersion_subtypeVal_depthStratum.contMDiff.mdifferentiable one_ne_zero p)
  have : FiniteDimensional ℝ G := .of_surjective D.toLinearMap hs
  have hD : D.range = ⊤ := LinearMap.range_eq_top.2 hs
  have hker : D.ker.ClosedComplemented := D.ker_closedComplemented_of_finiteDimensional_range
  let K : D.ker ≃L[ℝ] (Fin (n - finrank ℝ G) → ℝ) := ContinuousLinearEquiv.ofFinrankEq <| by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [hD, finrank_top, finrank_euclideanSpace_fin] at h
    rw [finrank_fin_fun]
    omega
  -- A translation of the target removes the constant term.
  let a : G := D (φ p).val - F p
  let ψ : OpenPartialHomeomorph G G := (Homeomorph.addRight a).toOpenPartialHomeomorph
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, G) m G :=
    ψ.mem_maximalAtlas_of_contMDiffOn (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  refine .mk_of_continuousAt hFp.continuousAt
    ((D.implicitCoordEquiv hD hker).trans ((ContinuousLinearEquiv.refl ℝ G).prodCongr K))
    φ ψ hpφ (mem_univ _) hφ hψ fun v hv ↦ ?_
  have hy : (φ.extend (𝓡c n)).symm v ∈ φ.source := by
    simpa only [φ.extend_source] using (φ.extend (𝓡c n)).map_target hv
  have hv' : (φ ((φ.extend (𝓡c n)).symm v)).val = v := by
    rw [← φ.extend_euclideanQuadrant_apply, (φ.extend (𝓡c n)).right_inv hv]
  have h : F ((φ.extend (𝓡c n)).symm v) + a = D v := by
    have h' : F ((φ.extend (𝓡c n)).symm v) = F p + D (v - (φ p).val) := by
      rw [hnorm _ hy, hv']
      exact congrArg (F p + ·)
        (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := 𝓡c n) F p _)
    rw [h', map_sub]
    simp only [a]
    abel
  simpa [ψ] using h
