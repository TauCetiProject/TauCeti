/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ExternalProduct
public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Analysis.Calculus.ContDiff.Adjoint
import TauCeti.Analysis.InnerProductSpace.Euclidean.FinAddEquivProd
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Homogeneous symbols lifted from a factor to a product, cut off near an axis

Let `M₁` and `M₂` be manifolds modelled on `ℝⁿ¹` and `ℝⁿ²`, and chart `M₁ × M₂` on `ℝⁿ¹⁺ⁿ²` by
products of charts (`TauCeti.prodEuclideanChartedSpace`), as the theory of pseudodifferential
operators between bundles over a manifold modelled on a Euclidean space requires. A covector `ζ`
at `(x, y)` has the components `ξ = ζ ∘ dι₁` on `T_xM₁` and `η = ζ ∘ dι₂` on `T_yM₂`, for the
inclusions `ι₁ = (·, y)` and `ι₂ = (x, ·)` of the factors (`TauCeti.prodCotangentFst`,
`TauCeti.prodCotangentSnd`), and `ζ = 0` exactly when `ξ = 0` and `η = 0`
(`TauCeti.prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff`).

A smooth positively homogeneous function `s(x, ξ)` of degree `m` on the cotangent bundle of `M₁`
(`TauCeti.homogeneousCotangentSymbols`), such as the principal symbol of an operator on `M₁`, lifts
to `((x, y), ζ) ↦ s(x, ξ)` on the cotangent bundle of `M₁ × M₂`. The lift need not be smooth
along the covectors with `ξ = 0` and `η ≠ 0`, where `s` is evaluated at its zero covector. The
remedy, as for the external product of two homogeneous symbols on Euclidean spaces
(`TauCeti.HomogeneousSymbol.externalProduct`), is a conic cutoff. Fix smooth positively
homogeneous functions `q₁` on `T*M₁` and `q₂` on `T*M₂` of a common degree `k > 0`, positive at
nonzero covectors, such as the squared norms `|ξ|²` and `|η|²` of Riemannian metrics, and a conic
cutoff `χ` (`TauCeti.ConicCutoff`), vanishing on `t ≤ 1/4` and equal to `1` on `t ≥ 1/2`. The
**cut-off lift**

`((x, y), ζ) ↦ χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η))) s(x, ξ)`

(`TauCeti.conicCutoffFstCotangentSymbol`) is a smooth positively homogeneous function of degree
`m` on the cotangent bundle of `M₁ × M₂`
(`TauCeti.conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols`): the cutoff is `0` near
the covectors with `ξ = 0`, and smooth elsewhere. It agrees with the lift of `s` on the cone
`q₂(y, η) ≤ q₁(x, ξ)` (`TauCeti.conicCutoffFstCotangentSymbol_of_le`). The same holds for a
function on `T*M₂` lifted with the cutoff `χ(q₂ / (q₁ + q₂))`
(`TauCeti.conicCutoffSndCotangentSymbol`,
`TauCeti.conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols`,
`TauCeti.conicCutoffSndCotangentSymbol_of_le`). Since `q₁ / (q₁ + q₂) + q₂ / (q₁ + q₂) = 1`, at
every nonzero covector one of the two cutoffs is `1`. These are the manifold counterparts of the
cutoffs `TauCeti.HomogeneousSymbol.conicCutoffFst` and `TauCeti.HomogeneousSymbol.conicCutoffSnd`
of homogeneous symbols on Euclidean spaces, which use `q₁ = ‖ξ‖²` and `q₂ = ‖η‖²`.

## Smoothness in a covering family of charts

Membership in `TauCeti.homogeneousCotangentSymbols` asks for smoothness of the reading
`(z, η) ↦ s(e⁻¹ z, ⟪η, ·⟫ ∘ de)` in every chart `e` of the maximal atlas
(`TauCeti.chartCotangentSymbol`). In two charts `e`, `e'` the readings differ by the change of
variables `(z, η) ↦ (τ z, (dτ_z⁻¹)† η)` for the transition `τ = e' ∘ e⁻¹`
(`TauCeti.chartCotangentSymbol_eq_chartCotangentSymbol_trans`), which is smooth. So it suffices to
check smoothness in one chart around each point
(`TauCeti.mem_homogeneousCotangentSymbols_of_forall_exists`); for the cut-off lifts these are the
product charts, in which `ξ` and `η` are read as the two blocks of the frequency
(`TauCeti.prodCotangentFst_innerSL_comp_mvfderiv`,
`TauCeti.prodCotangentSnd_innerSL_comp_mvfderiv`).
A homogeneous function of positive degree is moreover continuous up to the zero covector in every
chart (`TauCeti.continuousOn_chartCotangentSymbol_of_pos`), which makes the cutoff vanish near the
covectors with `ξ = 0`.

## Main definitions

* `TauCeti.prodCotangentFst`, `TauCeti.prodCotangentSnd`: the components of a covector of
  `M₁ × M₂` on the two factors.
* `TauCeti.conicCutoffFstCotangentSymbol χ q₁ q₂ s`,
  `TauCeti.conicCutoffSndCotangentSymbol χ q₁ q₂ s`:
  the cut-off lifts of a function on the cotangent bundle of a factor.

## Main results

* `TauCeti.mem_homogeneousCotangentSymbols_of_forall_exists`: smoothness in a covering family of
  charts suffices.
* `TauCeti.continuousOn_chartCotangentSymbol_of_pos`: continuity up to the zero covector for
  positive degree.
* `TauCeti.conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols`,
  `TauCeti.conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols`: the cut-off lifts are
  smooth positively homogeneous functions on the cotangent bundle of `M₁ × M₂`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2 (the external product of symbols) and §9 (the external product of elliptic operators).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (principal
  symbols as functions on the cotangent bundle).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### Changing the chart of a function on the cotangent bundle -/

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] {m : ℝ}

/-- **The transformation law of covectors read in two charts.** For charts `e`, `e'` of the `C¹`
maximal atlas and `z` in the source of the transition `τ = e' ∘ e⁻¹`, the covector `⟪η, ·⟫ ∘ de` at
`e⁻¹ z` is `⟪(dτ_z⁻¹)† η, ·⟫ ∘ de'`. -/
theorem innerSL_adjoint_ringInverse_comp_mvfderiv
    {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    {z : CoordinateSpace n} (hz : z ∈ (e.symm.trans e').source) (η : CoordinateSpace n) :
    (innerSL ℝ (ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e.symm.trans e') z)) η)).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n) e' (e.symm z)) =
      (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm z)) := by
  have hx : e.symm z ∈ e'.source := hz.2
  have key := toDual_symm_comp_inverse_mvfderiv he he' (e.map_target hz.1) hx η
  rw [e.right_inv hz.1] at key
  rw [← key, innerSL_toDual_symm_comp_inverse_mvfderiv he' hx]

/-- **Changing the chart in which a function on the cotangent bundle is read.** For charts `e`,
`e'` of the `C¹` maximal atlas and `z` in the source of the transition `τ = e' ∘ e⁻¹`, the reading
of `s` in `e` at `(z, η)` is its reading in `e'` at `(τ z, (dτ_z⁻¹)† η)`. -/
theorem chartCotangentSymbol_eq_chartCotangentSymbol_trans
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ)
    {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    {z : CoordinateSpace n} (hz : z ∈ (e.symm.trans e').source) (η : CoordinateSpace n) :
    chartCotangentSymbol s e (z, η) = chartCotangentSymbol s e' ((e.symm.trans e') z,
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e.symm.trans e') z)) η) := by
  have hx : e.symm z ∈ e'.source := hz.2
  rw [chartCotangentSymbol_apply, chartCotangentSymbol_apply, OpenPartialHomeomorph.trans_apply,
    e'.left_inv hx, innerSL_adjoint_ringInverse_comp_mvfderiv he he' hz]

/-- **Smoothness in one chart around each point suffices.** A function `s` on the cotangent bundle
which vanishes at the zero covectors and is positively homogeneous of degree `m` is a smooth
positively homogeneous function of degree `m` as soon as every point lies in the source of a chart
of the maximal atlas in which the reading of `s` is smooth at the nonzero frequencies. -/
theorem mem_homogeneousCotangentSymbols_of_forall_exists
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (h0 : ∀ x, s x 0 = 0) (hhom : ∀ x ξ (t : ℝ), 0 < t → s x (t • ξ) = (t ^ m : ℝ) * s x ξ)
    (hloc : ∀ x, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M, x ∈ e.source ∧
      ContDiffOn ℝ ∞ (chartCotangentSymbol s e) (e.target ×ˢ {η | η ≠ 0})) :
    s ∈ homogeneousCotangentSymbols n M m := by
  refine mem_homogeneousCotangentSymbols_iff.2 ⟨h0, hhom, fun e he p hp ↦ ?_⟩
  obtain ⟨e', he', hx, hs'⟩ := hloc (e.symm p.1)
  set τ := e.symm.trans e'
  have hz : p.1 ∈ τ.source := by simp [τ, hp.1, hx]
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have he₁' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he'
  -- Near `p` the reading in `e` is the reading in `e'` after the change of variables `Φ`.
  set Φ : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
    fun q ↦ (τ q.1, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ τ q.1)) q.2)
  have hτ : ContDiffAt ℝ ∞ τ p.1 := contDiffAt_symm_trans_of_mem_maximalAtlas he he' hz
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans one_ne_zero he₁ he₁' hz
  have hinv : ContDiffAt ℝ ∞ (fun w ↦ Ring.inverse (fderiv ℝ τ w)) p.1 := by
    have h1 := contDiffAt_ringInverse ℝ (n := ∞) ((ContinuousLinearEquiv.unitsEquiv ℝ _).symm A)
    rw [show (((ContinuousLinearEquiv.unitsEquiv ℝ _).symm A :
        (CoordinateSpace n →L[ℝ] CoordinateSpace n)ˣ) : CoordinateSpace n →L[ℝ] CoordinateSpace n) =
        fderiv ℝ τ p.1 from hA.fderiv.symm] at h1
    exact h1.comp p.1 (hτ.fderiv_right (by simp))
  have hΦ : ContDiffAt ℝ ∞ Φ p :=
    (hτ.comp p contDiffAt_fst).prodMk
      ((hinv.adjoint.comp p contDiffAt_fst).clm_apply contDiffAt_snd)
  -- `Φ p` is a nonzero frequency over the target of `e'`.
  have hΦp : Φ p ∈ e'.target ×ˢ {η | η ≠ 0} := by
    refine ⟨(τ.map_source hz).1, fun h ↦ hp.2 ?_⟩
    have hc := innerSL_adjoint_ringInverse_comp_mvfderiv he₁ he₁' hz p.2
    rw [show ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ τ p.1)) p.2 = 0 from h,
      map_zero, ContinuousLinearMap.zero_comp] at hc
    exact (innerSL_comp_mvfderiv_eq_zero_iff he₁ (e.map_target hp.1)).1 hc.symm
  have hev : chartCotangentSymbol s e =ᶠ[𝓝 p] chartCotangentSymbol s e' ∘ Φ := by
    filter_upwards [(τ.open_source.prod isOpen_univ).mem_nhds (mk_mem_prod hz (mem_univ p.2))]
      with q hq
    exact chartCotangentSymbol_eq_chartCotangentSymbol_trans s he₁ he₁' hq.1 q.2
  exact (((hs'.contDiffAt ((e'.open_target.prod isOpen_ne).mem_nhds hΦp)).comp p
    hΦ).congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Continuity up to the zero covector.** A smooth positively homogeneous function `s` of
positive degree on the cotangent bundle is continuous in every chart of the maximal atlas,
including at the zero covectors: near a point of the zero section, `|s(z, η)| ≤ C ‖η‖ ^ k` for a
bound `C` of `s` on the unit frequencies. -/
theorem continuousOn_chartCotangentSymbol_of_pos {k : ℝ} (hk : 0 < k)
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n M k) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) :
    ContinuousOn (chartCotangentSymbol s e) (e.target ×ˢ univ) := by
  obtain ⟨h0, hhom, hsmooth⟩ := mem_homogeneousCotangentSymbols_iff.1 hs
  intro p hp
  rcases eq_or_ne p.2 0 with hp0 | hp0
  swap
  · exact ((hsmooth e he).continuousOn.continuousAt ((e.open_target.prod isOpen_ne).mem_nhds
      ⟨hp.1, hp0⟩)).continuousWithinAt
  -- At the zero covector, `|s| ≤ C ‖η‖ ^ k` near `p`, where `C` bounds `s` on the unit sphere.
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target p.1 hp.1
  have hK : IsCompact (Metric.closedBall p.1 (r / 2) ×ˢ Metric.sphere (0 : CoordinateSpace n) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKsub : Metric.closedBall p.1 (r / 2) ×ˢ Metric.sphere (0 : CoordinateSpace n) 1 ⊆
      e.target ×ˢ {η | η ≠ 0} := fun q hq ↦
    ⟨hball (Metric.closedBall_subset_ball (by linarith) hq.1),
      ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hsmooth e he).continuousOn.mono hKsub)
  have hbound : ∀ q ∈ Metric.closedBall p.1 (r / 2) ×ˢ (univ : Set (CoordinateSpace n)),
      ‖chartCotangentSymbol s e q‖ ≤ C * ‖q.2‖ ^ k := by
    rintro ⟨z, η⟩ ⟨hz, -⟩
    rcases eq_or_ne η 0 with rfl | hη
    · simp [chartCotangentSymbol_apply, h0, Real.zero_rpow hk.ne']
    have hη' : 0 < ‖η‖ := norm_pos_iff.2 hη
    have hunit : ‖η‖⁻¹ • η ∈ Metric.sphere (0 : CoordinateSpace n) 1 := by
      simp [norm_smul, hη'.ne']
    have heq : chartCotangentSymbol s e (z, η) =
        ((‖η‖ ^ k : ℝ) : ℂ) * chartCotangentSymbol s e (z, ‖η‖⁻¹ • η) := by
      rw [chartCotangentSymbol_apply, chartCotangentSymbol_apply, ← hhom _ _ _ hη']
      congr 2
      rw [map_smul, ContinuousLinearMap.smul_comp, smul_smul, mul_inv_cancel₀ hη'.ne', one_smul]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _ ⟨hz, hunit⟩) (by positivity)
  have hval : chartCotangentSymbol s e p = 0 := by
    simp [chartCotangentSymbol_apply, hp0, h0]
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, hval]
  have hlim : Tendsto (fun q : CoordinateSpace n × CoordinateSpace n ↦ C * ‖q.2‖ ^ k) (𝓝 p)
      (𝓝 0) := by
    have hc : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ C * ‖q.2‖ ^ k :=
      continuous_const.mul ((continuous_norm.comp continuous_snd).rpow_const
        fun _ ↦ Or.inr hk.le)
    simpa [hp0, Real.zero_rpow hk.ne'] using hc.tendsto p
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [prod_mem_nhds (Metric.closedBall_mem_nhds p.1 (half_pos hr)) univ_mem]
    with q hq
  exact hbound q hq

/-- The reading in a chart of a real-valued smooth positively homogeneous function `q` of positive
degree, positive at the nonzero covectors: it is continuous on the chart target times all
frequencies, smooth at the nonzero frequencies, nonnegative, and positive exactly at the nonzero
frequencies. -/
private theorem chartCotangentSymbol_re_facts {k : ℝ} (hk : 0 < k)
    {q : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    (hq : (fun x ξ ↦ (q x ξ : ℂ)) ∈ homogeneousCotangentSymbols n M k)
    (hqpos : ∀ x ξ, ξ ≠ 0 → 0 < q x ξ) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r : CoordinateSpace n × CoordinateSpace n}
    (hr : r.1 ∈ e.target) :
    ContinuousAt (fun r ↦ (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re) r ∧
      (r.2 ≠ 0 → ContDiffAt ℝ ∞ (fun r ↦ (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re) r) ∧
      0 ≤ (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re ∧
      (0 < (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re ↔ r.2 ≠ 0) := by
  have h0 := (mem_homogeneousCotangentSymbols_iff.1 hq).1
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hval : (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re =
      q (e.symm r.1) ((innerSL ℝ r.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm r.1))) := by
    simp [chartCotangentSymbol_apply]
  have hiff := innerSL_comp_mvfderiv_eq_zero_iff he₁ (e.map_target hr) (η := r.2)
  refine ⟨Complex.continuous_re.continuousAt.comp ((continuousOn_chartCotangentSymbol_of_pos hk hq
    he).continuousAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hr, mem_univ _⟩)),
    fun hr2 ↦ Complex.reCLM.contDiff.contDiffAt.comp r (((mem_homogeneousCotangentSymbols_iff.1
      hq).2.2 e he).contDiffAt ((e.open_target.prod isOpen_ne).mem_nhds ⟨hr, hr2⟩)), ?_, ?_⟩
  · rw [hval]
    rcases eq_or_ne r.2 0 with h | h
    · simpa [h] using (Complex.ofReal_eq_zero.1 (h0 (e.symm r.1))).ge
    · exact (hqpos _ _ (hiff.not.2 h)).le
  · rw [hval]
    refine ⟨fun h hr2 ↦ ?_, fun hr2 ↦ hqpos _ _ (hiff.not.2 hr2)⟩
    rw [hr2, map_zero, ContinuousLinearMap.zero_comp,
      Complex.ofReal_eq_zero.1 (h0 (e.symm r.1))] at h
    exact lt_irrefl _ h

end Chart

/-- `χ(a / (a + b)) c` is smooth at `w` when `a` and `b` are nonnegative and continuous at `w` with
`a w + b w > 0`, provided `c` is smooth at `w` where `a w > 0`, and `a` and `b` are smooth at `w`
where both are positive. If `a w = 0` the cutoff vanishes near `w`, and if `b w = 0` it is `1` near
`w`. -/
private theorem ConicCutoff.contDiffAt_mul_div_add {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (χ : ConicCutoff) {a b : X → ℝ} {c : X → ℂ} {w : X}
    (ha : ContinuousAt a w) (hb : ContinuousAt b w) (ha0 : 0 ≤ a w) (hb0 : 0 ≤ b w)
    (hab : 0 < a w + b w) (hc : 0 < a w → ContDiffAt ℝ ∞ c w)
    (hsm : 0 < a w → 0 < b w → ContDiffAt ℝ ∞ a w ∧ ContDiffAt ℝ ∞ b w) :
    ContDiffAt ℝ ∞ (fun x ↦ (χ (a x / (a x + b x)) : ℂ) * c x) w := by
  have hlim : Tendsto (fun x ↦ a x / (a x + b x)) (𝓝 w) (𝓝 (a w / (a w + b w))) :=
    (ha.div (ha.add hb) hab.ne').tendsto
  rcases ha0.eq_or_lt with ha' | ha'
  · -- The ratio tends to `0`, so the cutoff vanishes near `w`.
    rw [← ha', zero_div] at hlim
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx
    simp [χ.apply_eq_zero_of_le_one_div_four hx.le]
  rcases hb0.eq_or_lt with hb' | hb'
  · -- The ratio tends to `1`, so the cutoff is `1` near `w`.
    rw [← hb', add_zero, div_self ha'.ne'] at hlim
    refine (hc ha').congr_of_eventuallyEq ?_
    filter_upwards [hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx
    simp [χ.apply_eq_one_of_one_div_two_le hx.le]
  obtain ⟨ha2, hb2⟩ := hsm ha' hb'
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w
    ((χ.contDiff (n := ⊤)).contDiffAt.comp w (ha2.div (ha2.add hb2) hab.ne'))).mul (hc ha')

/-! ### Covectors of a product -/

section Prod

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]

attribute [local instance] prodEuclideanChartedSpace

/-- The inclusion `y ↦ (y, b)` of the first factor is smooth for the Euclidean product charts. -/
private theorem mdifferentiable_prodMk_right (b : M₂) :
    MDifferentiable 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
      (fun y : M₁ ↦ (y, b)) :=
  by
    have h := (prodEuclideanDiffeomorph (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂)
      ∞).symm.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := b)))
    rw [coe_prodEuclideanDiffeomorph_symm] at h
    exact h.mdifferentiable (by simp)

/-- The inclusion `y ↦ (a, y)` of the second factor is smooth for the Euclidean product charts. -/
private theorem mdifferentiable_prodMk_left (a : M₁) :
    MDifferentiable 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
      (fun y : M₂ ↦ (a, y)) :=
  by
    have h := (prodEuclideanDiffeomorph (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂)
      ∞).symm.contMDiff.comp ((contMDiff_const (c := a)).prodMk contMDiff_id)
    rw [coe_prodEuclideanDiffeomorph_symm] at h
    exact h.mdifferentiable (by simp)

/-- The **component on the first factor** of a covector `ζ` of `M₁ × M₂` at `p`: its restriction
`ζ ∘ dι₁` to the tangent vectors of `M₁`, along the inclusion `ι₁ = (·, p.2)`. -/
def prodCotangentFst (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, CoordinateSpace n₁) p.1 →L[ℝ] ℝ :=
  ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
    (fun y : M₁ ↦ (y, p.2)) p.1)

/-- The **component on the second factor** of a covector `ζ` of `M₁ × M₂` at `p`: its
restriction `ζ ∘ dι₂` to the tangent vectors of `M₂`, along the inclusion `ι₂ = (p.1, ·)`. -/
def prodCotangentSnd (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, CoordinateSpace n₂) p.2 →L[ℝ] ℝ :=
  ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
    (fun y : M₂ ↦ (p.1, y)) p.2)

theorem prodCotangentFst_apply (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentFst p ζ = ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (fun y : M₁ ↦ (y, p.2)) p.1) :=
  (rfl)

theorem prodCotangentSnd_apply (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentSnd p ζ = ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (fun y : M₂ ↦ (p.1, y)) p.2) :=
  (rfl)

@[simp]
theorem prodCotangentFst_zero (p : M₁ × M₂) : prodCotangentFst (n₁ := n₁) (n₂ := n₂) p 0 = 0 :=
  ContinuousLinearMap.zero_comp _

@[simp]
theorem prodCotangentSnd_zero (p : M₁ × M₂) : prodCotangentSnd (n₁ := n₁) (n₂ := n₂) p 0 = 0 :=
  ContinuousLinearMap.zero_comp _

@[simp]
theorem prodCotangentFst_smul (p : M₁ × M₂) (t : ℝ)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentFst p (t • ζ) = t • prodCotangentFst p ζ :=
  ContinuousLinearMap.smul_comp _ _ _

@[simp]
theorem prodCotangentSnd_smul (p : M₁ × M₂) (t : ℝ)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentSnd p (t • ζ) = t • prodCotangentSnd p ζ :=
  ContinuousLinearMap.smul_comp _ _ _

/-! ### The cut-off lifts -/

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)

/-- The **cut-off lift** of a function `s` on the cotangent bundle of the first factor `M₁` to the
cotangent bundle of `M₁ × M₂`: at a covector `ζ` with components `ξ` on `M₁` and `η` on `M₂`, it is
`χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η))) s(x, ξ)`. For homogeneous `q₁`, `q₂` of a common positive
degree, positive at nonzero covectors, the cutoff vanishes near the covectors with `ξ = 0`, where
the lift `s(x, ξ)` of `s` need not be smooth, and it is `1` on the cone `q₂(y, η) ≤ q₁(x, ξ)`. -/
def conicCutoffFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  (χ (q₁ p.1 (prodCotangentFst p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
    s p.1 (prodCotangentFst p ζ)

/-- The **cut-off lift** of a function `s` on the cotangent bundle of the second factor `M₂` to
the cotangent bundle of `M₁ × M₂`: at a covector `ζ` with components `ξ` on `M₁` and `η` on `M₂`,
it is `χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η))) s(y, η)`. For homogeneous `q₁`, `q₂` of a common positive
degree, positive at nonzero covectors, the cutoff vanishes near the covectors with `η = 0`, and it
is `1` on the cone `q₁(x, ξ) ≤ q₂(y, η)`. -/
def conicCutoffSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  (χ (q₂ p.2 (prodCotangentSnd p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
    s p.2 (prodCotangentSnd p ζ)

theorem conicCutoffFstCotangentSymbol_apply
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        s p.1 (prodCotangentFst p ζ) :=
  (rfl)

theorem conicCutoffSndCotangentSymbol_apply
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        s p.2 (prodCotangentSnd p ζ) :=
  (rfl)

/-- On the cone `0 ≤ q₂(y, η) ≤ q₁(x, ξ)` with `q₁(x, ξ) > 0`, the cut-off lift of `s` from the
first factor is `s(x, ξ)`. -/
theorem conicCutoffFstCotangentSymbol_of_le
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₁ p.1 (prodCotangentFst p ζ)) (hnonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ))
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s p ζ = s p.1 (prodCotangentFst p ζ) := by
  rw [conicCutoffFstCotangentSymbol_apply, χ.apply_eq_one_of_one_div_two_le, Complex.ofReal_one,
    one_mul]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- On the cone `0 ≤ q₁(x, ξ) ≤ q₂(y, η)` with `q₂(y, η) > 0`, the cut-off lift of `s` from the
second factor is `s(y, η)`. -/
theorem conicCutoffSndCotangentSymbol_of_le
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₂ p.2 (prodCotangentSnd p ζ)) (hnonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ))
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s p ζ = s p.2 (prodCotangentSnd p ζ) := by
  rw [conicCutoffSndCotangentSymbol_apply, χ.apply_eq_one_of_one_div_two_le, Complex.ofReal_one,
    one_mul]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The product chart at `p` reads a point `x` of its source through the charts of the factors at
`p.1` and `p.2`. -/
private theorem chartAt_prod_symm_apply (p : M₁ × M₂) (z : CoordinateSpace (n₁ + n₂)) :
    (chartAt (CoordinateSpace (n₁ + n₂)) p).symm z =
      ((chartAt (CoordinateSpace n₁) p.1).symm (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) z).1,
        (chartAt (CoordinateSpace n₂) p.2).symm (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) z).2) := by
  simp [prodEuclideanChartedSpace_chartAt]

private theorem mem_chartAt_prod_target_iff (p : M₁ × M₂) {z : CoordinateSpace (n₁ + n₂)} :
    z ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target ↔
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) z).1 ∈ (chartAt (CoordinateSpace n₁) p.1).target ∧
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) z).2 ∈
          (chartAt (CoordinateSpace n₂) p.2).target := by
  simp [prodEuclideanChartedSpace_chartAt]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]

/-- **The first component of a covector read in a product chart.** In the product chart at `p`,
the covector `⟪ζ, ·⟫ ∘ de` at a point `x` of its source has the first component `⟪ζ₁, ·⟫ ∘ dc₁`,
where `ζ₁` is the first block of `ζ` and `c₁` the chart of `M₁` at `p.1`. -/
theorem prodCotangentFst_innerSL_comp_mvfderiv {p x : M₁ × M₂}
    (hx : x ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentFst x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (chartAt (CoordinateSpace (n₁ + n₂)) p) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).1).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₁) (chartAt (CoordinateSpace n₁) p.1) x.1) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨x₁, x₂⟩ := x
  set c₁ := chartAt (CoordinateSpace n₁) p.1
  set c₂ := chartAt (CoordinateSpace n₂) p.2
  have hx' : x₁ ∈ c₁.source ∧ x₂ ∈ c₂.source := by
    simpa [c₁, c₂, prodEuclideanChartedSpace_chartAt] using hx
  have hc₁ : c₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) 1 M₁ :=
    IsManifold.chart_mem_maximalAtlas p.1
  -- The product chart along the first factor is `y ↦ F (c₁ y, c₂ x₂)`.
  have hcomp : ((chartAt (CoordinateSpace (n₁ + n₂)) p : M₁ × M₂ → CoordinateSpace (n₁ + n₂)) ∘
      fun y : M₁ ↦ (y, x₂)) =
      fun y ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (c₁ y, c₂ x₂) := by
    ext1 y
    simp [c₁, c₂, prodEuclideanChartedSpace_chartAt]
  ext v
  have h1 := mvfderiv_comp_apply x₁ (mdifferentiableAt_atlas (chart_mem_atlas _ p) hx)
    ((mdifferentiable_prodMk_right x₂) x₁) v
  rw [hcomp, mvfderiv_apply_eq_fderiv_comp_symm hc₁ hx'.1] at h1
  -- Near `c₁ x₁` its reading in `c₁` is `z ↦ F (z, c₂ x₂)`, with derivative `w ↦ F (w, 0)`.
  have hev : ((fun y ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (c₁ y, c₂ x₂)) ∘ c₁.symm)
      =ᶠ[𝓝 (c₁ x₁)] fun z ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (z, c₂ x₂) := by
    filter_upwards [c₁.open_target.mem_nhds (c₁.map_source hx'.1)] with z hz
    simp [c₁.right_inv hz]
  have hF := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)).symm.hasFDerivAt.comp
    (c₁ x₁) ((hasFDerivAt_id (c₁ x₁)).prodMk (hasFDerivAt_const (c₂ x₂) (c₁ x₁)))
  rw [hev.fderiv_eq, show (fun z ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (z, c₂ x₂)) =
    _ ∘ fun z ↦ (id z, c₂ x₂) from rfl, hF.fderiv] at h1
  simp only [prodCotangentFst, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← h1]
  exact EuclideanSpace.inner_finAddEquivProd_symm_mk_zero ζ
    (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) c₁ x₁ v)

/-- **The second component of a covector read in a product chart.** In the product chart at `p`,
the covector `⟪ζ, ·⟫ ∘ de` at a point `x` of its source has the second component `⟪ζ₂, ·⟫ ∘ dc₂`,
where `ζ₂` is the second block of `ζ` and `c₂` the chart of `M₂` at `p.2`. -/
theorem prodCotangentSnd_innerSL_comp_mvfderiv {p x : M₁ × M₂}
    (hx : x ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentSnd x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (chartAt (CoordinateSpace (n₁ + n₂)) p) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).2).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₂) (chartAt (CoordinateSpace n₂) p.2) x.2) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨x₁, x₂⟩ := x
  set c₁ := chartAt (CoordinateSpace n₁) p.1
  set c₂ := chartAt (CoordinateSpace n₂) p.2
  have hx' : x₁ ∈ c₁.source ∧ x₂ ∈ c₂.source := by
    simpa [c₁, c₂, prodEuclideanChartedSpace_chartAt] using hx
  have hc₂ : c₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) 1 M₂ :=
    IsManifold.chart_mem_maximalAtlas p.2
  -- The product chart along the second factor is `y ↦ F (c₁ x₁, c₂ y)`.
  have hcomp : ((chartAt (CoordinateSpace (n₁ + n₂)) p : M₁ × M₂ → CoordinateSpace (n₁ + n₂)) ∘
      fun y : M₂ ↦ (x₁, y)) =
      fun y ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (c₁ x₁, c₂ y) := by
    ext1 y
    simp [c₁, c₂, prodEuclideanChartedSpace_chartAt]
  ext v
  have h1 := mvfderiv_comp_apply x₂ (mdifferentiableAt_atlas (chart_mem_atlas _ p) hx)
    ((mdifferentiable_prodMk_left x₁) x₂) v
  rw [hcomp, mvfderiv_apply_eq_fderiv_comp_symm hc₂ hx'.2] at h1
  -- Near `c₂ x₂` its reading in `c₂` is `z ↦ F (c₁ x₁, z)`, with derivative `w ↦ F (0, w)`.
  have hev : ((fun y ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (c₁ x₁, c₂ y)) ∘ c₂.symm)
      =ᶠ[𝓝 (c₂ x₂)] fun z ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (c₁ x₁, z) := by
    filter_upwards [c₂.open_target.mem_nhds (c₂.map_source hx'.2)] with z hz
    simp [c₂.right_inv hz]
  have hF := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)).symm.hasFDerivAt.comp
    (c₂ x₂) ((hasFDerivAt_const (c₁ x₁) (c₂ x₂)).prodMk (hasFDerivAt_id (c₂ x₂)))
  rw [hev.fderiv_eq, show (fun z ↦ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (c₁ x₁, z)) =
    _ ∘ fun z ↦ (c₁ x₁, id z) from rfl, hF.fderiv] at h1
  simp only [prodCotangentSnd, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← h1]
  exact EuclideanSpace.inner_finAddEquivProd_symm_zero_mk ζ
    (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) c₂ x₂ v)

/-- A covector of `M₁ × M₂` vanishes exactly when both of its components on the factors vanish. -/
theorem prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} :
    prodCotangentFst p ζ = 0 ∧ prodCotangentSnd p ζ = 0 ↔ ζ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  set e := chartAt (CoordinateSpace (n₁ + n₂)) p
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 1 (M₁ × M₂) :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source _ p
  -- Write `ζ = ⟪η, ·⟫ ∘ de`; its components are `⟪ηᵢ, ·⟫ ∘ dcᵢ` for the blocks `ηᵢ` of `η`.
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace (n₁ + n₂))).symm
    (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e p).inverse)
  have hζ : (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e p) = ζ :=
    innerSL_toDual_symm_comp_inverse_mvfderiv he hp ζ
  rw [← hζ, prodCotangentFst_innerSL_comp_mvfderiv hp, prodCotangentSnd_innerSL_comp_mvfderiv hp,
    innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.chart_mem_maximalAtlas p.1)
      (mem_chart_source _ p.1),
    innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.chart_mem_maximalAtlas p.2)
      (mem_chart_source _ p.2)] at h
  rw [← hζ, (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).map_eq_zero_iff.1 (Prod.ext h.1 h.2),
    map_zero, ContinuousLinearMap.zero_comp]

/-! ### The cut-off lifts are homogeneous symbols -/

/-- The cut-off lift of `s` from the first factor, read in the product chart at `p`: at `(z, ζ)`
it is `χ(Q₁ / (Q₁ + Q₂)) S`, where `Q₁`, `S` are the readings of `q₁`, `s` in the chart of `M₁` at
`p.1` at the first blocks of `z` and `ζ`, and `Q₂` that of `q₂` in the chart of `M₂` at `p.2` at the
second blocks. -/
private theorem chartCotangentSymbol_conicCutoffFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (conicCutoffFstCotangentSymbol χ q₁ q₂ s)
        (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      (χ ((chartCotangentSymbol (fun x ξ ↦ (q₁ x ξ : ℂ)) (chartAt (CoordinateSpace n₁) p.1)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1)).re /
        ((chartCotangentSymbol (fun x ξ ↦ (q₁ x ξ : ℂ)) (chartAt (CoordinateSpace n₁) p.1)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1)).re +
          (chartCotangentSymbol (fun y η ↦ (q₂ y η : ℂ)) (chartAt (CoordinateSpace n₂) p.2)
            ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
              (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2)).re)) : ℂ) *
        chartCotangentSymbol s (chartAt (CoordinateSpace n₁) p.1)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, conicCutoffFstCotangentSymbol_apply,
    prodCotangentFst_innerSL_comp_mvfderiv hx, prodCotangentSnd_innerSL_comp_mvfderiv hx,
    Complex.ofReal_re]
  rw [chartAt_prod_symm_apply]

/-- **The cut-off lift from the first factor is a homogeneous symbol.** Let `q₁` and `q₂` be
smooth positively homogeneous functions of a common degree `k > 0` on the cotangent bundles of
`M₁` and `M₂`, positive at nonzero covectors, such as the squared norms of covectors for
Riemannian metrics. If `s` is a smooth positively homogeneous function of degree `m` on the
cotangent bundle of `M₁`, then its cut-off lift
`((x, y), ζ) ↦ χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η))) s(x, ξ)` is a smooth positively homogeneous
function of degree `m` on the cotangent bundle of `M₁ × M₂`. -/
theorem conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₁ M₁ m) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s ∈
      homogeneousCotangentSymbols (n₁ + n₂) (M₁ × M₂) m := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨h0, hhom, hsm⟩ := mem_homogeneousCotangentSymbols_iff.1 hs
  have hq₁hom := (mem_homogeneousCotangentSymbols_iff.1 hq₁).2.1
  have hq₂hom := (mem_homogeneousCotangentSymbols_iff.1 hq₂).2.1
  refine mem_homogeneousCotangentSymbols_of_forall_exists (fun p ↦ by
    simp [conicCutoffFstCotangentSymbol_apply, h0]) (fun p ζ t ht ↦ ?_) (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, fun w hw ↦ ?_⟩)
  · -- The ratio `q₁ / (q₁ + q₂)` is homogeneous of degree `0`.
    have h₁ := Complex.ofReal_injective ((hq₁hom p.1 (prodCotangentFst p ζ) t ht).trans
      (Complex.ofReal_mul _ _).symm)
    have h₂ := Complex.ofReal_injective ((hq₂hom p.2 (prodCotangentSnd p ζ) t ht).trans
      (Complex.ofReal_mul _ _).symm)
    rw [conicCutoffFstCotangentSymbol_apply, conicCutoffFstCotangentSymbol_apply,
      prodCotangentFst_smul, prodCotangentSnd_smul, h₁, h₂, hhom _ _ _ ht, ← mul_add,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht k).ne']
    ring
  -- In the product chart at `p`, apply the smoothness of `χ(a / (a + b)) c`.
  set e := chartAt (CoordinateSpace (n₁ + n₂)) p
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  set c₁ := chartAt (CoordinateSpace n₁) p.1
  set c₂ := chartAt (CoordinateSpace n₂) p.2
  set π₁ : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) →
      CoordinateSpace n₁ × CoordinateSpace n₁ := fun w ↦ ((F w.1).1, (F w.2).1)
  set π₂ : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) →
      CoordinateSpace n₂ × CoordinateSpace n₂ := fun w ↦ ((F w.1).2, (F w.2).2)
  have hπ₁ : ContDiff ℝ ∞ π₁ := by fun_prop
  have hπ₂ : ContDiff ℝ ∞ π₂ := by fun_prop
  have hwt := (mem_chartAt_prod_target_iff p).1 hw.1
  -- The covector is nonzero, so one of its blocks is.
  have hη : (π₁ w).2 ≠ 0 ∨ (π₂ w).2 ≠ 0 := by
    by_contra! h
    exact hw.2 (F.map_eq_zero_iff.1 (Prod.ext h.1 h.2))
  obtain ⟨hA, hAsm, hA0, hApos⟩ := chartCotangentSymbol_re_facts hk hq₁ hq₁pos
    (IsManifold.chart_mem_maximalAtlas p.1) (r := π₁ w) hwt.1
  obtain ⟨hB, hBsm, hB0, hBpos⟩ := chartCotangentSymbol_re_facts hk hq₂ hq₂pos
    (IsManifold.chart_mem_maximalAtlas p.2) (r := π₂ w) hwt.2
  refine ContDiffAt.contDiffWithinAt ?_
  refine (ConicCutoff.contDiffAt_mul_div_add χ (c := chartCotangentSymbol s c₁ ∘ π₁)
    (hA.comp hπ₁.continuous.continuousAt)
    (hB.comp hπ₂.continuous.continuousAt) hA0 hB0 ?_ (fun h ↦ ?_) (fun ha hb ↦
      ⟨(hAsm (hApos.1 ha)).comp w hπ₁.contDiffAt, (hBsm (hBpos.1 hb)).comp w hπ₂.contDiffAt⟩)
    ).congr_of_eventuallyEq ?_
  · rcases hη with h | h
    · exact add_pos_of_pos_of_nonneg (hApos.2 h) hB0
    · exact add_pos_of_nonneg_of_pos hA0 (hBpos.2 h)
  · exact (((hsm c₁ (IsManifold.chart_mem_maximalAtlas p.1)).contDiffAt
      ((c₁.open_target.prod isOpen_ne).mem_nhds ⟨hwt.1, hApos.1 h⟩))).comp w hπ₁.contDiffAt
  · filter_upwards [(e.open_target.prod isOpen_univ).mem_nhds ⟨hw.1, mem_univ w.2⟩] with v hv
    exact chartCotangentSymbol_conicCutoffFstCotangentSymbol χ q₁ q₂ s p hv.1

/-- The cut-off lift of `s` from the second factor, read in the product chart at `p`: at `(z, ζ)`
it is `χ(Q₂ / (Q₁ + Q₂)) S`, where `Q₂`, `S` are the readings of `q₂`, `s` in the chart of `M₂` at
`p.2` at the second blocks of `z` and `ζ`, and `Q₁` that of `q₁` in the chart of `M₁` at `p.1` at
the first blocks. -/
private theorem chartCotangentSymbol_conicCutoffSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (conicCutoffSndCotangentSymbol χ q₁ q₂ s)
        (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      (χ ((chartCotangentSymbol (fun y η ↦ (q₂ y η : ℂ)) (chartAt (CoordinateSpace n₂) p.2)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2)).re /
        ((chartCotangentSymbol (fun y η ↦ (q₂ y η : ℂ)) (chartAt (CoordinateSpace n₂) p.2)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2)).re +
          (chartCotangentSymbol (fun x ξ ↦ (q₁ x ξ : ℂ)) (chartAt (CoordinateSpace n₁) p.1)
            ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
              (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1)).re)) : ℂ) *
        chartCotangentSymbol s (chartAt (CoordinateSpace n₂) p.2)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, conicCutoffSndCotangentSymbol_apply,
    prodCotangentFst_innerSL_comp_mvfderiv hx, prodCotangentSnd_innerSL_comp_mvfderiv hx,
    Complex.ofReal_re]
  rw [chartAt_prod_symm_apply, add_comm (q₁ _ _)]

/-- **The cut-off lift from the second factor is a homogeneous symbol.** Let `q₁` and `q₂` be
smooth positively homogeneous functions of a common degree `k > 0` on the cotangent bundles of
`M₁` and `M₂`, positive at nonzero covectors. If `s` is a smooth positively homogeneous function of
degree `m` on the cotangent bundle of `M₂`, then its cut-off lift
`((x, y), ζ) ↦ χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η))) s(y, η)` is a smooth positively homogeneous
function of degree `m` on the cotangent bundle of `M₁ × M₂`. -/
theorem conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₂ M₂ m) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s ∈
      homogeneousCotangentSymbols (n₁ + n₂) (M₁ × M₂) m := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨h0, hhom, hsm⟩ := mem_homogeneousCotangentSymbols_iff.1 hs
  have hq₁hom := (mem_homogeneousCotangentSymbols_iff.1 hq₁).2.1
  have hq₂hom := (mem_homogeneousCotangentSymbols_iff.1 hq₂).2.1
  refine mem_homogeneousCotangentSymbols_of_forall_exists (fun p ↦ by
    simp [conicCutoffSndCotangentSymbol_apply, h0]) (fun p ζ t ht ↦ ?_) (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, fun w hw ↦ ?_⟩)
  · -- The ratio `q₂ / (q₁ + q₂)` is homogeneous of degree `0`.
    have h₁ := Complex.ofReal_injective ((hq₁hom p.1 (prodCotangentFst p ζ) t ht).trans
      (Complex.ofReal_mul _ _).symm)
    have h₂ := Complex.ofReal_injective ((hq₂hom p.2 (prodCotangentSnd p ζ) t ht).trans
      (Complex.ofReal_mul _ _).symm)
    rw [conicCutoffSndCotangentSymbol_apply, conicCutoffSndCotangentSymbol_apply,
      prodCotangentFst_smul, prodCotangentSnd_smul, h₁, h₂, hhom _ _ _ ht, ← mul_add,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht k).ne']
    ring
  -- In the product chart at `p`, apply the smoothness of `χ(a / (a + b)) c`.
  set e := chartAt (CoordinateSpace (n₁ + n₂)) p
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  set c₂ := chartAt (CoordinateSpace n₂) p.2
  set π₁ : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) →
      CoordinateSpace n₁ × CoordinateSpace n₁ := fun w ↦ ((F w.1).1, (F w.2).1)
  set π₂ : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) →
      CoordinateSpace n₂ × CoordinateSpace n₂ := fun w ↦ ((F w.1).2, (F w.2).2)
  have hπ₁ : ContDiff ℝ ∞ π₁ := by fun_prop
  have hπ₂ : ContDiff ℝ ∞ π₂ := by fun_prop
  have hwt := (mem_chartAt_prod_target_iff p).1 hw.1
  -- The covector is nonzero, so one of its blocks is.
  have hη : (π₂ w).2 ≠ 0 ∨ (π₁ w).2 ≠ 0 := by
    by_contra! h
    exact hw.2 (F.map_eq_zero_iff.1 (Prod.ext h.2 h.1))
  obtain ⟨hA, hAsm, hA0, hApos⟩ := chartCotangentSymbol_re_facts hk hq₁ hq₁pos
    (IsManifold.chart_mem_maximalAtlas p.1) (r := π₁ w) hwt.1
  obtain ⟨hB, hBsm, hB0, hBpos⟩ := chartCotangentSymbol_re_facts hk hq₂ hq₂pos
    (IsManifold.chart_mem_maximalAtlas p.2) (r := π₂ w) hwt.2
  refine ContDiffAt.contDiffWithinAt ?_
  refine (ConicCutoff.contDiffAt_mul_div_add χ (c := chartCotangentSymbol s c₂ ∘ π₂)
    (hB.comp hπ₂.continuous.continuousAt) (hA.comp hπ₁.continuous.continuousAt) hB0 hA0 ?_
    (fun h ↦ ?_) (fun hb ha ↦
      ⟨(hBsm (hBpos.1 hb)).comp w hπ₂.contDiffAt, (hAsm (hApos.1 ha)).comp w hπ₁.contDiffAt⟩)
    ).congr_of_eventuallyEq ?_
  · rcases hη with h | h
    · exact add_pos_of_pos_of_nonneg (hBpos.2 h) hA0
    · exact add_pos_of_nonneg_of_pos hB0 (hApos.2 h)
  · exact (((hsm c₂ (IsManifold.chart_mem_maximalAtlas p.2)).contDiffAt
      ((c₂.open_target.prod isOpen_ne).mem_nhds ⟨hwt.2, hBpos.1 h⟩))).comp w hπ₂.contDiffAt
  · filter_upwards [(e.open_target.prod isOpen_univ).mem_nhds ⟨hw.1, mem_univ w.2⟩] with v hv
    exact chartCotangentSymbol_conicCutoffSndCotangentSymbol χ q₁ q₂ s p hv.1

end Prod

end TauCeti
