/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ContinuousW1p
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.ContDiff.PartialDerivatives
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Autonomous
import TauCeti.Geometry.Symplectic.AlmostComplex.CompleteLift
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Smooth dependence of pseudoholomorphic maps on parameters

Let `Ω ⊆ ℂ` be an open set with compact closure, let `J` be an almost complex structure on an open
set `W` of a finite-dimensional real vector space `V`, and let `2 < p < ∞`. A family `F t` of
solutions of `∂ₛu + J(u) ∂ₜu = 0` in the Banach space `W^{1,p}(Ω, V) ∩ C⁰(closure Ω, V)`
(`TauCeti.ContinuousW1p`), for instance one given by the implicit function theorem, is a priori
smooth in the parameter only as a map to this Banach space. This file proves that it is smooth in
the parameter and the point together: if `J` is smooth and `F` is `C^n` in a finite-dimensional
parameter `t`, then `(t, z) ↦ F t z` is `C^n` on the interior, and so are its derivatives of all
orders in `z`; for the derivative of order `i` it is enough that `J` is `C^{n+i}`
(`contDiffOn_uncurry_iteratedFDeriv_extendZero_of_cauchyRiemannSection_eq_zero` in the namespace
`TauCeti.ContinuousW1p`).

The case `n = 0` is elliptic regularity with estimates: for smooth `J`, solutions which converge in
`W^{1,p} ∩ C⁰` converge with all derivatives on the compact subsets of `Ω`
(`TauCeti.ContinuousW1p.continuousOn_iteratedFDeriv_extendZero`).

The general case is by induction on `n`, applied to the **prolongation** of the equation. If
`F t` is a family of solutions for `J`, then `(F t, dF_t e)` is a family of solutions, with
parameter `(t, e)`, for the structure

`(x, y) ↦ ((v, w) ↦ (J x v, (dJ x y) v + J x w))`

on `V × V` (`TauCeti.completeLift`), which is again almost complex. This structure is of class
`C^{n+i}` if `J` is of class `C^{n+1+i}`, and the family `(t, e) ↦ (F t, dF_t e)` is of class `C^n`
if `F` is of class `C^{n+1}`. So by induction the derivatives in `z` of `F t` and of `dF_t e` are
`C^n` in `(t, z)`, and the derivatives in `z` of `F t` are `C^{n+1}`
(`TauCeti.contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt`).

## Main results

In the namespace `TauCeti.ContinuousW1p`:

* `continuousOn_iteratedFDeriv_extendZero`: the topology of `W^{1,p} ∩ C⁰` controls the derivatives
  of the solutions in the interior.
* `contDiffOn_uncurry_iteratedFDeriv_extendZero_of_cauchyRiemannSection_eq_zero`,
  `contDiffOn_uncurry_extendZero_of_cauchyRiemannSection_eq_zero` and
  `contDiffAt_uncurry_extendZero_of_cauchyRiemannSection_eq_zero`: families of solutions are smooth
  jointly in the parameter and the point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix B.4 (elliptic regularity and compactness).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open ContinuousMap (closureToLp extendZero_of_mem)
open scoped ContDiff ENNReal NNReal

namespace TauCeti

namespace ContinuousW1p

open WeakDerivStep

/-! ### Prolongation of the Cauchy–Riemann equation -/

section Prolongation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [CompactSpace (closure (Ω : Set E))] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Prolongation of the Cauchy–Riemann equation.** Let `u` be a zero of the Cauchy–Riemann section
of `J`, and `ξ` a zero of its linearization at `u`. Then `(u, ξ)` is a zero of the section of the
complete lift of `J`. -/
private theorem cauchyRiemannSection_prodMkL_eq_zero (j : E →L[ℝ] E) {J : F → F →L[ℝ] F}
    {W : Set F} (hW : IsOpen W) (hJ : ContDiffOn ℝ 1 J W) {u ξ : ContinuousW1p μ Ω p F}
    (hu : u ∈ mapsToSet W) (h : cauchyRiemannSection j J u = 0)
    (hξ : fderiv ℝ (cauchyRiemannSection (μ := μ) (Ω := Ω) (p := p) j J) u ξ = 0) :
    cauchyRiemannSection j (completeLift J) (prodMkL μ Ω p F F (u, ξ)) = 0 := by
  have hJu (x) : ContDiffAt ℝ 1 J (prev _ u x) := hJ.contDiffAt (hW.mem_nhds (mem_mapsToSet.1 hu x))
  have hJ0 : Continuous fun x ↦ J (prev _ u x) := continuous_iff_continuousAt.2 fun x ↦
    (hJu x).continuousAt.comp (prev _ u).continuous.continuousAt
  have hT : Continuous fun x ↦ completeLift J (prev _ (prodMkL μ Ω p F F (u, ξ)) x) :=
    (contDiffOn_completeLift (n := 0) hW (by simpa using hJ)).continuousOn.comp_continuous
      (prev _ (prodMkL μ Ω p F F (u, ξ))).continuous fun x ↦ by
        rw [prev_prodMkL_apply]
        exact ⟨mem_mapsToSet.1 hu x, mem_univ _⟩
  rw [cauchyRiemannSection_eq_zero_iff j hT]
  rw [cauchyRiemannSection_eq_zero_iff j hJ0] at h
  rw [Lp.eq_zero_iff_ae_eq_zero] at hξ
  filter_upwards [h, hξ, coeFn_fderiv_cauchyRiemannSection_right j hJu ξ,
    coeFn_weakFDeriv_prodMkL u ξ, ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ h₂ h₃ h₄ hx
  rw [h₂, Pi.zero_apply, eq_comm, sub_sub, sub_eq_zero] at h₃
  rw [h₄]
  rw [extendZero_of_mem _ (subset_closure hx)] at h₁ h₃ ⊢
  rw [extendZero_of_mem _ (subset_closure hx)] at h₃
  rw [prev_prodMkL_apply]
  ext v
  · simpa using DFunLike.congr_fun h₁ v
  · simpa [add_comm] using DFunLike.congr_fun h₃ v

end Prolongation

/-! ### Regularity of single maps and convergence -/

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} [CompactSpace (closure (Ω : Set ℂ))] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : V → V →L[ℝ] V} {W : Set V}

private theorem eLpNorm_weakFDeriv_le_of_dist_lt {u v : ContinuousW1p volume Ω p V}
    (h : dist v u < 1) (O : Set ℂ) (hO : O ⊆ Ω) :
    eLpNorm (weakFDeriv _ v) p (volume.restrict O) ≤ ((‖u‖₊ + 1 : ℝ≥0) : ℝ≥0∞) := by
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hO)).trans
    ((Lp.eNorm_def _).symm.le.trans (eNorm_le_coe.2 (NNReal.coe_le_coe.1
      ((norm_weakFDeriv_le _ v).trans ?_))))
  have h₁ := norm_le_norm_add_norm_sub' v u
  rw [dist_eq_norm] at h
  push_cast
  linarith

/-- Let `u` be a map with values in an open set `W`, and `z₀ ∈ Ω`. On a small ball about `z₀`, the
maps near `u` take values in a small ball about `u z₀`. -/
private theorem exists_forall_mapsTo_closedBall (hW : IsOpen W) {u : ContinuousW1p volume Ω p V}
    (hu : u ∈ mapsToSet W) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ ε > 0, ball ((prev _ u).extendZero z₀) ε ⊆ W ∧ ∃ ρ > 0, ball z₀ ρ ⊆ Ω ∧
      ∀ v : ContinuousW1p volume Ω p V, dist v u < ε / 4 →
        MapsTo (prev _ v).extendZero (ball z₀ ρ)
          (closedBall ((prev _ u).extendZero z₀) (ε / 2)) := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW ((prev _ u).extendZero z₀) (by
    rw [extendZero_of_mem _ (subset_closure hz₀)]
    exact mem_mapsToSet.1 hu _)
  have hcu : ContinuousAt (prev _ u).extendZero z₀ := ((prev _ u).continuousOn_extendZero.mono
    subset_closure).continuousAt (Ω.isOpen.mem_nhds hz₀)
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 ((Ω.isOpen.eventually_mem hz₀).and
    (hcu.eventually (ball_mem_nhds _ (by positivity : 0 < ε / 4))))
  refine ⟨ε, hε, hεW, ρ, hρ, fun z hz ↦ (h z hz).1, fun v hv z hz ↦ ?_⟩
  have h₁ := (dist_extendZero_prev_le v u z).trans_lt hv
  have h₂ : dist ((prev _ u).extendZero z) ((prev _ u).extendZero z₀) < ε / 4 := (h z hz).2
  have h₃ := dist_triangle ((prev _ v).extendZero z) ((prev _ u).extendZero z)
    ((prev _ u).extendZero z₀)
  rw [mem_closedBall]
  linarith

/-- If `J` is `C^i`, the zeros of the Cauchy–Riemann section near `u` which converge to `u` do
so with their derivatives of order `i`, uniformly near every point of the domain. -/
private theorem exists_tendstoLocallyUniformlyOn_iteratedFDeriv_extendZero (hp : 2 < p)
    (hp_top : p ≠ ⊤) (hW : IsOpen W) {i : ℕ} (hJ : ContDiffOn ℝ i J W)
    (hJsq : ∀ x ∈ W, J x * J x = -1) {u : ContinuousW1p volume Ω p V} (hu : u ∈ mapsToSet W)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ ρ > 0, ∃ η > 0, ∀ w : ℕ → ContinuousW1p volume Ω p V, (∀ n, dist (w n) u < η) →
      (∀ n, w n ∈ mapsToSet W) →
      (∀ n, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (w n) = 0) →
      Tendsto w atTop (𝓝 u) →
        TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ i (prev _ (w n)).extendZero)
          (iteratedFDeriv ℝ i (prev _ u).extendZero) atTop (ball z₀ ρ) := by
  obtain ⟨ε, hε, hεW, ρ, hρ, hρΩ, hmaps⟩ := exists_forall_mapsTo_closedBall hW hu hz₀
  refine ⟨ρ, hρ, min 1 (ε / 4), lt_min one_pos (by positivity), fun w hwd hwW hw0 hw ↦ ?_⟩
  have hconv : TendstoUniformlyOn (fun n ↦ (prev _ (w n)).extendZero) (prev _ u).extendZero atTop
      (ball z₀ ρ) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ ↦ ?_
    filter_upwards [hw.eventually (ball_mem_nhds u hδ)] with n hn z _
    rw [dist_comm]
    exact (dist_extendZero_prev_le _ _ z).trans_lt hn
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa only [iteratedFDeriv_zero_eq_comp] using
      ((continuousMultilinearCurryFin0 ℝ ℂ V).symm.isometry.uniformContinuous
        |>.comp_tendstoUniformlyOn hconv).tendstoLocallyUniformlyOn
  exact (forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_const hp hp_top
    hi (half_pos hε) (half_lt_self hε) (hJ.mono hεW)
    (fun y hy ↦ hJsq y (hεW (closedBall_subset_ball (half_lt_self hε) hy)))
    (Ω := ⟨ball z₀ ρ, isOpen_ball⟩) (fun n ↦ hmaps (w n) ((hwd n).trans_le (min_le_right _ _)))
    (fun n ↦ (isWeakCauchyRiemannOn_of_cauchyRiemannSection_eq_zero hJ.continuousOn hJsq (hwW n)
      (hw0 n)).mono hρΩ)
    (fun O _ hO ↦ ⟨‖u‖₊ + 1, fun n ↦ ⟨weakFDeriv _ (w n),
      (hasWeakFDerivOn (w n)).mono ((subset_closure.trans hO).trans hρΩ),
      eLpNorm_weakFDeriv_le_of_dist_lt ((hwd n).trans_le (min_le_left _ _)) _
        ((subset_closure.trans hO).trans hρΩ)⟩⟩)
    hconv.tendstoLocallyUniformlyOn).2.2 i le_rfl

/-- **The `W^{1,p} ∩ C⁰` topology controls all derivatives of pseudoholomorphic maps.** Let
`2 < p < ∞`, and let `J` be an almost complex structure of class `C^i` on an open set `W`. On the
pairs of a zero `u` of the Cauchy–Riemann section of `J`, with values in `W`, and a point `z` of
the domain, the derivative of order `i` of `u` at `z` is continuous in `(u, z)`. In particular, if
`J` is smooth, zeros which converge in `W^{1,p} ∩ C⁰` to a zero converge in `C^∞` on the compact
subsets of the domain. -/
theorem continuousOn_iteratedFDeriv_extendZero (hp : 2 < p) (hp_top : p ≠ ⊤) (hW : IsOpen W)
    {i : ℕ} (hJ : ContDiffOn ℝ i J W) (hJsq : ∀ x ∈ W, J x * J x = -1) :
    ContinuousOn (fun q : ContinuousW1p volume Ω p V × ℂ ↦
        iteratedFDeriv ℝ i (prev _ q.1).extendZero q.2)
      ({u | u ∈ mapsToSet W ∧
        cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J u = 0} ×ˢ Ω) := by
  rintro ⟨u, z₀⟩ ⟨⟨huW, hu⟩, hz₀⟩
  have hz₀' : z₀ ∈ Ω := hz₀
  obtain ⟨ρ, hρ, η, hη, H⟩ := exists_tendstoLocallyUniformlyOn_iteratedFDeriv_extendZero hp hp_top
    hW hJ hJsq huW hz₀'
  refine tendsto_of_seq_tendsto fun q hq ↦ ?_
  obtain ⟨hq₁, hqm⟩ := tendsto_nhdsWithin_iff.1 hq
  have hq₁' : Tendsto (fun n ↦ (q n).1) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hq₁
  -- Discard the first terms of the sequence.
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hqm.and (hq₁'.eventually (ball_mem_nhds u hη)))
  have hgood (n : ℕ) := hn₀ (n + n₀) (Nat.le_add_left _ _)
  have ht := H (fun n ↦ (q (n + n₀)).1) (fun n ↦ (hgood n).2) (fun n ↦ (hgood n).1.1.1)
    (fun n ↦ (hgood n).1.1.2) ((tendsto_add_atTop_iff_nat n₀).2 hq₁')
  refine (tendsto_add_atTop_iff_nat n₀).1 ?_
  have hz : Tendsto (fun n ↦ (q (n + n₀)).2) atTop (𝓝 z₀) :=
    (tendsto_add_atTop_iff_nat n₀).2 ((continuous_snd.tendsto _).comp hq₁)
  have hcont : ContinuousAt (iteratedFDeriv ℝ i (prev _ u).extendZero) z₀ :=
    ((contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero (n := i) hp hW hJ hJsq huW
      hu).contDiffAt (Ω.isOpen.mem_nhds hz₀')).continuousAt_iteratedFDeriv le_rfl
  exact ht.tendsto_apply_of_tendsto tendsto_id (mem_ball_self hρ)
    (tendsto_nhdsWithin_iff.2 ⟨hz, hz.eventually (ball_mem_nhds _ hρ)⟩) (hcont.tendsto.comp hz)

/-! ### Families of pseudoholomorphic maps -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Prolongation of a family.** The derivatives of a family of zeros of the Cauchy–Riemann section
of `J`, together with the family, are zeros of the section of the complete lift of `J`. -/
private theorem cauchyRiemannSection_prodMkL_fderiv_eq_zero (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 1 J W) {U : Set P} (hU : IsOpen U)
    {F : P → ContinuousW1p volume Ω p V} (hF : DifferentiableOn ℝ F U)
    (hFW : ∀ t ∈ U, F t ∈ mapsToSet W)
    (hF0 : ∀ t ∈ U, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0)
    {t : P} (ht : t ∈ U) (e : P) :
    cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (completeLift J)
      (prodMkL volume Ω p V V (F t, fderiv ℝ F t e)) = 0 := by
  refine cauchyRiemannSection_prodMkL_eq_zero _ hW hJ (hFW _ ht) (hF0 _ ht) ?_
  have hS := (contDiffAt_cauchyRiemannSection_right 1
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (J := J) (u := F t) fun x ↦
      hJ.contDiffAt (hW.mem_nhds (mem_mapsToSet.1 (hFW t ht) x))).differentiableAt (by simp)
  have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : Lp (ℂ →L[ℝ] V) p (volume.restrict (Ω : Set ℂ))) t
    ).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds ht) hF0)
  exact DFunLike.congr_fun ((hS.hasFDerivAt.comp t
    (hF.differentiableAt (hU.mem_nhds ht)).hasFDerivAt).unique h0) e

private theorem contDiffOn_prodMkL_fderiv {U : Set P} (hU : IsOpen U)
    {F : P → ContinuousW1p volume Ω p V} {n : ℕ} (hF : ContDiffOn ℝ (n + 1) F U) :
    ContDiffOn ℝ n (fun r : P × P ↦ prodMkL volume Ω p V V (F r.1, fderiv ℝ F r.1 r.2))
      (U ×ˢ univ) :=
  (prodMkL volume Ω p V V).contDiff.comp_contDiffOn
    (((hF.of_le (by exact_mod_cast n.le_succ)).comp contDiffOn_fst mapsTo_fst_prod).prodMk
      (hF.fderiv_apply_prod_of_isOpen hU le_rfl))

variable [FiniteDimensional ℝ P]

/-- The induction step in the smooth dependence on parameters: the derivative of order `i` in `z` of
the family `F` is `C^{n+1}` if the derivative of order `i + 1` of `F` and those of the orders up to
`i` of its prolongation are `C^n`. -/
private theorem contDiffOn_succ_iteratedFDeriv_extendZero {U : Set P}
    (hU : IsOpen U) {F : P → ContinuousW1p volume Ω p V} {n i : ℕ} (hF : DifferentiableOn ℝ F U)
    (hFs : ∀ t ∈ U, ContDiffOn ℝ (i + 1) (prev _ (F t)).extendZero Ω)
    (hGs : ∀ r ∈ U ×ˢ (univ : Set P),
      ContDiffOn ℝ i (prev _ (prodMkL volume Ω p V V (F r.1, fderiv ℝ F r.1 r.2))).extendZero Ω)
    (hFn : ContDiffOn ℝ n
      (fun q : P × ℂ ↦ iteratedFDeriv ℝ (i + 1) (prev _ (F q.1)).extendZero q.2) (U ×ˢ Ω))
    (hGn : ∀ j ≤ i, ContDiffOn ℝ n (fun q : (P × P) × ℂ ↦ iteratedFDeriv ℝ j
      (prev _ (prodMkL volume Ω p V V (F q.1.1, fderiv ℝ F q.1.1 q.1.2))).extendZero q.2)
        ((U ×ˢ univ) ×ˢ Ω)) :
    ContDiffOn ℝ (n + 1) (fun q : P × ℂ ↦ iteratedFDeriv ℝ i (prev _ (F q.1)).extendZero q.2)
      (U ×ˢ Ω) := by
  have hsnd (t e : P) : (prev _ (fderiv ℝ F t e)).extendZero = ContinuousLinearMap.snd ℝ V V ∘
      (prev _ (prodMkL volume Ω p V V (F t, fderiv ℝ F t e))).extendZero := by
    ext z
    simp [extendZero_prev_prodMkL]
  have hGs' (e : P) {q : P × ℂ} (hq : q ∈ U ×ˢ (Ω : Set ℂ)) :=
    (hGs (q.1, e) ⟨hq.1, mem_univ _⟩).contDiffAt (Ω.isOpen.mem_nhds hq.2)
  refine contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt (hU.prod Ω.isOpen) (n := n)
    (h := fun t ↦ (prev _ (F t)).extendZero) (k := fun e t ↦ (prev _ (fderiv ℝ F t e)).extendZero)
    (fun q hq ↦ (hFs _ hq.1).contDiffAt (Ω.isOpen.mem_nhds hq.2)) (fun e q hq ↦ ?_)
    (fun e q hq ↦ ?_) hFn (fun e j hj ↦ ?_)
  · rw [hsnd]
    exact (ContinuousLinearMap.contDiff _).contDiffAt.comp _ (hGs' e hq)
  · have hz : q.2 ∈ closure (Ω : Set ℂ) := subset_closure hq.2
    have := ((evalL volume p V ⟨q.2, hz⟩).hasFDerivAt.comp q.1
      (hF.differentiableAt (hU.mem_nhds hq.1)).hasFDerivAt).hasLineDerivAt e
    simpa only [Function.comp_def, evalL_apply, ContinuousLinearMap.comp_apply,
      extendZero_of_mem _ hz] using this
  · have h₁ : ContDiffOn ℝ n (fun q : P × ℂ ↦ iteratedFDeriv ℝ j
        (prev _ (prodMkL volume Ω p V V (F q.1, fderiv ℝ F q.1 e))).extendZero q.2) (U ×ˢ Ω) :=
      (hGn j hj).comp (f := fun q : P × ℂ ↦ ((q.1, e), q.2)) (s := U ×ˢ (Ω : Set ℂ)) (by fun_prop)
        fun q hq ↦ ⟨⟨hq.1, mem_univ _⟩, hq.2⟩
    refine ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j ↦ ℂ)
      (V × V) V (.snd ℝ V V)).contDiff.comp_contDiffOn h₁).congr fun q hq ↦ ?_
    rw [hsnd, ContinuousLinearMap.iteratedFDeriv_comp_left _ (hGs' e hq)
      (by exact_mod_cast hj), Function.comp_apply,
      ContinuousLinearMap.compContinuousMultilinearMapL_apply]

private theorem contDiffOn_nat_uncurry_iteratedFDeriv_extendZero_of_eq_zero (hp : 2 < p)
    (hp_top : p ≠ ⊤) (hW : IsOpen W) (n i : ℕ) (hJ : ContDiffOn ℝ (n + i : ℕ) J W)
    (hJsq : ∀ x ∈ W, J x * J x = -1) {U : Set P} (hU : IsOpen U)
    {F : P → ContinuousW1p volume Ω p V} (hF : ContDiffOn ℝ n F U)
    (hFW : ∀ t ∈ U, F t ∈ mapsToSet W)
    (hF0 : ∀ t ∈ U, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0) :
    ContDiffOn ℝ n (fun q : P × ℂ ↦ iteratedFDeriv ℝ i (prev _ (F q.1)).extendZero q.2)
      (U ×ˢ Ω) := by
  -- The target space and the parameter space are doubled at every step.
  induction n generalizing V P i with
  | zero =>
    refine contDiffOn_zero.2 ((continuousOn_iteratedFDeriv_extendZero hp hp_top hW
      (by simpa using hJ) hJsq).comp (f := fun q : P × ℂ ↦ (F q.1, q.2))
      (s := U ×ˢ (Ω : Set ℂ)) ?_ fun q hq ↦ ⟨⟨hFW _ hq.1, hF0 _ hq.1⟩, hq.2⟩)
    exact (hF.continuousOn.comp continuousOn_fst fun _ hq ↦ (mem_prod.1 hq).1).prodMk
      continuousOn_snd
  | succ n ih =>
    have hF' : ContDiffOn ℝ ((n : ℕ∞ω) + 1) F U := by exact_mod_cast hF
    have hJ1 : ContDiffOn ℝ 1 J W := hJ.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1 + i))
    have hFd : DifferentiableOn ℝ F U := hF'.differentiableOn (by simp)
    have hT := contDiffOn_completeLift (n := (n + i : ℕ)) hW
      (hJ.of_le (by exact_mod_cast (by omega : n + i + 1 ≤ n + 1 + i)))
    have hTsq : ∀ q ∈ W ×ˢ (univ : Set V), completeLift J q * completeLift J q = -1 :=
      fun q hq ↦ have hq' := hW.mem_nhds hq.1
        completeLift_mul_self ((hJ1.contDiffAt hq').differentiableAt one_ne_zero)
          (eventually_of_mem hq' hJsq)
    have hGW : ∀ r ∈ U ×ˢ (univ : Set P),
        prodMkL volume Ω p V V (F r.1, fderiv ℝ F r.1 r.2) ∈ mapsToSet (W ×ˢ (univ : Set V)) :=
      fun r hr ↦ mem_mapsToSet.2 fun x ↦ by
        rw [prev_prodMkL_apply]
        exact ⟨mem_mapsToSet.1 (hFW _ hr.1) x, mem_univ _⟩
    have hG0 := fun r (hr : r ∈ U ×ˢ (univ : Set P)) ↦
      cauchyRiemannSection_prodMkL_fderiv_eq_zero hW hJ1 hU hFd hFW hF0 hr.1 r.2
    exact_mod_cast contDiffOn_succ_iteratedFDeriv_extendZero hU hFd
      (fun t ht ↦ by
        exact_mod_cast contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero (n := (i + 1 : ℕ)) hp
          hW (hJ.of_le (by exact_mod_cast (by omega : i + 1 ≤ n + 1 + i))) hJsq (hFW _ ht)
          (hF0 _ ht))
      (fun r hr ↦ contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero (n := i) hp
        (hW.prod isOpen_univ) (hT.of_le (by exact_mod_cast Nat.le_add_left i n)) hTsq (hGW r hr)
        (hG0 r hr))
      (ih hW (i + 1) (hJ.of_le (by exact_mod_cast (by omega : n + (i + 1) ≤ n + 1 + i))) hJsq hU
        (hF'.of_le (by exact_mod_cast n.le_succ)) hFW hF0)
      (fun j hj ↦ ih (hW.prod isOpen_univ) j
        (hT.of_le (by exact_mod_cast Nat.add_le_add_left hj n)) hTsq (hU.prod isOpen_univ)
        (contDiffOn_prodMkL_fderiv hU hF') hGW hG0)

/-- **Smooth dependence of pseudoholomorphic maps on parameters.** Let `J` be an almost complex
structure of class `C^{n+i}` on an open set `W` of a finite-dimensional space `V`, and let
`2 < p < ∞`. Let `F` be a family of elements of `W^{1,p}(Ω, V) ∩ C⁰(closure Ω, V)`, with values in
`W`, of class `C^n` in a finite-dimensional parameter `t` ranging over an open set `U`. If every
`F t` solves `∂ₛu + J(u) ∂ₜu = 0`, then the derivative of order `i` in `z` of the maps `F t` is of
class `C^n` in `(t, z) ∈ U × Ω`. If `J` is smooth, this holds for the derivatives of all orders. For
the order `0` it says that `(t, z) ↦ F t z` is of class `C^n`. -/
theorem contDiffOn_uncurry_iteratedFDeriv_extendZero_of_cauchyRiemannSection_eq_zero
    (hp : 2 < p) (hp_top : p ≠ ⊤) (hW : IsOpen W) {n : ℕ∞} {i : ℕ}
    (hJ : ContDiffOn ℝ (n + i) J W) (hJsq : ∀ x ∈ W, J x * J x = -1) {U : Set P} (hU : IsOpen U)
    {F : P → ContinuousW1p volume Ω p V} (hF : ContDiffOn ℝ n F U)
    (hFW : ∀ t ∈ U, F t ∈ mapsToSet W)
    (hF0 : ∀ t ∈ U, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0) :
    ContDiffOn ℝ n (fun q : P × ℂ ↦ iteratedFDeriv ℝ i (prev _ (F q.1)).extendZero q.2)
      (U ×ˢ Ω) :=
  contDiffOn_iff_forall_nat_le.2 fun m hm ↦
    contDiffOn_nat_uncurry_iteratedFDeriv_extendZero_of_eq_zero hp hp_top hW m i
      (hJ.of_le (by exact_mod_cast add_le_add_left hm (i : ℕ∞))) hJsq hU
      (hF.of_le (by exact_mod_cast hm)) hFW hF0

/-- **Joint smoothness of families of pseudoholomorphic maps.** Let `J` be an almost complex
structure of class `C^n` on the open set `W`, and `2 < p < ∞`. If `F` is a `C^n` family of solutions
of `∂ₛu + J(u) ∂ₜu = 0` in `W^{1,p}(Ω, V) ∩ C⁰(closure Ω, V)`, with values in `W` and parameter in
an open set `U` of a finite-dimensional space, then the map `(t, z) ↦ F t z` is of class `C^n` on
`U × Ω`. -/
theorem contDiffOn_uncurry_extendZero_of_cauchyRiemannSection_eq_zero (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hW : IsOpen W) {n : ℕ∞} (hJ : ContDiffOn ℝ n J W) (hJsq : ∀ x ∈ W, J x * J x = -1) {U : Set P}
    (hU : IsOpen U) {F : P → ContinuousW1p volume Ω p V} (hF : ContDiffOn ℝ n F U)
    (hFW : ∀ t ∈ U, F t ∈ mapsToSet W)
    (hF0 : ∀ t ∈ U, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0) :
    ContDiffOn ℝ n (fun q : P × ℂ ↦ (prev _ (F q.1)).extendZero q.2) (U ×ˢ Ω) :=
  ((continuousMultilinearCurryFin0 ℝ ℂ V).contDiff.comp_contDiffOn
    (contDiffOn_uncurry_iteratedFDeriv_extendZero_of_cauchyRiemannSection_eq_zero hp hp_top hW
      (i := 0) (by simpa using hJ) hJsq hU hF hFW hF0)).congr fun q _ ↦ by simp

/-- **Joint smoothness of families of pseudoholomorphic maps, at a point.** Let `J` be an
almost complex structure of class `C^n` on the open set `W`, and `2 < p < ∞`. Let `F` be a family of
elements of `W^{1,p}(Ω, V) ∩ C⁰(closure Ω, V)` which is `C^n` at the parameter `t₀`. If `F t` has
values in `W` and solves `∂ₛu + J(u) ∂ₜu = 0` for all `t` near `t₀`, then `(t, z) ↦ F t z` is `C^n`
at `(t₀, z₀)` for every `z₀ ∈ Ω`. -/
theorem contDiffAt_uncurry_extendZero_of_cauchyRiemannSection_eq_zero (hp : 2 < p)
    (hp_top : p ≠ ⊤) (hW : IsOpen W) {n : ℕ∞} (hJ : ContDiffOn ℝ n J W)
    (hJsq : ∀ x ∈ W, J x * J x = -1) {F : P → ContinuousW1p volume Ω p V} {t₀ : P}
    (hF : ContDiffAt ℝ n F t₀) (hFW : ∀ᶠ t in 𝓝 t₀, F t ∈ mapsToSet W)
    (hF0 : ∀ᶠ t in 𝓝 t₀,
      cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ContDiffAt ℝ n (fun q : P × ℂ ↦ (prev _ (F q.1)).extendZero q.2) (t₀, z₀) := by
  refine contDiffWithinAt_univ.1 (contDiffWithinAt_iff_forall_nat_le.2 fun m hm ↦
    contDiffWithinAt_univ.2 ?_)
  obtain ⟨O, hO, -, hFO⟩ := ((hF.of_le (m := m) (by exact_mod_cast hm)).contDiffWithinAt
    (s := univ)).contDiffOn le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ] at hO
  obtain ⟨U, hU, hUo, htU⟩ := _root_.mem_nhds_iff.1 (inter_mem hO (hFW.and hF0))
  exact (contDiffOn_uncurry_extendZero_of_cauchyRiemannSection_eq_zero (n := m) hp hp_top hW
    (hJ.of_le (by exact_mod_cast hm)) hJsq hUo (hFO.mono fun t ht ↦ (hU ht).1)
      (fun t ht ↦ (hU ht).2.1) fun t ht ↦ (hU ht).2.2).contDiffAt
        ((hUo.prod Ω.isOpen).mem_nhds ⟨htU, hz₀⟩)

end Plane

end ContinuousW1p

end TauCeti
