/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Uniform limits of holomorphic maps on a complex normed space

Mathlib's `TendstoLocallyUniformlyOn.differentiableOn` shows that a locally uniform limit of
holomorphic functions on an open subset of `ℂ` is holomorphic; its proof uses the Cauchy integral
formula on circles. This file proves the corresponding statement for uniform limits on an open
subset of an arbitrary complex normed space `V`, with values in a complex Banach space `E`
(`TendstoUniformlyOn.differentiableOn`). It is the input needed to see that bounded holomorphic
functions form a closed subspace of the bounded continuous functions. On a locally compact, that is
finite-dimensional, domain such as `ℂⁿ`, locally uniform convergence is uniform on compact
neighbourhoods, so locally uniform limits of holomorphic maps are holomorphic as well
(`TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`); this identifies the limits
produced by Montel's theorem in several variables.

## Main results

* `UniformCauchySeqOn.exists_tendstoUniformlyOn_of_differentiableOn` supplies bounded
  continuous limits that are holomorphic on a specified open subset. This treats both
  the strip and the half-plane in the KMS and ground-state density arguments.

* `TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le`: if `‖f‖ ≤ M` on `ball c r`, then
  `‖fderiv ℂ f c‖ ≤ M / r`.
* `TauCeti.norm_image_sub_le_of_forall_mem_ball_norm_le`: such a map is Lipschitz on every smaller
  concentric ball.
* `TendstoUniformlyOn.differentiableOn`: a uniform limit of holomorphic maps on an open set is
  holomorphic.
* `TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`: on a locally compact
  complex normed space, a locally uniform limit of holomorphic maps on an open set is holomorphic.
* `Summable.summable_norm_fderiv_of_norm_le`, `Summable.hasFDerivAt_tsum_of_norm_le`: a series of
  holomorphic maps dominated on an open set by a summable series of constants can be
  differentiated termwise.
* `IsOpen.differentiableOn_tsum_pow_smul_of_bound`: a power series with holomorphic coefficients
  and a uniform coefficient bound is jointly holomorphic on a common disc.
* `IsOpen.exists_differentiableOn_eqOn_add_tsum`: the telescoping step in exhaustion proofs of
  the `\bar∂`-lemma. Local solutions `h k` whose consecutive differences are holomorphic on an open
  set `U`, corrected by holomorphic approximations `P k` of these differences, converge to a
  function that is `h m` plus a holomorphic function on `U`.
* `TauCeti.exists_differentiableOn_eqOn_add_tsum`: the same step on growing balls, with entire
  corrections.

## References

* J. Mujica, *Complex Analysis in Banach Spaces*, North-Holland Mathematics Studies **120**,
  North-Holland, 1986.
-/

public section

open Filter Metric Set Topology

variable {V E ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

namespace TauCeti

/-- **Cauchy's estimate on a ball in a complex normed space.** If `f` is holomorphic on
`ball c r` and bounded there by `M`, then `‖fderiv ℂ f c‖ ≤ M / r`. -/
theorem norm_fderiv_le_of_forall_mem_ball_norm_le {f : V → E} {c : V} {r M : ℝ}
    (hd : DifferentiableOn ℂ f (ball c r)) (hr : 0 < r) (hM : ∀ y ∈ ball c r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f c‖ ≤ M / r := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_ball_self hr))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv₀ : 0 < ‖v‖ := norm_pos_iff.mpr hv
  -- Along the complex line through `c` in the direction `v` this is Cauchy's estimate on the discs
  -- of radius less than `r / ‖v‖`.
  have hmaps : MapsTo (fun t : ℂ ↦ c + t • v) (ball 0 (r / ‖v‖)) (ball c r) := fun t ht ↦ by
    simpa [norm_smul, lt_div_iff₀ hv₀] using ht
  have hline : HasDerivAt (fun t : ℂ ↦ c + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add c
  have hderiv : HasDerivAt (fun t : ℂ ↦ f (c + t • v)) (fderiv ℂ f c v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℂ) (l := f) ?_ hline
    simpa using (hd.differentiableAt (ball_mem_nhds c hr)).hasFDerivAt
  have hlim : Tendsto (fun ρ : ℝ ↦ M / ρ) (𝓝[<] (r / ‖v‖)) (𝓝 (M / (r / ‖v‖))) :=
    (tendsto_const_nhds.div tendsto_id (div_pos hr hv₀).ne').mono_left nhdsWithin_le_nhds
  rw [← hderiv.deriv, div_mul_eq_mul_div, ← div_div_eq_mul_div]
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (div_pos hr hv₀)] with ρ hρ
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 (r / ‖v‖) := closedBall_subset_ball hρ.2
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ.1
    ((hd.comp (by fun_prop) hmaps).diffContOnCl_ball hsub)
    fun t ht ↦ hM _ (hmaps (hsub (sphere_subset_closedBall ht)))

/-- **A bounded holomorphic map is Lipschitz on smaller concentric balls.** If `f` is holomorphic on
`ball c R` and bounded there by `M`, then for `r < R` it is Lipschitz on `closedBall c r` with
constant `M / (R - r)`. -/
theorem norm_image_sub_le_of_forall_mem_ball_norm_le {f : V → E} {c : V} {r R M : ℝ}
    (hd : DifferentiableOn ℂ f (ball c R)) (hrR : r < R) (hM : ∀ y ∈ ball c R, ‖f y‖ ≤ M) {u v : V}
    (hu : u ∈ closedBall c r) (hv : v ∈ closedBall c r) :
    ‖f u - f v‖ ≤ M / (R - r) * ‖u - v‖ := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  refine (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun x hx ↦ hd.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hx)))
    (fun x hx ↦ ?_) hv hu
  have hsub : ball x (R - r) ⊆ ball c R := ball_subset_ball' (by linarith [mem_closedBall.mp hx])
  exact norm_fderiv_le_of_forall_mem_ball_norm_le (hd.mono hsub) (sub_pos.2 hrR)
    fun y hy ↦ hM y (hsub hy)

end TauCeti

/-- **A uniform limit of holomorphic maps is holomorphic.** If holomorphic maps `F n` on an open
subset `U` of a complex normed space converge uniformly on `U` to `f`, with values in a complex
Banach space, then `f` is holomorphic on `U`.

This is the analogue, for domains in an arbitrary complex normed space, of Mathlib's
`TendstoLocallyUniformlyOn.differentiableOn` for domains in `ℂ`. -/
theorem TendstoUniformlyOn.differentiableOn [CompleteSpace E] {l : Filter ι} [l.NeBot]
    {F : ι → V → E} {f : V → E} {U : Set V} (hf : TendstoUniformlyOn F f l U)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U) : DifferentiableOn ℂ f U := by
  -- The Cauchy estimate `TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le` makes the derivatives
  -- uniformly Cauchy on a smaller ball, so they converge uniformly there by completeness of
  -- `V →L[ℂ] E`, and `hasFDerivAt_of_tendstoUniformlyOnFilter` identifies the limit as the
  -- derivative of the limit function.
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
  have hr : 0 < R / 2 := half_pos hR
  -- Around each point of `ball x (R / 2)`, the ball of radius `R / 2` stays inside `U`.
  have hsub : ∀ z ∈ ball x (R / 2), ball z (R / 2) ⊆ U := fun z hz =>
    (ball_subset_ball' (by linarith [mem_ball.mp hz])).trans hRU
  -- The derivatives are uniformly Cauchy on `ball x (R / 2)`, by the Cauchy estimate applied to
  -- the differences `F m - F n` on balls of radius `R / 2`.
  have hcauchy : UniformCauchySeqOn (fun n => fderiv ℂ (F n)) l (ball x (R / 2)) := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := mem_uniformity_dist.mp hu
    have hδ : 0 < ε * (R / 2) / 2 := by positivity
    filter_upwards [hf.uniformCauchySeqOn _ (dist_mem_uniformity hδ), hF.prod_mk hF]
      with m hm hFm z hz
    have hd₁ := hFm.1.differentiableAt (hU.mem_nhds (hsub z hz (mem_ball_self hr)))
    have hd₂ := hFm.2.differentiableAt (hU.mem_nhds (hsub z hz (mem_ball_self hr)))
    have hest := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      ((hFm.1.sub hFm.2).mono (hsub z hz)) hr fun y hy => by
        simpa [dist_eq_norm] using (hm y (hsub z hz hy)).le
    rw [fderiv_sub hd₁ hd₂] at hest
    refine hεu ?_
    rw [dist_eq_norm]
    calc ‖fderiv ℂ (F m.1) z - fderiv ℂ (F m.2) z‖ ≤ ε * (R / 2) / 2 / (R / 2) := hest
      _ < ε := by field_simp; linarith
  -- By completeness, the derivatives converge pointwise, hence uniformly on the small ball.
  choose! g' hg' using fun z (hz : z ∈ ball x (R / 2)) =>
    cauchy_map_iff_exists_tendsto.mp (hcauchy.cauchy_map hz)
  have hT := hcauchy.tendstoUniformlyOn_of_tendsto hg'
  refine (hasFDerivAt_of_tendstoUniformlyOnFilter
    (hT.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr (ball_mem_nhds x hr)))
    ((hF.prod_mk (hU.mem_nhds hx)).mono fun n hn =>
      (hn.1.differentiableAt (hU.mem_nhds hn.2)).hasFDerivAt)
    (eventually_of_mem (hU.mem_nhds hx) fun y hy => hf.tendsto_at hy)).differentiableAt
    |>.differentiableWithinAt

/-- A uniform limit on `S` of bounded continuous maps holomorphic on an open subset
`U` retains all three properties. The boundary of `S` need not be regular. -/
theorem TendstoUniformlyOn.continuousOn_isBounded_differentiableOn
    [CompleteSpace E] {l : Filter ι} [l.NeBot] {F : ι → V → E} {f : V → E} {S U : Set V}
    (h : TendstoUniformlyOn F f l S) (hU : IsOpen U) (hUS : U ⊆ S)
    (hF : ∀ᶠ i in l, ContinuousOn (F i) S ∧ Bornology.IsBounded (F i '' S) ∧
      DifferentiableOn ℂ (F i) U) :
    ContinuousOn f S ∧ Bornology.IsBounded (f '' S) ∧ DifferentiableOn ℂ f U := by
  refine ⟨h.continuousOn (hF.mono fun _ hi => hi.1).frequently, ?_,
    (h.mono hUS).differentiableOn (hF.mono fun _ hi => hi.2.2) hU⟩
  obtain ⟨i, hi, hdist⟩ := (hF.and (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one)).exists
  refine (hi.2.1.thickening (δ := 1)).subset (image_subset_iff.mpr fun z hz => ?_)
  exact mem_thickening_iff.mpr ⟨F i z, mem_image_of_mem _ hz, hdist z hz⟩

/-- A uniformly Cauchy family of bounded continuous maps on `S` holomorphic on an
open subset `U` converges uniformly to a map with the same regularity. -/
theorem UniformCauchySeqOn.exists_tendstoUniformlyOn_of_differentiableOn
    [CompleteSpace E] {l : Filter ι} {F : ι → V → E} {S U : Set V}
    (h : UniformCauchySeqOn F l S) (hU : IsOpen U) (hUS : U ⊆ S)
    (hF : ∀ᶠ i in l, ContinuousOn (F i) S ∧ Bornology.IsBounded (F i '' S) ∧
      DifferentiableOn ℂ (F i) U) :
    ∃ f, TendstoUniformlyOn F f l S ∧ ContinuousOn f S ∧ Bornology.IsBounded (f '' S) ∧
      DifferentiableOn ℂ f U := by
  rcases l.eq_or_neBot with rfl | hl
  · refine ⟨fun _ => 0, ?_, continuousOn_const, ?_, differentiableOn_const _⟩
    · simp [Metric.tendstoUniformlyOn_iff]
    · exact (Bornology.isBounded_singleton (x := (0 : E))).subset
        (image_subset_iff.mpr fun _ _ => rfl)
  choose! f hf using fun z (hz : z ∈ S) => cauchy_map_iff_exists_tendsto.mp (h.cauchy_map hz)
  have ht := h.tendstoUniformlyOn_of_tendsto hf
  exact ⟨f, ht, ht.continuousOn_isBounded_differentiableOn hU hUS hF⟩

/-- **A locally uniform limit of holomorphic maps is holomorphic.** If holomorphic maps `F n` on an
open subset `U` of a locally compact complex normed space, such as `ℂⁿ`, converge locally uniformly
on `U` to `f`, with values in a complex Banach space, then `f` is holomorphic on `U`.

This is the analogue, for domains in a finite-dimensional complex normed space, of Mathlib's
`TendstoLocallyUniformlyOn.differentiableOn` for domains in `ℂ`. -/
theorem TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace [LocallyCompactSpace V]
    [CompleteSpace E] {l : Filter ι} [l.NeBot] {F : ι → V → E} {f : V → E} {U : Set V}
    (hf : TendstoLocallyUniformlyOn F f l U) (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U)
    (hU : IsOpen U) : DifferentiableOn ℂ f U := by
  intro x hx
  -- On a compact neighbourhood `K ⊆ U` of `x` the convergence is uniform, so `f` is holomorphic
  -- on the interior of `K`, which contains `x`.
  obtain ⟨K, ⟨hKx, hK⟩, hKU⟩ := (compact_basis_nhds x).mem_iff.mp (hU.mem_nhds hx)
  have hT : TendstoUniformlyOn F f l (interior K) :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hf K hKU hK).mono interior_subset
  have hd : DifferentiableOn ℂ f (interior K) :=
    hT.differentiableOn (hF.mono fun _ hn => hn.mono (interior_subset.trans hKU)) isOpen_interior
  exact (hd.differentiableAt (interior_mem_nhds.mpr hKx)).differentiableWithinAt

namespace TauCeti

/-- A power series with holomorphic coefficients on an open parameter set is jointly holomorphic
on the product of that set and the disc of radius `t` if `‖c n s‖ * t ^ n` is uniformly bounded. -/
theorem _root_.IsOpen.differentiableOn_tsum_pow_smul_of_bound [CompleteSpace E]
    {U : Set V} (hU : IsOpen U) {c : ℕ → V → E} {t M : ℝ} (ht : 0 < t)
    (hdiff : ∀ n, DifferentiableOn ℂ (c n) U)
    (hbound : ∀ s ∈ U, ∀ n, ‖c n s‖ * t ^ n ≤ M) :
    DifferentiableOn ℂ (fun p : ℂ × V ↦ ∑' n, p.1 ^ n • c n p.2) (ball 0 t ×ˢ U) := by
  intro ⟨z, s⟩ ⟨hz, hs⟩
  obtain ⟨r, hzr, hrt⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have hr : 0 ≤ r := (norm_nonneg z).trans hzr.le
  have hsumm : Summable (fun n : ℕ ↦ M * (r / t) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr ht.le) ((div_lt_one ht).mpr hrt)).mul_left _
  have hu : IsOpen (ball (0 : ℂ) r ×ˢ U) := isOpen_ball.prod hU
  -- The geometric majorant is uniform on the smaller disc, including in the parameter.
  have htend := tendstoUniformlyOn_tsum_nat (f := fun n (p : ℂ × V) ↦ p.1 ^ n • c n p.2)
    (s := ball (0 : ℂ) r ×ˢ U) hsumm fun n ⟨w, a⟩ ⟨hw, ha⟩ ↦ by
      have hpow : r ^ n = t ^ n * (r / t) ^ n := by
        rw [← mul_pow, mul_div_cancel₀ _ ht.ne']
      rw [norm_smul, norm_pow]
      calc
        ‖w‖ ^ n * ‖c n a‖ ≤ r ^ n * ‖c n a‖ := by
          gcongr; exact (mem_ball_zero_iff.mp hw).le
        _ = (‖c n a‖ * t ^ n) * (r / t) ^ n := by rw [hpow]; ring
        _ ≤ M * (r / t) ^ n := by gcongr; exact hbound a ha n
  have hpart (N : ℕ) :
      DifferentiableOn ℂ (fun p : ℂ × V ↦ ∑ n ∈ Finset.range N, p.1 ^ n • c n p.2)
        (ball 0 r ×ˢ U) :=
    DifferentiableOn.fun_sum fun n _ ↦ ((differentiable_fst.pow n).differentiableOn).smul
      ((hdiff n).comp differentiable_snd.differentiableOn fun _ hp ↦ hp.2)
  have hd := htend.differentiableOn (Eventually.of_forall hpart) hu
  exact (hd.differentiableAt (hu.mem_nhds ⟨mem_ball_zero_iff.mpr hzr, hs⟩)).differentiableWithinAt

/-- If holomorphic maps `F i` on an open subset `U` of a complex normed space satisfy a summable
norm bound `‖F i y‖ ≤ u i`, then their Fréchet derivatives are absolutely summable at every point
of `U`. -/
theorem _root_.Summable.summable_norm_fderiv_of_norm_le {F : ι → V → E} {U : Set V} {u : ι → ℝ}
    (hu : Summable u) (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hU : IsOpen U)
    (hF_le : ∀ i, ∀ y ∈ U, ‖F i y‖ ≤ u i) {x : V} (hx : x ∈ U) :
    Summable fun i ↦ ‖fderiv ℂ (F i) x‖ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  exact (hu.div_const r).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦
    norm_fderiv_le_of_forall_mem_ball_norm_le ((hF i).mono hrU) hr fun y hy ↦ hF_le i y (hrU hy)

/-- **Termwise differentiation of dominated series.** If holomorphic maps `F i` on an open subset
`U` of a complex normed space satisfy a summable norm bound `‖F i y‖ ≤ u i`, then their sum has
Fréchet derivative `∑' i, fderiv ℂ (F i) x` at every `x ∈ U`. For `V = ℂ` this is
`Complex.hasDerivAt_tsum_of_summable_norm`. -/
theorem _root_.Summable.hasFDerivAt_tsum_of_norm_le [CompleteSpace E] {F : ι → V → E} {U : Set V}
    {u : ι → ℝ} (hu : Summable u) (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hU : IsOpen U)
    (hF_le : ∀ i, ∀ y ∈ U, ‖F i y‖ ≤ u i) {x : V} (hx : x ∈ U) :
    HasFDerivAt (fun y ↦ ∑' i, F i y) (∑' i, fderiv ℂ (F i) x) x := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  have hr2 : 0 < r / 2 := half_pos hr
  have hball {y : V} (hy : y ∈ ball x (r / 2)) : ball y (r / 2) ⊆ U :=
    (ball_half_subset y hy).trans hrU
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  refine hasFDerivAt_tsum_of_isPreconnected (hu.div_const (r / 2)) isOpen_ball
    (convex_ball x (r / 2)).isPreconnected (fun i y hy ↦ ?_) (fun i y hy ↦ ?_)
    (mem_ball_self hr2) (.of_norm_bounded hu fun i ↦ hF_le i x hx) (mem_ball_self hr2)
  · exact ((hF i).differentiableAt (hU.mem_nhds (hball hy (mem_ball_self hr2)))).hasFDerivAt
  · exact norm_fderiv_le_of_forall_mem_ball_norm_le ((hF i).mono (hball hy)) hr2
      fun w hw ↦ hF_le i w (hball hy hw)

/-- **Telescoping step.** If consecutive differences `h (k + 1) - h k`, from the `m`-th on, are
holomorphic on an open set `U` of a complex normed space and are approximated within `2⁻ᵏ` on `U`
by functions `P k` holomorphic on `U`, then on `U` the corrected limit
`h 0 + ∑' k, (h (k + 1) - h k - P k)` is `h m` plus a holomorphic function. -/
theorem _root_.IsOpen.exists_differentiableOn_eqOn_add_tsum [CompleteSpace E] {h P : ℕ → V → E}
    {U : Set V} (hU : IsOpen U) {m : ℕ} (hP : ∀ k, DifferentiableOn ℂ (P k) U)
    (hdiff : ∀ k, m ≤ k → DifferentiableOn ℂ (h (k + 1) - h k) U)
    (hP_le : ∀ k, m ≤ k → ∀ z ∈ U, ‖(h (k + 1) - h k) z - P k z‖ ≤ (1 / 2 : ℝ) ^ k) :
    ∃ K : V → E, DifferentiableOn ℂ K U ∧
      EqOn (fun z ↦ h 0 z + ∑' k, (h (k + 1) - h k - P k) z) (h m + K) U := by
  set e : ℕ → V → E := fun k ↦ h (k + 1) - h k - P k
  have hsumm : Summable fun k ↦ (1 / 2 : ℝ) ^ (k + m) :=
    (summable_nat_add_iff m).2 summable_geometric_two
  refine ⟨fun z ↦ ∑' k, e (k + m) z - ∑ k ∈ Finset.range m, P k z, ?_, fun z hz ↦ ?_⟩
  · refine DifferentiableOn.sub ?_ (DifferentiableOn.fun_sum fun k _ ↦ hP k)
    refine (tendstoUniformlyOn_tsum hsumm fun k z hz ↦ hP_le _ (Nat.le_add_left m k) z hz)
      |>.differentiableOn (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun k _ ↦ ?_) hU
    exact (hdiff (k + m) (Nat.le_add_left m k)).sub (hP (k + m))
  · have hs : Summable fun k ↦ e k z := (summable_nat_add_iff m).1 <|
      .of_norm_bounded hsumm fun k ↦ hP_le _ (Nat.le_add_left m k) z hz
    have htel : ∑ k ∈ Finset.range m, e k z = h m z - h 0 z - ∑ k ∈ Finset.range m, P k z := by
      simp only [e, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_range_sub fun k ↦ h k z]
    simp only [Pi.add_apply]
    rw [← hs.sum_add_tsum_nat_add m, htel]
    abel

/-- **Telescoping step on growing balls.** If consecutive differences `h (k + 1) - h k` are
holomorphic on the growing balls `ball c (r k)` of a complex normed space and are approximated
within `2⁻ᵏ` on `closedBall c (r k)` by entire functions `P k`, then on `ball c (r m)` the corrected
limit `h 0 + ∑' k, (h (k + 1) - h k - P k)` is `h m` plus a holomorphic function. -/
theorem exists_differentiableOn_eqOn_add_tsum [CompleteSpace E] {h P : ℕ → V → E} {c : V}
    {r : ℕ → ℝ} (hr : Monotone r) (hP : ∀ k, Differentiable ℂ (P k))
    (hdiff : ∀ k, DifferentiableOn ℂ (h (k + 1) - h k) (ball c (r k)))
    (hP_lt : ∀ k, ∀ z ∈ closedBall c (r k), ‖(h (k + 1) - h k) z - P k z‖ < (1 / 2 : ℝ) ^ k)
    (m : ℕ) : ∃ K : V → E, DifferentiableOn ℂ K (ball c (r m)) ∧
      EqOn (fun z ↦ h 0 z + ∑' k, (h (k + 1) - h k - P k) z) (h m + K) (ball c (r m)) :=
  isOpen_ball.exists_differentiableOn_eqOn_add_tsum (fun k ↦ (hP k).differentiableOn)
    (fun k hk ↦ (hdiff k).mono (ball_subset_ball (hr hk)))
    fun k hk z hz ↦
      (hP_lt k z (closedBall_subset_closedBall (hr hk) (ball_subset_closedBall hz))).le

end TauCeti
