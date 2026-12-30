/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Convergence
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.CriticalProduct
import TauCeti.Analysis.Sobolev.Local.MeanOscillation
import TauCeti.Analysis.Sobolev.Mollification.VariableRadius
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Sets.Opens

/-!
# Localized smooth approximation of critical Sobolev maps into a smooth retract

Let `K` be a compact subset of a finite-dimensional space that is a smooth retract of a
neighbourhood, for instance a compact submanifold or a compact matrix group. In dimension `d` the
spaces `W^{k,d/k}`, `1 ≤ k < d`, are critical: their elements need not be continuous. Nevertheless a
map `u` in `W^{k,d/k}_loc(Ω)` with values in `K` is a limit of maps of the same kind that are smooth
on a prescribed open set `S` with compact closure in `Ω` and equal to `u` off `S`
(`TauCeti.exists_seq_contDiffOn_mapsTo_tendstoWkpLoc`). No separation between `S` and the set where
`u` is kept is needed, and the approximations converge up to and across the boundary of `S`.

## Proof

Choose a smooth `h` with `0 ≤ h ≤ 1` that is positive exactly on `S`, and mollify `u` at `x` over
the ball of radius `δ h(x)` (`TauCeti.variableMollification`). Off `S` this is `u`, on `S` it is
smooth, and it converges to `u` in `W^{k,d/k}` as `δ → 0`. Its value at a point of `S` is an average
of `u` over a small ball, so by the Poincaré inequality and `W^{k,d/k} ⊆ W^{1,d}` it lies near `K`,
uniformly on `S` (`TauCeti.HasWeakFDerivOn.exists_pos_forall_infEDist_integral_smul_lt`). The
retraction may therefore be applied, and composition with it is continuous on bounded maps in the
critical space (`TauCeti.TendstoWkpLoc.comp_contDiff_of_critical`).

The first-order case for every exponent `d ≤ p < ∞`, without localization, is
`TauCeti.MemW1pLoc.exists_seq_contDiffOn_mapsTo_tendsto`.

## Main results

* `TauCeti.exists_seq_contDiffOn_mapsTo_tendstoWkpLoc`: the localized approximation.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.2.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {Ω S : Opens E} {u : E → F} {K : Set F}

/-- The mollification of variable radius `r` at a point with `r x > 0` is a weighted average over
`B(x, r x)` with a weight as in
`TauCeti.HasWeakFDerivOn.exists_pos_forall_infEDist_integral_smul_lt`. -/
private theorem infEDist_variableMollification_lt (φ : ContDiffBump (0 : E)) (hφ : φ.rOut = 1)
    {c : ℝ≥0} (hc : ∀ y, φ.normed μ y * μ.real (ball (0 : E) 1) ≤ c) {ε : ℝ≥0∞} {x : E} {r₀ : ℝ}
    (H : ∀ r ≤ r₀, ∀ ρ : E → ℝ, (∀ y ∉ ball x r, ρ y = 0) →
      (∀ y ∈ ball x r, ‖ρ y‖ ≤ c / μ.real (ball x r)) → ∫ y, ρ y ∂μ = 1 →
      infEDist (∫ y, ρ y • u y ∂μ) K < ε) {r : E → ℝ} (hr : 0 < r x) (hr₀ : r x ≤ r₀) :
    infEDist (variableMollification (φ.normed μ) r u μ x) K < ε := by
  rw [variableMollification_eq_integral_smul hr.ne']
  refine H (r x) hr₀ _ (fun y hy => ?_) (fun y _ => ?_) ?_
  · refine mul_eq_zero_of_right _ (Function.notMem_support.1 fun h => hy ?_)
    rw [φ.support_normed_eq, hφ, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hr, ← div_eq_inv_mul, div_lt_one hr] at h
    rwa [mem_ball, dist_comm, dist_eq_norm]
  · have hb : 0 < μ.real (ball (0 : E) 1) := 
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    have hrd : 0 < r x ^ finrank ℝ E := pow_pos hr _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (φ.nonneg_normed _)), abs_of_pos hr,
      Measure.addHaar_real_ball_of_pos μ x hr, inv_mul_eq_div, div_le_div_iff₀ hrd (by positivity)]
    calc φ.normed μ _ * (r x ^ finrank ℝ E * μ.real (ball (0 : E) 1))
        = φ.normed μ _ * μ.real (ball (0 : E) 1) * r x ^ finrank ℝ E := by ring
      _ ≤ c * r x ^ finrank ℝ E := by gcongr; exact hc _
  · rw [integral_inv_mul_comp_inv_smul_sub _ hr.ne', φ.integral_normed]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A radius function for the open set `S`: smooth, Lipschitz, positive exactly on `S` and at most
one. -/
private theorem exists_contDiff_lipschitzWith_pos_iff (hS : IsCompact (closure (S : Set E))) :
    ∃ (h : E → ℝ) (L : ℝ≥0), ContDiff ℝ (⊤ : ℕ∞) h ∧ LipschitzWith L h ∧ (∀ x ∉ S, h x = 0) ∧
      (∀ x ∈ S, 0 < h x) ∧ ∀ x, 0 ≤ h x ∧ h x ≤ 1 := by
  obtain ⟨h, hsupp, hh, hrange⟩ := S.isOpen.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  obtain ⟨L, hL⟩ := hh.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hS (hsupp.trans_subset subset_closure))
    (by simp)
  have h01 (x : E) : 0 ≤ h x ∧ h x ≤ 1 := hrange (mem_range_self x)
  refine ⟨h, L, hh, hL, fun x hx => ?_, fun x hx => ?_, h01⟩
  · rwa [← SetLike.mem_coe, ← hsupp, Function.notMem_support] at hx
  · rw [← SetLike.mem_coe, ← hsupp, Function.mem_support] at hx
    exact lt_of_le_of_ne (h01 x).1 (Ne.symm hx)

/-- A normalized bump of outer radius one as the profile of the mollification. -/
private theorem exists_contDiffBump_rOut_eq_one (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ (φ : ContDiffBump (0 : E)) (c : ℝ≥0), φ.rOut = 1 ∧
      ∀ y, φ.normed μ y * μ.real (ball (0 : E) 1) ≤ c := by
  let φ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := φ.continuous_normed.bounded_above_of_compact_support
    (φ.hasCompactSupport_normed (μ := μ))
  refine ⟨φ, (C * μ.real (ball (0 : E) 1)).toNNReal, rfl, fun y => ?_⟩
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  gcongr
  exact (le_abs_self _).trans (hC y)

/-- A sequence of positive radii that are small in the three ways needed below and tend to zero. -/
private theorem exists_seq_pos_le_tendsto {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ) (L : ℝ≥0) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ (∀ j, δ j ≤ r₀) ∧ (∀ j, δ j ≤ ρ) ∧ (∀ j, |δ j| * L ≤ 1 / 2) ∧
      Tendsto δ atTop (𝓝 0) := by
  set c := min (min r₀ ρ) (1 / (2 * ((L : ℝ) + 1)))
  have hc : 0 < c := by positivity
  have hle (j : ℕ) : c / (j + 1) ≤ c := div_le_self hc.le (by simp)
  refine ⟨fun j => c / (j + 1), fun j => by positivity,
    fun j => (hle j).trans ((min_le_left _ _).trans (min_le_left _ _)),
    fun j => (hle j).trans ((min_le_left _ _).trans (min_le_right _ _)), fun j => ?_, ?_⟩
  · rw [abs_of_pos (by positivity)]
    calc c / (j + 1) * L ≤ 1 / (2 * (L + 1)) * (L + 1) :=
          mul_le_mul ((hle j).trans (min_le_right _ _)) (le_add_of_nonneg_right zero_le_one)
            L.coe_nonneg (by positivity)
      _ = 1 / 2 := by field_simp
  · simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c

/-- The mollification of variable radius is smooth on `S` if the radius is positive on `S` and the
balls `closedBall x (r x)` with centre in `S` lie in an open set on which `u` is integrable. -/
private theorem contDiffOn_variableMollification_of_integrableOn {V : Opens E}
    (hu : IntegrableOn u V μ) {φ : ContDiffBump (0 : E)} (hφ : φ.rOut = 1) {r : E → ℝ}
    (hr : ContDiff ℝ (⊤ : ℕ∞) r) (hr0 : ∀ x ∈ S, 0 < r x)
    (hrV : ∀ x ∈ S, closedBall x (r x) ⊆ V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (variableMollification (φ.normed μ) r u μ) S := by
  have hφs (y : E) (hy : 1 < ‖y‖) : φ.normed μ y = 0 := by
    rw [← Function.notMem_support, φ.support_normed_eq, mem_ball_zero_iff, hφ]
    exact hy.le.not_gt
  refine (contDiffOn_variableMollification S.isOpen
    ((integrable_indicator_iff V.isOpen.measurableSet).2 hu).locallyIntegrable φ.contDiff_normed
    hφs hr.contDiffOn fun x hx => (hr0 x hx).ne').congr fun x hx => ?_
  rw [variableMollification_apply, variableMollification_apply]
  refine integral_congr_ae (.of_forall fun y => ?_)
  rcases lt_or_ge 1 ‖y‖ with hy | hy
  · simp [hφs y hy]
  · have hmem : x - r x • y ∈ V := hrV x hx <| by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (hr0 x hx).le]
      exact mul_le_of_le_one_right (hr0 x hx).le hy
    simp only [indicator_of_mem (SetLike.mem_coe.2 hmem)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An open set with compact closure in `Ω` may be enlarged so as to contain `S`. -/
private theorem isCompact_closure_sup {W : Opens E} (hW : IsCompact (closure (W : Set E)))
    (hWΩ : closure (W : Set E) ⊆ Ω) (hS : IsCompact (closure (S : Set E)))
    (hSΩ : closure (S : Set E) ⊆ Ω) :
    IsCompact (closure ((W ⊔ S : Opens E) : Set E)) ∧ closure ((W ⊔ S : Opens E) : Set E) ⊆ Ω := by
  rw [Opens.coe_sup, closure_union]
  exact ⟨hW.union hS, union_subset hWΩ hSΩ⟩

/-- **Mollifications of variable radius stay near `K`.** Let `1 ≤ k ≤ d` and let `u` lie in
`W^{k,d/k}` on every open set with compact closure in `Ω` and take values in `K` almost everywhere.
Let `S` be open with compact closure in `Ω`. For every `ε > 0` there are maps `v j → u` in
`W^{k,d/k}_loc(Ω)` that agree with `u` off `S`, are smooth on `S` and take values within `ε` of `K`
there. -/
private theorem exists_seq_contDiffOn_infEDist_lt_tendstoWkpLoc [FiniteDimensional ℝ F]
    (hk : 1 ≤ k) (hkd : k ≤ finrank ℝ E)
    (hu : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemWkp k (finrank ℝ E / k) W u μ)
    (huK : ∀ᵐ x ∂μ.restrict Ω, u x ∈ K) (hS : IsCompact (closure (S : Set E)))
    (hSΩ : closure (S : Set E) ⊆ Ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : ℕ → E → F, (∀ j, ∀ x ∉ S, v j x = u x) ∧ (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (v j) S) ∧
      (∀ j, ∀ x ∈ S, infEDist (v j x) K < ε) ∧
      (∀ j, ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
        MemWkp k (finrank ℝ E / k) W (v j) μ) ∧
      TendstoWkpLoc k (finrank ℝ E / k) Ω v u atTop μ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hp1 : (1 : ℝ≥0∞) ≤ finrank ℝ E / k :=
    (ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd
  have hp : (finrank ℝ E : ℝ≥0∞) / k ≠ ∞ := ENNReal.natCast_div_natCast_ne_top (by omega)
  obtain ⟨h, L, hh, hL, h0, hpos, h01⟩ := exists_contDiff_lipschitzWith_pos_iff hS
  obtain ⟨φ, c, hφ, hc⟩ := exists_contDiffBump_rOut_eq_one μ
  have hφs (y : E) (hy : 1 < ‖y‖) : φ.normed μ y = 0 := by
    rw [← Function.notMem_support, φ.support_normed_eq, mem_ball_zero_iff, hφ]
    exact hy.le.not_gt
  -- On a neighbourhood `V` of the closure of `S`, `u` is in `W^{1,d}`, so its averages over small
  -- balls lie near `K`.
  obtain ⟨V, hSV, hVΩ, hV⟩ := Opens.exists_between_and_isCompact_closure hS hSΩ
  have hu1 : MemWkp 1 (finrank ℝ E) V u μ := by
    simpa using memWkp_critical_of_le_of_forall (m := 1) (a := 0) (by omega) (by omega)
      (by omega) (by simpa using hu) hV hVΩ
  obtain ⟨D, hDp, hD⟩ := hu1.exists_memLp_hasWeakFDerivOn
  obtain ⟨r₀, hr₀, hr₀K⟩ := hD.exists_pos_forall_infEDist_integral_smul_lt hDp.memLpLoc
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) huK) hS hSV c hε
  obtain ⟨ρ, hρ, hρV⟩ := hS.exists_cthickening_subset_open V.isOpen hSV
  have : IsFiniteMeasure (μ.restrict (V : Set E)) :=
    isFiniteMeasure_restrict.2 (hV.isBounded.subset subset_closure).measure_lt_top.ne
  -- The radii `δ j * h`.
  obtain ⟨δ, hδpos, hδr, hδρ, hδL, hδ0⟩ := exists_seq_pos_le_tendsto hr₀ hρ L
  have hrle (j : ℕ) (x : E) : (δ j • h) x ≤ δ j := by
    simpa using mul_le_of_le_one_right (hδpos j).le (h01 x).2
  have hrpos (j : ℕ) (x : E) (hx : x ∈ S) : 0 < (δ j • h) x := mul_pos (hδpos j) (hpos x hx)
  have hbdd {W : Opens E} (hW : IsCompact (closure (W : Set E))) :
      IsBounded ((W ⊔ S : Opens E) : Set E) := by
    rw [Opens.coe_sup]
    exact (hW.isBounded.subset subset_closure).union (hS.isBounded.subset subset_closure)
  have h0' (W : Opens E) (x : E) (hx : x ∉ W ⊔ S) : h x = 0 :=
    h0 x fun hxS => hx (Opens.mem_sup.2 (.inr hxS))
  refine ⟨fun j => variableMollification (φ.normed μ) (δ j • h) u μ, fun j x hx => ?_,
    fun j => ?_, fun j x hx => ?_, fun j W hW hWΩ => ?_, tendstoWkpLoc_iff.2 fun W hW hWΩ => ?_⟩
  · exact variableMollification_eq_self φ.integral_normed (by simp [h0 x hx])
  · refine contDiffOn_variableMollification_of_integrableOn
      ((hu V hV hVΩ).memLp.integrable hp1) hφ (contDiff_const.smul hh) (hrpos j) fun x hx y hy => ?_
    exact hρV (mem_cthickening_of_dist_le y x _ _ (subset_closure hx)
      ((mem_closedBall.1 hy).trans ((hrle j x).trans (hδρ j))))
  · exact infEDist_variableMollification_lt φ hφ hc (hr₀K x (subset_closure hx)) (hrpos j x hx)
      ((hrle j x).trans (hδr j))
  · obtain ⟨hW', hW'Ω⟩ := isCompact_closure_sup hW hWΩ hS hSΩ
    exact ((hu _ hW' hW'Ω).variableMollification hp1 (hbdd hW) φ.contDiff_normed hφs hh hL
      (h0' W) (hδL j)).mono le_sup_left
  · obtain ⟨hW', hW'Ω⟩ := isCompact_closure_sup hW hWΩ hS hSΩ
    exact (((hu _ hW' hW'Ω).tendstoWkp_variableMollification hp1 hp (hbdd hW) φ.contDiff_normed
      hφs φ.integral_normed hh (h0' W)).comp_tendsto hδ0).mono le_sup_left

/-- Local convergence of uniformly bounded maps in `W^{k,p}` is bounded convergence in `L^∞` on
relatively compact open sets. -/
private theorem boundedTendstoLp_top_of_ae_norm_le {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {v : ℕ → E → F} {R : ℝ} (hvR : ∀ j, ∀ᵐ x ∂μ.restrict Ω, ‖v j x‖ ≤ R)
    (huR : ∀ᵐ x ∂μ.restrict Ω, ‖u x‖ ≤ R) {W : Opens E} (hW : IsCompact (closure (W : Set E)))
    (hWΩ : closure (W : Set E) ⊆ Ω) (hv : ∀ j, MemWkp k p W (v j) μ) (hu : MemWkp k p W u μ)
    (hvt : TendstoWkp k p W v u atTop μ) : BoundedTendstoLp ∞ v u atTop (μ.restrict W) := by
  have : IsFiniteMeasure (μ.restrict (W : Set E)) := isFiniteMeasure_restrict.2
    (hW.isBounded.subset subset_closure).measure_lt_top.ne
  have hvR' j := ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hWΩ) (hvR j)
  have hvm j := memLp_top_of_bound (hv j).memLp.aestronglyMeasurable R (hvR' j)
  refine boundedTendstoLp_top_of_tendsto hp1 (.of_forall hvm)
    (memLp_top_of_bound hu.memLp.aestronglyMeasurable R
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hWΩ) huR))
    ⟨ENNReal.ofReal R, ENNReal.ofReal_ne_top, .of_forall fun j => ?_⟩ hvt.tendsto_eLpNorm
  rw [eLpNorm_exponent_top (hvm j).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (hvR' j)

/-- **Localized smooth approximation of critical maps into a smooth retract.** Let `Ω` be open in
dimension `d` and `1 ≤ k < d`. Let `K` be a compact subset of a finite-dimensional space `F` that is
a smooth retract of an open neighbourhood `N`: there is `π : N → K`, smooth on `N`, with `π y = y`
for `y ∈ K`. Let `u : Ω → K` lie in `W^{k,d/k}` on every open set with compact closure in `Ω`, and
let `S` be open with compact closure in `Ω`. Then there are maps `w j` that are smooth on `S` with
values in `K` there, agree with `u` off `S`, lie in `W^{k,d/k}` on every open set with compact
closure in `Ω`, and converge to `u` in `W^{k,d/k}_loc(Ω)`.

The open set `S` is where `u` is changed. To keep `u` on an open set `V` and to make it smooth on an
open `W ⊆ U` disjoint from `V`, take `S = U \ closure V`, which contains `W`. -/
theorem exists_seq_contDiffOn_mapsTo_tendstoWkpLoc [FiniteDimensional ℝ F] (hk : 1 ≤ k)
    (hkd : k < finrank ℝ E)
    (hu : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      MemWkp k (finrank ℝ E / k) W u μ)
    (hK : IsCompact K) (huK : ∀ᵐ x ∂μ.restrict Ω, u x ∈ K) {N : Set F} (hN : IsOpen N)
    (hKN : K ⊆ N) {π : F → F} (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π N) (hπN : MapsTo π N K)
    (hπK : ∀ y ∈ K, π y = y) (hS : IsCompact (closure (S : Set E)))
    (hSΩ : closure (S : Set E) ⊆ Ω) :
    ∃ w : ℕ → E → F, (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (w j) S) ∧ (∀ j, ∀ x ∈ S, w j x ∈ K) ∧
      (∀ j, ∀ x ∉ S, w j x = u x) ∧
      (∀ j, ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
        MemWkp k (finrank ℝ E / k) W (w j) μ) ∧
      TendstoWkpLoc k (finrank ℝ E / k) Ω w u atTop μ := by
  classical
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hp1 : (1 : ℝ≥0∞) ≤ finrank ℝ E / k :=
    (ENNReal.one_le_natCast_div_natCast_iff (by omega)).2 hkd.le
  -- Replace `π` by a globally defined `C^k` map that agrees with it near `K`.
  obtain ⟨g, η, hη, hg, -, hgπ⟩ := hK.exists_contDiff_hasCompactSupport_eqOn_thickening k
    fun y hy => (hπ.contDiffAt (hN.mem_nhds (hKN hy))).of_le (by exact_mod_cast le_top)
  obtain ⟨η', hη', hηN⟩ := hK.exists_thickening_subset_open hN hKN
  set ε := min η η'
  have hε : 0 < ε := lt_min hη hη'
  obtain ⟨v, hvu, hvs, hvK, hv, hvt⟩ := exists_seq_contDiffOn_infEDist_lt_tendstoWkpLoc hk hkd.le
    hu huK hS hSΩ (ENNReal.ofReal_pos.2 hε)
  have hvε (j : ℕ) {x : E} (hx : x ∈ S) : v j x ∈ thickening ε K := by
    simpa [thickening] using hvK j x hx
  have hgv (j : ℕ) {x : E} (hx : x ∈ S) : g (v j x) = π (v j x) :=
    hgπ (thickening_mono (min_le_left _ _) K (hvε j hx))
  have hvN (j : ℕ) {x : E} (hx : x ∈ S) : v j x ∈ N :=
    hηN (thickening_mono (min_le_right _ _) K (hvε j hx))
  -- The approximations are bounded by a common constant.
  obtain ⟨R, hR⟩ := (hK.isBounded.thickening (δ := ε)).exists_norm_le
  have huR : ∀ᵐ x ∂μ.restrict Ω, ‖u x‖ ≤ R :=
    huK.mono fun x hx => hR _ (self_subset_thickening hε K hx)
  have hvR (j : ℕ) : ∀ᵐ x ∂μ.restrict Ω, ‖v j x‖ ≤ R := huR.mono fun x hx =>
    (em (x ∈ S)).elim (fun hxS => hR _ (hvε j hxS)) fun hxS => (hvu j x hxS).symm ▸ hx
  have hb (W : Opens E) (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
      BoundedTendstoLp ∞ v u atTop (μ.restrict W) :=
    boundedTendstoLp_top_of_ae_norm_le hp1 hvR huR hW hWΩ (fun j => hv j W hW hWΩ) (hu W hW hWΩ)
      (hvt.tendstoWkp hW hWΩ)
  -- Compose with `g`; almost everywhere on `Ω` this changes nothing off `S`.
  have hgu : (fun x => g (u x)) =ᵐ[μ.restrict Ω] u := huK.mono fun x hx =>
    (hgπ (self_subset_thickening hη K hx)).trans (hπK _ hx)
  have hw (j : ℕ) : (fun x => g (v j x)) =ᵐ[μ.restrict Ω]
      fun x => if x ∈ S then π (v j x) else u x := by
    filter_upwards [hgu] with x hx
    split_ifs with hxS
    · exact hgv j hxS
    · rw [hvu j x hxS, hx]
  refine ⟨fun j x => if x ∈ S then π (v j x) else u x, fun j => ?_, fun j x hx => ?_,
    fun j x hx => ite_eq_right hx, fun j W hW hWΩ => ?_, ?_⟩
  · exact (hπ.comp (hvs j) fun x hx => hvN j hx).congr fun x hx => ite_eq_left hx
  · simpa only [ite_eq_left hx] using hπN (hvN j hx)
  · refine (memWkp_comp_contDiff_of_critical_of_forall hk hkd hg (fun W hW hWΩ => ?_) (hv j) hW
      hWΩ).congr_ae (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hWΩ) (hw j))
    exact memLp_top_of_bound (hv j W hW hWΩ).memLp.aestronglyMeasurable R
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hWΩ) (hvR j))
  · exact (TendstoWkpLoc.comp_contDiff_of_critical hk hkd hg hb
      (fun W hW hWΩ => .of_forall fun j => hv j W hW hWΩ) hu hvt).congr_ae (.of_forall hw) hgu

end TauCeti
